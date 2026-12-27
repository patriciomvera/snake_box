import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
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

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s700251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371954918371161129118) (lf 57349) (lf 57349)) (node (lf 1269787) (lf 14020102025498824769596) (lf 1269787) (lf 1269787)) (node (lf 483383) (lf 3195219) (lf 483383) (lf 483383)) (lf 113813212455051)) (node (node (lf 40134926016521) (lf 66528037642341) (lf 40134926016521) (lf 40134926016521)) (node (lf 15100797073) (lf 141304359002353) (lf 15100797073) (lf 15100797073)) (node (lf 106115288719529) (lf 3195253) (lf 106115288719529) (lf 106115288719529)) (lf 7583899665)) (node (node (lf 42334217674757) (lf 69826438094895) (lf 42334217674757) (lf 42334217674757)) (node (lf 1035923583082487942) (lf 3457297) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9298023808193998979228) (lf 53332287332425)) (node (node (lf 1224988445433233416) (lf 140204444672215) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11879686315) (lf 3506477) (lf 11879686315) (lf 11879686315)) (lf 11953940561512800755716) (lf 68725987057741))) (node (node (node (lf 4630683653) (lf 17248821465) (lf 4630683653) (lf 4630683653)) (node (lf 981886983952621706) (lf 69827243728991) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12416622757) (lf 3293529) (lf 12416622757) (lf 12416622757)) (lf 121509793849485)) (node (node (lf 110512261111941) (lf 8255266859) (lf 110512261111941) (lf 110512261111941)) (node (lf 1351717) (lf 141303956119745) (lf 1351717) (lf 1351717)) (node (lf 1531963) (lf 3473785) (lf 1531963) (lf 1531963)) (lf 5973385285)) (node (node (lf 112710479126669) (lf 140203773452495) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940888539839889416) (lf 3473689) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 69823216672799) (lf 119311441666201)) (node (node (lf 46732801187861) (lf 66528440295481) (lf 46732801187861) (lf 46732801187861)) (node (lf 61026049810447) (lf 3424565) (lf 61026049810447) (lf 61026049810447)) (lf 47833655336967) (lf 139103322218709))) (node (node (node (lf 4764803079) (lf 6778560549) (lf 4764803079) (lf 4764803079)) (node (lf 10537361557) (lf 140204578889951) (lf 10537361557) (lf 10537361557)) (node (lf 7986405415) (lf 3514795) (lf 7986405415) (lf 7986405415)) (lf 131405532717255)) (node (node (lf 1812062219) (lf 15772262573) (lf 1812062219) (lf 1812062219)) (node (lf 95119098552453) (lf 3326211) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738222026797) (lf 3506557) (lf 35738222026797) (lf 35738222026797)) (lf 16443416773)) (node (node (lf 43432789811215) (lf 68727597867061) (lf 43432789811215) (lf 43432789811215)) (node (lf 58827026571307) (lf 3408159) (lf 58827026571307) (lf 58827026571307)) (lf 7084410014100092207262) (lf 6376104027)) (node (node (lf 47830433718279) (lf 1153058410315284696) (lf 47830433718279) (lf 47830433718279)) (node (lf 7010555477762724118670) (lf 3408193) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 127007486173319) (lf 53332690001999))) (node (node (node (lf 7305658333200028598407) (lf 7986798631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10551960965571011592206) (lf 70927023808609) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953558553) (lf 3211625) (lf 35737953558553) (lf 35737953558553)) (lf 7583948877)) (node (node (lf 7453250302387237781643) (lf 1957999) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 56627600613383) (lf 3178761) (lf 56627600613383) (lf 56627600613383)) (node (lf 106115557187757) (lf 1638472) (lf 106115557187757) (lf 106115557187757)) (lf 14564384967)) (node (node (lf 113810124972175) (lf 1135043461982748852) (lf 113810124972175) (lf 113810124972175)) (node (lf 129204361715851) (lf 3326247) (lf 129204361715851) (lf 129204361715851)) (lf 17248559295) (lf 16846151899)) (node (node (lf 31337759301641) (lf 13946306040904549089338) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751766697) (lf 3342663) (lf 106114751766697) (lf 106114751766697)) (lf 118760746303684) (lf 140202833862875)))) (node (node (node (node (lf 1106053) (lf 6510338141) (lf 1106053) (lf 1106053)) (node (lf 50031738724379) (lf 16980598973) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532087) (lf 3342675) (lf 1532087) (lf 1532087)) (lf 129206509461643)) (node (node (lf 79791760605869319544422404) (lf 66527500738601) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15100780697) (lf 141304358969537) (lf 15100780697) (lf 15100780697)) (node (lf 106115288703145) (lf 3342709) (lf 106115288703145) (lf 106115288703145)) (lf 12396716473472877395984)) (node (node (lf 81000834017446539126980612) (lf 140203907735787) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31338833174565) (lf 3195157) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956091) (lf 48933972287513)) (node (node (lf 11879456911) (lf 136905775308983) (lf 11879456911) (lf 11879456911)) (node (lf 11611234445) (lf 3440943) (lf 11611234445) (lf 11611234445)) (lf 125907840344261) (lf 51132995575837))) (node (node (node (lf 10000343173) (lf 876647) (lf 10000343173) (lf 10000343173)) (node (lf 51129237069845) (lf 69826975227999) (lf 51129237069845) (lf 51129237069845)) (node (lf 16443220149) (lf 3178845) (lf 16443220149) (lf 16443220149)) (lf 13758931085)) (node (node (lf 110512261243017) (lf 2056427) (lf 110512261243017) (lf 110512261243017)) (node (lf 29139809902597) (lf 9482770506746634698944) (lf 29139809902597) (lf 29139809902597)) (node (lf 3959775259) (lf 3187075) (lf 3959775259) (lf 3959775259)) (lf 6241820693)) (node (node (lf 112711552966797) (lf 9372026984762366017710) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716705222823) (lf 3195163) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 123709622493337)) (node (node (lf 10182981059645553156100) (lf 66528305946681) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 61027123585039) (lf 3408183) (lf 61027123585039) (lf 61027123585039)) (lf 12027736550504854519879) (lf 139103322218653))) (node (node (node (lf 2617434119) (lf 1876133) (lf 2617434119) (lf 2617434119)) (node (lf 8117414155484147122316) (lf 9445881521099734106334) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639143) (lf 3228003) (lf 12416639143) (lf 12416639143)) (lf 131405532717199)) (node (node (lf 5033517067) (lf 16980517069) (lf 5033517067) (lf 5033517067)) (node (lf 125905424130181) (lf 3424517) (lf 125905424130181) (lf 125905424130181)) (node (lf 68723570860077) (lf 3408255) (lf 68723570860077) (lf 68723570860077)) (lf 1761367)) (node (node (lf 25840603750407) (lf 68727329300565) (lf 25840603750407) (lf 25840603750407)) (node (lf 32438747488267) (lf 3522847) (lf 32438747488267) (lf 32438747488267)) (lf 9371810785588483047582) (lf 6376087627)) (node (node (lf 47832447049751) (lf 1153058410180837560) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715618958) (lf 3522881) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5973286983) (lf 53332689936415))) (node (node (node (lf 40133315338247) (lf 16040911047) (lf 40133315338247) (lf 40133315338247)) (node (lf 10671546511) (lf 70927023611969) (lf 10671546511) (lf 10671546511)) (node (lf 66524279136281) (lf 3244399) (lf 66524279136281) (lf 66524279136281)) (lf 5302198289)) (node (node (lf 42332338626571) (lf 69826572574823) (lf 42332338626571) (lf 42332338626571)) (node (lf 56628540137479) (lf 3358987) (lf 56628540137479) (lf 56628540137479)) (node (lf 139100906021037) (lf 1966192) (lf 139100906021037) (lf 139100906021037)) (lf 16577716439)) (node (node (lf 113811198697611) (lf 69827109511271) (lf 113811198697611) (lf 113811198697611)) (node (lf 1053944579064422538) (lf 3457321) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 12953526449) (lf 16846119067)) (node (node (lf 48932092846101) (lf 140204578791643) (lf 48932092846101) (lf 48932092846101)) (node (lf 132504104607917) (lf 3195211) (lf 132504104607917) (lf 132504104607917)) (lf 118760746303624) (lf 123710025162911)))) (node (node (node (node (lf 1089541) (lf 141302345490653) (lf 1089541) (lf 1089541)) (node (lf 10404368998033204142090) (lf 16980549821) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 3825639461) (lf 3359063) (lf 3825639461) (lf 3825639461)) (lf 1679437)) (node (node (lf 92919001325703) (lf 62129453998121) (lf 92919001325703) (lf 92919001325703)) (node (lf 12953264273) (lf 141304224751857) (lf 12953264273) (lf 12953264273)) (node (lf 106115288604825) (lf 3252619) (lf 106115288604825) (lf 106115288604825)) (lf 745559)) (node (node (lf 112709673787531) (lf 132507192058063) (lf 112709673787531) (lf 112709673787531)) (node (lf 57728185999399) (lf 3326229) (lf 57728185999399) (lf 57728185999399)) (lf 35738356146207) (lf 66526963769369)) (node (node (lf 11879456905) (lf 1144050661371592886) (lf 11879456905) (lf 11879456905)) (node (lf 12684992677) (lf 3162419) (lf 12684992677) (lf 12684992677)) (lf 125907571875973) (lf 105181121517887267174711324))) (node (node (node (lf 13221601413) (lf 1925351) (lf 13221601413) (lf 13221601413)) (node (lf 33537050976269) (lf 115457138711704186634747998) (lf 33537050976269) (lf 33537050976269)) (node (lf 9002857885867424645268) (lf 3244383) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7449731143)) (node (node (lf 7379454317793297612932) (lf 16040943787) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 55528894341157) (lf 3195139) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819341499) (lf 3277179) (lf 12819341499) (lf 12819341499)) (lf 102762974726248130400518164)) (node (node (lf 1171471) (lf 1657395039200723048) (lf 1171471) (lf 1171471)) (node (lf 828759099802173604) (lf 3326235) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200686117023) (lf 136904298930377)) (node (node (lf 954862087519273109) (lf 113643749955258445950812216) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11142328850567594852366) (lf 3522871) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 118211393167559) (lf 139103053652125))) (node (node (node (lf 10134560903) (lf 1892455) (lf 10134560903) (lf 10134560903)) (node (lf 52228882915351) (lf 9445881518900173848766) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292311) (lf 3375461) (lf 12819292311) (lf 12819292311)) (lf 1071978770998051014)) (node (node (lf 11476770955) (lf 16980418733) (lf 11476770955) (lf 11476770955)) (node (lf 1026919682362613892) (lf 3514795) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 68723839311925) (lf 1179664) (lf 68723839311925) (lf 68723839311925)) (lf 5973401623)) (node (node (lf 81605370723237347941498886) (lf 13724936103172250566740) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 10994736881380184383498) (lf 3260709) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 11806492703664705601592) (lf 6107521051)) (node (node (lf 963857191877664902) (lf 69827377979451) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 97318524526737) (lf 3227973) (lf 97318524526737) (lf 97318524526737)) (lf 7047159881) (lf 69825364451359))) (node (node (node (lf 13745036271621) (lf 15503777959) (lf 13745036271621) (lf 13745036271621)) (node (lf 10671595673) (lf 70926889525345) (lf 10671595673) (lf 10671595673)) (node (lf 31339638497305) (lf 3375473) (lf 31339638497305) (lf 31339638497305)) (lf 6510190665)) (node (node (lf 15944059559941) (lf 69826572574767) (lf 15944059559941) (lf 15944059559941)) (node (lf 96218610196615) (lf 3244301) (lf 96218610196615) (lf 96218610196615)) (lf 103915996946589) (lf 9076798002144061472918)) (node (node (lf 6420178585566483398790) (lf 69826975162455) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538124898317) (lf 3244331) (lf 33538124898317) (lf 33538124898317)) (lf 9445602264933595545776) (lf 68725987057755)) (node (node (lf 10330573028832560988168) (lf 1144052309766652090) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 132503030800529) (lf 3342667) (lf 132503030800529) (lf 132503030800529)) (lf 50032947060747) (lf 140202699612367)))) (node (node (node (node (lf 4630585349) (lf 17248821471) (lf 4630585349) (lf 4630585349)) (node (lf 120407060603019) (lf 70927023726687) (lf 120407060603019) (lf 120407060603019)) (node (lf 7852171301) (lf 3539287) (lf 7852171301) (lf 7852171301)) (lf 121509793849541)) (node (node (lf 92918464454789) (lf 108807751456828358694338600) (lf 92918464454789) (lf 92918464454789)) (node (lf 864778000343957648) (lf 141304224686273) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 7084382990303170461848) (lf 3375481) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1794263)) (node (node (lf 86321394720901) (lf 132507191861423) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112224777) (lf 3326231) (lf 57727112224777) (lf 57727112224777)) (lf 69823216705583) (lf 123709622509769)) (node (node (lf 29139004497941) (lf 66528440393833) (lf 29139004497941) (lf 29139004497941)) (node (lf 25841409253391) (lf 3309875) (lf 25841409253391) (lf 25841409253391)) (lf 1026937276696404100) (lf 139103053766861))) (node (node (node (lf 7231862348606289805445) (lf 7047258181) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10478164980977407000588) (lf 115457138711701987074490430) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7986421815) (lf 3408225) (lf 7986421815) (lf 7986421815)) (lf 7449731087)) (node (node (lf 1006739467) (lf 16175161549) (lf 1006739467) (lf 1006739467)) (node (lf 10773348923201055662084) (lf 3260675) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16845889723) (lf 3391869) (lf 16845889723) (lf 16845889723)) (lf 14564368533)) (node (node (lf 17043571204103) (lf 140753663541424) (lf 17043571204103) (lf 17043571204103)) (node (lf 828759099802157192) (lf 3473693) (lf 828759099802157192) (lf 828759099802157192)) (lf 105015642808479) (lf 9150593986187843240088)) (node (node (lf 17044108140551) (lf 141303956299961) (lf 17044108140551) (lf 17044108140551)) (node (lf 105015240155279) (lf 3440955) (lf 105015240155279) (lf 105015240155279)) (lf 118210990497927) (lf 1826911))) (node (node (node (lf 13355835527) (lf 7047274535) (lf 13355835527) (lf 13355835527)) (node (lf 34636696838159) (lf 70927023841393) (lf 34636696838159) (lf 34636696838159)) (node (lf 16577388695) (lf 3506533) (lf 16577388695) (lf 16577388695)) (lf 1071978770998018190)) (node (node (lf 13624270987) (lf 1080992568731861164) (lf 13624270987) (lf 13624270987)) (node (lf 25841275035655) (lf 3424519) (lf 25841275035655) (lf 25841275035655)) (node (lf 33538661785629) (lf 1376296) (lf 33538661785629) (lf 33538661785629)) (lf 7986667591)) (node (node (lf 87420906365063) (lf 139104933028053) (lf 87420906365063) (lf 87420906365063)) (node (lf 129204361732267) (lf 3211559) (lf 129204361732267) (lf 129204361732267)) (lf 1441222253865304120) (lf 14832853195)) (node (node (lf 1253401) (lf 69827243630683) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 3211591) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125765) (lf 69825364353055))) (node (node (node (lf 40133852209157) (lf 62129454243881) (lf 40133852209157) (lf 40133852209157)) (node (lf 10671562897) (lf 70926621089857) (lf 10671562897) (lf 10671562897)) (node (lf 66524816023593) (lf 3482023) (lf 66524816023593) (lf 66524816023593)) (lf 6510190609)) (node (node (lf 42333143965709) (lf 61030076637231) (lf 42333143965709) (lf 42333143965709)) (node (lf 127004935774343) (lf 3326223) (lf 127004935774343) (lf 127004935774343)) (lf 7084401006900703232156) (lf 53332287348761)) (node (node (lf 1187857) (lf 13798732086666477748310) (lf 1187857) (lf 1187857)) (node (lf 1351104630041640972) (lf 3375405) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 55530236715013) (lf 68725718605853)) (node (node (lf 14563877013) (lf 14020102025499227619420) (lf 14563877013) (lf 14563877013)) (node (lf 8855301943827497320592) (lf 3211601) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12175328519691929477130) (lf 140202699579551))))) (node (node (node (node (node (lf 90117) (lf 9371954918370892693662) (lf 90117) (lf 90117)) (node (lf 17044376608779) (lf 16980599029) (lf 17044376608779) (lf 17044376608779)) (node (lf 168229171806260) (lf 3227987) (lf 168229171806260) (lf 168229171806260)) (lf 120410282221707)) (node (node (lf 40134926082057) (lf 62129454227529) (lf 40134926082057) (lf 40134926082057)) (node (lf 15101075615) (lf 141304359002337) (lf 15101075615) (lf 15101075615)) (node (lf 136902151184567) (lf 3228021) (lf 136902151184567) (lf 136902151184567)) (lf 7584096273)) (node (node (lf 42334217805837) (lf 110621361578709332567834702) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035927981128999046) (lf 3490065) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1564735) (lf 66526963769429)) (node (node (lf 9731956877) (lf 140204444672183) (lf 9731956877) (lf 9731956877)) (node (lf 103915460059301) (lf 3522861) (lf 103915460059301) (lf 103915460059301)) (lf 11953940565910847266820) (lf 53332555702301))) (node (node (node (lf 4630814725) (lf 1153045214564942040) (lf 4630814725) (lf 4630814725)) (node (lf 1286173) (lf 69827243663455) (lf 1286173) (lf 1286173)) (node (lf 12416622741) (lf 3359067) (lf 12416622741) (lf 12416622741)) (lf 13758980237)) (node (node (lf 92919001391241) (lf 7181262891) (lf 92919001391241) (lf 92919001391241)) (node (lf 29140078370853) (lf 141303419248833) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094124075) (lf 3506553) (lf 4094124075) (lf 4094124075)) (lf 7852466261)) (node (node (lf 112711552868493) (lf 140203773452463) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940896786378440712) (lf 3490073) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 69823216607263) (lf 136903762043033)) (node (node (lf 10182836931263069331460) (lf 66528440164409) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 34637770711055) (lf 3506485) (lf 34637770711055) (lf 34637770711055)) (lf 47834057990151) (lf 123709890928797))) (node (node (node (lf 1543626759) (lf 13134604255219358924836) (lf 1543626759) (lf 1543626759)) (node (lf 12684861595) (lf 140204578824415) (lf 12684861595) (lf 12684861595)) (node (lf 7986405399) (lf 3539297) (lf 7986405399) (lf 7986405399)) (lf 113813078204559)) (node (node (lf 2885804043) (lf 16980517093) (lf 2885804043) (lf 2885804043)) (node (lf 125905692598437) (lf 3350935) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222026781) (lf 3539325) (lf 35738222026781) (lf 35738222026781)) (lf 14295802005)) (node (node (lf 43433863553039) (lf 66528306045013) (lf 43433863553039) (lf 43433863553039)) (node (lf 32438613270539) (lf 3440927) (lf 32438613270539) (lf 32438613270539)) (lf 9371810785588751548590) (lf 6241869899)) (node (node (lf 47832447000599) (lf 1153058410315284664) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 3440961) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035945575462789254) (lf 69825498701911))) (node (node (node (lf 1122313) (lf 6912794663) (lf 1122313) (lf 1122313)) (node (lf 10551960982613777399830) (lf 70927023808577) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524816023607) (lf 3309929) (lf 66524816023607) (lf 66524816023607)) (lf 5302231057)) (node (node (lf 1155085) (lf 69826572574827) (lf 1155085) (lf 1155085)) (node (lf 30239724199943) (lf 3211529) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115557187741) (lf 1671244) (lf 106115557187741) (lf 106115557187741)) (lf 16577667287)) (node (node (lf 113811198713999) (lf 1117027413064843444) (lf 113811198713999) (lf 113811198713999)) (node (lf 1053944579064430763) (lf 3375401) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12953559225) (lf 14967070875)) (node (node (lf 48929945346057) (lf 140204713140459) (lf 48929945346057) (lf 48929945346057)) (node (lf 97318390276241) (lf 3424585) (lf 97318390276241) (lf 97318390276241)) (lf 972888033719779464) (lf 123710025195679)))) (node (node (node (node (lf 1138821) (lf 6510338137) (lf 1138821) (lf 1138821)) (node (lf 50029859659787) (lf 17249050869) (lf 50029859659787) (lf 50029859659787)) (node (lf 12483739828) (lf 3391829) (lf 12483739828) (lf 12483739828)) (lf 1053962173398221003)) (node (node (lf 84122371432583) (lf 57731139051561) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953297041) (lf 141304358904033) (lf 12953297041) (lf 12953297041)) (node (lf 136902151184565) (lf 3162487) (lf 136902151184565) (lf 136902151184565)) (lf 12396716473472743178256)) (node (node (lf 81000834017453136196747268) (lf 132507192090831) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 22542605918217) (lf 3227925) (lf 22542605918217) (lf 22542605918217)) (lf 35738356211759) (lf 66526426865689)) (node (node (lf 9731940489) (lf 140204310323415) (lf 9731940489) (lf 9731940489)) (node (lf 11879686309) (lf 3457327) (lf 11879686309) (lf 11879686309)) (lf 112713432342661) (lf 68725718556701))) (node (node (node (lf 11074084997) (lf 194620672491620) (lf 11074084997) (lf 11074084997)) (node (lf 33537051025421) (lf 69826975227967) (lf 33537051025421) (lf 33537051025421)) (node (lf 12148056213) (lf 3244381) (lf 12148056213) (lf 12148056213)) (lf 14832738445)) (node (node (lf 6198790635083801870468) (lf 1925323) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528894308389) (lf 9482770504547611443392) (lf 55528894308389) (lf 55528894308389)) (node (lf 8254873643) (lf 3195259) (lf 8254873643) (lf 8254873643)) (lf 7852433477)) (node (node (lf 6346382602072256233604) (lf 9372022478413690945710) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716168335497) (lf 3244315) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117047) (lf 136903762026697)) (node (node (lf 117108525703317) (lf 66527500640313) (lf 117108525703317) (lf 117108525703317)) (node (lf 11142112669538808283150) (lf 3424567) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12027736546106405347334) (lf 139103053717709))) (node (node (node (lf 4765048839) (lf 16443547845) (lf 4765048839) (lf 4765048839)) (node (lf 1302559) (lf 9445881521099734106302) (lf 1302559) (lf 1302559)) (node (lf 12416639127) (lf 3260771) (lf 12416639127) (lf 12416639127)) (lf 131406606491847)) (node (node (lf 80396297311661228071944203) (lf 16980517037) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 125906229502117) (lf 3449251) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860061) (lf 3473791) (lf 68723570860061) (lf 68723570860061)) (lf 6376071255)) (node (node (lf 43432789794823) (lf 68727329300533) (lf 43432789794823) (lf 43432789794823)) (node (lf 58827831894059) (lf 3178789) (lf 58827831894059) (lf 58827831894059)) (lf 9371806279240076607646) (lf 8255168603)) (node (node (lf 10256777044238889312262) (lf 2056315) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8781505959233624260750) (lf 3547567) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7047028807) (lf 69825498701855))) (node (node (node (lf 22541666164743) (lf 16040911015) (lf 22541666164743) (lf 22541666164743)) (node (lf 12819095695) (lf 70926889590897) (lf 12819095695) (lf 12819095695)) (node (lf 35737953542185) (lf 3260783) (lf 35737953542185) (lf 35737953542185)) (lf 7584096335)) (node (node (lf 24740957888523) (lf 62129856897103) (lf 24740957888523) (lf 24740957888523)) (node (lf 10847144912192706764806) (lf 3391755) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 139100906021021) (lf 2031736) (lf 139100906021021) (lf 139100906021021)) (lf 16577650887)) (node (node (lf 113810124955783) (lf 69827109511255) (lf 113810124955783) (lf 113810124955783)) (node (lf 1417261) (lf 3506473) (lf 1417261) (lf 1417261)) (lf 141300197695665) (lf 9224371956933029609626)) (node (node (lf 10330428896601853558792) (lf 140204578660539) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833297) (lf 3244363) (lf 132503030833297) (lf 132503030833297)) (lf 118760746287240) (lf 140202833862863)))) (node (node (node (node (lf 872488965) (lf 15101321437) (lf 872488965) (lf 872488965)) (node (lf 10404369013426366930954) (lf 16980353213) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 3825639445) (lf 3424599) (lf 3825639445) (lf 3825639445)) (lf 6241755205)) (node (node (lf 110511187370119) (lf 66527500509225) (lf 110511187370119) (lf 110511187370119)) (node (lf 15100747921) (lf 141304224751841) (lf 15100747921) (lf 15100747921)) (node (lf 136902151184553) (lf 3277175) (lf 136902151184553) (lf 136902151184553)) (lf 185823505596500)) (node (node (lf 95118293049483) (lf 132507192058031) (lf 95118293049483) (lf 95118293049483)) (node (lf 57727112241161) (lf 3211543) (lf 57727112241161) (lf 57727112241161)) (lf 69823350956079) (lf 66526426767385)) (node (node (lf 792713258540826760) (lf 1117028512710705334) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11611185293) (lf 3195187) (lf 11611185293) (lf 11611185293)) (lf 125908377247941) (lf 123709890977997))) (node (node (node (lf 11074183301) (lf 15705358564) (lf 11074183301) (lf 11074183301)) (node (lf 51129237020685) (lf 115457138711704186634747966) (lf 51129237020685) (lf 51129237020685)) (node (lf 1499191) (lf 3293535) (lf 1499191) (lf 1499191)) (lf 5302181903)) (node (node (lf 7379454317793767399558) (lf 16846250187) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 55528357404677) (lf 3219847) (lf 55528357404677) (lf 55528357404677)) (node (lf 16845873339) (lf 3309947) (lf 16845873339) (lf 16845873339)) (lf 14832836821)) (node (node (lf 17043571204107) (lf 17248952559) (lf 17043571204107) (lf 17043571204107)) (node (lf 792726454291169416) (lf 3375389) (lf 792726454291169416) (lf 792726454291169416)) (lf 105015911243935) (lf 123709622395033)) (node (node (lf 954862087250813060) (lf 113643749955258445145505848) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11142328850567594819598) (lf 3211577) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 127007486189767) (lf 9298167940976811278492))) (node (node (node (lf 11208302727) (lf 7449944167) (lf 11208302727) (lf 11208302727)) (node (lf 34636696870927) (lf 9408965512754617893054) (lf 34636696870927) (lf 34636696870927)) (node (lf 16577454263) (lf 3391845) (lf 16577454263) (lf 16577454263)) (lf 999912930287337614)) (node (node (lf 13624254603) (lf 15369609389) (lf 13624254603) (lf 13624254603)) (node (lf 1026919682631049348) (lf 3547567) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 35738221912093) (lf 1245208) (lf 35738221912093) (lf 35738221912093)) (lf 6376054855)) (node (node (lf 87420906365067) (lf 13724918087123332661300) (lf 87420906365067) (lf 87420906365067)) (node (lf 10994736881380318601226) (lf 3309861) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 11806492703664705601592) (lf 8255135771)) (node (node (lf 963870386419859607) (lf 68727732002907) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 132503030849709) (lf 3260741) (lf 132503030849709) (lf 132503030849709)) (lf 5973286921) (lf 69825364418639))) (node (node (node (lf 22541129293829) (lf 1108016365720617126) (lf 22541129293829) (lf 22541129293829)) (node (lf 10671595665) (lf 70926889525313) (lf 10671595665) (lf 10671595665)) (node (lf 66524279119913) (lf 3408241) (lf 66524279119913) (lf 66524279119913)) (lf 7583932489)) (node (node (lf 24740152582149) (lf 62129856700463) (lf 24740152582149) (lf 24740152582149)) (node (lf 127005338443943) (lf 3260685) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971885) (lf 1777753)) (node (node (lf 7600842271574581174410) (lf 69826975162423) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33538124849165) (lf 3260715) (lf 33538124849165) (lf 33538124849165)) (lf 1613893) (lf 53332555816989)) (node (node (lf 10330573028832560971784) (lf 2072701) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 132504104607889) (lf 3391821) (lf 132504104607889) (lf 132504104607889)) (lf 12175328519692063703115) (lf 122610245034143)))) (node (node (node (node (lf 1409392645) (lf 141302345474265) (lf 1409392645) (lf 1409392645)) (node (lf 120409073885339) (lf 70927023726655) (lf 120409073885339) (lf 120409073885339)) (node (lf 7852171285) (lf 3178841) (lf 7852171285) (lf 7852171285)) (lf 13758980293)) (node (node (lf 110510650499205) (lf 1925227) (lf 110510650499205) (lf 110510650499205)) (node (lf 1008893188419813520) (lf 141304224555201) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 9150449853405433594008) (lf 3408249) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14631485652)) (node (node (lf 95117487743109) (lf 140203773485263) (lf 95117487743109) (lf 95117487743109)) (node (lf 57728185999369) (lf 3375385) (lf 57728185999369) (lf 57728185999369)) (lf 69823216705567) (lf 136904298930391)) (node (node (lf 46731190542357) (lf 66528440393817) (lf 46731190542357) (lf 46731190542357)) (node (lf 61026049810471) (lf 3326259) (lf 61026049810471) (lf 61026049810471)) (lf 1026937276964839556) (lf 121510733389981))) (node (node (node (lf 1105927) (lf 7047258149) (lf 1105927) (lf 1105927)) (node (lf 10478164998020038606868) (lf 141304358953183) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309031) (lf 3440993) (lf 4228309031) (lf 4228309031)) (lf 61029271330887)) (node (node (lf 1812045835) (lf 16175161517) (lf 1812045835) (lf 1812045835)) (node (lf 10773348927599102173188) (lf 3285391) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12550758555) (lf 3416479) (lf 12550758555) (lf 12550758555)) (lf 14832804037)) (node (node (lf 25839664226311) (lf 2007157) (lf 25839664226311) (lf 25839664226311)) (node (lf 1400875) (lf 3490077) (lf 1400875) (lf 1400875)) (lf 140200551833775) (lf 9150562459341049888920)) (node (node (lf 30238650343447) (lf 136905775325369) (lf 30238650343447) (lf 30238650343447)) (node (lf 131404458762415) (lf 3506491) (lf 131404458762415) (lf 131404458762415)) (lf 127007083520135) (lf 53332690034767))) (node (node (node (lf 11208417415) (lf 7986864231) (lf 11208417415) (lf 11208417415)) (node (lf 52228882882575) (lf 70927023841377) (lf 52228882882575) (lf 52228882882575)) (node (lf 9076653869361651826838) (lf 3539301) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8781650092016033906830)) (node (node (lf 11476885643) (lf 1135039063197843628) (lf 11476885643) (lf 11476885643)) (node (lf 56628003282983) (lf 3457287) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723570810925) (lf 1409068) (lf 68723570810925) (lf 68723570810925)) (lf 7986667543)) (node (node (lf 96216999387271) (lf 139104933028021) (lf 96216999387271) (lf 96216999387271)) (node (lf 102815948431499) (lf 3227943) (lf 102815948431499) (lf 102815948431499)) (lf 12953575613) (lf 16846135515)) (node (node (lf 13745439023113) (lf 69827243630651) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783057) (lf 3227975) (lf 106114751783057) (lf 106114751783057)) (lf 110514274869385) (lf 105785658228184424664186958))) (node (node (node (lf 40134925950981) (lf 66527500755017) (lf 40134925950981) (lf 40134925950981)) (node (lf 12953313433) (lf 70926620958785) (lf 12953313433) (lf 12953313433)) (node (lf 66524816023577) (lf 3506545) (lf 66524816023577) (lf 66524816023577)) (lf 7583932433)) (node (node (lf 42334217707533) (lf 69826438291535) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005875364007) (lf 3375377) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401697964) (lf 66526426882121)) (node (node (lf 9346855575561) (lf 13798705064517816729654) (lf 9346855575561) (lf 9346855575561)) (node (lf 1351112876580225036) (lf 3391789) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 55530505150469) (lf 53332555767885)) (node (node (lf 12416393353) (lf 14020102025499227619388) (lf 12416393353) (lf 12416393353)) (node (lf 8855301943827363070096) (lf 3244369) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175328519692063694858) (lf 140202699514015))))) (node (node (node (node (node (lf 90119) (lf 9371950412022486253726) (lf 90119) (lf 90119)) (node (lf 32437673631771) (lf 139105067245757) (lf 32437673631771) (lf 32437673631771)) (node (lf 1499317) (lf 3277139) (lf 1499317) (lf 1499317)) (lf 129207314800843)) (node (node (lf 79791760533807327459983364) (lf 62129454227497) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10537345169) (lf 141304358969585) (lf 10537345169) (lf 10537345169)) (node (lf 136901614297257) (lf 3277173) (lf 136901614297257) (lf 136901614297257)) (lf 12396716463577138528272)) (node (node (lf 80999653353768227677749252) (lf 110620845065368920025317422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981531652230) (lf 3522833) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738356244527) (lf 53332287332377)) (node (node (lf 9731956873) (lf 136905775440087) (lf 9731956873) (lf 9731956873)) (node (lf 95119232770189) (lf 3359023) (lf 95119232770189) (lf 95119232770189)) (lf 11953940565911115702276) (lf 68725987057693))) (node (node (node (lf 78582687194285503361908741) (lf 843877) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15944730714125) (lf 69827243663423) (lf 15944730714125) (lf 15944730714125)) (node (lf 16443187381) (lf 3391835) (lf 16443187381) (lf 16443187381)) (lf 14832738501)) (node (node (lf 110511187435657) (lf 13355992209000575352874) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741763391493) (lf 9482770506747171700928) (lf 24741763391493) (lf 24741763391493)) (node (lf 4094124059) (lf 3539321) (lf 4094124059) (lf 4094124059)) (lf 5973385237)) (node (node (lf 112710479093893) (lf 131407143362735) (lf 112710479093893) (lf 112710479093893)) (node (lf 10920940896786378424328) (lf 3522841) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 106115691405487) (lf 123709622493385)) (node (node (lf 10182981046451145187332) (lf 66528306077785) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 61027123585063) (lf 3522869) (lf 61027123585063) (lf 61027123585063)) (lf 56630151012359) (lf 139103322218701))) (node (node (node (lf 2617368583) (lf 2007269) (lf 2617368583) (lf 2617368583)) (node (lf 103914386186389) (lf 140204578693311) (lf 103914386186389) (lf 103914386186389)) (node (lf 93696104730989123407757334) (lf 3162467) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 131406606491851)) (node (node (lf 5033287691) (lf 16175112397) (lf 5033287691) (lf 5033287691)) (node (lf 99517145063557) (lf 3391749) (lf 99517145063557) (lf 99517145063557)) (node (lf 68723839311931) (lf 3359103) (lf 68723839311931) (lf 68723839311931)) (lf 16443416725)) (node (node (lf 25840603750411) (lf 66528306044981) (lf 25840603750411) (lf 25840603750411)) (node (lf 58827831877675) (lf 3473695) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751548574) (lf 8255152219)) (node (node (lf 30238650327047) (lf 1121531563521802424) (lf 30238650327047) (lf 30238650327047)) (node (lf 8781442908838841073806) (lf 3473729) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1035945575865442438) (lf 53332690001951))) (node (node (node (lf 13745036271623) (lf 108203214782563847118569510) (lf 13745036271623) (lf 13745036271623)) (node (lf 10551960982613777399822) (lf 70927023743073) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 31339772715033) (lf 3391851) (lf 31339772715033) (lf 31339772715033)) (lf 6510207049)) (node (node (lf 15944059559947) (lf 62129856929871) (lf 15944059559947) (lf 15944059559947)) (node (lf 56628540203047) (lf 3260681) (lf 56628540203047) (lf 56628540203047)) (node (lf 139101174472891) (lf 1687630) (lf 139101174472891) (lf 139101174472891)) (lf 14564384919)) (node (node (lf 96217938911371) (lf 1135041811574325428) (lf 96217938911371) (lf 96217938911371)) (node (lf 1053937981860438154) (lf 3408169) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 12953559217) (lf 16846119115)) (node (node (lf 31337759285257) (lf 140204713140443) (lf 31337759285257) (lf 31337759285257)) (node (lf 132503030833321) (lf 3539273) (lf 132503030833321) (lf 132503030833321)) (lf 110514207752328) (lf 123710025162959)))) (node (node (node (node (lf 1138823) (lf 6510321753) (lf 1138823) (lf 1138823)) (node (lf 50031738740763) (lf 17249050813) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 3424597) (lf 1482805) (lf 1482805)) (lf 1053962173263995018)) (node (node (lf 92918464454791) (lf 66528037642313) (lf 92918464454791) (lf 92918464454791)) (node (lf 15100780689) (lf 141304358904001) (lf 15100780689) (lf 15100780689)) (node (lf 136901614280873) (lf 3211639) (lf 136901614280873) (lf 136901614280873)) (lf 712789)) (node (node (lf 86321394720907) (lf 132507192090799) (lf 86321394720907) (lf 86321394720907)) (node (lf 57727112241189) (lf 3277077) (lf 57727112241189) (lf 57727112241189)) (lf 35738356211743) (lf 66526963769417)) (node (node (lf 97316510998665) (lf 140204310323383) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685025453) (lf 3506479) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 68725718491165))) (node (node (node (lf 13221568645) (lf 1892581) (lf 13221568645) (lf 13221568645)) (node (lf 51129237069837) (lf 69826975096895) (lf 51129237069837) (lf 51129237069837)) (node (lf 16443154597) (lf 3277149) (lf 16443154597) (lf 16443154597)) (lf 990904631520952460)) (node (node (lf 7379382255801213173892) (lf 1925291) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528088969221) (lf 3162371) (lf 55528088969221) (lf 55528088969221)) (node (lf 8254873627) (lf 3219847) (lf 8254873627) (lf 8254873627)) (lf 5704818709)) (node (node (lf 7527046286980976582794) (lf 1974385) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716705222821) (lf 3277083) (lf 101716705222821) (lf 101716705222821)) (lf 106115691307167) (lf 119311307448473)) (node (node (lf 117108525670533) (lf 113643749955258445950943320) (lf 117108525670533) (lf 117108525670533)) (node (lf 11142328850567594852390) (lf 3473719) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12027736550504451858438) (lf 121510330736797))) (node (node (node (lf 79187223900077411688054791) (lf 16443547813) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 17044242358287) (lf 9445881521099733975230) (lf 17044242358287) (lf 17044242358287)) (node (lf 16577405111) (lf 3309923) (lf 16577405111) (lf 16577405111)) (lf 122609439662223)) (node (node (lf 9597722763) (lf 16174915757) (lf 9597722763) (lf 9597722763)) (node (lf 1026919682631073957) (lf 3482023) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 35738221977645) (lf 3506559) (lf 35738221977645) (lf 35738221977645)) (lf 5973401671)) (node (node (lf 43433863536647) (lf 68727329169461) (lf 43433863536647) (lf 43433863536647)) (node (lf 58827026554891) (lf 3195173) (lf 58827026554891) (lf 58827026554891)) (lf 1581121) (lf 6376087579)) (node (node (lf 10256777044239291965446) (lf 69827377979499) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 97318524526761) (lf 3178821) (lf 97318524526761) (lf 97318524526761)) (lf 57729259986953) (lf 69825364451407))) (node (node (node (lf 40133852209159) (lf 16577781959) (lf 40133852209159) (lf 40133852209159)) (node (lf 14966841503) (lf 70926889590881) (lf 14966841503) (lf 14966841503)) (node (lf 35737953542169) (lf 3285391) (lf 35737953542169) (lf 35737953542169)) (lf 6510206993)) (node (node (lf 42333143932939) (lf 62129856897071) (lf 42333143932939) (lf 42333143932939)) (node (lf 10847144912193109417990) (lf 3457291) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 106115557138605) (lf 2064508) (lf 106115557138605) (lf 106115557138605)) (lf 14430036119)) (node (node (lf 113811198697607) (lf 69827109511223) (lf 113811198697607) (lf 113811198697607)) (node (lf 33538124898341) (lf 3522857) (lf 33538124898341) (lf 33538124898341)) (lf 17248559289) (lf 1810525)) (node (node (lf 10330573011789929414664) (lf 1144052860663447770) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106114751733905) (lf 3260747) (lf 106114751733905) (lf 106114751733905)) (lf 1663051) (lf 123710025097375)))) (node (node (node (node (lf 1409359877) (lf 141302345490649) (lf 1409359877) (lf 1409359877)) (node (lf 10404369013426501148682) (lf 9445872513900345000124) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094074901) (lf 3473751) (lf 4094074901) (lf 4094074901)) (lf 6241755149)) (node (node (lf 110512261111943) (lf 108807751488355205487820872) (lf 110512261111943) (lf 110512261111943)) (node (lf 15101075609) (lf 141304224751809) (lf 15101075609) (lf 15101075609)) (node (lf 136902151184537) (lf 3309943) (lf 136902151184537) (lf 136902151184537)) (lf 1761493)) (node (node (lf 112710479093899) (lf 140203907735759) (lf 112710479093899) (lf 112710479093899)) (node (lf 31338833158153) (lf 3277079) (lf 31338833158153) (lf 31338833158153)) (lf 69823350956063) (lf 103972048137830297584173128)) (node (node (lf 1220629) (lf 1144050110474928310) (lf 1220629) (lf 1220629)) (node (lf 6936768500368374268044) (lf 3227955) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 117111747289221) (lf 139103322218715))) (node (node (node (lf 13221666949) (lf 1876069) (lf 13221666949) (lf 13221666949)) (node (lf 51131384569877) (lf 115457138711704186634616894) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228325431) (lf 3318163) (lf 4228325431) (lf 4228325431)) (lf 7449862223)) (node (node (lf 7379454317793767399556) (lf 15772246187) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528894275589) (lf 3227907) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819325099) (lf 3342715) (lf 12819325099) (lf 12819325099)) (lf 14564368581)) (node (node (lf 25839664226315) (lf 16175194289) (lf 25839664226315) (lf 25839664226315)) (node (lf 828755251310133384) (lf 3391773) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551866543) (lf 136904298930329)) (node (node (lf 954862087519248516) (lf 113643749955257345633878072) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 97318524510375) (lf 3359035) (lf 97318524510375) (lf 97318524510375)) (lf 113812943986823) (lf 9298154428528259072156))) (node (node (node (lf 13355786375) (lf 7986815079) (lf 13355786375) (lf 13355786375)) (node (lf 52228882915343) (lf 2105473) (lf 52228882915343) (lf 52228882915343)) (node (lf 12282290327) (lf 3424613) (lf 12282290327) (lf 12282290327)) (lf 1071970524325265550)) (node (node (lf 10403045515) (lf 16980222125) (lf 10403045515) (lf 10403045515)) (node (lf 1368103) (lf 3358983) (lf 1368103) (lf 1368103)) (node (lf 68723839311917) (lf 1277980) (lf 68723839311917) (lf 68723839311917)) (lf 7986733143)) (node (node (lf 96216999387275) (lf 13724936101521842143284) (lf 96216999387275) (lf 96216999387275)) (node (lf 102816082665643) (lf 3326245) (lf 102816082665643) (lf 102816082665643)) (lf 1441222253865320508) (lf 104576584825608357357895706)) (node (node (lf 963870386017198214) (lf 68727732002875) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106114751783081) (lf 3293509) (lf 106114751783081) (lf 106114751783081)) (lf 7047028745) (lf 52232641437727))) (node (node (node (lf 40133315338245) (lf 66528037642343) (lf 40133315338245) (lf 40133315338245)) (node (lf 12953313437) (lf 70926889394241) (lf 12953313437) (lf 12953313437)) (node (lf 66524279119897) (lf 3441009) (lf 66524279119897) (lf 66524279119897)) (lf 5167980561)) (node (node (lf 42332338626565) (lf 69826438324303) (lf 42332338626565) (lf 42332338626565)) (node (lf 100616656707719) (lf 3326221) (lf 100616656707719) (lf 100616656707719)) (lf 139100905971869) (lf 53332287348809)) (node (node (lf 7600842271574581174406) (lf 69826975031351) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11068316684945203691532) (lf 3309867) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 55530505183301) (lf 68725718605901)) (node (node (lf 10268893321) (lf 68727732084797) (lf 10268893321) (lf 10268893321)) (node (lf 7084346957107568115856) (lf 3359055) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175256455500821782538) (lf 140202699579599)))) (node (node (node (node (lf 2483134469) (lf 15101305049) (lf 2483134469) (lf 2483134469)) (node (lf 981871590655615114) (lf 70927023595583) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 93091568025198314593222676) (lf 3211609) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 112713566560397)) (node (node (lf 92919001325701) (lf 8255299691) (lf 92919001325701) (lf 92919001325701)) (node (lf 1008911880251736216) (lf 141303956250849) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 9150449853405433495704) (lf 3424633) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1744981)) (node (node (lf 112709673787525) (lf 140203773485231) (lf 112709673787525) (lf 112709673787525)) (node (lf 10920724715757726105608) (lf 3408153) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 34638307647519) (lf 123709622509721)) (node (node (lf 29138736029701) (lf 66528440393785) (lf 29138736029701) (lf 29138736029701)) (node (lf 34637770743823) (lf 3375413) (lf 34637770743823) (lf 34637770743823)) (lf 1630279) (lf 139103053766813))) (node (node (node (lf 1543577607) (lf 7852564549) (lf 1543577607) (lf 1543577607)) (node (lf 10478164998020038606860) (lf 141304358887615) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309015) (lf 3473761) (lf 4228309015) (lf 4228309015)) (lf 100949364644899552838074382)) (node (node (lf 2885787659) (lf 16980467917) (lf 2885787659) (lf 2885787659)) (node (lf 10773348927599370608644) (lf 3293443) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 9224227824150619963546) (lf 3441021) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16443482325)) (node (node (lf 43431850270727) (lf 68727597867109) (lf 43431850270727) (lf 43431850270727)) (node (lf 32438747504683) (lf 3522845) (lf 32438747504683) (lf 32438747504683)) (lf 140200551833759) (lf 9150593986187843141784)) (node (node (lf 47830836387863) (lf 141303956283577) (lf 47830836387863) (lf 47830836387863)) (node (lf 96218744414351) (lf 3350935) (lf 96218744414351) (lf 96218744414351)) (lf 127008023109831) (lf 69825498701915))) (node (node (node (lf 13355901063) (lf 7449927719) (lf 13355901063) (lf 13355901063)) (node (lf 52231030431767) (lf 70927023841345) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515577) (lf 3424615) (lf 1515577) (lf 1515577)) (lf 5302231113)) (node (node (lf 13624369291) (lf 1135035764260307116) (lf 13624369291) (lf 13624369291)) (node (lf 30239321546759) (lf 3490055) (lf 30239321546759) (lf 30239321546759)) (node (lf 68723570810909) (lf 1425454) (lf 68723570810909) (lf 68723570810909)) (lf 103367511432038939215052822)) (node (node (lf 113809185431687) (lf 136905641205973) (lf 113809185431687) (lf 113809185431687)) (node (lf 129204227498123) (lf 3260711) (lf 129204227498123) (lf 129204227498123)) (lf 141300197744825) (lf 14832853147)) (node (node (lf 31337759301653) (lf 69827243499579) (lf 31337759301653) (lf 31337759301653)) (node (lf 132504104607919) (lf 3260743) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125705) (lf 105785658223678075989245982))) (node (node (node (lf 22541666230281) (lf 66527500754985) (lf 22541666230281) (lf 22541666230281)) (node (lf 15100797081) (lf 70926084087873) (lf 15100797081) (lf 15100797081)) (node (lf 66524279021593) (lf 3539313) (lf 66524279021593) (lf 66524279021593)) (lf 7584096329)) (node (node (lf 24740957888517) (lf 69826438291503) (lf 24740957888517) (lf 24740957888517)) (node (lf 127005338427527) (lf 3408145) (lf 127005338427527) (lf 127005338427527)) (lf 9298023808194401632412) (lf 48934106505241)) (node (node (lf 1140973581) (lf 13798732086115580952630) (lf 1140973581) (lf 1140973581)) (node (lf 11068316684945203691532) (lf 3440941) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 55531042021381) (lf 68725987057749)) (node (node (lf 14564139161) (lf 114852675792889672658288700) (lf 14564139161) (lf 14564139161)) (node (lf 450613) (lf 3293521) (lf 450613) (lf 450613)) (lf 120410416455883) (lf 8265145767599913156766))))) (node (node (node (node (node (lf 141837671120900) (lf 1843297) (lf 141837671120900) (lf 141837671120900)) (node (lf 50029859676187) (lf 16980599005) (lf 50029859676187) (lf 50029859676187)) (node (lf 1532085) (lf 3293523) (lf 1532085) (lf 1532085)) (lf 120410416439435)) (node (node (lf 79791760605864921497911300) (lf 66527500738633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953297049) (lf 141304358969569) (lf 12953297049) (lf 12953297049)) (node (lf 136901614297241) (lf 3309941) (lf 136901614297241) (lf 136901614297241)) (lf 12396716473472877428752)) (node (node (lf 81000833945388945089052676) (lf 110621361574202983892762670) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1384489) (lf 3178773) (lf 1384489) (lf 1384489)) (lf 35738356244511) (lf 66526426865737)) (node (node (lf 97316511015049) (lf 136905775440055) (lf 97316511015049) (lf 97316511015049)) (node (lf 11611234469) (lf 3408175) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 68725718556749))) (node (node (node (lf 9463472261) (lf 876645) (lf 9463472261) (lf 9463472261)) (node (lf 33537051025429) (lf 69827243532351) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058213) (lf 3490139) (lf 12685058213) (lf 12685058213)) (lf 121509793800333)) (node (node (lf 110512261177481) (lf 1958123) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528357437477) (lf 9482770506747171569856) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341787) (lf 3162491) (lf 4228341787) (lf 4228341787)) (lf 7852499029)) (node (node (lf 112711552835717) (lf 140203773255855) (lf 112711552835717) (lf 112711552835717)) (node (lf 92919941079177) (lf 3162395) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117051) (lf 136904298930389)) (node (node (lf 10182981059645284720644) (lf 66528306077753) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 61026049777679) (lf 3359031) (lf 61026049777679) (lf 61026049777679)) (lf 56630687883271) (lf 123709890863261))) (node (node (node (lf 4764852231) (lf 1876165) (lf 4764852231) (lf 4764852231)) (node (lf 14832607389) (lf 140204310257855) (lf 14832607389) (lf 14832607389)) (node (lf 12819308727) (lf 3195235) (lf 12819308727) (lf 12819308727)) (lf 122609439694991)) (node (node (lf 2885902347) (lf 16175112365) (lf 2885902347) (lf 2885902347)) (node (lf 125906229469349) (lf 3416479) (lf 125906229469349) (lf 125906229469349)) (node (lf 33539064438813) (lf 3383707) (lf 33539064438813) (lf 33539064438813)) (lf 9003002018649834291348)) (node (node (lf 43432789794827) (lf 66528305913909) (lf 43432789794827) (lf 43432789794827)) (node (lf 58826892337163) (lf 3490079) (lf 58826892337163) (lf 58826892337163)) (lf 9371810785588751483038) (lf 6241869851)) (node (node (lf 47830836371463) (lf 1153058410315055288) (lf 47830836371463) (lf 47830836371463)) (node (lf 8781505959783715651726) (lf 3506497) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1646665) (lf 69825498701903))) (node (node (node (lf 22541129293831) (lf 16577847527) (lf 22541129293831) (lf 22541129293831)) (node (lf 10551960982613777367054) (lf 70927023743041) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279136297) (lf 3457387) (lf 66524279136297) (lf 66524279136297)) (lf 7583948873)) (node (node (lf 24740152582155) (lf 62129856929839) (lf 24740152582155) (lf 24740152582155)) (node (lf 56628003266567) (lf 3326217) (lf 56628003266567) (lf 56628003266567)) (node (lf 103916399599773) (lf 1835104) (lf 103916399599773) (lf 103916399599773)) (lf 14967038151)) (node (node (lf 113810124955787) (lf 2023543) (lf 113810124955787) (lf 113810124955787)) (node (lf 1053944578930204810) (lf 3424553) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 17248559293) (lf 14698504347)) (node (node (lf 48929945329673) (lf 140204713140411) (lf 48929945329673) (lf 48929945329673)) (node (lf 106114751766673) (lf 3162443) (lf 106114751766673) (lf 106114751766673)) (lf 972888033719779464) (lf 140202833862871)))) (node (node (node (node (lf 9262121092) (lf 12987084341976450695256) (lf 9262121092) (lf 9262121092)) (node (lf 10404224882845128286218) (lf 16980549853) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094107701) (lf 3490133) (lf 4094107701) (lf 4094107701)) (lf 1053962173398212746)) (node (node (lf 110510650499207) (lf 66528037642281) (lf 110510650499207) (lf 110510650499207)) (node (lf 15101075613) (lf 141304358772929) (lf 15101075613) (lf 15101075613)) (node (lf 136901614280857) (lf 3228023) (lf 136901614280857) (lf 136901614280857)) (lf 745557)) (node (node (lf 95117487743115) (lf 140203907735783) (lf 95117487743115) (lf 95117487743115)) (node (lf 31338833174537) (lf 3293461) (lf 31338833174537) (lf 31338833174537)) (lf 69823350956087) (lf 53332287234073)) (node (node (lf 11879456909) (lf 135805189939383) (lf 11879456909) (lf 11879456909)) (node (lf 103915460010125) (lf 3522863) (lf 103915460010125) (lf 103915460010125)) (lf 117111478853765) (lf 105180088500219139439820828))) (node (node (node (lf 11074117765) (lf 1925349) (lf 11074117765) (lf 11074117765)) (node (lf 51131384569883) (lf 69826438225983) (lf 51131384569883) (lf 51131384569883)) (node (lf 16443154581) (lf 3211615) (lf 16443154581) (lf 16443154581)) (lf 1695823)) (node (node (lf 7379454313395251101828) (lf 16040943819) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29140078338053) (lf 3187075) (lf 29140078338053) (lf 29140078338053)) (node (lf 94905178124558541550600218) (lf 3244411) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852433429)) (node (node (lf 7527046286980775231620) (lf 7584211049) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716705222793) (lf 3293467) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117039) (lf 136903762026649)) (node (node (lf 810733705035423876) (lf 113643749955258445950943288) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11142328842320922066958) (lf 3506487) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 12027736550504854511622) (lf 139103053717661))) (node (node (node (lf 9597689991) (lf 15369543845) (lf 9597689991) (lf 9597689991)) (node (lf 34636696870935) (lf 9445881521099197104318) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292327) (lf 3342691) (lf 12819292327) (lf 12819292327)) (lf 131405532684431)) (node (node (lf 10403029131) (lf 16980418765) (lf 10403029131) (lf 10403029131)) (node (lf 1026915284316102788) (lf 3490053) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 35738221977629) (lf 3539327) (lf 35738221977629) (lf 35738221977629)) (lf 7986683991)) (node (node (lf 43433863667727) (lf 64328208916533) (lf 43433863667727) (lf 43433863667727)) (node (lf 10994736874783114616842) (lf 3227941) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1441187619047702584) (lf 8255135819)) (node (node (lf 819742003801809030) (lf 69827377979483) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 106114751783085) (lf 3195205) (lf 106114751783085) (lf 106114751783085)) (lf 4899512329) (lf 52232909873183))) (node (node (node (lf 40134925950983) (lf 16577781927) (lf 40134925950983) (lf 40134925950983)) (node (lf 8191210140077751713934) (lf 70926889590849) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 66524816023605) (lf 3309935) (lf 66524816023605) (lf 66524816023605)) (lf 7583948817)) (node (node (lf 42334217674763) (lf 69826572574799) (lf 42334217674763) (lf 42334217674763)) (node (lf 100617059377319) (lf 3178765) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557138589) (lf 2080894) (lf 106115557138589) (lf 106115557138589)) (lf 16577650839)) (node (node (lf 113811198828687) (lf 66528440148023) (lf 113811198828687) (lf 113811198828687)) (node (lf 24741897609229) (lf 3195179) (lf 24741897609229) (lf 24741897609229)) (lf 17248559281) (lf 53332555817037)) (node (node (lf 10330573028832560988180) (lf 1135045110511911098) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 132504104607913) (lf 3293515) (lf 132504104607913) (lf 132504104607913)) (lf 58829979623499) (lf 140202833862815)))) (node (node (node (node (lf 2483101701) (lf 15101321433) (lf 2483101701) (lf 2483101701)) (node (lf 87421711769739) (lf 2089087) (lf 87421711769739) (lf 87421711769739)) (node (lf 3557072917) (lf 3490135) (lf 3557072917) (lf 3557072917)) (lf 12249052438445024641036)) (node (node (lf 84122371432581) (lf 108807456308923179341512744) (lf 84122371432581) (lf 84122371432581)) (node (lf 15101075601) (lf 141304224686305) (lf 15101075601) (lf 15101075601)) (node (lf 136901614182553) (lf 3342711) (lf 136901614182553) (lf 136901614182553)) (lf 1794261)) (node (node (lf 112711552835723) (lf 140203907735727) (lf 112711552835723) (lf 112711552835723)) (node (lf 57728185999397) (lf 3293463) (lf 57728185999397) (lf 57728185999397)) (lf 34638576082975) (lf 103972048106303450790821912)) (node (node (lf 15944596496389) (lf 2039929) (lf 15944596496389) (lf 15944596496389)) (node (lf 1433647) (lf 3277107) (lf 1433647) (lf 1433647)) (lf 125907840311429) (lf 123709890977949))) (node (node (node (lf 13221798021) (lf 7852597349) (lf 13221798021) (lf 13221798021)) (node (lf 10478020865789331144716) (lf 115457138711704186097745982) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825655847) (lf 3375457) (lf 3825655847) (lf 3825655847)) (lf 6375989263)) (node (node (lf 1138699) (lf 16980517099) (lf 1138699) (lf 1138699)) (node (lf 10773132750418941878276) (lf 3252619) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12819325083) (lf 3375485) (lf 12819325083) (lf 12819325083)) (lf 16443449557)) (node (node (lf 43431850270731) (lf 17248952497) (lf 43431850270731) (lf 43431850270731)) (node (lf 828759099802173576) (lf 3440925) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 1237015) (lf 136905775554777) (lf 1237015) (lf 1237015)) (node (lf 131403519221931) (lf 3391803) (lf 131403519221931) (lf 131403519221931)) (lf 127008023060679) (lf 9298167940976408625308))) (node (node (node (lf 11208351879) (lf 7047274567) (lf 11208351879) (lf 11208351879)) (node (lf 52231030431771) (lf 70927023841401) (lf 52231030431771) (lf 52231030431771)) (node (lf 16577388711) (lf 3457381) (lf 16577388711) (lf 16577388711)) (lf 1071978770998050958)) (node (node (lf 11476787339) (lf 1135039063198040236) (lf 11476787339) (lf 11476787339)) (node (lf 30239724216359) (lf 3383707) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311901) (lf 1294366) (lf 68723839311901) (lf 68723839311901)) (lf 6376054807)) (node (node (lf 113809185431691) (lf 139104933028069) (lf 113809185431691) (lf 113809185431691)) (node (lf 96218878664843) (lf 3162407) (lf 96218878664843) (lf 96218878664843)) (lf 1441222253865320504) (lf 14967087323)) (node (node (lf 963870386419851398) (lf 68727731871803) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97318524493969) (lf 3342661) (lf 97318524493969) (lf 97318524493969)) (lf 99135754527523827993837576) (lf 69825364418591))) (node (node (node (lf 22541666164741) (lf 62129454243913) (lf 22541666164741) (lf 22541666164741)) (node (lf 15100797085) (lf 70926621089889) (lf 15100797085) (lf 15100797085)) (node (lf 35737953443865) (lf 3457393) (lf 35737953443865) (lf 35737953443865)) (lf 7584096333)) (node (node (lf 24740957921293) (lf 69826438324271) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875314855) (lf 3293455) (lf 127005875314855) (lf 127005875314855)) (lf 139100905906333) (lf 66526963769431)) (node (node (lf 7600842271574514024582) (lf 65427854778423) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1351112876580225060) (lf 3326251) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 42336097181701) (lf 51133398229021)) (node (node (lf 12416393367) (lf 68727731888189) (lf 12416393367) (lf 12416393367)) (node (lf 8855301943827497320616) (lf 3178833) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 12175328513094859710474) (lf 122609976598687)))) (node (node (node (node (lf 2483200005) (lf 17248821469) (lf 2483200005) (lf 2483200005)) (node (lf 981886983952629915) (lf 69827243729007) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685090997) (lf 3277145) (lf 12685090997) (lf 12685090997)) (lf 14832738507)) (node (node (lf 110511187370117) (lf 7449960491) (lf 110511187370117) (lf 110511187370117)) (node (lf 1008911880251703440) (lf 141303956250817) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 9150449853405299277976) (lf 3449251) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6241853525)) (node (node (lf 95118293082253) (lf 131407411798191) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940896786378440740) (lf 3424537) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 69823216672815) (lf 136903762043081)) (node (node (lf 46732801155093) (lf 66528440295513) (lf 46732801155093) (lf 46732801155093)) (node (lf 61027123585067) (lf 3391797) (lf 61027123585067) (lf 61027123585067)) (lf 47834058006599) (lf 123709890928845))) (node (node (node (lf 2617319431) (lf 7852564517) (lf 2617319431) (lf 2617319431)) (node (lf 10478164998020038557708) (lf 141304358756543) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 3691307031) (lf 3490145) (lf 3691307031) (lf 3691307031)) (lf 122609439695047)) (node (node (lf 5033271307) (lf 16980467885) (lf 5033271307) (lf 5033271307)) (node (lf 99517413531813) (lf 3318163) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 3473789) (lf 1548349) (lf 1548349)) (lf 14832803989)) (node (node (lf 25840603766799) (lf 68727597867093) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841543503883) (lf 3359007) (lf 25841543503883) (lf 25841543503883)) (lf 140200551768223) (lf 1794139)) (node (node (lf 30238247673863) (lf 141303956054201) (lf 30238247673863) (lf 30238247673863)) (node (lf 131404458746023) (lf 3375425) (lf 131404458746023) (lf 131404458746023)) (lf 118211393151111) (lf 53332690034719))) (node (node (node (lf 13356032135) (lf 7986798663) (lf 13356032135) (lf 13356032135)) (node (lf 10551816850382935736334) (lf 70927023808625) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35737953558569) (lf 3178857) (lf 35737953558569) (lf 35737953558569)) (lf 6510207053)) (node (node (lf 13624500363) (lf 1135039062795190444) (lf 13624500363) (lf 13624500363)) (node (lf 56628540153895) (lf 3522823) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570745373) (lf 1572928) (lf 68723570745373) (lf 68723570745373)) (lf 14967054551)) (node (node (lf 96217938927759) (lf 136905641074869) (lf 96217938927759) (lf 96217938927759)) (node (lf 102816082649227) (lf 3309863) (lf 102816082649227) (lf 102816082649227)) (lf 12953575601) (lf 14967070923)) (node (node (lf 48929945346069) (lf 13946297033705294348346) (lf 48929945346069) (lf 48929945346069)) (node (lf 132503030849681) (lf 3293511) (lf 132503030849681) (lf 132503030849681)) (lf 119310502109321) (lf 123710025195727))) (node (node (node (lf 40133852274697) (lf 57731273269289) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953313425) (lf 141304359002361) (lf 12953313425) (lf 12953313425)) (node (lf 94300641436780481776877608) (lf 3178869) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 6510157841)) (node (node (lf 42333143932933) (lf 61029808201775) (lf 42333143932933) (lf 42333143932933)) (node (lf 819750800968704134) (lf 3440913) (lf 819750800968704134) (lf 819750800968704134)) (lf 9298010295745849426076) (lf 66526426882073)) (node (node (lf 1140957193) (lf 140204444672231) (lf 1140957193) (lf 1140957193)) (node (lf 1351112876580175884) (lf 3457325) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 11953868503918762827780) (lf 53332555767837)) (node (node (lf 7969822186296669536392) (lf 14020102025499227422780) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 483381) (lf 3162451) (lf 483381) (lf 483381)) (lf 129206509478091) (lf 9371954918371161194654))))))
set_option maxRecDepth 524288 in
private def p700251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32e47388dfd1cdd329e6548ca69ce315645e38ad1187e089405d801b101e095c6da8e69880239a2737c70503522c1c5578bff1c7e39b63a989fe9cd7118423681e91cc639a625684a70aaa2f045e38ac715a232e461f89fd101e1f1472f4dcd882a12946e64df19be2155a733c8cb19b539965c884029cc7100c6e6cb91172a2abc55b8b0716563732730c2250176006c26884d5098a04145778af1155e2adc5938b0b1b9b37340d44e5f88361abc0d48b07155e2e445ff8403041a1a4a72ecb0d1cb734a40034e598e3e178272bcbc704ce39565688b469ca71fd448a86509ca329d4352880b034a2c1c5578aad17222ffc00386930ea608344fe89410806393e28681c504cd39363498b0719522ffa486c913121a392e46388329c4f389c2ac85550d1e08342098435034a39262018b0719522e42723c6a5034a2c245598c1d0cfe1c5a722c913121a20ca713c5590aaa104c2538e269c8732a45934e1581523362107c5590aaa118423684a71c2a083a720ca750e0a07a42ac8bc1158e32e472083ff0836083c4fe8b2b0ea62adc6018e3e9c8306a45838aaf164e382c1074e3f8df21c143494e3d9bd6155271dc693035238e63a9841b13f938de0d484ad0d5e27f271acc79160138ce33c8ce29bd737ac5804e3195a62f22717c4a7080538b603582d903e238ae1918e2996422da663c8b689c4f084c6d981a29c4b271c6754e23955e2ffc3494e2193fe280425689410805242648488329c3f27046754e1d939233aa70dccc71709385e70b85529c3302640074e17979237744fe4e158806384e5958c91172936d62a98dfb17822b1c65c89ff1b6a2802701ce0313fd38465788ab716162bbc5578b27041e08441ff868f0351383e61c880e9c1b31e463b4e0b895a27fa704cce5122a33a2703c413083638165008e0399722b1c700cbc10ab137fe27884e7081537f620d8a009bf7104c20d85531bf337045004a85950a33aa6dac7531b6937de4078c3f15a22f1c2aa4df58aa637ce4078df1978e37be6208c3e9bdb12b43a982129bd731e45e24de983e2379e5e18de5993e2c7a6f1ccb9158e2f042aa4de198fa0c8c6efcad316d937765698cc2931326244e34ddb996e37666638cc49baf24e46744dd593a21d4c1098b2b156e2e546018403033e1a4a6e9c0a519c1374665d8cb89b9f2bbc5788aaf156e2c9c58581a3034a0ffc6e6c68f0425372e04d8ce0949b29346774dc98eae1acc6e3c6df0d35025e04b800e9b8b28d451b885b12f5370e5638cb91401370665c8cbb178136fe5e08ac7197227fa6dec447081536ee0518cd89b732aec5794db78a2a28dc51a88e912f536d63578213035236ce5938db199522c1a6d7c58b0bd536b66c0881d0ed536ae53984d70aa936a622684471499369e2038409093136963f5892702c619626d1c39519b5361647088ef1b0a0f1a6d0c95912b6255c34d840b1ae21f9c4c0853b14a1291629a8a449b3f1f9c6c448bd949625fc45e88cf106536564f28d949b3b1e843ca869a9b2f255c6cb8d711302292a6cdc7310bd136663f58927149d23464688cda9b2f25644ab869b1ae236563f08a4e89d713d4275840a9b2728144e04d91923a278c5254d818e3636026c7ca4914a2279c522c53b0815290e5228a43079136360cb819b1a57001c69586929b171a5439389590b8621b44e04d8993021bc26c3c67b0cc233446c2c16319c9360e3d285fd10461b846c0c7270d35354e339866119c233943f589271aa535fe0ad8155001d35f6098816304ca1f646724d7b88062e4c5ca8ab3156e2d645b88d7b075a0ec4175825b10c228e26bdc351105222841758a3704b60eca6bcc145076135de6ad85e50d6a166a6bac06300fa01fc66c8ce107ca24e445d88c7119a356c419886910d6179419986b5006e166a68fc3f11a3d35ce46188b7106535c648e8923106535be3f58731104535b649e89b49ad72ce46b4cc7916fd359e2f585e90b12162c41985bb001d359668785eb0bd2208c2c38d638dce1a6a6aeca01136a357465c4d6184721e243bb86929abf1a642e287df0f2a208a6aeccbb1935356e45385eb0bd2211c6acc869106514be2978cdc9aaf32ec5f94d5582c6064a6a9c5b50cb1354600980eb000d353e4da89b110ea25f26a6cb3b188233026a5c9d113fd35264078a5b0cbe351e6768d459192338a6a1cce91a83245c49c4d3f86760dea69ecc4d105534ee19e83b09a1b1e146868cfd17fe32a463f4d398fd6208a69bc7930d3534d63e58cee9a67348449c4d31907e0dfa697cb531a5b001c55f8abc9a573014694cc6d1571349e4b38d25949233ba691cce3117a33b2690c8a706720cdc424886b1065122624084890815347e45b88c31066347648789389a3732ec59a4d19922e33ba68bc33d06ed34562468485081534464468d109a2729e444789b49a2329e44da4d0f8e321c9434d4d0d8ee61dfc3494d0b94fa1562684c28119a1341e4628ce29a0b142453485529a07216c22186db0d2630046028ab315763234625897d11c620aa680c15702ba060c007858b0c5933fe398873519c2334c04181f299fb1a9c4aa4cfb85ee0afc20542f399b20bcc66e4cf98b161944300800e866b0cd466c4cf78b62163434d4cf581b2183a679c6510cb203643064cf18cd633940b08658887326d44d6843912f9) (q (ReplayFast.packedGroup 6 0x84c5958ab718061a4c34e819f15e210cc6db84e389c613bc2054d9399aa09d466b87cb19de2454100819507fe364c0d44dcf99aa09d466b828719a608040ca880f186e30e461d8ad7158e2b2c59f8cb9163e2b446e782490f5a1e6c34d86c9086a2bc472f819f13fa38ec3a98e7e96632b0c5984435837610d41334dcf98722b1c65c8ad119aa138c277840b086637f45784c2f99aa0a1c66981950de61c1438881a919d610346178d4184921eb43cd8d4095e719b4672867f19c21a0c6748cd504ea335c100819517fe2bcc3e587bf0f8a33bc34989151b271a746c98db784921e6c34d85b10c3e394a6c9ca8d0aca24e2579ccd504ea335c1438cd3155a001c0dc8bff17222bcc4078c37187230ec56b8ac715962cfc65c8b1f04ce290c21ac43503e12bce66a827519ae0a1c6698201032a1bcc3888e3f19d61cfc1068af3081a30bc12487ad1a831a6c69ac5b10c4a3962617ca9f0ac6138c4e389c90816261c42288b910652bce3888ceb153e100c7378cb715ae2cfc133851d0a42337467783dd1a812bc620181a9172a1a3c55b8b2b04252b461ff8e3694872ab45218007094e06e409c82668347041c67381a304e333b4108c6790d06338c107c8c919d106966488c028347153408381790346076414f824b19ce089466a80bb0402006c0ca80e3034a1db43be87471d0a1e441248693042238fc00384bf03822c9c032820f155e2f0c5838acb03522c7c13841a5803602ec112854d020e05e40d181d9053e092c7088ce7034a153408381790346076414f824b19ce089405d801b041e2f045e18bc7158e2b2c5688cb9163e30fc720880f02fe19b43a68211164e2ca45958aaf15662adc5838c2f156a300c0038af11c761f7435789fd1baa11840df81f095e31a3436b81a904e3104c0f841a384e2068a521cb271722084c71c840289eb12b472f89fc84e3089400d80bb1b9e041c67381a589aa19e408541a3844a3354669827119ae006c05d810719ce389c5df8ad7167e13d40be81a31c4e2f1c5688c3f177e2b5c59f84f50cfe2f045638cb9101e06943688e511c8d068e3df8257101639a41098b27155e2c1c6fd81a2834b203c13386a5094e06945838b09155e2acc5938c1d04261a44728871689eb1df43a38e850f2206943498007160e1f1409c81c7155e099c59384a70425041e673822519aa02ec100801b032a038c6688285051609cc6698cdf19ae37c412484f514aa29f453a8a7b14d233a46768ceb19de13ac4c18e8715e2041c5778aaf155a001c0dc8a4295e3260c32f867119ca338448a8d73141216cc525844f10e5290e25f8d1f19b211dc03581f1163e2b2c5e1854f0a06144466e89171412292a3c8c7470d522ab473b8ab489eb089466a819501c608046f8824919a209cc66b828b19be0a146698ce70176006c73584f50c2a1aa43a381070f222bcc6368c2c89eb089466a819501c608046f8824919ce33441428cd30516337c1398cd71cd633b4275843309ea12fc05d801b1d1233a433b866b020e33945778af1155e2adc5568b2717222ffc6458b0b000e06e45218d93177e2f0c5e38ad715962b445c28b1f193a30fc40787b90f7e095412b87c50426397c2548d350866285c6db81f11a9e00fc67583ab130629fc66e89271b1d36de22e847b19d6260c53f8a111385364e2ac855508da38ba521c1b90cd6339466a84eb086613d425f86f30df21c1438881e903ce202c71f8e49035233ac3a98bbf1786105c56b8acb167e33145b38a431b6e33ba521c98314fe290c13385030a2233744938d931495290e0988149008a337418e8a45124e33645258d8f07ae0bbc5214e89844a33540ca80e3040237c41248ce719a20a14669828b19be09cc66b8e6b19da13ac25f8e8919de1f2c28a8555178e2b4461f880f0de61c446758a911ae628444c389c09d13089466a8e6b19da13ac21984f719b613d425f8cd10176006c5408d1f19b211dc2ac8bbf17822f0c5e38ad7158e2b2c5688b8516f62c7c64e8c3f1d0e203c3dc87c904a21efc12a82570f8a33940f88e5f122a01ac0038ab5156e2cac10984a906ee0c6418589b5075633ac66e89831b1d3a1e54086f30e2233ac4c189c71382111c4ab8a051212292a724c5590aaa11b42538e4903513a163a386a917fe300c73bcaaf156e2c1c5958e749cd712fc73b8e6a9d0723144194e178a2a375470b4e77844a02ec00d877d0f021d1c0838aef15e22abc55b8b27161639d610983ff035137c61128cd519a20a2c66f8ce71be229f453a8a6919d233b467787af0f621e7434d8ce30cbe19c46728ce1122a1fd42d888b719e539c637388729cc3020c0f84909921e24226f8c22519aa1db4668827319ae0a2c66f828519a6339c05d801b1cee129420a8e611b9a33b420187af0f621e74286846119c61a6c33b865f0ce239c46748ce519c216c473a8df1101d3a0671f8e7f842639f66018e7b99222caa73cc915127139de673822519aa33441428cd30516337c1398cd70eda39ac67687af0f621e74671869b0cee197c3388ce919ca33842d88e711ce615645e38ad1187e203c73ac7b90f9633bc48a8e53115633ca739c45d08f611dc6758cd91522029c1f88d329ce3338c3388ce10cbe33942d8867719d21bcc3888ceb1cb217a401688c30b3539ae11280bb003639ac2ac8bc1158e) (ReplayFast.packedGroup 6 0x301465c8b1f03e21a940d484d11c75083e364846108da398c26284a71bc613d20eece3719ae38cc7138cdf020e089466a80bb0402006c25f8247082633bc28a81dd19d611ec2a98bbf17822f0c56b8ac715962cfc65c8b1f1b6a2bc467684f709d6336c21980fb19c6083c03f81db19c2099c3dc87d91046339468785fd14121daa107c51508f6154c5e18acb193a2c7c5df8ad7198a395c72f8dcf136a07c40dc8251000e2ad455b8b2b041e37b451b420f925e083a578ce271c6638dc66b822519aa091c0ee8ceb19be11ec2098cef0a2a12fc2a98bc1158e32e45e18acb163e2bc46dac4bf020e089466a80bb0036065409c824d028205ec00381f119ca2ab455c87910de61bfc3858713155e2aec6708b07180a38ec349882319da1cfc3f284f70d36336c07d8ce30b0e284436341dd99be38dc66b841319de14541128cd5048e12fc7198e27020e02ec00d899703ba154c5df8bc315ae2b2c59f8cc5163e36b46da8ced09d610cc703807f03b6338413387311c8d381e28a855317862b2c58f8bbf15ae331472b8dcf03e206e4128800715622ad45598ab7191a2cac6f68dc49b6b389c7198e3719ae104c6778cdf0a2a265c0ee84bf0aa62efc56b8cc517862b2c58f8dad044a33541238af1820e02ec00d8db515a32f045638cb9177e2b5c59f82250176006c0328af115a136d672b8e491a9f1aa43a38d4e9b5b089405d801b027209340bd8255000e07c45568ab1156a1a945578ab3156e2c1c6468b2b03520ff41ff82130d221d4c6e241dd932e337c71b8cd7082633bc28a822519aa091c25f8e331c4e041c05d82010036118423681dd1c0e13dc66d80fb0aaa338c5df8ad7167e331470582670f72208c6da8a091b59382e73184ad027209540038a35146e2ab4558885b155e2acc5838c8d03521a344bd4e0799be38cc71b8cd7082633bc28a84bf044a02ec00d8ced161615546eec46108da398c10681dd0a2a2efc5e08ad7158e2cfc65c82671c161f5c3548d4f9d0a1a4a585ce2719be089405d801b0272001c2aa8791179237747054413844a335412384bf1c6e335c7198e2719be041c05d801b161633b427b84eb19b610cc07d8ce31a9e129c1278e63082615645e18acb163e381c031806500fe001c6708ab5156e3594595873f0425381e0f886f310461fac672866f041d353e713822519aa2c2c67684f719b603ec6718cdf09d610cc50b8247097e38dc66b8e33020e02ec00d8555177e2f0c56b8acb167e2c7c64e88c919d239bc675847b1c0e39a403281db03ce001c1338aad15622ad43a68aaf15662adc5838c8d1656084c1ff81a90d1a1abc6a74e698aaa2f0c5658c9d163e39a2737c225020e389c66a8247161633b427b8cdb01f6338c4648ce91cd71a043378d6f99c235bc6724e0782f6381a734c47b142e381c72b8e5f1b9e26c40f889b503722154003897d156232b46464db59b021cc42fe8ce1185319a46724b0b820e201c11280bb1b6a1aa43a38b0b094e084c5938aaf185218543c74e5999462c8e6208b22961738dc66b8e270176006c1128db50f22001c09c8e3300ca1aa43a38e850d2627cc25f8cdf1cae11ec5858cea9caf06f42a98bbf17862b5c5658b3f163e099c615c6cb03e12c2e3a386a91c66389c66f8107100e089466a801b08da06a45858ab718561e3c07d8cdb09e237fc4c18e389ca310a44b24e07849a050470381f09c93154c5e18acb163e2f045638cb9177e2b5c59f8a431b9f1bcc6e78e478f72208a521c1f104a2290a568c2250176006c032817b03b6001c1338aad156a1d345578ab7160e2cac56882129c0f33943798d389b6b12fc71b8cd719be089405d801b1b6a129c2868e071cc5390661a8b2e9b6b089425f8e3319be02ec00d855517822b1c65c8e0b13fe12b46da4e0b88c211b47058e629c7f272c4ff4e3988ba271c4e18727108a259271bc107044a09dc66a4e33820e089466a8e2f8512334a713c107044a385e66a828d19a1384628a85549b7b107c2588dbc9bf7154c5e08ac7197213d46da4df18a2a373c5df8bc315ae2b2c59f8b1f04ce10d40ee8e5f1c2d373e0f481df1cae154a108cbbf0347331c59f410799ce041c10881a29a8332344bd42ef842639f4349427199b20bbc66e41a3844a339c66a8271020e068c52a8ced14e233a45368ceb14b633bc0718195040235026e6c8bb1c95350633c867f0cda338c6708ce5122a24e42b28d4084e3068c0838ce719be29d41384db785b20eaa69acab5000d2bc63c880068347041c6738211034514ae293852b081513d620084f4948710d45218aaf160e2b445788413083607c44fe81b90ea630be003821315e739ec55a41a399da089466a81a319be09d466b828719a6041c0bc8ce70176080400d819501c630bc57984bf094a10546e68249080606ec33c868302fe19fc3368ce319d2338467287ad0f361a6c2d88d3519d61c4423481f1163e2b2c61d880f0f721f2c3df8cef04262a3448a8e53165624e432c8601156e0f740b88d93956a00ec003490b921624444194c2f99aa08040ca876d0f02092467185650ace1a0c3368ce919ca24e448589111d052bce11281a319be041c67380bb0036038c0bf817d1c6619b4672867f19c21a0c6748ced19aa09d466b828719a608040ca8af3155e2c1c6178dcf0f961efc3e28cef1b26))) (q (ReplayFast.packedGroup 6 0x1adc3608ceb1d3e0fa41f283eb07a6337c6688cdd08f602d472480ab1d4701542f04e4996c223346718ceb0d8a1a5c031800b1c923acc5e08bc5158e2b3465c8b011d4624ec25f84f719da3aac09f81810c2a2802724ca6f1c913ace2ab85111d5502d605a800901653a7e5b086c50d2e3acc2148e9e9d77073475cc69316263ade6568c009d6b20ac6fdcdfb000d3ace1248ea301b60e542168e9e9bbb298c2a98ddd1d5d3ac63ec8eab84ee335a752c775139e27f2751c24904ee08842038e9e96c33a8c0138113001e015408f86b70d823a9404a8eab19c12b0e5618b609d5f28dc51c89cd139e3ab64b589691c4d3aae08f8cd102523aa633a8ce29d4f0d541e04ea58bc202d2751c0270226003c08f8cd10252338c0498e889d4314441324e9f9196231c4b04e9d87a633a274dc2ed1d33100c5ac8cad17250276013800e8123024404e800e9c4f1a4c4158e271809270654e89c0931326243634e978fde293a74aca4f19dd3a4e52e8e9189ae1562747c4db06fd3a3616b851f07653a2e19e8519076113b60df82d908ca1112270c4e109da102a744c67519c13a1e66b828319bd3a16625882a9d0731244154e7f8bd617844e0805510da171273ec7ed19c939ee16a88728f571eac3cc869a9cef1f2c28a82649cdf028404a800f082a059c30089110b661952587c093013e003a55fcabf161d39a62d7800717b232b45584e6388062afc5cc4e5f919a338a5cdcb9b1cbb1a4c5618c089ca32aec726cb97080529465288cee9a5334a42014e49919633b26aac3d71aa9391e0b081929c17382c30085ff0e3e359a71dce4d035105660a981589c6f247c66e4e3395a62d22560c00715862b02490c92119dd2ace5598bd88a7314e42054e2f880620ac5cb8e2798da312a70cc1610fe6195a705c6010bfe17f46b3872b0d352c2e5858b8498d72aec6354e0786ae0f1a504c9531056282463f4e05814e3382462c3f11a6624e404c88cd118a105443588670662270c21682d29a53001c6948b969bff0f1c66e445988b20752525ca4b19dd37ee55e8c35189937c639789591391346628a85111a3134060ab815d1a02003c321858b0bc9075e39b89c70bd207fc22c86ef0b6a075a557caaf14a12f8e64f8be29bdb1d2c4ff4de3800e35145e64d199a3233724c0c98119dd235646a8cda9bbb37645df4ad199c62b4466d4dcf9cba069a6dac40315862e6a3dbc6a50dee36b23d9c7b70d2e1eca6d6ce4d034d2fd66638bf49adf0424577c00715de35166548aac9617331c5df4ad1919a33a2280c501080e13f2521c35919b928364568832941332a462249899276280248ac65319c9025e045809682b3056400748c9811a38623c8c33b01c114d64ff84af196e331c5da42258d661af44e441dd844a3354083828f03b913ee4478930848f3604241898883bb041c1128cd50402065407181dd103e09241238413941a33b2123c22519aa0654071820103ba041c40f8249097e09dc66b8e3319be389c1238ceb09f6295405d801b0ab22f045e18ac7159632e458f8413094e093c2868e63083628043c88d4f000e1bfc504441383ba295466f81950402089466a81071c4e091c67584fb01c6207c12484bf0ab22f0c5658b1f082609dc66b8e330176006c5688e571a9e37ea209c22519aa041c13b8cd71c66337c71381dd048e33ac27d8a550176006c09c824d02f6094c00381f10f221bfc20944fb88f638ba27acdff19b5091e0ee8a551c4e337c0838807044a335405d820100360654071899715262a745438ced19d233bc1448277103e334c66b82490a2a12fc2aa8bbf17822f0c5688ad7158e2b2c59f8cc519722c7c1238dad1cae1a046a78df109ea290c3a682130d4a1c545938ca91835091e0ee8a5519be089466a819501c60804083881f049212fc5438cef04ee335c28a85550512334c5498ced0176006c5858ddc83bb389c66f8107044a3354100819501c60774123824910261e5c3d487a70f4633b4671869b14ba29cc07d8cef19d2336c67186750cc6338467288bb0b62245467944b3826204fc0a08cdd19ca245c32b8a51149214d445989ee848f089466a8cdf03ba389c1238ceb14de29e46768ce909ee336c07d8d44848f089466a810719be07741238e27096633b427b8cdb01f6338c4648db519d112ce0838cdf1c4e38cc1128cd503ba091c52e8cef14e633a44f981d91ade338c46684151b9e243c4bf84b31a2a13ec21489c2896712cc2588a4a9b9f231420a897f1b9e271c4e187271ca1373e20f8da709f535be33186751add36d65338e6b19dd2abe4bf841591723a0a107ce1b15f507767198cdf020e089466a80bb0402006c0ca80e31c6e335c0ee82490eda1e5c3d487a319da1a6c364820f082a129c2868e5f1cc61344702441599be389c083822519aa0654071820103ba092400d80bb1c6638dc66b876d0f5233b43cb87a30d36083c3648413155e10542ab4af199ba24364868938956f22ec4194aaf9c6638dc66b822519aa0654071820103ba09243b681070f5233b43cb87a30d361b2400d80bb19be083c6fd4415894a105473181bb177e2f0c56b8acb167e2c7c133874d04262c9c5958aaf156e2c1c55a81a9000e1a94504c06503e1104e7138cdf044a02ec00d8139049a05ec0038557155a2ae45e08bc3155e2aec5638acb160e) (q (ReplayFast.packedGroup 6 0x2be04d8ec281530364007409b91962a8c66f8a9d19d6028c66c8479015a335454b8ced09ae2a2c6778a550d2a018c054809b0262013c007802d0056009c01488cd19c61e3405788c7121622ec419885102261b1c4b0842901660e52089c13119b211e426b869d00c61ca41208cd302c6058466e8cd70a26395c2ac8bc1158e32e450089ff127a3b3a059c405080e26441b48163077a334443985b31d1102be1f583d319a2337407c81810a2637ac2a9409b919a044c66e8919015e02a44658aa319be2a7467580a319b211e40568cd5152e33b426b8a550d2e338c3c680b3001e00a404d82410ab22f045638cb9048902ce0298055016509160168988822702a44658aa319be2a7467580a319b211e40568cd5152e33b426b8a8b19de295434b85130aa22f145668b01119a338c04d8cd101f2018c0c0813f19ae1fb4751409b8d2e1a5440c88af00aa003c04d85c312222432058c93b0d8d02be49b88ca8153232c5518cdf153a33ac0518cd908f202b466a8a9719da135c5458cef14aa1a5c03188cd19c602a466e85130aa22f145668b01015e04c40ab811319a102be46580a3001a002c12288c7078a02bc14980b0878b16cc55b42459266206432c411381f20602054c00d00160f4c48c816906ae0f1c1e2844f060620b4418887119e619543f680d30a8a101c25882d10729028e0568cd51196028c668824519a602a40898ce0848b091472f4e058ef2352e103823c848b232c74f80ad19aa2a8c66f8e0519ca028c66883e5152e33b426b8a8b19de295403180f91a9633840508e070aa62f145668b01048a3b660988180848b2a8c30881d9048a0a6612582989daf15cc2f68616848b1a5c66b87ed1266091276acaf30429091632c82450cad381e28185150a26335c66e81671232381a6a5c0ad19aa232c76680a39546337c54b8ced09ae2a2c6778a9d19d6295403180a31192029c66980b7119a338474f8ce30e261e341408cd70a2a154c5e08bc3158e2b2c65c8b1f03e607c40cc8197037606e40038ab915762e5c6a584029c0b233467186630cba38146684ed38aa62f045638cb913fe280449e8ddd0fa63b3a768c0ff01da001a767c9cd139e389a709c4031c260852766c67519a13a1e5378e869d6f144c51b4dcd8d263adc5ac495d92ba33aa465c8cb1d9a397c3618dcd19c93b3605386c31d853b2e671860b0cba3392764c1bd040e080c763c693180a31b40dc8ab9000d285650a8cec938f271c6774eb394de11e42ac49c799d625fc4e348cb9d66232c7614ec590d21782761ccd119ca198c72f4ec181a6003a75fc3c919b93ace1408191119623344638ce31d6624e275ecaad000d3ace67286970d2a242440288231a1e373632e8ce096172c2c1d848cb919606443054c298016003405848cb815a090441187ed11960a641f4860a9197090441187eb19de1fb466b8cd1015a3354031829519be233467180f90a2a182c1e988cb19ba33b409f8533160b37ac0c045398b663732299c4d714ba1552057c00b001a02ba1acccdd0a6614e2146c487091e102a0d5cad3160902ce1e2865506b21832056c0ad035602840598ce08143028404a800e81670a3466880b318513aae1e28cdc9d53144c12140b3835602cc05686970d862064751c933121b195c466890c9d3f2a8c54e8cdf08f633aa457c6530cb222bc30646c387ca182e49c88c71215090e3898a6303e6379c2ab41ab851a02b41208243035606b436180b51d46003a273cbc50aad090e146824109ce1b1c305858719c6090c74f43cb8796337274fcce5051a3a163318cd08487161c05680b30d2e090c486c8bb0c19182e14682890169090634b8d0f0e5202d2059c2770165044e4668ea88167139c056804f001e00b401486c70e521a5c687828d104202cc0b883e5121902b61468289001a002c273869719a202b405581131a1e0f9406c88cd19c6182c363858d0bb60904485893910321942725c26704ca06e46174af395e6001a724cc91156909061208cd08c171a5c68786c30bc222ec46388330b6609021aec1bb037234a210bc93d1401044e006800b015a02ac089835d1c96002c00680ad0156044c06f88cd19c6334410b89110481085e4668ce307ca334449c88190cae0902089c3e50d2e343c10b811301c239242c3858d0bb622ec3058833122224e440c8cf29c9323342f082459176231c30585b31065085e06e88cd19c603541468cd1042e22ec463883310da219c32a82418cc6339210bc11301aa0a3406e80db001a002c27386970482343c10b828901560f9412186c70bc209142d9839505862ada121c58d0bb6242c32a4241801a002c14480ac842f036c089800d0016139c10b82410d8e0a341448243015a02ac2c685db07ca0e5419388bb126621cc419421789ce085c12086c6842f085c006800b0d2e1a54411828d0512201405680ab0b1a0f9468e8ab689cf0a242734e3991ea23ec4154b6195763a12273cb610d8a1adc3608e49153a25744ac895f1c72139c1468e9f016a17841c68d59927222ec6ac4e9f87ca345449c8eb3138d38e6669828f19be33b454e88cd1046338c7558cdd1d3e11dc71c8cd907ca24e4759c8bb10ce20ca755c3d312193a7e3dc827719ae0a3c66f828d19a209241008511027e099459f8ad7177e198c7598ce514ba1fac6774e4999a6) (ReplayFast.packedGroup 6 0x25466c40a799c233440538cd8813f338404f8cd2814b338466880a519a5372e6e58cd0831b06346684185830a3342056c0ad19c1026666c809919a10236668808d19b106460c88cd081570c1c0ec8179015502d618381d902f2171c05a43f7860e15341cb836b125a0fda168c30705a10b3e183836b059d0a06183854d132e07641404cff99ce33fc67546198c32338a30ec61d19c518263048ce48c1b18443064d8399ce33ac6718ce51b0633b2307c62f0c1d180e3018ce28c37186c67146078c0e3392311c62319c51806671860119c907460ec824b03a104be1b582230c2204ba095c22306d605e40954171872e092c0bc817082e70e5c12581790c5e05ca137c26f19ad195e32b8ce48b3718442cd41b5844606d20d9c1d9036516662e385988e3f338438f8cea8e37339c38d8cea91ab338c46a8cec89e333542788cda89ef335466d84f719d9047e08f8cd48247338c668812319b50f8e66d8cd907c633421e6ccdd19b60f3466c43e999b6337c1f48ce887cf337c66883e719b50f3e66d8cdf079e3372093ccdb024e338a08dccd10236336a1e8ccdb19a20f4466e48058c5e285c125880482ef0e5c317824b02ed05d61cb824b0c5e05e40ba43f9872e24b42a6817906d60fe21fac3970a9a0c1c0bc836b07e9064e0c98cd0824b338c0928cd4822f338c08b8cda8223338c0888cd0823b338c08e8cd09a0f341c6744d479a8e33a26c0cceb1b02339a315c62b19c51ec63d88cd48c3f187c67146218c42338a313c62719c518963128ce28f43339c3d08cec8f5f33b43d78cd48f53335467687a919cd36766768d9d19cd1e66671879919d91e4e671879319cd1eb667187ad19a91e7e671879f19cd20464088ce68f4b338c67387a519d91e76676879d19a91e6e671879b19a91e9e6718cd50f4e339a3d9c9f30446201c30887b2903f207c67347f599de1fd467247e599ca1f9467347e799de1f9c67347f999de1fe466b47e199de1f8467348139026339a40bc81719cd1ff6403824b0c5e1ff2400c62f100e285c12588008fff201c50b824b0ffd1fce66b87f319c91fde66b87f719c91fee6728cef0ff6335a51fca3f19dd09b61368cd69033206467347ef99ce33bc3f78cd69cfb339c73e8cd68fd3335c3f48ce68fc7335c3f18ce69047208c67347b593e6088c30887b4955327cc403854d125a285c5544aa593e6265c2a68a17125a2a92553c9f3142e15344038997154d0f7666e8cdf07ba33a21eac3d519bd0f6e66f8cd107b63372141ccdf19ae0a0c6734a8999d633bc5448cde9543337c6758aa119cd0fbe66f8ce907de33621f9cce919a20fcc66f429799a2339c14b8cde9ac32af46038007032e07b40de824d1ac1247e48f892510652366453893311b1047e668811f19b53b8650089ff12823b7e4e884029dbb26cc61d8a4f993e3272524ca4f08a629223d8cced0f62338a1eaccd907aa337238ec7290e3a1a6a76dc08100fa3384399c73319a53b4e4f1891b149d3b3620b81a69d971cc439a8ce100fe334a761c1431d153abe245848308153a9e49f893d1d5938e60998e389d4724fc0cd870b1cfd3a2611d81eb1d0b2cd465d8b1c9cff07cc72c89b49cbf1a4c7678c0505c2396a71cc0e5040606040658afb198e2ba270ac2db05b23ad2329c6010ca52b4e5698b8e8bc7189c08e8111001e023c2dc85e29183230466d4e078a2a374e0a087d904cd36c62ff86529a6f16c43294c8b98822c0a5cdc23d047603c407281991a512b5e55d89af135a11d43858988958f24c46398ac719722b364ff8a01159727444e78abb927e25044c4409d819a027255bc79f1a6d272611e823909ba066c4c4cb9b080524e61aa85250785041e61b8c3b15ae2b2c59f8b1f04c2041c0f6490d809e035c007480380c60cda015c337066200ac169480190021a6440143c990620bec1e183c901ae0d9a466c37b06fe0cf41a082a3054e38ba1cecc37187230ec61e8ad7158e2b2c5668cc516f6327458089b313620604444890d1d5e28c41ce88cc921b0ea41d08a35119b27d41bd449f88f2155a24ec6790ce2374c6684225844a33aa214cea719b90a0624f84050939028e5698b24813710a414080a319c2026c3cf8eca91972a744e447ed840a080c6944631837a3b1a29ccca9191512c660286928853207c04d4293852633421e9c8c7121224e21cac395118e0f1e21082d0878b295c75743bd9b622f9a140c0a319c2026c3cf8ce307d63b32120c5150a65028e04d86b30d76028c67285390bc102be5638201166a08f2051c09b0f3e338c0518e84815b385466940a38136029c04780a519b2334c0568ce5015e2a8c74f80a2815f02b434a86b30d76339435e8e7f19d60a5c23e80a38146337a056c3eb103e182a051c7a319aa1a546ce8ced09ae0fac35d86b30d7a1a7431780ad19de028c6758a9d1cfd02b654589391d8a17142f040a394de0a0466b876d01461f6428a8ddd104a3b4a051c3eb11c2207c49c409b8d3a018c0568cd5119629545518a9d152e2a2c66f8ceb19da33bc26b80a319b211e404d8ce5015e0a041498cd719a61f6428a855317822f0c5638acb19722c7c1228241119a338c3c682168483336423c84d71bba38e46258abb180a1a4c3bc8240848b06f437f81f08483154c5e08ac71972377447d81139d9e27fa059c6310bad)))) (q (q (ReplayFast.packedGroup 6 0xf7c66843ed99be33441f68cd887cb336c67483e519b115ae2b58cde8ad315a466f45658aca337a3cbcce70f2e33522fecce30bfa33926afcce71abe33b23f8ccef0fe233923efcce50fbe339a10cc21919a918b63168ce29acb338c6738d6519c134e66738cef1a7233926bfcceb1b1233ba399cce10e66339a0fcc1f919a507f60fe8cd28e43334c3908ce08e47334c3918cea8e33339c38c8ce09a1f33846878ce68bbf177c67045dd8bba338239acceb19ce1cd4669472b99d61cac670472799ce1c9c67545d98bb23382392cce70e4a3382398cce119ce1cc4675473d900e171c4cb81d90e791ce60ec8807132e1ce24dfc9bf19d5233e67188cf19d9234e66d88d319c523064608ce29ab7356c670438d871a336a509ca1319d9283e5078cec940f281c6764a11942233b2501ca0319d922fe66d88bf19d934866908cd8870f0e1c66d43918722336a1c5c38b19b522e667488b919c522de67488b719d9230e67488c319d924d649a8ce8918f33a44638cda917733a445d8cda82533354671812919b5048666a8ce3024233421c4c38919b50e161c28cda871f0e3c66d43938726336a087ccdb021e334208cccd5023233420c7c18f19a1043666a810d19a10456671811519a91e56676879519cd34266748e6719d909d666f8cd704ea335213fccd719a209fc66f427b99be335c13d8cd284fb335c669827d19cd09e666b8cd104f2334a13bccd719aa09dc673427399aa335c1398cd0903b2074673428f99aa337c1478ce6850f3354669828719bd0a2e66a8cd10516337a148ccd119a60a4466f429599a6337c14a8ce69547339c6848cd68317062c6684183830633420fdc1fb19a50a2666a8cd30512339a142ccd519a60a14668429399ce0a4c6694a9f9c2e339a51dca3b19dd205640a8ce6926724cc674481b9036339a542cce9150a33ba543cceb19ce2a1c6774a9399d633b45498ce69417282c6764a8399de339c5418cec953b33ac6748a9f19bd2a6e6748ceb153a339a548cce919d62a446764a7f99de33ac53f8cec952b33ac6768a9519bd2a066748cef150233b24dec9bd19d526e64dc8cea953333a46768a9919bd2a366748cef151a337a545cce919de2a2c6734a9799d2339c54b8cec904320846734a8f99be33b454d8ce68adb15b466f45678ace337a4caccdf19ce2a8c674496199be339c5478cee926f24dc674456f8ade337a496c9f3132e258239dc9970b8e076439d42d386d60b4a1fdccdd1afe33420bcc36b060e05e4496854d07f504b6111836b0c2205e4096429f83b2201c2a6817904960a7a14dc223100e07641258179053524a66c38cdc8c5f285c4ca45c38b8e170a2e2c62f0b890e5e1cb892d142e24a26b9cce91ae633b26b8ccef1ae2337246fc36b13e624b430888de91bb27cc1b5861111b9235e4f9836b125a235a4b2c9f312c90b36183836b0599258e4cb89628cab19546724d9599da33bc6ca8ce687870f0c66e4d6799c2359c6714cf38c2233cc67249ef93e627ba4f6c9f3142e27b267ac62f19e924ae1cb862f142e24aa4f8ca1713e1236e4f9861106d624b446d4a5394a633ba6ccccef19ba33946cc8ce6843f088c125821e843b092c111821c835f088c0ec81ae853b201c11181d90a9a092c14e4d8f99da33bc6c78cdc9b2333746768d9119dd09261248cd486cf0dac1b34363872e0dac1b14a439486336a1dbc3b719b90e061c08cda86af336c1ab8cdc86bf0d7c66e436186c233721adc35b19b50d961cb836b06c90da61cb8368917b338c6758cef117a33b21dfc3bf19b90c9e1938cd886570cac66c43b5876a3372178ccdd05e23362181c30706050bf617e8cdc99f7336467d8cda85f30be466c4305872e0c1217dc2fb19b90bde17b8cd885eb0bd466c4301872e0c1c1804329865233622a5c3970496285c2a542ff872e0c1c17f4993932e264a0e9c1d90496074a0eac1d903a9073e0ec824b039d06c60ec8223036113fe11189f306d613fa522ccef148a3372280c9f30a9a088c1b58500893307642a683070931126e4cb81d90a9a126a274cced09d2336a1aaccdd06aa336a272cced09ca337a4f5c9eb19dd086e10d8cd48a8b153450b824b0a89149e66f852719dd0ee61dc8cdc8a4b33742928cde8a53337c2948cdc8a8f0e5c1258a170a9a151a135c26b19ad28f651e8cee8ac3158466f455f8abe337a2aec55d19bd156e2ad8cde8a930e5c1258a170a9a15222a1c3970a9a285c2a14541872e153412585408a7f33bc66b853f19b914de677853719ad14c666f8cd70a6233ba297ccdf0a5e33ba296ccdf19ae14b466e4299844615340ec81790531367e6758cef1b3e339a328c65119c935de67086111aed196632c8ce48cb7196c6724da599ce33bc6688cdd1b4a3392678ccd119e2335a6a4cd4919d1165e2cb8ce28b13338c2c48ce08c5318a46714cf999c6339467c8ce08b27164c671458799c6161c67045958b2a338a2c7c58f19c1162e671858b19c116362c68ce08b2316446704aab932e24b44038a170a9a2aaa6beccd11afa33726c2ccd11b0a337219cc33919b107fe0ff8cd29a6733646998ce8938b271467549c3938633aa2f3c5e719c117962f28ce08bd717ac67045e98bd233826cdcceb19c2366c67345e18bc23382468c8d119d915c62b88cde8bb7176c670409599c2) (q (ReplayFast.packedGroup 6 0xc9e1938e3694171ee43e387cb02c2195a193c3271bae21ac6b943279d2e018c0538d1f064e0cac5054e9f832a10c2505ca9108f62a046b98a0b08260bcc2188513032a090a74bca81152e2a4452a8d471ae6342446188b706d621c417985131d3a3a5c6218bcb1792155c2aa847b09a60a1274ec7c70f9605847394e979cf2203c3c186710cbe17942f486b5050a1ce4743c6990dbe33ca73cc6f30e1a17a2739c7b90f8e196208cc10d0232003a737c5ff0cad39ae4808eb69ccf0bcc6b94e538a221552723c97f1ae539163388a969c6f0ccc21083369a8b108c215833099df1fd434d4ced86ae043c6d14ceb81420ce2674c5b50cb1339e5318969147133964aa80071a8a31fa671c11b1192338600782f10665337e6568b9308053376433862e99a70afc1798330923f1c7c395869a91b310bc36281b28c23339448f8cdc86d70dac30888d894932924677471d99a61c746734cdb9db6339a668cce519da3b4c677480799d63b2c673465399d63abc66f45e399c6194c67243c799a2338c2f18ce0860f0c1c1e3409b99d2336c04d8ce6820f201c0834e1999d23a7c6734cd999d2391466e428d99a60a3467548cb99d233ac4658ce6814333840508cd899ab33547588ce69a6f339469b8ce0921733944858ce899af3a1c67348af99ca1844457490999de242467449c199ce33a44e08cea86b30d6466b493999ba337c49c8cda885310a466d44e199be138466d4d5999d2356466d480390063362305cce919b6182c67246c399d2336c66c86c319c90f4e6778ce907a6336a6d8ccd719ce3a5c67743c999ba0dac1e4439599d2336c1838394961f33845878cd280570dac0158cd88123334c0488cd8893b12746694c2999c636c46724ab79d8a33822e3cce3156e339a0ecc3070b8e0764614424799d6339c1238cde9a33346467448c999a2232466c409799a2025c6694e1799ca335c7238cd09c17334466b8e1919c937c66758ced1be2334a680cce519c633446808ce09c1333ac6718ce11c16339222cc1d908b135566728cd919a2355466e4aaf99ae338466c8ce319d239bc67248c599d233ac6718cd1118a33623d5cce30f5633b20acccd102b2335a125cceb19de338c5578ce883af33ac6728ce10496075c66949f399d233bc7298ce4882b33a420a8ce2896727cc67784b319d136ee6748cd119da39cc6704daf99c636bc670452b99be14ac67744e399aa138c66f4d4399de350c66e4af199d22bc466d4da999d233bc73c8ce489eb13d466a4da799d633bc7358ce69b4336a4677454d860e07642a68da69aeb33a46ba8cda92432484672492599ca249466e492399de248c66e490f99d2243c677491399d2244c66e4d979c6e339248dcce5123633ba48eccdd123a33ba4f4c9e919dd278e67689e319dd06b60d68cd4930b2614675498b931633ba520ca4119dd26364c68cee930f261c675497f99de25fc67549b7936e33aa4abcceb12ae33b2502ca0519d90f061e08cdc930733ac4c18cee92b733ac4ad8cec92bf257c67544ef99be13bc66a4221849608820fbc1f719a507d60fa8cd28c9f193c672464b8c9633922dbc5b719c116ce67085b319c916f62de8ce4930326046754d8b99de33b46758ce71b2e33724f2ccef13ca33b2493cce519ba249c6774d5399d633bc66e8ce71b4233b2523ca4719dd279e67789e719d914f6677853d19ad14ee677853b19b926ee4dd8cea8923334c66f849119b11216675848519b1121e675848719a51236675848d19b1123e675848f19a5125e6758cd9092e334a245cceb0916337a241cceb0906337a24acceb19a6125466f44f399da13cc66d44eb99aa13ac67645638ac6337a39bcce119d61cdc66942c399b60b0c66c42c985923362165c2cb19b50b1e1638cd887070e0c66d432d865a3362198c33119b10cce1998cd8857f336415f8cda8583336c1608cd8866f0cdc66c42c5858a3362240ccdf09023362244ccd90912337a68acceb1a2a336268fccd31b763342249cceb19b2124c66f4d1d99d234746774a1799d233bc6688cd91a3e33b22dcc5b919c116ee2dd8ce08b831704672499799ce33bc6a98cdc811f33840478cd0812733840498cd28117334c0458cd08c87190c672464d8c9a33920aaccdd02aa33420adccdd02b633420aecce502ba33420abcce502ae33420b6cce502da33720b4ccdd02d233920a9ccd102a6335a0b2ccdd02ca335a0b5cce502d6335a0b3ccd702ce3392134c26919ad057e66b8cdd02be33423d1cce70f4633524c8cced0b8e339c6c58cea92b333ac4ac8cec8e5b33843968cd28e5f33ac3978cd28e53334c3948ce689fb265c50b8990844727cc111836b0a9a13f227cc2230a9a0dac27c47eb99ce33bc3f58ce48b6333942d88ce08c0b181467245ff99ca17fc67146418c82339231fc63f19c919163228ce48c8f191c67246498c92339267bcce519ee33822dacce10b6a33922dfc5bf19c9058e6728cdd02c63342488cce5122233a26c4ce0919dd24666728ce9123233720b7cce519ba05bc66b416199ca33440b08cd6922f33bc66e891719d10eee1dd8cdc865f0cbc66c4189831233420c3c18719a10f5e66e8cd907ae33421f5ccdb19a20fac67443e199b6337c1f08cd89b0f336c74e8cdc87b3337467483d919b10fc66748cd907e233421efccdd19d2) (ReplayFast.packedGroup 6 0x31fa72fc4d70f0a29d423b855917822f1c65d8c4117e630fc40786710cbe1ee42da89151dae1792709c83d140134363c28a750de61be438787050bd617a42b98d0d021e003c32f85b497932f2c5e485589a1b135c23b80e3025e156405b8bc1177e2f0c65d8cc7193e2cd45bd8bf319722e9c5b3823f047a0dfc1bd861713fe065c0ef81e7054e12a43a88e5f06463b3c70988550a1e1112167c28102b2343454282cf07a53cb66ad8dd69a1b135c3c28a7502b21c44167810f001e34346218bcb17923aca686c80f0ce2197c3dc85b51e490b3e09780d30cbe1fec6c486568503135c3c28a7508ee038c09181110a02003c2ac803b17822f0c5e38cbb193e310459a8b1f193a30fc11f823d032a066c6868f2b05021c44218880f12760b3c3a689b1136a1b5418c81f108863aea795ca851e53341c793c9091bad343626b847714ea15645e08cbb178e310461f8bc3193e2d9c01d840d1a1a1bcc38788b91acd34363c28b35047e066c65c880f0f8e1f0c3de82cf0d260a9c6008c07195a30d45fc8b990d0a27fc04189d11d9e100c16f887f0645320653a847705021c44218880f127626c451089fc816b02d46a3436b8e22020c44981f103e60c944d989b508861b6c0cd82a71a1a3aec165c7bd101d02d6551827919022a44388805b04fe063c1b58477016a0b2c7908d089e4716d432a4f218f06134c097855901a62f1c5058c41187e203a640c18f1a8e375c13f818f01690dae5408ee6864f230c48442cb94f635dc1b58d4680b7063c551827f00b629545348a7d14ea3b9a02dc18f154609fc02d8c4317962f2416584d709a60c9c33b81228a8717942f486b50b35016e203818b154609e40c7805d0a860564640880f0f72016c33b866b0cfa044400785b51e41016e0c7818b04fe2a8c203827900ba150c640880f1c6e1ee40ac8ee509ae0b2c5e08bbf178632ec6638c9f166a2dec5c28b1f193a016c178800f0222034c32f89190cad32060c58aa304f2063c02e827f0f06048c08884d3001e0b2c5e08bbf178632ec6638c9f166a2dec5c28b1f193a016c1788e368a871c4478e405b82b2038c20284071c6e0b546408ee50f0a08f41008f1d0e22203c3dc8f2300be016c13785030a863c9431a863707653c966c486589e47003c182811101a6197c4388914990310342038c811e3b345419c4c819e3a003c02f8c81111a3c8c2f285e90dbe1ad439c4c818e2211ec4d98c8113693c8e33b888d0bca18743358914990300ec640880f0cfa19dc33587b91e43245478fc61d0bc93c7633b81109903038c3c287830efe048c69889551a1a320436d8cad03de07c457181970cfa021a165c05d031e062c165827e9e37273c4ff4eb19b1223163fd865885970ce422e855880bb056413c8aa3031609fc071840d05423ac453a878509ae0b2c15f88c506fe2dec5bf8cbb18f22f0461c8b39197e342c2aa823f047a27fc23d84610a06129c0f482010ea6203c709867d0cee19ac3dc80b71c1209bc007805d12293c6665d8b7b1e270a841bf48c583162a8c13c818f084210b413f8eb105963c4c16382bf09ae1e1453a82a101c62314786cf0d101d3c5e3fd86569e2b144c2aa4f13880a1bcc388870f1a6638dc4e285e9150a21c478948c582b21ee4462865f025e242c781c0d30cad23160718111001e00ec1678cbb178215642aa847b118a38dc542851305e10b3e59a8b7b047e08f41ba81970e9a12a40638ed48597135c3c28a75085a1084150815901c6101423b8f15059e15645e08bc7197631045bd8c3f101e1ee41bf82ca9b2732446c942cb821e0b2c091800f0ce2197c4858ce8859f1bcc388870f1c3a27141678a850dd621b43174eb19546062c7588f151e050b3e2f485e5109e1ad4167859b02453c5633e86770cd6048c08882cf001e213c2da85e49e073c0c210818f03163482789c6eb0c5d3c462ff8f0f8b8220ca786c37f1e1730e4783ccbb16f53c0e13f818b154609e40ac818f1d623c0c15f84d314fa10b421084051e0e342c2aa847b0a0638dc785800d01a237fc182851312fe29fc4e14f0b9c6e0b1c15f800f025e0be4784cd2310653c1e15f8f058542038c7804f0390920b3c1c94f0197823bfe65d8b7b06fd3b6e19f8e149d6309fc0c78ee51a12230c1674d779522375a0bbc6f30e1a17aa05acd731222197c6b98913122221a446180b51d6235dc2f28009001600c4331819302ee2a8a758ceb11ae50dae6b9891110ce230c684836b12b6387c32f865d0e6102d677288c31df235cc48789130a2624444338851118634241b580631db6256c4e18e1f08ba123c3798731016a2a7c55184d30fb2053c2a78bc1177e2f0c65d8cc7193e2dec59f8b1f086a3bfa76dcd73121e298c48985131222214468488e11db62f045df8cbb198e2dec5c2866315462a7c0a78e8d1dff134c08188cc9dfb1c4c1494efb8e6a387277cc65f12153bde092800e9dcb0c9c7728a971deb19e46a34ef38bda1952778c2bf06613bbe5698cce9ddb219c6eb4eeb98822e02774c70d0e2202b2773cd1d1ae53b961938ec51dc7198c6a34edb8aaa155c269847b05113b4e6b98ecb9226375a3d7c05306091e763d7879d0d353b166eb8eb7922235ca74bc425085a0cc2193c327014e351c6b98e971bae3ac632e89109d5f134c2ac4e97864e2a5c05386711a8d))) (q (q (ReplayFast.packedGroup 6 0x21cc02b82fe892b114c7718831105a23742778495050e354448f879b0e7e09d43e58a5b051604fc4288a9d12ce219c4c3886d1bae138c1f7807d0cda17f432a86510ec6152c3148249032a2c0c7a68b3f198e2bec58d8c37030207b440780f301ce06e40de877d1a552c0e03e85230f96296c09f8b03167e2d1c6638c4115f62c6c666818103da28d407980e7037227446174b0380fa148c3e58a5b027e099c0dc81bd1606060407980e71c96001c26484ad157228d46368cc9180a32ec3498cb90efa27fa581c5230f9604fc13381bb14b62bf45808cbb18f22dec6658c3d146a203c4fb89d1119a03cc0738e4a8a97179404e862c89df3b8c418882d11ba114c54e8b271d7a2594203840509de1094712897f04ea152c2b883f31aa22c0a75eca9d1d7a38944368d5117fd3af63608a9d0ad235447b14b27953a2c9a6a8c67f051512567718831105a23742298a9d0de61254593ce1f1c3a219c2b48dd6892b3b8c24a86f3105a2a74143870f160625943608bff156e21b46eb85691c492c0e2778425085e257c7128867130a21b434d85e10f3618a430d82490ec619b432844958de620b454e83f31bae219c4348e1f1c4a10944b28d510929114e7718a9d0f0a2c0c1f98ebd08a620c441688dd1e56375c52d891110ce21a43e38b27101e1bcc70f8e25084a25946a8c70f17fd2c9e1f98a9d1dc620c441688dd1bae219c795885109be30e46218cbb17962cd45bd8cb916da2c9450089ff127627444e68b271c3e117424986f31aa234c441f8837129603f40758325063e01ac16b8d289aa320ac6228c4d195230d463f8abd1ec208fc0f9806b1aa13d860cc819b12a5114e75e8b0307e63b8c26f8785153a10540818f611bae229c4198835108a211c7b486f3123e1cfc2298f6d187232ec59a8b7b17e632e411f837b0c2e06640cd8341067e197c2fd8d8917d6296c6488a011906254a7b6c3f3153a3dbc6eb44539ed2247c39f871f0de60fcc54e8dd71eda270c32f8d890c5e1024202845309fd3db61f98a9d1bae040c26f87850ca612847b78c391eda32ec19f8b7b06f53dbe32f8d8914b6203c3e5827e9edb30e46218cbb17962cd45bd8bb1047a08fc1bf837b0332065c0cd834109da160a7b4c3f3153a375c70e8e1f0bd6178404786eb0b8a120c3178d889ec319c420a44ff89fe15c2776c32516f632ec5b24eeb88ca0c8a732cca91cc93af658182909bf732a475e4b279dda270a581cee3153a19e420a8b03092a37ec26f8785027e2c9c59d8c4119823baa593c0f709be1e1411f8195164e2bf465d8cb91dd73bac33f87369dd7389470e897f1276296c5004b27830219fc336806303ad2c0e33c841501ee3b8c26f8a9d16060d041bd8b7b19762bf47b0866d027e24440c08dd700fa0fba581c679082a214407b8ee309be1e1454e8b27047a3d8409f82050cfe19b42d989111722375c32883ef0f7201f41ae81810a3a2c0c77588cc9ec319e46fdc4150cfe19b448885b3172219443fb87f3123e1a6c5ffc5870bc12e4630d85fd16ff247c2f04b2790a203dc54e8b35167232ec63c8afd16fe0dfc1bd866d067e24446eb83ef00fa0a9c1528181105604ec6fd41a58d2606945f544ed979a2f546548c35188a2ab45c88bff164e2d4c415800708061a4c10a82bb0a3a25dc2764f5f994e2c1a76dc3b306823b6a7a5c1670cad3b8e7b083f31a8e3d7c7a58d7311862a7477186751ed13dae3ef869a9ed31cc42d98e1d12b23d52771cf611dc60fca7b0cd471ebe230c14b86631ec13d9e3ea8f65837a099a7b1cab71bad3d864858d769ebf2a747a24f5d8f721f2c4bf8d249eab17847aa85e8907320e41924f5b8f8e1bcc6a44f59837a07c27a5ca9d1e963d166a38f451ea53d5e16a831c9ea7230c6eb8f5312153d56016859a9ea7197c6a34f518b7a1fdc3284f4f8b6e17827a6c7cb0a4604fc1324f4b852e351c2b48a9d1186375c331890a9e9319e41454f4785460dfa7a2c67907e53d0e32989c29e832f0c79fcc9f16cd3cf62f485eb10d2213c4194f3b909e16625c5cc7917153ce609883a70cae1ee451b4f379a121e045684f21870e0d547904f358ebe1952799c42d109a0b4a797c5251e5d3cc632c86550ebe1832797c529081512d67558ebf096a0d9a790c48906610276027809c9df300ac42683309daf122429485709d733ae40e5490d8786243475f4e5f809e003a6c2c867066e014422d4d0d85e624e42448d0b866233c649c82bf070e102c29483c2993b018c040807d18ed0d760c08afd160232ec63c8b35168a08fc11e82670332065c101835c98ef1cdc2f442818a7e0f2a02ec86b0605016e551805d0cee09fc551827900b611dc02e818f02b2062c07181230222134c685800f17822f1465d8c7916f631dc140866b0cfa16d4551866b04fe29f41bd893106762384678826d0ff632064788d84859f07c419181b705aa0182140c88f112219ac111c5b51c1217a448a87f3123d02d62da85e880bb09fc13c805b00ba063c551818b01c6103405a84d705020b3c6868eb3154e135c3c2840717822f0c5e38cbb193e310459a8cb9193a30fc11f81950cbe3204111860a9a1b135c3c28a7508ee05640718d0d1cbe003c05b810f1e42156477c8bc1106a32ec59a8b7b197208fc11e837b140227fc0cd84a912a6273c10a8e439c86) (ReplayFast.packedGroup 6 0x1dc47dc8ecf1576032c1b689fa820f039c0834b6d8f5a187c7b4410788fa05a40b6800f0b16004409887110a9609242fe8201044212ec25083c305aa3ef47dc880f1886041c5e581bb03722db4003831d15720a8c7284fb98ee21df47dc4fbd837a09141308fbb963e327c5a14fb98d2630046028cad18da2f6455c85a9000e06e402681f115aa331c58d4fb7951a34721dec3bd0bf52f9e6548be69f6b05a40074fb3927a0a9c444837f10862df464f8c549f630a9c444837906420b541cd88731f5f259c51c4eef8682273447b8a371dde0ec27d6c5e50c022c3a7d5c16d02d2003c5878fa98b1617927d3c6631b112ace41585ad1566311a7d2ccd91226211c42485e506660bc42e24fa38bca0ccc24085b506093e8642c882b112e31146548c5e9f3f0b6c16b8e2e9f3b14bc1e14bd398da2f4a6e6c4df01ee3e743348dcc9f3b3d2457e8afb1976331c5bd8b851f373a344664dcd81ee137c291813f14ae3e64031818115fa2c0457d8cbb18f2331c5bd8ccb168a2e1475e8a39146e099c1d9835d12d6110c3a281b905d61e2c6e64f998bca0ccc71b858b05a52c9e59385fa9f2f001c2f886929f2720c441688dc9f2326cc191859d1cf7259c73d4f7f8b6617942f4861b0b0e3da63288f378dbe1ce2768c93f1d9d358632a86590c3617f42f086df0ffd34363f18f688bdf3dfc2f7827e99f7046c0074b93980e1a4a5c7c7eb0cb117be7bf83e915a217bc7c282968bdf3dfc148856d04960fa46848ad11176231c4198f7f132a2a344998f371da229543e58711101e30fc6208ca318862f2c5928c39197632e46128bf310a20a2c5c7847d1f1617bc03180830cbe16cc2f285e90ae61ad430b87390bda1b7c32845ef848a07cc0f8819b03763b3c77089f913fe2e5c265822718da2aec62587550bde20aa5c7c24b07d222ec46388331efe265479b8a8d0f962954388880f12660a2c61b8cc7198a34342918b8f00c60ce419b839107260e1c16082f919f6064c007856102ae035425e8901139628da5c7c3e91176231c41989331a1a092c6848ad11efe26545468f371da229543e58711101e310c5e58b25187232ec65c8b35171e05240a28d61186a2e647cb4b8f951a0fa445d88c7106624cc686852314aa265479b87cb04961c444078c4317962c945a48b8f187232ec65c88511a1210d413282671dc208141018207037206f45c98b95157632b464889f916b22dc44e682eb06a20eaa768ca550ada1f2c388880f187e31046518c37198e33146218bcb164a30e465d8cb910a20a2c7c8847d1f163e4c0358ed115722af46368c35172e3134770882b12da14844e68a349f2709140f9819b0462044a7c8c7cb0e22203c6218bcb16920a2c0718c39197632e468685231f26018c0c98339066e04c467d826704ca12840dd81bd1f213e4e29187cb0e22203c6218bcb164a30e465d8cb91f2605247688ab918da2e5c7cbcee108d23e560dd81f09f271c444078c4317962c945a48c39197632e40838265086a06f41028f91840e08ac55d8a008923124419b4f8f8b761792770cee1099613742014f8d9cfa05ac32c4f8b911235b27c4c7eb0ca13dfe7c48ad107d23dfa556c1f1048a07cc0dd81b9000e2ab45588ca9195a2c1c646897d1362250449f81a8900701f44014f8995a23e1e33c89949f031224179893884973e0414b824b15a20fa454e8f858cbe182a41cc84110713c7615f8f1c9f0721c41984f8184962b441f48a9d1eff198c3054e4b87fe392a7becb0703513b7e0dd81b9037a001c5588ab9195a31b46468b971dbe371227fc409080a14a427f45a79a362bf2125c5a704960f7454e8f731ef7197c7b84f139e260ce2597c21506a62cbc61a8b749ef319e43368f77882a3dd64888dd69ee73b2c20a4f719232375a7a4c07d03012e0e5e58b829dc70dec7838afc956b1f5c13345a7953a092c1ee8ecb082a375c48c8663052d092e77182ff0b4e10546838851156a0a5414b828f050604fc26f8f4900fa060457e8b0115f632ec63c8cc716f62c845a28bad170a092a7a4c4931e91092e54e88cd0376147423282d7088a099c0f883b312ce1ee437988e114523894125848b0a553d2654e83ef1bae219c43589c31d2e00aa624c2a711163bb255ac2ff051e03dc14b45a7956a169c0818f48956b0bfc14a45a785fe3b8c54e8f49052e0a0c33186750e6213b424983ef1c3a375c422890a89db19d409f84df0f1a01f40c08afd16022bec65d8c79198e2cd45bd8bf3175a2b5411e823f1d7a0dfc1bd8e630406081c0cb819b054e0d042768e150b06185c2fd8beb1922312455a8c031056001c34981b90b4e01327b7c2db06453bb6776837e9db73b6c1d84f6d868238527b4c7e90d353d2617f828e8d5b1cc42f5445380c6201c03f85ea85ff114c17f8f4908290086356802103513d8e152831c9d7b1324747c33d06f5398e1518e8e89b7136c7314b479732100a59fc5e10bd601542e24b2795822fc2581c1ab198513be422896489c716c42f044958d321b7c35b42ff89de2a7417f897f121e12542718dd68d6f349452884b913dd138e2b4855f1386294435b8dc6892b375c2af8a4b0ec2294217fc453051613bc7718831105a237454e8d51123e1cac24a82ff1bae19b448842ff905a3b8c54e893507de15a44e189650cda10142d985fd0caa)) (q (ReplayFast.packedGroup 6 0x17bc125828709be1e141bf823f047a0a9420b82070f6d13b6239831508ce100c2648d1689b70a6c2f7853507e603dc14344a78c363eb21b6c61b13e63eaa14dc53507e60f7409f893707de24d42f7824b00fa11f414d84a71a8e35cc07d8f4915fa2c0465d8c7916f62c84122828f1d1e136c0f881f31e1a06ec0dc81990336065c19f836d1c71136e23e807d027e03ec7a48b0118f22c841228b4515fa32ec5f98b7b10a21bcc389870b09b6198c2d985e10bd215cc01680ab0c2e013c77944db9d1e1db43bb88230d261ee46038c351732136c28e88cd09b2100a26dc26504ce08bc0dd88cc894f0a6c29a83f307de0f742f784a701f60a3c33184ec894f0a6c29a83f304960fbc23e807d07ba04fc2f7841510a2129c7a48afd16022bfc65d8c79193e2dec5908bad16ce0a3c26f88cd0376147416b81f10646267c22244a781ee0a3a14dc53507e63bd412587110a6a0fcc1f7847d00fa0f7409f85ef0cda129c07b84df1e9213b457e8b01082a32ec63c88510535129e125853507de0fcc1ee813f14da19b4388847d00fa24dc49a85ef0cf2105445c84a71f4a136c7a48afd160232ec63c8b7b164230f46508ebd048a07c440781bb0f721efc33f8abb0b6626c43288f2512ce373226dc6790cda03cc073841510a229b4388847d00fa3e9433f8f7f0b66136c40787b90ca23c943008565809e05c226dcc43187e2f2c6208b2519462ab2253c8510e2211f403e813f0efa1dc42538f4915fa2c0465d8c7916f62c8475e824503e21a4c0dd8c0709b62332253c7710efa1db442886790e2211f403e813f01c603cc0738ec7163e327c5a1866d0cfe20242b28f7f180a3ef47898201094e092410980291656364c0554c058ee21df43498fb9180a0b6472d4ec7848a3b1c0f84fa58cfe3dfc2d98d61009e05c400580aa9d1f131c7474f53867a2d1a789c1bd0f8a099a76ec2d3066539264f28d248a6b14d45468567020e0a5c32f8da899b3001c7248cae8a6b159c2f7810705160a5c148824b1e263d4c3c187110f96137c76e85351f6219c46eb8d5b19b224644238fa51f6f1b842f24f13820e0a5c2b3828b0f06092c53082910e221f2c4078c3919762dec2f78103153215b426f8edd1f623c4a5b7ccad16dd3ec63c18edd0ce2029a7d5c6510fe21a6a7d3cead13653e8e2e285e49f2f080411e4f8780ee0a947764f79847a09940d18b328a6b148c52b880f0a6a30dc4b488fd198b331c6624f69832e08fa786c1f103e606ec0dc8199032e34a21b6c36d08053b7652b847d0e221f2c29a880f12d221f476e4acd94ae2b32495c8a71255159e083856705213b864b689b2998b331451c4567882a159c7db40b391f220ac6228ca9179a16140594e5d9a8e29b43898415121e3c9432a87b90fea1fc430d861f101e1cf434d8c39188632ec5e58cb9164a28040f9893b1c4306543634dcd8bfa191c35b4d518b8e18b22b3c1070496351c20a88510ace17bc26f8535052d312e31485e49763023c6e585df001e04443164b85814e3e622b3c107051514d652b87110f961e144078c39188630dc61f8cbb1796331c6208cb9164a2ec46088ca3140227fc49e893f139e27347678ead105606f46228c4b0dba32a46368c5f172e3b842348521048a26cc22283130b9a225a083c1070a6a19e414a45358a6a35cc54c81071bae198c4884535820e14d42b38fa71bad159e2b381070a6a3de4147878d0bde3e4c07d8dd7114e24ac46e84ed0cea20d44238849170a018c7d18338970b148c09f84df03022bf465d8b3516f608f411f8ebd06fe081c0cc819b032e0d7415d87d716db39745aa4567820e14d43318f708a6b3e1c083436d972e2e646368c351572301c7cb429b96f62c847ca88cc820f041c6838dd712160a6c3368294853710540838dd7121e244c2f7824b1a8e341c48587d9028221a443588e110a23de46e6828e820f10544288d470bde092c52a8995151a24cc2b3856d0ac21f2c083828709be03dc3c2829b027e148c336867f0b660db45b680630bca39e42b9880f1f6630e46218cbb17962dec65c8b490a6a23325b6c523027e21440c08afd16022bfc65d8c79193e2dec65c8ccb168a2d9c4668fb10a6b28044ff826703923b421b6c5b3015a0ce473c82a11e190a6e2f7824b1a8e105452a8995151a24cc2b38561020e19b433f85b31f563582083c66d05361c443e58851020e04fc2918d510b663dfc6b08063013a013c0b880d901aa002c05b80ab16da152c12485350ae6161c0ca81b301e63f046a28181037606f416a8afd16022bec65d8c79198e2dec5628cb9168a30f45c28ebd004a3d3440783ab05661d1c3be836d1d9e2aec4fd4b6d8c4a2db42f045358a461c443e5854b0492161c0ca81b3081a351416a8fc1037606e40de80071ed22ae44078c6d18722e5c65d8403197213244e8833d1c4214d27e0c1ed1f7f3eec1334f698efa1dc43e585231dde1c447dc869308d2301c61a8c4d173220ac201893d0992274419e89fb07562b4c66141078cfe041a728c2f306620cdc01582c51219041e38887cb10a216cc7bf8d6100c60274098816d02d2003c05080110b1600a423e85e116da152c12485ed0bfa080411084bb1f7a12841e182d5020e3d2457e8b0115fe32ec63c8c9f15d632e45908b45187a32845b3843503e6203c7c5831d0d52) (ReplayFast.packedGroup 6 0x327e441887716c1324665c8e1c991f1f7c2fe8914990700b40074c799b96003a636c7311542208a633c931181631d2632c61916fd169e07881970302169c11f46e5801e20cc372886b00c1317628d8ba3840a2e8a62dcb471c9a2e4c5b08779139e24f44fc4ba3899627445d14c598dfe315e4b589b2855b2e4c2588d3d055a396a093c72d0bcd045e08b8127001d315601b8f3a8dc7190c32386e319f21792396c72d0e421a6a371c0570b6a1b8c629c5890bc91b8e2fe85ff106617a42f288730b0e1b8c34d4c518b0e1cb42f34c4f9192003c4488dca989b05b475f805f0cb1311e3958bfe988b0bcc4868336988306146804c3588f6373226dc83109b530ce0878ce2932f19dc4cb4bbd87aa313257ccbbd15f12bd65de8af495cf2ef45734b11977a2c425aacbbd16a92dde5de8b7696332ef458c4b93986a2e4a613cc351865308661a8c2097fb30d45fe4bef986a2fba5efcc3517bd2f5661a8bd495ef30d457b4b17986a2c5a5f6cc6d17d92f766368bdc96a331b45a84ae598da2b925b9cc6d16e52d766368b5c984b32447414ba999222ea2201cc910805308e6488d34983332446474c179922320a5edcc9117b52f466488bd0969f32445a74b5b99222d6a604ccad18112e9e6568ba6800f32b40034c03995a32aa5f4ccad17d12f3e6568bce969b32b45a64b29995a2ca2584ccad16112f2e6548c0296af32a45ab441d97961072026cbcb00992cf65e58b3c8eab31043aa46dd98821b725d6cc4117592b566208ad4956331045584b3b98822cea60acc791829303e63c8c0e819731e40654acf98f22b3a432cc9f10c9302e64f8c0a976b327c5da4bab993e2eaa5cecc9f17392b7664f8adc9593327c5644175993e05d2452ccbb1149210e65d8842980332ec60046b199761ac25d2ccbb17492bae65d8aea95b732ec56d4025997600925ddccc717752ebe6638bae9743331c5d04b95998e2e5256cccc715b12b166638ac4914b31944524c1598ce2292432cc5d10c9210e6298842982731644214c1198a2210a607cc571085303662d884298173154421482b989e20aa604cc471055300e622882a8eab309c3aa4c01984a1d525ddcc230ea91b7660b86dc9773305436e4bb798321b725dacc130db92ebe60886dc8d63302c3584bad981e1ac25d5cc0d0d611a4e60486929753300c3494ba798021a4a257cbb9095d2e965db84ae97472eec2574ba1976a12ba222cbaf08892e7e5d68444973b2eac2224b95974e1112576cba9088910765d2841c95d72e7c20e4ae99746107256fcb9d08392b765d0841c88072e5420140cb95da032a56dcaeb01952b6657480ca809b2b7c0264ad595ba0132567cadb00992b2656c804c958b2b540264025958a0092558cacf004905d65648024800f2ac4003417382ea00340b94d7b8a4635ea059c8ff01650e8e1d18f38848711ec1214e39905a394245eca7f1179088e0b58222848f1a641234d838c7e360a6e6c07f1d5135263e38d4889b71a6426d4da787023c826a9ca7f1aa5361617b8d849b3f24047614cf1879a33c26c5ca7f1b15338e1eb8ce29afb35f40af4cff8de633fa6cac3cd1f01334e1e68cd29b2719dc7bd4d4f87be3dca24ac6e30929344e5428da899db1a0c6d349979252265a66ac70d1df932e674b8ef8989b102476b4c3f827e3a82603c7c719a90f2620483c88f6f1c443db499195262642602c4791a252fce54283d292730f3c49c4b998e36367a5cbca831b292bc66c38af0942f2a0450b4b7b87a233b25b3c2291a9d2d2600f8ecc88b31bbc22c4b358caa195c3fb85c285370a1c13f866d05350e762db839c963f3b3c5184b0385460dda3d6cb0f1acd129e25f8acc873b1c842f0429b882a351c14385ef0496244414d83dd07de24dc1ce84a68a6318a458f85e4822b045477b439d90a229b43d6827501ee137c3c2839d0a621fec74a8659139604c44ff8b031e910e763c284df01ee11f43888a6d07391eb633f85b285370a6c20a8911050e129e253861f0c4a19fc2d986550bca059c587479b8f5a1e6c34d44a78cfe16cc58084a70caa18a42a54b258b821952580c5b3094e1954316816702d62af62c5800e8a5b059c007429b8bde2af414d84151222351c143824b1bae2a3433f847d0e22214453685b304ea137c3c2852d073b0e74098818115fa2c0465d8c79166a2dec65c8b21194208fc46689ff03e23e2c0cd81c31d9d0e7653686591ce61fcc3fb880f0d3630e434e8cbb073a2dec4b688cc8a5b14b40b78dff1ce60cec4078f0b06f52c7e311809d0ca92af6125841512220a1c33f8f7f0b6602840b38ab98c02195214dc5ef050e0a6a4f9c94113f514d64a089b0853703dc13a428785360a5429a83f30cf20a1a4c5c39b063d13b616b8322850f0a6c143829489b71f9c4c586b6850f10546a3829b0a6a0fcc1ee83ef126a17bc12584db0cda019c039808100c629b4428813f0b6639e425385e90ca21cb439087b90d361fc42918eef163e203c61c8c43187e32ec5e58c4116f62d246518f4d050e001c55c8abd18da30d45cb8c4d09da3e2c415428784060a1a26dc53507e619b426d853507e60f7409f8181160231e461e824b1a8e29b420a829b126a27cc33f85b3094e19443dc880f163f1e1414349f389b614d41f983dd027e060457e8cbb16f62cd46a3829b07de))))) (q (q (q (ReplayFast.packedGroup 6 0x25c0fd82850c021e1432a8a0110da24ec4e24f5994d21f2c407876d0f0a1df43b882851eb2003c7ebc6010caa195c31685bd0b321a5c3ff4fd180a6015432c865510e61d7c37487fe9eb3018c00880991cb611dc7ac84b09f0313545348f15178e37bc5e18de5177e37640d18bc11ba23c1c73b873d086a1c3c37a8701050a1e147c089ff140203f46988ece886b39dc53485150f96203c3c2877d0ee20a1421a8f131a6a1a4c51a8b31095a084a7e1caa71bad3bf623b85568acf054c6a38ad1082a159c42886650a2a135452e81310f9632e40b180111ca62f045df8bc71e0e37440d18def1cee1cf477e82851f0339dc52e87cb0f0a0814103880f13fe280437a87011d9e12c4349894b1cb6393c6da4efd84ce1c3c78981b9101e396c3be877109611cf619f80bb06f5054e39e8fad02a505566c487fb19d1054e39e8f291516055413c8f2b1dfa3ef45408f8115a2105445c893309aa21440a98193011e372c139800f0f0a3f0c3008fc082a705640b081530b16372c6d7862d0bca3f4430741558e7a05547d6ce83011e3e3e20a86291f1d05565688efd1e5629ec39e81550326018c04780a7014a372c0078711053a02dc620c4791a8e105426a8eb310a22f045e18f071bca293c0f98aad00360f26152837e82ab1cf420a8efd1a8e135445c8c410f9204c47958a7b1f0206141e48eb3177e386c7eb86f30dee1c443818d67050a05543c28edd8a223b747d64fd789aa3acc5e38def1786293c5df8e1b034611e40c288510f9204c453d8f8b101e1e143be8771050a3f2c0aa83fb1ace162c31685e519ea3f462db8fcf8d2e1ce27e5c5111e2612c45b08edd868223e41d843c9830a1cf420a8d071e560f243798e791b5e21c4487ce371db90f260c2873d082a3bf46a384d5117204c47958a7b07920a143c2880f188638c4729815505e6359c0fe83368793243c4288e5d05e60cdc71b849b148a0f2272ec47b09aa29ec2888e5317822efc5e18bc71ba2068c70d8a4f1bde3c4c13282671fa21d1c0dd877d174e3184646897d136626c441b889698831cf47c08c408e7b3f2c5518415121e1cf43328b248e7b3cac3868efd1f963ef420a890f15a2351c26a8a6f1f0209e47e7819300c609cc3c286651f82397430d86010bfa01542de800f11921a6c39e802911261b1c49d8d5c9f9f19940b04fcb882a243c7e78665082a243c5928fcb1f9f2a2c6eb4b258c4604747418cb916493f2e20a890f15a2351c7c08efd1e563f2c53784d510a21c3409881630a22394c5e08dd1177e386c5e38def1fa21dc43be87851786293c79f8de503463c1c65c80111f9e0a1423d8f13174e388c2588c8d160e3cec7eb888716c20d041d5837705aa0a841994fd7936626d44be89411fab06ec7e9c1a903dd3cee4498f3b13653f464ff8a01101e24fc49e87bf0f8a12c45b0889d11420ec27e7c15700c6320c464862d112611e43218fcd864639ec4d94fcb9dfa1054487885115a2351c7c08f2b03263f2c05b86010c5a195c32a85730f7216744388fcd1bae28fc75f4fcd80c61c3426a8a6f1ca62f045e18bc71e0e37945f18a4f1bde175c40788930f0a347c23d81f3155a006c00f837e9f97018c38684d514de232404b889308f23acc14e8bc31bca3cfc527824503e207cc19289b3136a06ec15282a312fa24fc0d48fc99622325a7c0cf8115a13f1e14e80a49f8b141c2868db5192e25f27dcc511093d3e063b68efd1e563e047d88fbd1a8e1054312861f0c563e94428890f04f23f043328fc302b2372c6d785e50d663ee27e1c2790e2229bc0c98063011e029c6e582731d66003c5e08bc3178e02dc6e88de5149e37bc50089ff03e207cc7c5880f127e1b5c0cb87bb0d2612c45608b61037e275455d4fc182c23c5a7dec47b04f13ec626a84d30f613e063b68efd1e563e046a384150c4a187c7d28a6f09aa243c7d887c902ee203c6218e311d66394c05382f30bd6179419b86b303fa3ee62db873882ef1c4405281769f6316cc32a81850bc93eb626a8eb3177e068c5e08dd10a2209941038205175232bc7d5c9e113fd3e06315876d1dfa3cac6a384150c3e243c7d2870d1f02347433288511f56058c6aa82f30cae026451f890c9f5713545378e5317822f1c7838dd11bde2804407893d128224fc3dc87bf0f8a195c34984b119722d545b0801105760d041bb4f818cca3e027d2c415121e351c54584db0b8d3e0623c889309aa29bc3868eb317822efc5e18bc71ba2386c5278def13fe26cc40789cb12ce1ee43df87c514a6195c28181311972058c0088c6b89aa11e47c589b3136a3b6c49f890318d612c2481c85b12063dee44e89fe9e77020c0f88323087e0b6c4be4f39811a056c0c94f2189a6394a785c2a506493bf65468f289df3208c77bc7e70fc21a6a292cbef16e910a629284289deb2b045f885f88b4b30942d28c229de7161c687869b0fce208a76bc2f306653b3603f85e89907013c6414ec391da239c69e4ea98efe1dcc3494ea1801200340954e83823a04440074e51970631f26e6c921123620ca69acb93192a25ea680c37906ee03ac2638d2899c7203c6218e33198f09941338cbb840608140dd8d2898cf0a9c6334cb982ba055c0074cad9a5a2b0469e89d90d2532ae68788228d571aac2c246e38ca2196430080a10dc532a64c087f51a49) (q (ReplayFast.packedGroup 6 0xa1c0a9843515361cc46eb8f771ee62b444708d5b0fb2053c54f8fdd014910d64008c190686372c047800f016e029414e80a708ee018c5c28f731522054c534851515a2105462d84d510a238445e08bbf17862f1c6e881a31bb2379479f8def1fe210d471f81bd0df207c271fc14b0f9638fc13181bb1fee1c145c984b116be396c1768f629fef35243be86391a6a28e271fc7cb049a07c474084011c7d10d614e8a690a2a1f2c72b8e7704ce10d40dd8e3e9fe31dc478d4e3f8e0a3a0469a8dd593a228d260ccb85068620047b98a9102a629a428a87cb03263fe409883fb02b6058c379891f0e6e1c7c4df80110b161cfc14e879b0bca2b44316859d0b8a13542f688510aaa21c45e08bbf178e0cdc78381a317ea37bc73b8f1304ce18f46a481b911ea1df45c984b11a7a396c15380c701760dd2400c15314d20d0c5c28c19014a1cdc63b81930bd636bc02c82851972003c40080d901aa161c6a38ad1082a18943c284d71e4216dc5e0869b1ba238fc3b54c19853a054c53485150f960d0c5c28d4715a2105426a8f15177e2f0c0d18e1b1bb2379460c8063011e029c6e5800f08ee02dc62d814f120239ac73b8f131d1a3a2c4e78dd51d0207ca62dc415197216cc4888d60983329a426a8f15177e37640d18bc11e0e214428a87cb032604c47f88e771e26099c4808e6b095a1cf40dd8a39139e084c4bd8c1916552e1614383431f5a2e1247dc8fb19cd2e165c2834318b63dcc54b815314c61454149847b153e208426b855315a210545e08bbf17863c1c6e881a31bca3fb47ef8ff900c6023c0538dcb1fee091400787d9172612c405b8ffb0296396c07e83c89ff7099c13281bb0372081455d8acd168e396c11482af15b93fe60c98ff39b5e0fea62dc3431f5a316a5f4c63d0d1617e45f48bf898b72e141498343170a2a7c6a38c5b00c611ec0a98a630a2a135c2a98bc31bca09145e08dd11fda3f7c7f94ff79b96023c0078cb91feb24442d98ab898b711ec1a18b85153e054c531851509ae154c5e08dd118b61c2c37f8fed1fe72e9c5fc868a98b7054c1a18b85153e064c23d8a630a2a135c2a98bc31bca2efc6ec8e1b03462f046e88f0702622b4420a8fed1fbe21447f08ff10fb224041338eef14723a2c1e286db03763a9c7868c5b0562076c56e4ff1997216cc7d44b85970a0a1a7f7c9d1146d2e165c28f7302a62a9c6a34f7585aa3aaa6a7cead11420dea5c2c287170a353a58cc901029e148c3e58f21177e068c70d8dd91cee099c1d883b31d1639ac51c87530db601241a0843f13be072c58c8cb4970b054c480814f0a4629843e583431a8e2b4420a8d07154e13544288dd70aaa21a44358bc1177e2f0c5c28f071ba2068c70d8dd908f23a3473b826707623a2c7358a39119a1d4c36d8abb03ba0dbc5668add0efa26226a7c59f02a52ff62c58cb88b3f351c20a8567954e3dd21a1c56717fa0d0c54d8d4e86870a1c2b381530686048409184d30526167c59283429fc70d145d0434395a2159c149815306862a7c269859f9a8e1f64531851508f61c4c2a98bc1177e2f0c6e881a31bca167c7ef8fed0d263f8c0a3c1471fd3080c132434395a22ff40b1819300c6159c149871308f62a7c0a98a630a2a134c2a98bc31bca01e423d8a630a2a134c2a98bc31bca07cc0cd81f103763e041228bc11ba22efc6a38fed159a2e4c7638229168e27441a18ba097fb0a1c568856717fa0a4a7f2c1cb12f62c6464b4bfd8ace2ff454f815315363ddc480814f0fb23f7626985231a8e105452e824110a22f045df8d1b1e0e37440d18dd91fc23fb41338a3903721b6c0dd897b1a6a32340cd878b000e03f411f4bfd850e159c149871317fa2b42343c47b14c6135c2a98bc3149e26d44d9893f127a25a46ee88f70d0d17362e6824497fb351c0a9856705263f747f48fe48d0f34f45fe86869fcb298c291847b0aae2f0c6f2807909a6293c5e08dd11e0e38c47ef8fe11fda3f9476381bd12d631642e6c5cd176d3fb63bc8f1a9fd33fa45684feb8fa21f5c531852309ae154c5df8bc3149e26d44d9896d14423a9c55d820506962e82592c41512222c927f4cd471fba054c531856705261f443eb8fe49fcf26d475389b29fcb3c845e18de51782374478384d31fbe3f843498fe388f601e4560806d1d8d01e60cb807903e53f8619f80eb06f53f7e49f878b14013f7654f85678ace0a1a7edc58517aa321a7ecc2031b19167e0de859f12d62ed22b3cd470ace0484091815301c63f5c3328919164907fe0ca81fe964b2c9420a4fd78f0a134c53487cb1e422f045e38d1b1e0e37bc11f823d101e081c38786f50e023f467118b071f872d241bf497392e628e271dca371c7627345b04f8188ea3d660cc81f29c7728e451b83c512da27440cd8e3b1c99159e3328567050d38ee23a81f28acf054c53485670326351c56884151172341c26a89111eb2375c7e88aa71c222f045e38dd11bde3f6453487cb101e1f2c28a8f8109aa1db43be87711c76002c7eb4e3b853a29a428a819300c6232400784b508ee004401682d510e215543168659178617f46f28f3f0ffe07cc18e86c9082e38ea7c0ca69050a1e146f985329eb31054488885115a2351c26a8d0702a629a42b3819300c63c545e08bc3178e37446f28def1f863e040a481451fa23d647ecc6f30e1e) (ReplayFast.packedGroup 6 0x4dc19d82a5054e18e45608dff1056140c4e68a369b3f24046cf4d059a0a0baa6cfc4d51d662f1471a8bc31e7e2efc70d84790a26050c6cf83b307623a3416c833f20363dac0318cdb00e60c4c2f58edb0ae624f46074f6b83020c9407988891db5206e7bb8053082a24cc2d985311e56178440d8ad89e57161c30d86511cbb1f947b54ad98bc218b451dc5fd1a1d167e1cc831c820f014c04c81070505014e04c866d00a5057e073834706f5014e2cf8053122e057c7948a8d0132105414fc36d0b6640ec14f88c582de2312404c16f1e2d014e04c859f02be3ca479590390cda10544288a8d15022b4426a8a550b6614c41b685e50bc240ec03186f308f615645e08bbf17862f1c7838dd11bca3cfc5278def03e607c402988090dc61ee43fd813f1cb920267c5880880a7013c0298659147621ca404cfb500c602ac4048011101e1db43c2877d0ee218b42f68f6d01ce04d419f873d15b13db60e08b0703520a8c18e8f6d06ed070671181c11bf520263dc86d710123c944ff8a0102e21d2c49f87dd8fba30c65d48c3086db10542d9858706d940ee2f285e1161e1cb430087f10ca140e62cf89331e5140de22783029f6b002c00680aa993b05b47da459f82be327404c859f0cda152a81ac0df01b23aaa2a5c919082a16cc5c886510caa05b40b4800f0b162dfc3ab854aa067050409e81371cb62cb4726821512da273c51850319d5a26ba64ecc9d15a140be28c89d1174912460568490a05b38d40c0502b86760eba814c5231471409e5b08ecf1c9a25b451a5025864a0c8c1538e14a0473954666502196c234f4258820b1a59407e7328b07034d406e15282a31a5136de1528d2c993b02640af859f1a8e10541258a5b10a2144c26a85551782346c7838dd11fe24074336836f8496351c26a85130aaa2f1471a8bc31e7e2efc70d81a317823c1c20a8851122216cc623901b172219443dc8ecb1dde30fc133873d15e603cc6db8c9d06dd36de68b81b9015a31da68bce5b1a5a2cb45af821308020cf417583aa86df1cf468b82d91b6e393c19e836f04260c74595846b0805345e39e8ac11cb620ac59682a71a2e084a579c73d03023af41bf803d0426005c5794e7b876639ec51c501d81ee1e141bd837f047e28041a08419107e1abc504501b826204fc76586588b3f0264336841502be02642cf89110b660a6c08380631efe17943148625160140661d9901797162d1280ac77d101d38fe71f831c8fef1fdc69b50138c020282808c4930ae1403e2878556a01b15642aa846b08be402e2848b46a01311744e150078aaa1564287850908d636d2802c6010969400e58981ca9ea73ae45c98f531b6d3d662388f58a0030d640b28dfe834b06942fc4375867e0dd2577c5370a7a102a085caef02153ffe68282ec9ffb0b0419c4ffb88c614342ab4ff792ce26ca7b1c9411ec53fd60ca82489f7b137c7ef8c0a9ec711cc4da4f5b96960af279cc597001d3b2e3f987f70d3538fe1cc83789c5f250470bc9d1139a38ba605cd2d1b9e34f44a084171815353e3be87710d2535265e984b086e7377c718832506e61562682c00716b1316e7c589b51a7a2f5435543438586242a17fc7570ffd057e33f809882b3180432b41539ad22f1204cc343154602647d6809905fe0d0c13f827304f2054c0ac815f1ee6064c5488063011e029c6e5800f08ee135c3c28a6915a210544288ff51d261f1c5e08bc3178e374479f8def140227fc40787050df23b3c1538c19906e0c920acc343013209fc0a9851305fe29a413982791a8e2b4420a84df0f0a214478a8bc1177e2f1c68d8f071ba2386c6ec8def188a3f847f681590326023c0538dcb001e3fd43e389011a9228e438286cf1a6a12c4746814d1cb5159e2d9865482b309cc6a3878502b205840c28f5b1b5d0bfe1a1827f02a60bfc2b34b35946e353c51c44359be6156217fc1530a260d0c7de8a610aae0d0c1398bc71bde0d0c13c871102a6351c2cf87851a9102661a18099154507666ec83c4813310d41258ad102a629a41a182ff02be09e438780990242044426981d908ee30620ecc0991d060484269811101c6054c534834305fe057c13c870f1a8e0bc446487851c6e0ccc59a8359054230e41e08f0706760df204cc15314d20d0c17f815f04f21c3c0c9827309a6026423b81d9183315645e38def166a1e146a34b35901e19943dc89190cb2195c2ff84b510e2105204cc34305fe057c13984d30326018c0a982791e72351c60c88c9013230e462180b71ba238c40518c5b08ba199459a4c4581fa3da259ac34302be24643008f4b166a09b46224c5b8f0a29a438785531a0a07cc0f880790a1e06640cd8b471a5a07044ff89cf17250bfe568843505fe10d41a1827902a629a42898c5b08ee19942ab8f7717822efc5e18bc71522374470d8de51bde13541398e1181061c3c0f981f10f0a0b2c03c81990336203c3e18b93096227fc51189d1168e06fc74682d71cb6030c1d64c5b82a629a41a182790e1e351c26a8f15178e37bc60c81210f0a203c3e38b249833351c0a98a69068609e438782730f0a203c3dc87c71c2e3ddc464860112663d2a1b3c4bb06cd10d621a834304fd0b2e3b982ca970b066c3bf823e8acf351c20a8aa71d9510d60a98d47082a19942b3434386863eb421a4801983a1c5a21ac343170a))) (q (ReplayFast.packedGroup 6 0x11e407190471e921794098863910e23774833c5030795410e26a86352085410626a890120864102832cb2520c70a1c141502d81c63a8426a8f1504ee0a245e2813f00fe40b2825c2a308e60c92821ca570fb21f343e9827d08f615645df8bc51c3638d482183d90c6e3d22821ca570286144c1fa83b10766060419f803f00e2410c560870b0d25410626f8a570286144c1fa8f1517822efc5e28dd11c36376471a83b3146e28e46738181139e25b44b5803f2081068652b83c5146e28e4673878b13a225b4415823f034236d2121c4df14ae3c545e28e35178637945df8e1b1782346c289824304fa04fc0c08e8b07620ecc03a85d5007e174c19f8feb1cb611bc2318e4c8487144c03f8713048611ec03c81f10302066c0838fad827604d472d44f9880a13e2592d04b1f5a19945924e1188ee38427d6d04b1f5939c649a805285f725644ad895720c21a6c20588331b1e0bec738472f8e5e1a6a830c98113061a6c82fc95f0815412e33f904aa0bb02547c7505b94d23c52663c2670372331a82ccd890a6314c420a505780a60fd456850558de6203a3fcc7f914a113b623384eca0a72c447e15051819a05c2827c2db0639412e336904aa09b293c4d9504b80a6105449a85318b6614c2824c93700a5411e01380aa8e43024c39085b90bd12c1626a8b051d6534ae70281331a55315e37d8c56a08b24fc38389b4910f221c5a3504389aa144c23d8555177e2f0c5e28e1b149e38d41d983b103020cfc0388d2d1cb62d7c258893f136225a44b682eaa0830bac5ac8fdf174d1a1e02983f11126144c38986869f4f35b47d3503f878a23f469e503d8336065c72d8106a0772224584c2a710850dd60448ae31612001c5a48374a06b0d041bd4f9191ee3e42794c835106538e649f86b09b3f23f475a4c35854e0dfa4f9cecb1e95221e19f8d2c80a7014c568481b8e6602b42f446039cca0b746fd4173888e126a083c6d709621de43a6823c8133001c1a48cde812316242f0405380a602445458f288123180c0b980991036041c0298a5515362a5c26a841512660244031807f110e0bcc71c833317820a8478389f306fd221e03a806900fe018c42884d514aa3c545e08bc31e0e293c44389f381ee0a22443cebd06fe0dec150833f06820ce46968e5b1a7a1174443893d056226bc4b68e4c812324cc45c84151036014c54b8a9b02e60264083866909aa295404882f31c72367c5e08bc3178a14547838dd11bca38d461a80f701ce03cc144847b0e26091412181f1037606e45668e5b0d522c3425881a9139e27ca61ac18106f604c419d8eaa8123135452a85131e2a2f045df8bc31ba2068c6f2809101ee039c0798277027e0a2423d8713186a395c0f881dd037606e461f8acd1cb61f4435484b0837f2b040df8db48123135478a8bc51c6a2f0c5278bc11e0e21447cc818106fe0dec3008131027e04ec09a82a1068239f432c85c110e2003c19983310022024422e8d2d0e2634f46b6c8871ad9401616483389f333c545e28e35030204c409f8e7d0cad3e461a089cd11493b6623784631342385c519439986660ce4224830482e7351c0838099073205ca408c62d0ca2165472e43999036041c04c80531536105445c89330cd22144449808108f213547598bc31e7e0c8c16a8325054a2f1471a8a4f17c62efc6ec8e1b178229741cc8d9f10223b640c080e301ee3dcc7e68f6b0ae618b4300864309693dce38982889ed7224c7c885d69db30b540988133008a12d47558ebf1a5a0d7c5af854508660bb2408c7a7102203dc76c83a29b3f39f40b783a287330c9415382a306460b6c16b8e1707310e8e802865687330c9415382a514ba144c1cc81811db6039c47b902487330c941528323026a0e641d383a3204a17b44524bf185d62b0c5f84c07939a27fa40dc053132a180e083809902e7375c20a86691221041e40d8099020e014c6a384151a0e13547b58dd71e523dcc470886710d221ac52e85131e2a050c5df81a31c360ec419d90351b3e40ec7cc80e301ee02843d385df156e09dc603861b02e6099410080e08bbf343c2ef86030c5940d63988e251c3e311c7bbc42509dd3dae0838d4709aa341c45c8415103602640298a5515362a2c4998f6b207a40fc1798e3920863ddc031890f104236ba7bbcbc31bca2efc0d18bc11ba203dc3d380f301ce038c52a84d51042301c82090350b1609dc28a826704ca07747b6890f1eee02b2821c45d1c3202b419b50358c5a17ac81a80a0a083050413b503f81ee03cc0738a5509aa144c78a814312022efc0d18e1b17ea37641d883411cf7050c48085130766301c73d8e6b0b3a273c31e8ef50092381c13b503da0760bcc71c8bc1178a3c1c71a837b06fe0cec1508eab066604c403181809c7315542ac850308ba38e281dc5131e2a050c4808bc1177e2f147838e1b1c6a0dfc1d9818105420b5481cc06306653dae42884d51d662f045df8f0717ea367c7b5806319b6019c03985e91ace17ac2ce8871016e15cc696817f06f63ecc19d8d3d1d5623d4451813102ca1f6431e4f6b9b3e13547598bc51c6a2f0c6f28bbf1bb2068c5e08dd11e0e11e452a88511ed603dc07380f3180e09dc0a0851504ce09940ee8f6d05123dde12281bb037207cc5668ac10d3e1a4a7b6c9cf0e8e27fa7b5c18106f60dfc0988637027a) (q (ReplayFast.packedGroup 6 0x376451c89671782374400c83f12092105434286f31c3e24ec4068a008d0b214453487c709aa3c545df8dd91cd6273c480851314722f1c6f78e1b0346203c3c2877d0b923a3469a86db04ce09ca2e4c14f04e50066029836b07e6144c53483f107d602fc48087c700321c346a3889308f213542a88bc3149e3e2c8228ddc8033014c1b583f107d60fcc05f8d4708f2144c53489010f8e13542a88bc1177e2f0c5e38dd91e7e293c6f78e6b1472273c4e68ea70b9228e44b589b50e0612c41e28bd3054e210c19280190afd172623c8a691112267c80a8ddc86df13045a3436b8cda02fe824828100a60dac6a3836f07e60fac1f88415126a02fc34284d514b63c545e08f071ba23fc455786f50e1e1c0414284b11fc22fb42fa85c8955f296c26a8f15178e37bc5e18de5177e068c5e08f0710a22abc142808308ee07c40f982730f9606e40dd81bd1e7223346a781dd00362b040a28e76955f296c3c28e11101e1f2c13c46858b662e443168bfd0ca902fe0298d4706de0fcc1f584d50a260fc452d84790aa22f045e18f071ba2293c7f8868511261c3462b90451fce12c47c8903517da02fc2fa4685882a351c1b785b320f6014c49a8d4706de10542d98e9d07e60fac26a8a5b0a260fc423c8551178e37bc5e18a4f177e37644288f8b101e1a143be8bf9078a23dc6044a0b94b61e147ef880f042e27fc37b8ece86df282c52d8ad1082a092c26a88511e2a2f0468d8f071ba240747f8867f06dd282e33f841510a2014c49a8ad114b60dac2d9829b0a260fd426a86e31e2a1ee45e08bbf178a2f1c7838dd10346386c71a8def1fe2282c40787850efa2abc09f8f4d04ce1cf457980f31a2e071c024869307562cc42548212955f014c49a841505022abc7bf8b0094173ba473c429b80a624d420a828107de0a6c143807d16010dae6a3836b20923c3c6e4805307e60fac7d883f10eda105449a861f10a2282c79cca691e2a2f045e18bc71ba23cfc6f789ff1402203c49d86a30de61bd42e885d31c3a3b3c22e87b1854e0c921b5cf0f1b92014c1f983eb1f62144c53483f108f215445e18bc71bca3cfc5278def0e1a224c79c87b1086a1f2c83f832506460a8c16c836b04f13ce602983f107e611e41f58fb114d215445e18a4f1b92224c38689b312da315c5e08dd10eda2b3263cc08f18f137260298415126a187c3128dc89e1f014c20a89350c3e189433f8dc98b6619446e485e09da326c47688a32982b2fbc69e45939e721a6c2ca85931e1e003a2dcc5b9011e17a2584c88b1611172626a85130f0a14cc7088bc1177e2f145e381a31c3637bc13c87cb1802203c37a87010ba217242e986931fae0004002814905b2393c56a8c1508d63d4a7ebcfd701d6420e07e8ac09803273c1038c009c23144c2998bc71bde2f0c6f28bbf1c362f046e88e10886b1db47d88434a1031c445878e789ce71f2c0b78e72957305a455c507f810609e217bc2f7131e21ca79cc5bd0b7e3ce4419507d8b6232e404786590dbe17a283dc711014a39e283cc5b3106540ee4e889cf13113fbe49e903a8a3314647f74b1f933e2c7a83bc32506460b6480d4c1596d2409447b8341139a3052839c72d0f593fde3798ff6a0cb081428b82649efb171c409898114a139c626f90351c0a389a592c96912da0bb22ddcedf1bf63df40f5428180a616ec1409065031d0a06029818f0b7619a402980e320922c9414085bb1ce2092c3158d4715a2135452e841510a2188c83883d9010241cc4118e7d0fca1f7c28a869b0aaa1a745e08bc51e0e374471a837f20eb060415282a3054e04e40998d2d190e34f44a989cd13f541ce39a88170cae05bc0b68299022941c67cc83f51e2a018c403807f1782125c7838e2506fe21bc1508334a0df171c40e906d93023892834c5fd1b0116ee0298281031e2c943989049082a18a435685e10b7621b40138e25001e0cbc7da81fa8503351c0298281031d14c60418f0c85030a0429890658cd22c9482480531b121fac20a86230cae1944066805910da29441dc817104d5417653784d51ca641662ac82fd88f609f2140c053031e412459285311ce218ac8328ad109aa18a420a905901c6014c82e83d91d662f045e28f071c6a0dec19d906b10461ccc7a4813102820a0413b82fd20d141ae3f787e1028241ac6b2506990461ccc14c90470a7e17944368a50a0bb2c9482490650a6218ac20a88510c522b4482c80e300a60fd40a1906920ba0452834d0430bd6208c05682990fdd410e53784d50e66343c23d873f0ab22f045e28f071ba238d481a8e8f1fc20dfc0c0801700ca40b66968cb31a7a27847d3c93d13f53e3e3f387e11a1e2cfa298c5311a8d302e3dc86f3104514c6029818f164a39c420a88510c462b4452b80e300a614c483284d50cd2302c1ec84790102224c7598b051dda2f045e18131054a346c79f8a4f0caa195c191904518ae170473e80451a560452605c4d514ae038c8168f151f3204545e08bc300fe01d40348d1b1e0e3744527827d0baa173c2e98e051fc240d47ef8c0b1f4e08dc23784630fd914c65928e710c52105456880e300a614c48329043022a09dc7c7814100c62c1404a504389aa295c0718ea120820f647598bc11e0e37441bd837f1fbe0cec153904320d21ccc13e85eb028241ae0318b04a0d313547598bc51c6a) (ReplayFast.packedGroup 6 0x2f8c52787fd0fd6136c41182890de61cec7e686970cfd1ff64498479064a0a8c15282a714de411442884d50a2a315c7678f7313f63dac4d98c5b0d5625b45e68e231cca3db47f146fb84121c3448c87e90102224c37a824300a6361c23c801909a603dc6a38eed189229bc7598b050ffa0a945e08bc3026604e42ce8e5b1bf6346c6e88be3179a38147ef858509621bec2eb47fd81ee134c040889308f229bc7598b0517822f0c09881391a363cfc5278b8f064a411462b82a51a551fa600c8281082a16cc7958ad884871c3448c80531b0e1bd423c8209003239f40b7827d0cb2195c03e85ff0bfa351c49b841514de135475988230b6621b45e08bc304ee1bcc44986b71ba2379479f8a4f03e23a8c62b8fed0646012421f8eba84131bd400c80530f4a1e9c2e384d714de082412181410fd20f641f28e5301ee2f143348e350302018c31287ba8fd3082412181410032171c36486f50f4e1e9453784d70eda014c7598bc1178a38d43868d8701ee3d2458280731ba2346c7028665847e173e2828a008487082400c85c70d921bd43d387a514de135c3b680531b92090c1ec83e5027e394c07b8bc117862f1468d8f071ba2293c71a8e05047a08fc81a8181040a080c03f807500d217542e785d30a0a3ef469689ad13fa32cc4b489e08487372410480190b8e1b2437a87a70f4a29bc26b805308f23acc5e08bc31a363cfc527870d1b0e03dc4498081064a411458282a5027234aa104c6f500321e9c3d28053048608241ec83e501ee41047d2420980a61bd400c87a514de1e9c26b85c7209209f423d8559178a38d45df8dd91782346c12187e90eda1c346c380f7047a080411f86c9188a3d240cc8131026e04f431c86371b1a082481989170a7e1994377826e848700647d287fd1b9200643d3805307ca0f6437a87a514de135c3b68f151782374410b824311c2240e00c85c7082a187c7a8424389ae03dc5378f1517823c1c81a8bbf1bb2346c289824303411ff600c85c70fd21c3448c816f0ff3187c32b470da0ae1bd2296c16b0a591c0667c85e08deb006483146e78ef21f44600466d80fa295c07b84df0a4604fc2d38f4915fa2bec68d8f071ba2386c11f821703363b6c47e8e708ccb14fc3fc450b86460c9416d82a71a791416357841b1b59006600c8d4682bf065c72d40218a160b5c1d9401982be00640298ad1126e105445c89350cda0fcc1ef83f1004219944bf84d514ea21443738e5317822f0c5e38f071ba237946f785050f0a1df43b882850e1e020c23b81f303e206ec0dc81bd119a1a4c00d8b11158206a419f8b028a0b28044ff893b1396387c7ae90548043057c33280530cda0fcc1f8847902be224c3868a7507be24d445c8415126e006428286e71f722f0c6f28f3f17c6293c4da8941050a020c0f982451ed63cec7e480208dcf3f040b087fb0bfa19fc32c450580a619b41f983f108f2057c449870d15a2135453a83df126a22e420a893700321e146ae8eb3127e2f0c2828f3f149e3f0483f87fb1f9a17f433fc86d0d6d19b633f815e8b931fc42fe8a510772195a282c47914ea13547598bc3149e26cc5e38def0f0a203c36a8f8b177e386c5e08dd11e0e346c28887bf172612c463789030a0a31ac1d980fd05b639c2282c1450292095472d80fd047910e6391906c853f24fc21c415f80a6057c1ef866d053d125670f8e25127611742128559148a2f045258dd1139627ea14fc41500a6057c1ee8019122e0a7c1ef415f82be351a1b6c6e70dd634920afc15f00a61bd41f584d514ea0fc41b68019050224dc20a88b9126a214428284950e02282c23b855917822efc5e18bc71e0e068c6f28def0b9225fc139814f0a2209941338f130e7a06ec0dc88cd03ba1ff42c38aaf0de6210a557c80f03e6353c03b8ac08ffb25fc316854b0d6e247c7a787fc8a971d7c2a545c989aa29d423b8559178e37bc5e18a4f177e386c0d188510e2209cc2e48f8b101e1df43b88fca9417141414247018f9209ca282c4d514ea1e14282870112fe282c23b855917822f1c6e88def1402203c49d86f31c3d282e3e087370b0e210e70f8f771c4914163c284d514ea1ee43e4850504f11f0605287370bd5141623b855917822efc5e18d1b1ba2386c5278c4513fe272c692896712fe085c28247bb9f6e17aa380c4d51d662f1c6f78bbf1c361e1453a880f0dee1c443818279029e3b72282c7bb0f8211e453a880b0c6a18dc76d85050a162aec4d846f58cda0db2342c5870bd5152e3b28d24892b18943cd84951e9d0db600c854b1b120a0420a836d1b9216cc31685e50c0231e22a5c01902be3624140805315a210541b68dc907ea16cc31690130bc9057e02983f30cda057a14dce950dd2292a0afc05307e6372414d40199a8e014c00c83df0cfe014c00c83df0cda057c00c854a82bf014c00c83df0cfe014c00c83dd07b20f7c6c384d51d662f1c6f78bc3149e3cfc6f28bc11ba23c1c534866d123211e414084151b923fc442885b3157239cc8408a0b101e3e2c3be868500fa07c40f9815f063a0dfc024843f01ce03cc7ff415f854a0a8c0d48b071796057c0e046858b662ae45808d61161e05b455e85e4803300646a3436b814a31da0a6c14d05b20eca05fc1991b1a396c4ee8e4c803302fc48087c700a60dac1f98a690a260fac26a8f15177e)))) (q (q (ReplayFast.packedGroup 6 0x144c2998bc11ba2050c4808bbf1c36346c2d68bc51c6a2f0c6f2807d08ee3a340a6818101ca396c7f68b151b1a07340f545df891e25921cec019073a177c7d2439d873a00643d3805307ba246414c89028bbf00646e4839d00fe171c36487a70f4a1db4029860f0506177c26b8a5d0a260f942aa80f717822f1468d8dd11c6a08f411f8181018204ec33fce6d1b19183e1ce806900321e9c14c824a8bbf006482b82828b5b03c47b445859582301c415439d80323e9400c85c704fa0a543f28dc90f4e1e940298241178a38d40ff83d91b0e246404080f7030204c43fc41ff80a600643d387a500d2171c38d8a9b04fa0a541208bc51c6a2f0468d84d70eda04fc82b83e5092e03dc7128181047e1bbc03181fe8167166432b8009001605c2034cd47073a014c03483f100320a4c041858519aa224c1f9847907be0fac5378aa3153e0824288814f1d462efc5e18e1b1bca2f8c52780791f1602cc76d4585a09201a400c80530b0a36243f58189171e195c2ff85fd1a8e19fc20a458580d2006454f8d47003201a4149839d19aa014c1f8889307e611e41ef86871fd62a8a237c7d915450e760348019153e412423786fb00a601a41ef80191546053c1f9851105260fc41f584d31a8e10545378eb310a22f045df8f071ba2068c70d8fdf0b0a06446b2839d0e7e15cc7f785ad11f22d847b384b08b5b134c0108edb01fa23322c2c05300d20f7c1f583f309a60fc400c846f1a8e3acc5e08f071fc22efc6ec8bf51c36374420a885114de1bec551814f0a2224042c28fed0fb23e6c0a68eef01fa3bd22c2c46f0df6014c03483df029e0fcc28883f10032298c48087d9029a28e447d863d12d61a2c2d68bdb17f511be029806907e60f7c1f580190eda1e943d38fb114de2a8c7908bc1177e346c6e88e1b042e11ba284c0eb040608f2237cdc900a60f7c00c8aa3029e0fcc28883eb1f621e9c3b683f10526311476d89011f4901d62ce863c80d301a433480748413134c7909058826f298c78a40759a8e014c37a80690032412403a83d907ca04dc10482770512142423d8511028629bc82e84d517822efc5e18bc51e0e37440d18e1b1bca293c71a85851de61cfc3f08823082a1bcc428846f00ca01c42e980e71582345c64b826504be1f540dd869312fa24fc4d845d3a06a3af41bd833f205916160299049003201d41f286f500d20f6409b820904ee0a24284905d178a38d45e18a4f1bca2efc5fa8e1b03462f046e884d514de11ec2888143050218b41ce84150bda018c05088510302395c05b85df08de03cc41185e10e161ee42ce826504ce18f40dc88f91a2e40843a382168a1311ec288814314c624043ec8557177e068c70d8dd91c0e099474583b3076239ac47d81b903760cfc3a982eb042639045af41379a8e04dc029807507ca03dc03483d90286006437a9049041241745e28e350302018c6b287e1104610544289042873b00646b2828100a618b42f28415126a21b42a5413780ea351c02983d900d20f9407b801920821bd203acd470e1a014c37a8069003241246c3820900ea09dc144813700fa05045378b0501ce0e7477987e110461bcc620439d80a61c346c386f5003208248248075051201f4034827702822c140738a6f026e0a0431688b918821bcc41185eb0fc2090e7da860e826f01f40a0847914c614543ec849f177e2f0c5e281a31bb2379479f8e351c0e099447d82451e9206e40dd80f301ce0774560800703e62d6438582ed0d260c74106901a80eb351c824801900ea1c3448b80531b0e03dc37a84d308f208247598bc31bca04dc77987e110461bcc66d873303e22c1414c81b7026214fc74a876904dd04de824801900ea1c3448b80531b0e03dc37a806904120a04316906b1046343c3998765053214fc74a40759a8e014c37a870d1b0e134c23c801914c615645e28e35177e37640d18bc11ba203dc03481370ae63ecc03a827d028214543ec818104ca23ec033807304062b044158fdf11ea377209bc0530dea1c346c384d308f200648248a630ab22f0478380f700d20824140862d082a0dfc15380750e660e74411827d0ebe201203ac0f709ae3acc5e28e3517863cfc5df8dd908f201f47a48137027a18e431b80750e161bfc6ee850f0a12406c192887d163d01d626b8eb31786379423c8f5903e6066c0cb8ddd1a5a143c805406984121bd400c805304860f641f286fb2092351c53784d500ea04fc2888e5317822efc5e18bc51ba2068c6f28a4f1c6a01a420a8851051211ec389807f08df060407980e703e609140f881dd037206ec1328e5b185a2ab456687d10d521e3a034c6f50412090c8248d4714de014c1f284d500320f6437d80751ca62f1471a8bc3149e2efc0d18bc11e0e346c288813f050203dc0c0903500c601fc0348d890fd6208c39481fd0e3a17f43168651082a3154231c871066901d673e882304fa09dc37980f709a601fc23d8a6f0ab22f045e18bc51e0e37945f18a4f1c6a40d40f980791ada06040cd8135027634b46fd8d3d179a21ec2c285d710be26ca034c4d501ee38140c085d300fe01d403485d51fce11bc23187ed04ca08f411b825f0dae1e2c6d646fb80a624d43f4424384121bd400c805308f21c346c38919048641243f4889301021bec6a38415117229bc26a8eb317822efc5e18dd11e7e) (q (ReplayFast.packedGroup 6 0x1ba427e43ef80fa11ec19282a505460c8c0a181eb03e21c2c22981811c6a0a641f74453826604e46fd8b07053206a21f7cb2100fa11ec5828d7310a20fbc283850d073a2d1c0f581f1157e105638581a887df2d145908bc508f6127c2a78a7b09821ea41ce8267181607c21cec1bb03723a6a0e6c0190fd616cc7928cf307722e5a0a1c07d027e0fd45828181118638d45e28fb914c63c9a059c7bd0f862e4a040c5b5012a17a2034c6b30e71014e23382d712da2e7200cc053003201a454d808107e60fac1ef83f11546144405981430526064454f847709a6153c5e08bbf17863c1c0d18de51a8e105449a8fe112fe136c0e6814f0486020c14087b90fc2205c132906504ce1a6c4e082071e1a06e40dd81bd0d3a24ec0ef901b0d262b746da42819046349437989cb1e1a0cf41028ba084871cc46b287e11045050e00c806901022a8c02983df07d60fcc0a1846f1202053c54f8fdd0525050e059805301020fcc1ef801900d22a6c551851107e20fac54f86fb0526351c26b85010482020c23b8a5d082a22e449a818903222f045df8bc310a23c1c6e881a31bb2379479f8fe11fda07fc3dc87e50fbe1a6c4f6869d028617b4300863f1f220d9410e81cd12ce261c4378a351472074c2a489d100c212f4786800f08161bf41218011081a3b7c133424382920e9c156831c839b00640348a9b0166014c49a8081031207fc0a1863f0fca1f7c34d8817082a0a4c1f883f313823894439895f089212620a1c01900d22a6c0598053126a02040c481ff0fca1f7c34d8817082a0a0431686550d8221b44e040b380323e9400c87a700a602041f980691546171c36487a507be14441f883eb14ba02cc0a182411202053c3ec8bc1177e3bbc0d18e1b1bb209940a68e8d076628e4103820305b625ec69a8c8d1812001c2bc89491611050e00c85c70102014c3f281890ff2014c04083eb07e63ec400c82930eda1e9c1f884770f4a3a4c5e08d1b188a2f0c79f8bbf1c3637440598083154629741ef851311c2242c41a8edb029205142c28d2d105221fc28540b380321e94029808107e629741ef85130f4e0fac0348dc9154624040a787d91e423bbc5df819103462fd46cd82650b3a081c1018be8810302cc3348080827b11dc19240818102050c02983d901660064034813d15360a043988823082a22e43f0897f1aca3bcc712862d048607ea0a1c0b30cd202cc040813d003201a454d80530e621bd4568882307ea1f846b28ef3065e271c7c740b3803201a409e808115360a0402986fb1b121fac20a8d07104625fc6c08a510a96172432b80b304d50206040866900a6050c1ec839d00fa1bd423b81cd0a2a02043ec81411b0e00640348d4714ba13542aa8e5717822efc5e18bc5034637646f28e351c0e09947a481b901e6039c0ee8edf1cb607cc1518aeb183e0f763518714873b020433480530286361c00c8069153604f414480f70e6a02040e681410dea351c1208bc51c6a06040318d6518ee17ac34b8589082a21b44e085df1c4907360408669003201a454d813d04fa014c0a183d901020a04398839d104618b42f587e31172090a0a1c3dd039a006437a808100a60a645688415126a351c3ec85130286297426a8eef1ca62f045df8bc51e0e37440d18e1b17ea376471a8e07187e1cf47b68af301e639ea1eec081039a006403486f50512351c3ec85131202050c52e8533177e068c70d8dd91c0e0ecc51c86db087e01244308fe4839b1bd428980810286006413b81cd1c6a2f142998d46839b00640348a9b027a02040e68669073b1cc42c38d0d1045073600c806904fa09dc568845301ee0602040c13d003201a454d828100a61bec6a3808115a210546838935049613544288a5d039a0f6423b855917822efc5e18bc51e0e37440d18dd91bca3cfc5f18e35073a145414c83dd0f721f943ef869b0d3a0fbc7a4826704ca03cc0738edf1eda392a1f7c07f027204cc1f4832506fe0ddc44580f3158220ac4e6889f146d0fa615282a30b750f7603f88230de61c9c6c08cff03e21cfc2fe81b9037a18b432b86510ae61664098859d00223d242eb80e71116396c56084b110561aa4603439d9cfa05bc0ffc82320d2195a0e6ca5d10a2135403f851307ea3c545e08bbf178a37440d18e1b1c6a073409f818101ee03cc07380b30f72099c61f81b91eda345a059c8230e4e36042fe80b30c59073613b8e7d01ee208c8349070810304f400c80691536351c37d8053052a1cd4144827d09ae297441182410fca1f7c5e08bc50d363c1c6e88e350d3a2b4420a80f710a20dfc15081cd07b2020483a41cd827e0fd424b81811c4a018c4378334827b00647d280190f4e014c0e68d8701ee1e941ee84d707b20e742e386c90eda29740ff84771d262f045e28d1b1ba238d411e823f1e92030409e867e83ff014c0e683dd00321e9452e87a71b0e03dc26b839d0b8e1b243b6827d02821f6428a82411ef22f045e282071a36374471a823f030200542e741cd80323e941ce814300321e9c3d2876d00a607fc0e682990fb20fa41f7835d80fa137c07b852303020d74645833d1745073600c87a703fe0e7448081430b8e1b243d2876d00a60a0c26b8a5d0a2614cc5e08bbf178a346c70d8dd91c6a0ec40e683e501ee0cfc0c0823d047e01946c687cd0ea639aa0e6ca5d09ae) (ReplayFast.packedGroup 6 0x2d4c23c89d5095634f443e89b310c2159e191831f002e0af458f837a877b202c042c0190f020a1c0118a5508f215645e38def1782374410b8bbf0346346c568880f0ce2197c38887030dee127450089a5133602141de8753095a1a4c55d8af90a1a2e5413382dd05ae03040a843bd84c2098c098851107be07160c9828501c608f2042c94117863cfc5df81a31782355c23c83bd13ae1d3c3a98085168e2c5c0e5803d00920c8a042c50d087e07141328323063e005c0428ae3179e001c2c180b90c2d0ef65e18f3f177e068c23c869315ce0ef455d843f038a0c8c18f801701090ef62008507095a3ae40218264872b0814062cb9319662782011cad114aa0a1c00c8a91150a1e0428a87cb16022f045df8bc3178e37440d18dd91e7e37bc40786710046099c06289ff1402273c4e686d10d462e4c5d38c1d0e2e11dc0dd81e32076252c20c8d3d063a2164192410580321e0450086a316be2002062c6d10f960a1c28a84d1098a2c0c38281bb1b6a40ec64b8dc4804700645488781050e2a143e58a5516022f1c6f78671101e1bcc32f8bbf1bb2068c5e08dd10a2a2b440988023097e135c26884c509aa2c0c08f83eb0e0a1be40c98dcb011e003c05b80c5139e40ec74081bb04c503164fc8a37146a24ec4708967138a0e5445d88c701be159c419402394aa2a143e5801915221e045808bc71bde203c5df81a3178237447838ad1077a1c1437c8b5f07d6295454287cb00322a443c08b01178e37bc40783bd0df21c1458386710de6197c5e18f3f178237446ab8ad1020a1e047f88e23179a008c00180c50c2e384c2c140239c462f345d48beb0d262be44ff89cd0bf6185c2b98e130bd6160c76780630002008c8278150820b29545488a8516022f047838dd1177e068c1de82870f9600643c08bc71bde203c38286f916be2c1c098865f0ce22f0c79f851515a2038c05c819313fe3fc4500829d00c627445c986931d02318c57a8af904c604140dd81b9003a2d1c0a8831d064a252c16d889496bf1f2c143851500321e044ff8ff1140227445c98693190e2cc45938103020203bc1098ac10372098a593ce631a62254a1dec13100322a443c08a850f9629545808bc71bde19c432f880f178237446ab8f071a362b4424e87c106d615cc2da8b2703260a140718031047a08fc702800f04061a9408789ff06fe185c4e683bd16912c9e568801915221e045428a55160219c43e085730cbe2f046e88d571e0e0f7c1f58149028a27fc7f889cd163e0dfc30b82a5164d2c7e0818284960f04c400c8a910f020a1c54287cb14aa2c045e38def0ce2197c4078bc11ba23c1c68d8ad108be11ac23b849d0f820dac2da8b03160e0f7c1f58149028a27fc4e88b09968e406c696810106fd2c1e0c9828501c600c411e823f001e0814352810f168e2afc7e14b0389ae0a12580ca85050e14545488ad114aa09042ab847705092b4633c8018957b13445a34aaf88ca3e52177c0c709520bba3f4c5210fd11a2e09c868a90032e9c4004aad89b23d1a292c0c90a49131e10284c6941708e44e3c25103d926b61038b92930f290c6ff495f83361ac2489c4df1171240e4b68aba91eb23dc1e248b9842e27fc7178a00910f298461c8c371ba237647f88a011d4e28e23fec47508d207943fe485f8f06203a402c8fd20511ff63f6823a898f131c11e47e98a362d1a3f1c73b1a011e3e4678dcc8ed34064133475f84be08446d54747821e33ea338c6710e7b19f400c473b867a221a39ac4a9018e34a2395c511029e0992394c5030a22346430747278f721f24792471d93fe35a465f471b84761554386cb3b178d1bee3e587c91b11149645185fb0a4a0d4a37aca7b093d1bbe53d8fb88d1704cc72d46879c62394a33fc683003119a61d982db1199183e1fd83df1d7d177e46088d31065173e47888ef02dd172622b886f0dd218ba2ddc69b19ba16122ccc72b12b238722c2c72b0af3256470f405d8812101c006816506be400402e83c089fb16d400744b3919e1842233c06500e234b21b3c0db06cd114e13f868305050e764468cea8287050c22985110739114e0bc8a7900fa11ec2ab8bbf17862f1433d86830cde37646f28f3f149e38d4122832506463d2415182a5054e0b54098813f026604e4560800719122d641f78b25136626bc385869312aa273c3e88a3487df249c3f583a39cde0e8a1cec07d08f6050c1f7832305aa05e453c85030a2a114c71a8c8b18f60e745e28558873b29e426a84d30d061ea449886810cde23841ce44539e9219bc09889271d7d0fbe53c847b1e7e2f0c24f85590d0219ec341866f0a06145426a8fb1124e0e765cb87eb195507365318515093d050e00c807d08f6050c33a81cd1ae629bc26a8b051d663e1c0988133028204e433c8bc117862b0400389191e0e37446f28f3f149e2d641bd824506460cec16a83cb073a2e3c3f5853b0b62195c4c9854b09650e7659289b30e161a4c3ba8f1a839b00640a1867508f620c44898f931bae0e7479f8bc30cc619e40e68a630a2a155a1cec85100fa11ec19282a5054e0e7426085070a9e2f045e18bc51e0e379471a837b07de3d24061834503723ad21cec07d08f60c8c16a83250546050c48980190cea375c7c9883110a20e741f78b211c6a3d243318679026204cc09c85b3039a406c43986590866))) (q (q (ReplayFast.packedGroup 6 0x2400c870302e22084273cdd715e20ee47c980fb03022e5c71a851514c6139a381c01902de09dc3c68a971bae0fd4684402d8bd200b42f046d18b66196227bc1891bad0bbe14382ef188638c427b855515a20a1426984d71a1113de1778c431c623bf414342ef803219e43688085050e041427b847705de2f046e8870f0e2202143798dcb0bd616444848dd707d60f7c2c785e9050e006432f880d15ea16c426a88dd14021a6c454893b0fe2292474a86f79c3a15342a042ef80320a1c5888bc31bca2efc0d180110012217c40786790ce2197c08c876f0c2a372c58082ef0262064c1ef8149028a396c5868b2d096206f41318e7503dd0bbe5df81a317823c1c17782648da30a1c04284f7003219e4368885f05091b4608280190cbe3624042867916022efc0d18bc11e0e346c0088287101a0a1408184d3047a08fc10182070dee1a945818e631bae36b46e783df0da2052413346f7850e134c5e08d1b0032040c11e82070e061bdc3498bc11a360064081823f1e0e414a27bc01909ee155c23b8894820b0a1c534810503462efc77e8287010a29a408281a3177e13dc00c88958cf20a1227bc0190cf2197c580820b89a61552082c7cb050e29a4042801909ee39dc13386790ce2197c580820b02061e0c26982070aaa2f045e38d1b1e0e37446f7823f10be225436881df020a2c0a105c0190cf20a1400c8287002229a43e584f71cee099c33c80850cbe2c0423b8f13037606e42ab8bc1178e3c1c6e88def16222c1c00c828714d21f2c588867100221dbc105820d101e34b45a38af50e2213345af4b118ef61c144074b078d262b0405d82ee96030fac3054af980ce396a27bc4f70f960a1c53480190cf20a1457c8b0110bd2be600c8679050a0a1c57c8b01988638c437a853316052be63798131003219e424e8285050e19c40088b07160614cc57c8b00960f0a1c534849f17822c0468d8f07112a0faa581c0190cbe19c433c88af06d52c060c980310bd52be614380190cf22c0c5df8dd917823744783880d0f9629a41ef83eb0292051458f8d2d1fe228041bd8c871a621a8c59383a1166913de09887cb050e29a400c84770ce2155c5e08bc71e0e37446f784f70f02203c33c865f0de61c4437c8dcb0bd617a42c780310b62064c34d83eb0e7e135408244f7850e29a423b86710aae2f1c6f78af9050e11dc3388a690aae2f0c6f28bc71bde2c1c5e08f0702621f2c00880090032098c100867915ea2c046e5885f101e07c427b84eb02321854035843303260dec1bf83df05461cea583c7cb097e2be4131820116031f2c1438a690012006433c8af510be203c0f781190eda3fd257cc1310f960a1c53480110012006402181bd0cf2372c57a885f101e04643bd876f03261a4c1ef814515812bd600c86791b96197c3798ae78bd222be2d98d728e2f3f1c0c941c5837606f466f8d40810b2b4452a82870032008c23c8085150214543e586f517822efc5e18bc71a363c1c0d18f3f1bde07141ef83eb112a1c5c407877b0ede1854142818f115e39dc1318043028a06f43498ac1054a01dc71f48af8f96145437a8bc71bde203c3b68bc31bca2efc6ec81a317823c1c23c820105de093406081f103de014c03b819516ce09244b584bf100a2332177c2671e2606ec17747178e220a12252c65f0031071600c865f050e008c0428a810a2a1bd45e38def177e068c5e08f071a361f2c5688a550032071444a8717026239dc13382850e223c4c0dd880f0c2a1dec3b782ef85de2e4c1bd84a5099a2d1a44ac7cb050e00643c1885f09a6040c3a7c7110e061bdc11f823d040e3f4238bcad1050a07141438023010a2a0428a86f5178e37bc5e18de517823c1c3e5847915a2295400c8711101e19c430a877b0ede1d3c6e587168e9f00640c9810d023216d42f285e90d6a1ce434c86df115d1c5e031808f048a2abc0f9800f172602dc76382a5033a0dfc1bc86fb89462d1a0e2cd09010b0a1c0118ad1154e021426a81c50f721f2437d8b030ce21c5a307c5b3077b22ec4638832838b2b441438085160607143478ad1050e021426a83eb09ae047c26284d100462a9c00c878108f22954388880f1886028c6ef8e311f72127c48b85030a1a2d1c55f83bd03e606a4008801f1eae183a1dec01900c6064c32f8162838b0a1c04284c509a2135c0118aa700321e0423c8a55038a1c444078c431876028c7188a4f093e14345a38abf077a2aec4da89b110fa3f121dec68d048a06f403b8fd2838b2b441438b03010b00643c08287004611e452a8559178237444ff80190f020a1c0118a5508f215645e08dd1042e2f0c5278f3f1bca3c1c5538ad1010a1ee43df87c50f921bec1de8671140207143a787178e2e22ec4638dcb106632e42d987268e9f24fc5c98cb30d261d3c69e89e110fa12ac4d9837b10c20404077832300d62b023a7c93f0d262c444a088a113aa0dec55d810302023f5238bc0191176231c41985b319e617a434c8fce8acf0c8c18f80770579071652a8ad1050e008c00c8781010a1bec1de87c90f8a1efc553849d003211e42ac8bc11ba2085c5e18a4f1e7e2efc70d8f071a36280449f8941172632cc5a9871715762784286889d1142159c4cc81c505aa0b5c18683df02c60ddc7558389032507165ce83ad04a20f7c0b181c48acf26cc22085668e2f) (ReplayFast.packedGroup 6 0x346c6e88de5048a34ac25887a301623a920a1c28709aa11dc00c80fb0d3a375c1fa86130f721fac28a8a5d0a9e2f045df8bc3178a346c7838d571bb2379471a837b06fe3d2406182a7027234b46fd8c6f179a160c38183e902860f1443e889f12091c0e702878d16cd184e41182990f4502be83184f71622008c2d9800b0012184c58785eb0ae61644419827d0fbe181432b8d73003205c414480f9077a02bc3ef86050cae0ee400c84d7126e22a44118e9504822f0468d8f071aae2e82057c0190f1a135c6eb8a8b103e22a4120876b015e2f02309c0230b660ef427b87df0e7e2c4401185b31ae6004400580090032135407d8ba300c6028423b87030c262f6c32b86050eb220cc13b8823106a1e3442f8a5515362f0468d8f071ba208f41bd8fdf018e12a410a858317a22caa309c01901f613543c38a6f160a3acc09f813302722f043098d2d1e0e37444ff8b7506f6228425583528f0f1f7c54d8bd28e07006407d84d50fbe1c0c3c38657026205c40c084a715fa2a6c68d8f071aae208c5d0cba106f51e1e23b801901f6135439f85ed0eb2208c52a8a9b0ab22c145e08bc3026604e46ab8de51582185c12287870d251c0e23b801901f61f7c5ed86570bda1d6413b870310452f6e3ef80190262190c2538be91536208a5d1c4f7003203ec01185b31ae61f7c39f8b11002217ac2b98591006e20cc3028657174605bc5f4882304ee2a2c3c68bda97d31f7c32b816f003203ec39f876d0f2e1d6c5ed8a8b04d636c25edc4d50a2629742998f991782019468d8f07047a3af47f08ed497471f7c30286570022002c004817117462f4e41182990f2d2e8e3ef86050cae04c444d801901f6135439f8a5515162a6c70c85150aae2f045df8bc3178a346c7838d571ba2068c5278e3506f60dfc7a4818107b20ce419982711152126c2068ba10ed60804132825f0fae078c0dd8fe7159a20ec3c38b6d05752e8639f876d0f2e2d9e30b84c70a4913de58880230b6635cc2d88dcb0bd616442c788330d3618143ef865709ee22ec4ca86051c161f7c32b81630a2213dc52a801909aa15545e08d1b11522a7c40f876b0f1a040c7cb4b11804616cc6b985b10022006437987310e66343c39f87df077a20846eb8b1107e60f7c1f8847b14de13540c48a9f0ab2195c0818bc117862d7c7838de5149e14d2588c8211bae008c2d983bd0bb217746b985b120c6006407d8d0f0fbe1cfc39987310022002c004847b14de13542ac8bc1178a346c7838e3506f62c445af8657026206047a4806507b23af419f81711cb609dc596878d042a08f25afc7650a9629244c94b11803203ec26a847b14de15645e08f0706fe0a841bd8bc51c6a2f0c5278de51ba21bcc008800b006a065420b8039025a09dc58883d919b63d241228aaf0d1612c43548acc962311ec53784d50ab22f1471a8bc3149e2f0478383f5206a0cfc09f8fe7030220ec0328af59a5e0aea01ac01901f607bc0f9803d00fa0f6481a833f1fce34b441d8034912b0e6429acf8b1cc640d41bd8ebd06fe3f9c19f887d063220ac0df81f0806b2d4c69e82bb12d214d2011c00b005a008c44a87311a1e1f7c01a87270ca2181441990630b22179403180a11b9635cc0988019118e129e07d8b04806b22540168d0f0e661cc401a8af50046002c4708d891232242c2c885e500c602846e58d73106a1bcc00c881d20c6295c23e87df00160024289849f17822f0c5e28d1b1ba2379471a81f303e22c4413b8171027e0914557891503021d9c30a84a704912c4628980f909ae066c0c08ddd027604d481e48958032225448585910bca19e46e54105850e14440824895805a2b446e588950bca1964393858f1b8d2c1e32a8727160722ac3064035806a00a42f248958046372c44a85e50ca21644455883295eb009c01885e4912b00b436f80230016372c0b181610bca0a1c28880370b1e1a6c3f8810507e2375c57a84e7954e35ca011c01909ce19e401147279e6a1962011c019005a20c44888e8709ce22542f2858f006e008c39c82790e4e375c0fe808506711c9e2738023112a1794016858f003220c44888e870e7209e41438a7b07be0fc4288810505de06243934023912a17942c78019005a20c44888e870d36139c01b800b00463b2c3f8828715ea145408283f0804722542f2858f003200b441889111d0e1a6c273803700161964328816302c20a1c2888af507e2008c082897f0a952bd66eb8085137e33aa273c8950bca00dc2b98911005a343c3ef86590ca217b427381891042375a273c7330e622444831847b1a1e1cfc42880110016002400c84e700ca01f4581817104ee03e457a83e509a63e4c1358b9714c604dc5e08bc31e0e355c527837f06f63f8430b83411cb634b43c484b11a7a20ec62c47038e06006257ac0191bae1c0e54b885f0f1a2bd45e044e7a0c611ec005800909ce1c0c0b88b0387b23b5a381c91120c604c400c816f04ee03e40c08e35178a217c361826b1f26134c09b8b9689cf2444831847b0262006438184e704ee03e40c08afd15eb355c30b4895922200b4005801900c6027c0508dcb15a21cc4687847d0fbe196432881310eca418c273816f04ee03e40c08e35178a217c6eb83f504d634247498e9490bf29547488a9689cf002c0048171104204c427380188e0704c423e89110016)) (q (ReplayFast.packedGroup 6 0x181245dc00f161e02d2302c60b1a122a9c30248958c1e0dbc3058a9d14aa2a6c289889508ee155c5e38def177e386c5e08d1b00322a443c08085004622ec379891f101e1cfc3f986790f863a740b088e1122a09cc30384d7001e31e401d819301c608f411f8d8d018e03041d848bb86de182c54e8a551536144c44a84770aae2f1c6f78bc31e7e2f046e8801915221e0404285e900c6231c4858f550d2e1a741de88bb19e621443dc880f0cf21be413984d713fe2804767883f183122561b7860b15360214568827890bf3624302415582d605522c8c59100310dbe49a836e8f7b25ac36b8a3886df0dbc302c02300320ef446385b309ce343c2c8c5e901363d52273c6970fbe1c9c2cd865101b2397c2f2436f95a20faa082c2c10731008e01185b3020a0ef2096c4770ab104160188105025a09ca1aec4cd06dd0bbe23d8556841f1c441254105806202bc01185b30016002400c8287020a29a43e5851505de0284096811907e235541cc80370bd635cc379878109aa37da082c0af003219e40188285015e0a1c01880230b6616c400580090032041452a8085150a2a0405087110f02135433c811907e235540c983990a22394c09882a1059200dc5e08bbf178e20cc2f58f071ba2068c6f7889b0e720ddc4ff8f13101e1a7419e874b018904166c480af0062008c2d985b10032375c6b980b10cf20a1c26a80190f02167400880091b9604641ef83f10a22394c23b82ef17822f0c5e387b90f7e1f147838dd11bca28044ff893b1396349474a8a490a82264c250854d1c3a1bcc2ec810501de06fc72d84b1129a1abc58481bb03dd06fe0dc806b05b2052456a410580220dfc1bd90351cc60a8419f89e1007232d40ca81bf03dd00c60578031020a0a741434105815e00c40968dcb0032040c3c180230b6616c4005816106ba17ac13f84d309ce1fec6c4820f1bae3f041f88d73115611dc0588501106618342ac8845109204142a58765178226ec74a8d1b15de3a7c11f44e7825a372c0b0827f09a6008c2d885b306ba17ac37980af006200640818a6909ce164430283df0f7a3c543868b848c0b29a4269801902061e0c6eb86051ae51ef60968dcb004616c42d9816106ba17ac057803109ce164448f873f04fe29a426986f30032040c3c183df1e2a2f045e38d1b1e0e37bc11e8703101d16460b0827f14d2134c379801902061ce434e8591112a0f7a29acff10a69164623d8a69002200240c98dd7005e35cc470891912163c5428988351bba2f045e187bd10bd139e0968dcb02c209fc01185b10b660d742f58031015e1644273891e912b134c08187831e2a2f045e38d1b1e0e37bc11e880f05961c0e3e186930cdb2cc4332cfe11d1e08522c8ca550de6006408187830d2e1ce45488a9d137e137c2c886059232242c78a88350165164600c84df0fe605846e581030f06002c32b8605106620d40598f1507be064c749802f08ee33aa059cbc1178e346c6e88def170a08fc500880f0166321c7b0435d8b22163c48588330d363b2c3028656841f02bc018812d1b96008c2d985b1001636245428fc1041e1ce434d85eb0c0a1644419420f80321a5c5814031825a00c413c41058fe636245af8e0a806304b401883f107be02bc14884d30032040c3c180230b6600442888d730162394c1778bc10f7e1f1468d8dd10cc900c6057812d1b960a4426980190206008c2d9800b001209e41078193006200bc2f581fd19d602146eb8d89020a2462107c64f02c6375c2888a55010a15541cc8f19178104b656880ae816329b453a824a815f008c2d9800b003202bc6c48919121620d42c884f70162148c381813f041e22542f586ad0e4a24146b9878d025a19b43eb835c920b183c0114895803203e409f88e10022002c03180a103022bec70d8edb0779083e057891901621c0c09f800b1216164427b8d890a4620d401188e10b66004400c889501420ef407d8edb041e3d2244ac0af123202c4381813f0016242c2c884f71b12148c01185b30d5a0a3c23d8a630aae2efc70d83bd11c20ecc16a883500223b6c16489350665217e7838de5149e2252381ca9f015e242c2c88dcb0bd6343c39f86f30d5a002c27b8023123236242d9801910420a5c580847b14c6134c09b810317822f0c7838de5149e35cc00880090a6a0fc4164889481632a8c00580af1216164427b80b104ed13de58787330bd502c601185b3077a008c2d885b3015e362448580b115361cc442283e99c3e387409ac44d0c5d02c601185b10b6602bc6c48919016235cc00c812d00fa1a6c39f80110506137c3c680f9026e129c5e0813b026a346c7838e5b047a3af45968214825b02bc4858591004616cc005801901420b241de812d007224d40d88423067102c600c80f9015e242c2c888350046192c48c8d8911c216c4008800b0d3a1c942f582830142026c23b84d30a26153c5e08bbf1e0e355c6e88e1b1db604ec09a8dfb18462f345f5858301622a5c0a1cd9d104502c6269878d14ba40d430b8fed0bf502be01185b30b6200440058d73162213dc057869b0b1e17ac04f80a10052026c0588e7d050611dc26a82770286207c00c8dd707ea05bc5818656828700643c688230d8e295442f893b1bf102c600c85eb013603ec031869d050e11dc26a814314aa2a2c54d8559160a2f045e1868b0272) (ReplayFast.packedGroup 6 0x1b9c5a0826097ab00644748d3d17263ab43eb8bb50dfe0a525d9c245172527d607c80190cfe03dc34089f4943b006447088e911c6195c32c8d3d0bfe16f479449f58e620a544fa8c6d0b8e1e4c33185b1143a17842f48fb5190528b62d88c64943b319448a49f590ae198c3f243878e622a841c388578cc61f7c34d85df0b66311a1c3c6e91c490da6340801886130f3c1aa8da2848f2f2c70a8b4b160508ae33f80f9003203c407b80e501c612fc1158231070e04e414a806503720da412383cf11aa137426583090a5e25842b8845d03d62c8458d8b230346328c34082610cc61ee44938a5112ce215c7be8cec90af2da44b08019111e29ac6058325135e180c49e8f5a8613235400c81b900ca04e41848a591542223c23e81eb16422c6c70681a304be09845178930861312fc12388d5079e00640dc806502720c2412f82610a06146c29087d70fb228b43e88a1d0ae211740f58b2319461a045e98b930d3a268c398848b10ae13bc2ef886f1c3d268e4478abb135d215e1e785710ca624e4366c8d30c210c261e780190372019409c84bf168a2d0c0d18e551c1a3794666868103d607b4331845d08ca11f420785710a0623542658a5917a636d45ea8c210d9a0b8418883091262238c41588570e2a15fc3eb86cf182227d451a48578d461a8460746cd96d22b3c36684cb17a639945ef8b4b0b52209442b8b02848f00640dc806502720b644d182470a4623c454ed01904bd091e25f82d9003206e4032813900761a0433187eb153a2ecc6058b2103d607b423e86f318da171c12385b117d1302e0dc803b16d22b3c2ce832308fa1cc463685c7048e2fa60e78d7e97670064447906f18d92a7622e856903d62c845b48b8b063a0c8c150892f2056368a1b4c38701c603e407b867f04560a540dc8065027208c425f801917d21a0433189a306d211740f58b1b0346097c13085230f72234c2ef847f9b9a16cc371436987c206e425f85710a06097c5a28b431c1a2e2c6f281eb03da11fc3f58a9d06d111fe207801911e20ecc1d882e30946337c46a8bb314b211fc4d58930934706e452a8a8f1542258426e852311e2097c5a28b431caa2e2c6f28ccd076607ac0f682e30e16268c37f903b1465300647088671b9a2964291825f168a2d0c7068de5126207ac0f6845d0de626ac5508e2497d30f8446985df05e6369c5f48da297fb2b4c63e893097f3395412f43878cfe0a5407280f11a5a03e407b88d517a6132c6118b71046208ac0dd8387027e147412f8b4516862e2c6f28803086e05fc0f5480387560ecc44f83508877018c03f88030b66117476686f303dd0e1e07180f901ee12fc1c383cf1b46234c2ef843b05e62fa66788bdb8cc6184221dc4bf070e038c07b83cf1b460a8407c80e501e234b446a8bd3037608c4115846500fa07ac5908b1b16d2068c18e843b18010e1e07c80f70cfe03940788d2d17b608c411584bf00320cec46a8bd30702177c1c3829503762fe41aa840b17fa119403e81eb16422c6c5b481a3180210ec5f48323111e194a600c17d04bd2ff62448cd297f306ec09f851d04be2d145a18b8b1bca0eac16a82d7086e40e40f54be98a0614844b0857097b710cc46a8bd3899613745a34ba38986133c5a34ba190ae010475a4b67879a3afc588c2f30bbd10f6132843d04c12c1e42885de960b17f430085ff20e52c0e191832108220af2274c4e908152bbe0a0813f124d2b564ab8e1e953b24842ef467f81f219fa505c863009639a22adc4d711a90da629785270a56156c1b449379b1a07b2499c6590bce05b467c49058ca2196e2d985de824f230446988330b6619442fe861b024d0da61f082bf1b46230446983691066035c06f8f830cb5217e1d983b105ae0b6439a80992006097a3f9c19b0e16282a331c66f0cc6006227cc40909f11f2636a885b1c4d1c763e587c9124d13264e884c90e3a3af227ec6570cb2182427e45358b621a6a136c53504d90e2600685b51e6109b600c86791232008c042852d14aa00641ef8279071231e4047827304fe11dc3f99001080a09b23f9c33b06ae040c26986b586f6054c2ac426d9d5637fc181826d0da10e260c9827300b60d646ff838901a231e40c9812f04e517be2f486b50bc914d60428023003224cc29a800f0b6a05ac58345358bde24cc04280a902ce24143dc8ecb0d3a1fcc32a85b31ae62b44139827900321e040428a550206137c29a8a9d08ee3a4c5e08d1b1e0e374411e8ff1140219947218b268a6b137c08187810e2211f44078c39188630ec68d8f071ba2028c5278c450a691fce04289050fe61ee42f78a55015200642f6863f0c1224dc289885f08ee155c56a867904e52b565e38def1782355c08187830c2e203c2b986f30bc124de00c8a9911ba211c2f285e10e5a3ed413f4905810a059c2f78933015200647a586590c12181c2d885b310661a6c6b98847108a241433c827e920b1e0452a84d5154e3c5448f8bc10bd6346c24e8fb504e6040c3d98e21047d17be4998937010a02a40118019151a2a1454087fb02aa135423c800f1d663d2c0b38bc30c12181c06986591bca23742d88cf7108a1a6c2f7885f8cf209e22f7c7110cf2064c13980630bba1ecc71081f28153008c1b7860b0bde362442f8085077a1fec0aa85b31e4a02a432845ef8bde22541b7860b1266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1e24983e111aa0cc474b82c312ca0e1c3cf8c6c85cf0ec41d9835116e230941738c2288772ddc34942dd81f2006407280f701e219fc11588d502fa10ec23f88f10a4629641b4813f07c2177c4988c7318fa37440518e3315a63fb47ef83b305aa0b74248443b81f203dc33f88d502fa10ec23fc36911a6177c33187eb08fd10ee07c801911e2148c07b867f11aa296412380e501e208ac0be8369027e10ec2498731052a389470e8967127627bc51c87b918da171c4c285de93df33246678dd11c6613dc50049c78fae06f4301ca392046099a21dc0f9003223c429180f70cfe235452c813f01e2039421d868d0d2225ac3eb8a39199e38cc1338631052910ee07c8019110221d4478852301ee19fc46a8a5901ca03c4115817d06d204fc1f08603164639544f789c71fbe330c56983b305aa05fc21d849093df03e400c852301ee19fc46a8a5901ca03c4115813f1992374408984f70529271e00c888110ea3b3c52c83c514661f444cf89a1052a12c476380651cb5180e6668cc11fbe3b3c4fd89991465091e07c867f01ca03dc078822b11aa05f41b4813f0032295455089610a4623c412388d30bbe24c4428866302fe22042d9881b087633346608fdf1fda0f1431887b90fae1b8c089822d0466300221dce5509ee10ec3eb8f6489ef1de4116878b0c62097a21dcb231676044c65b8dd90876066c385823b138e38ea21dcecf078a28cc3e8899f134218c40f841139fbe044a1e7c1b91a09091e07c80f70cfe23540be80e501e208ac1b489610a4631f4719813f003223c456983b305aa091c0518c731ba22a8452a83e10bbe3f7c7f682dd85ba18c46e9825f03ba10ea16ecc7d1c66028c6398dd11fbe3fb4318825f05ba077423481ea85bb31f47198c731ba2097c133822d0fae2b32123c3e1092105f607c8019045619fc07880f701ca038c4fa888f14d605f44b084f7052a01f416e83cf027e198c3408247126112be0cc81ea848f1fac535888f08fa3a8c4768603064a0c8c276824705560b641cd83a5127a1fb40038d2d1cb632345a384af163a2c6c6e88ba5034628043a2825f037a12c2257c47d048a2c944be89d7135e293c257460388fa2d945b58b691ba22c8c65082450c0624f47c58a010de61db44114603905634f45608bdf0b5206fa1e7c52f079e258433187eb124e2944626860308ae21bc18146038fd60f3c2978927189a25846cc80191f3a24e41ab8a4313de003c3408602933b162c31642dd88fa01f44b08c7d18ea028c6ef8a4f0cc60c8c3f582d5133a0f3c29789271b323e7452889391486259c4f789af0e7e24f44a082dc933b11f403e8c7d014609143318ddf0646282c1928c731ba231ec75181bf05b63854156893d0ef2280227bc67f13ea13dc23e829489ef03e400c889b0cfe05f44b089f514d6223c07b80e309ee330c65f8ddf1c1a24c4340866302fe23844738a250fd60c8c1e7852f1b320b546268939001e27bc301c58b0f2617f431644f781f200644fa8a6b045613dc3bc89d313fd13de11589f501f200645358fdf105205f444784f707fa25044fd889d126231d45278f63135e1b3c5c98c9512f913de07c8019104e19fc0be89f514d6223c07880f709ee180c4988c7d0146377c16e82948c07258400c888f11c2239447387eb052a14bc03e86ff14a209144b38b23194626ca27bc22b13ea03e400c8a6b1fbe209c33f888f01e203dc0728b9309622d4c72d82bd00ce0c945b58f3f164631d449882951ef606e4515417d81f200644fa8a6b111e08ac07880f701ca13dc6398c7d18e237447198ddf1bb205f441389cd11c63f7c7f689fb1282268c4b5899d09622be430149a3946228cc3eb8b028c070c8c19282bd1696180c6fd8e230a3604e40248ab485bb01f423e8b25064a2d4415e417d89ee31f45698ddf014631cc6e880f9003227d4535888f045619fc07880f701ca05fc331868102fa304460c847d1d46091419186e7134606e416e81eb04662b1a373cc2315822fac373869298331ccc6078b0f0cdd3046535852311e20ec41d982d91c2a308c49e8b7113f627441a84c0f82d2303c58786cd14492c9623e8ea31649303e32d85e9191e343a337c65b0bd113de07c801913ea29ac4478be90cde01f427b4be991c624c2337c0f9003227d4535888f045603c40728be9158213dc337882b181723a44984b25848a12c2337c0f9003229ac447847d1d4603c4072800716b2396c49e893102fa23c43378b43197a3fb450089fb096208b451181bd04c119be79f8a4f06462c944d744f781f203dc00c89f5111e29ac1b4867f0cde1ccc49888e111e2289427b858b11752fa607c80e501ee03c400c89f5111e29ac1b4867f0cde08ac09c89a312612f562c5809f0bcd1b9e2fb86e696072e4c3f44a29857a2d5441549a380760064535888f11c223c44d1893d144a003c2c584f708fa06e451489af193632946e880a3140228ae11981ea945328ac50f8a2913f6099c7198cc2944b196c55c49a3803223a4535888f105634f45aa8bef0bee2894346868f1fbe330c65e8e331bbe293c58182dd00922f54133825f145208144d14bd594d6146c51589a39b6a11cc4d14a25803223a469e8a6b17aa2d0c65e8fed17261f5c0e3826704c2289411689fe97ab0064474882b16aa223c79f8b03009601245ea87d1040e) (q (ReplayFast.packedGroup 6 0x168c47883b30762099451b8a391142218420e44f79bca23c42918a5f0ae2091c27b45a3840e1f4413244f794be23c427b8859126115c64b589c689ef065c2ad800109f613da2adc437087e07aa27bc2eb16b230245d3834b0e163e0466f44bb85aa1a0c4788523027e0b743dc87df0fca099c1328a3906d21a6c0de82070d3a34d216ec73118da1db43d287930b8e28b411f85b11a6e137c2f085e919063ed416e441d8952000c00088f116c230246128b2d1c9a2d645b8821305d60d4407884d91f350da6220843f0c05036e25d80db044107d60f581f30e1618c20bdc7670441039607c80f7003205ec0728a7311a9039607c8369049e19fc39880f901ca00640bd80f70cc611fc288841d11e213dc0fa885710462a4c2948daa83eb16c43f285e90bc20a640fa87210de233e443385de89ef006447884f70a532f1428dce0d126110763988a8705321fac41185c720de16c40fd85e881cb093c07c867f01ee1074072866308fd13de3d284d704821564543845d20dd11fe39882e791a6177c30885b31e561782072c0f9003205ec07880f701ca04fc288892f11aa135c6d58bc1177e37440d18e1b07660b9c3bc822d0f1613dc3af8265009210fc36b8eb885cf0ec450089ff106e228425582e6885311b42ac441d81f20da21c5c33707160cd21a7cc150bf10c266fd8ae10111096652283c2849f03e407b867f02f6093c1b4801914f2096463e866305ef1ccc00c88c10bbe16cc5ea82f7001e18042f480ad111e303c49888f111c23e2217bc733001a1eb212cc733003229e4718866304b211e4056866e85d306e40f542b79e56179212cc55b0ab1093e14c817a848f2204498422b8a0e1434726417b8cfe05ec14a417d8ef21e2c5c9417b8cfe0bdc4b0847f01f203dc46a817d048e2c441f080f101ca093c4b587d70dfe06f40bd8d2d027201941158b4304ce098429081dd0ac62c6c5d785a311a6177c3088d951a1508ae58883e11bca2ed40f885a308ba234c3088d0a82f7093c0de847f0dfe19fc17b89610fae25ac07c801901ee2354535822b01e203940bd8b41168639546e88de5149e2ed4666825903de09144d889b3046624f46038ba084b311d422287e91ba905ee12781bd08fe1bfc33f82f712c21f5c07c801901ee2354535817d048e2c441f08259045a08cc1308263026205040bd85030a361fa42148b67078211144a084890c220d5c73f82c30739096612781bd08fe1bfc33f82f712c21f5c4b5869101f2006407b88d514d608ac1a781dd040a11140f78b1d164637446518c0713623f9c49e8308849f03e400c80f711aa11fc535822b01e20394127878b127e0adc12c81b903762804385819b1986330459e80a3175a08ec10287ed0ac6111420e88410ae10966385819b0f16006412c806505d2330c59e80a30ffa07ba174c93f003229ac50042598e16066c49f878b14d6096215bc70b033624fc3c5801914d634b403281b904b307b46e18b1c849f0adc33f82f712c203c407282e90fa2081c1278d2d027206e4130424f81f203dc33f88d505ee258417489cf040e1f4429482b7003211fc535822b01e203941a781b90376308c5f5825904ca146c3f4824f12822cec66089fc84b3273c10387d10032050449c8259199228dc47185f7177632dc7f6434f8cfe0bdc4b0847f0456098c130851b0fd205ec22281991d110ba629482b70cfe0bdc4b0847f048e03e407b88d50456006407880e50c622e4c258868b1cb6019437682e919862cf4051823b03d6081422242e98962396c5c98b750c6229ac603834f0d5611140f582e90a422b32376c1dd03321fa412f444588d211d45a342e9964629ac5668a0113fe25b42348445127a0ba47674529856e19fc17b896101f2006407b88d508fe29ac11580f101ca1de411682330c622e4c258868b1cb613dc13080650a42289c28d87e9157611d40f58b1d1ba227ea15bc67f05ee258407c801901ee235423f8a6b048e05f411580f101ca2d045a18dd11bca1bb449c85290fa218c425882b71cb62734603806513f608cc0f689a903d524e66e8814102721a2c37384b10ef2301a294c0f901ca03c411580f70cfe235423f86ed1caa33345a18de51682374417b8961003229ac123817d0a5218c425882b71cb6238c4e68c0700ca28c44fd8233133607b2376cb411ba200645358fde8ae301fc0328de30b01158e0f68f81095f06e43f642b7968637943188b931c4612c45ba8bcd1cb60d3c03286ab056e2d1c23a84ae856f2d4c5a18de51caa00641fe852112da11a422282e9056e3c3469e8713127a22042bf8c128a532d046e88961003223545358fec85ef03e407b88c105ed0c2643a8d3c85ef038c07c80f711aa05f41238b1105ee12242b1893906120b0c5ed42f7848e03dc07c88d502fa2c441f082f709c215c47788f2e870706e413342f781ee03e433f88d502fa091c4f78b11052a14a45de88330706263c22d86ed17b60bda4f7c0f701f2234a355c51b040a2fe462e4491927e3524355438389c20f8424883830786219c6c281d108b512461f0833088ff091c07b867f01f223540be847e849f093c0dc86310ef22e6a23fcaa109262c441f08331057e3cbc1c89010870f323c6c042dd89262a8439883871c39091e07c80f70cfe23540be8369048e0b7424987311c4a38741c3886f0bbd) (ReplayFast.packedGroup 6 0x393402b83371c6e251c240848903662bac27088d509ba04a410d8248801702f41a6833f000a19ec0018a5f0d0623c4291813f00162bec58d8c9903021a0433180630cb60dc443a888f110217a46048b6110361bcc6878b590ae21cfc17584b112da10dc21f89b10d5e07ba1b8c00b18e206b6001809994be23c44984089888a34f41728861168e25044d7400b817a031c1a6833f000a19ec0018a5f00021a0c4788523027e068c6ec825f04ca1ef421f87d1035a02645d3894701123024440837103962c5458b8b5d05d611cc05e80c7052a002c5e08bc31a36293c4da86a50d3e08e414443719102251c23a870b136a0b7628d8ca081130004002813f0a46031c0d1825f087e000c33d833f069a0d2405e8dd904ca1f440d6809911e2297c3de8ba718062d345e7882510b20b6c43082b91466277c16e81cb162a2b942fb81810d02022216ec9470d0211d4385819f15ae160464d8e3913ee2baa0d6c43f11e2297c3de8b1316b2072c0d6818100fa2c1c17541ad94be23c46458c7b160e13ec175400b8aaa155c7fd84a3081e2d1a001c67b00060b740dc88f1027e148c0058c7d15a60ecc16a83b11c6206ac0008683098a039405e810b06e206b452c8555051d13160c08681035a018c403807d03c229642ab8daf1542124c19b83351c3a3ccc1f042dd91e204fc291800b18fa2b4c1d982d5076238c471980a3035631cc68d800300021a0c12f8dd304ce12a406387b90fae1f44340867b035a13140c0806518462cac10982411b1a0b72262c0e502fe077410987a70ab607ac5958c6d08da100a25dc859037206ec6968d05083b221469e41ad8d02198c33d81ac801719ec00543dd833606644c4400b8d021a0c0058663035b1e945498731026b208c3f287df1cba161c5bf85990b0a16cc09a400b91e2296449886830d021cc433d8663000623c4291813f001606b43b687a70b8e039426f86c90b6217a4031818115fa2bec68d8f071c3608fc1bf83b3033620ec42c8e70835b1cc409f80f10bd617840d680630b6a038c01381150156060426f8afd15f63c1c70d903506fe0ecc41d885907173024630889881e3161c2c585890c3603c472e88d70bd2356c45485b50b62195c007869b01aa1daa0d6c7310c5a178430085fd0bfe18fc2da85b111ae31b4007869b108a0a640d686c681e3161c2c4861b0bb6397446b88a70ca1002e3418731000603c41c5800b001a18041ee862d0bbe161c2d98e5d0bc617a43288c6d01aa02ac4338299083a13d412488d9036612344e2441d880a121427789c487bb1a0c39884f687171cc42ef88c10b66359c62385e11722320c72e891481e31cc408b85b5188e17a42f08e5d013a187448a400380061a04341867b052a006c07888d481e7256472e40f180061a043418295003603944788523027e09045df8bc51c3638d470683b303020b5403180f1092e0e2a078c523027e23c41d98a67062624c200dc0e5000223c4291813f14ce134c7298bc1177e2f147838e1b1c6a0ec41d9818106820cfc01f8309186a3852001c6830511000634180f1000201c4144400181e21074533867b11e2148c09f867f0002060457d8e35178a155426a86ec8003148c478867b083a299c078867f0d06198c3408001027e038c079801b003a177c42885b3000615545e08bbf17862f146e88e1b1bb2379470683b1076624c4301828907ba1c8428c84c50fae1f4444084ba87bb379423681f31cae0f7456e8c1b134a20dc351853912f63b3c51943dd9bca11b40f98e5715ba26941ee47218e423932301c2d70ab6206a262c5230802274428c8a3313fe27ec3eb87d10d4e34d2001c7a70bbe16cc4288a6711e2148c25f84d1098a1bb46388bbf0aae11740018b8b199624c456c85870c363cac43386030e6238944e285e909de10bc1248289103211dc48a80d50141180e53388811db1000e001800111e20ec41d984371c9a2d745b983511052180c5f446ed898a1344533800311e2148c0d18e1b1bb20ec41d986ed0aae2f147068721165a393421f836904be1d9e3e882128e43000c0008b5d16e60d4441488a117d228dc51987d7088236d41758c97111e25ea376c003000210dc6da8e4d192e2d745b98351105222841758a37146611e43eb897a8cff000409f867f030203cc46a467f95f638d46458e1b178a31ec1d883b30aae155421b840f094639345ae893110b2180e18882ea81e31074533867b0cc61a0434188f10a4604fc07886030cfe1bb42fb81808ddb1a0c33d86030cc61a04376467f81e2000433f81810ddb01cc038881b0d57348c46790788cff2bec71a8e1b178a0ecc2ab855510b210dc188840f09863a64175460381e2107433d86630d021a0c09f84d704822f045e28f071c6a06040398071002e206c1bf865a8bef322c63d893089ef171c2d886250bc112ee2ad888f05d62d646048ba711421c2c51989a103e51076341828f0cc61a0c33d829500e21a0400888f10a4604fc078819703022bf457d8aff1916346c0d18e1b1bb2379463d83b10766156c2d184f70bee296420e8825097517de39887a518da1ee43ef87e504ce419434d869d12b2161c36381af081a06f44c4441d80e2065c09f80f103022bfc6f288f10a462bec70d83b30ab60b546ec81a315fa3c1c68d867b0cc61a04341841d0f720b7220ec13f0a46))) (q (ReplayFast.packedGroup 6 0x2b343ba8034813316d42d983e50c0a0d0c1cc405781320a24000828f0032148c09f80e914c6015c5e28e3502fe01f40c080fb1a1105fe00c86c301f602bc0c0806315ce1c9445785e51186166a074c7a90512000414787310f0e208c3f28e5d0b321614684844d0c5e16ec2d98dd70bde0fd419740998512000414780190a4604fc52e80990e621e1c0748129112a1b0a094c0fb09aa38f40c040e98e62018c03e85e90d5a16cc2d8869b0d82232c4e084850c5d0266000828f14ba0a24291813f00ae2f045df8bc3178a3c1c6e881a31c36293c71a809901d2184c41187970d3616c409480630bd104a6094801881d300643798d0f0e7e03a4094c18101f603d61b7860a81d311ec52e8d7500e205fc032807d09aa0dec81a837f067e3f9c41d8d2d1f4234f442983b28133297400080190a4604fc3dc8e5d04ca099c34e8099030235d426a8f6d15e502660de81bb037203d407486150c6234b4566820d1579002e4b587d7147100063408523027e23c400583b11c3631c40018a5f048e1a0c291813f11e2002c1d88e1b177e2e34645800314be0264291813f11e2002c1d88e1b18e2000c52f80011261006e0328d8c800304fc47886830006297c33d852300160ec45c68e1b0cc605fc00d80630cb62e2c6658bbf1caa2e245278b871ba2346c0008875111e206c2f482b70ae20bbc03286f31a1e0f8439f88d50bbe3484435845d09120ccc76884a1054225b44cc80570252080c4e4826502fa28845e989fa825334b46c68b4717a62b7a00dc66311e2000c52f8523027e002c1d88e1b177e2e3464586830036018c04cc18101ca015a00dc8f10006297c291813f00160ec470d8683177e006c02bc28f05de0a2200dc00314be148c09f88f100160ec470d8bbf1e42093c02b86830cf62e346458b871e0e006c7a4809906f220b415085e50b163cac435890f0ad20cd202bc8f10006297c291813f00160ec470d86830cf62efc5c38f070b66015c177828f049e02661bd84df0113348c03fc8cf1065015e341807e801719ec001868300ae002c446888f1036198c32d807f8512006e341801b0529002e3408089094612a41ff80570016000c52f80010d0623c4291813f00fe026429181a31c3609943eb885e80ff04fc094807f1c6a2f142aa829480ff04fc03f4129861200fc01e8a9c8113000c52f88f10a4604fc0448bfd0765022602b867b0006297c34188f10a4602241a0893118fa38c433186810252127c14a41298cb6206a044c057001619ec0018a5f00021a0c4788089007e34b45ba83510d0200fc5608bd71a5a0c2416b8e15061e2d1c4a2893118ce31d42bf8a4f0d4226d2044c13f126231f40d5807f8302039414440578016000c52f800111e2015c19e834100fe04a4044807d08fa409479f8c75126104a609f852311e2000c52f8571000221d444084bb1a7a20ac7208d2d00ca0b8c6da84750252333c0cf8b21163638d40d1821a833f11d40f581f1033e267c5c987d1147106b612f876704cd022603f8057067a002c0018a5f11e2148c09f808900ca01240fa8e41035a31f40d58e330437060412f826701ca1d9a0fac445126231f4094c1ab014638cc15c8180811301fc02b833d027e148c478800300160004696844501122b0452f85711a0a25b41b487d112621a4c63a870b2099022603f805706820cf40018a5f11e22094430812905ba0222094ccb314be23c429180991bb2201451987d113bd0266638893080ff015c1a0800b0006297c4788523027e0ecc70d8c71126223c409f852307662e3472a8b890006297c2b88001111a21d44408c091a7a2f6469680650372374c2d48ac880af148c478800314be002c000868300ae086c0fa80651a5a01fc5c38e1b171637446388ccb069a21d44408d3d114228cc4b6899913f62f4c147407f801600040fa80651a5a2dd410d807d07c21a0c33d807f00c6015c09f852311e2000c52f8571076604a45918e550cc6196c1a4809918e231d46ec8a4f06e23414200896d06a222845194371904a20a44308089095628ca1a6ca5f12610d2616a8c23165621d42f483371a0a1bcc687845d080210fc39f81ef04be3634109412985aa086c0fa807d07c2002c00080650cf601fc0318057027e148c478800314be15c463d8ccd1946198c32d893110ea22042f483371a0a1bcc22e812883eb086c34188f10a4604fc1a48b8d03ea0eca1a4cc8b069107d6341821b027e07d457d8349869206020fac21b00ae04fc29188f10006297c2b8800b00021a0c0d1834903022bf457f8d1b1bca0d34254828f0a46168c1b882e307ba07d42b184450e162e4a1b8cd2d1b1a11140fa434d94be15c412f826503721f445608693051e1e2c3f9434981ca0a3a10dc057027e148c478800314be15c4005867b000211ec1778bbf17862f140d18e1b1bb237945278e351c1a0ecc331821b0302039408580490573097c0ee81ea843701f4032807f00c611ec52f865b0bbe24c442885e911023414379812992da3b4202bc67b11a9002e33d800314be000434188f10a4604fc05b833f069a031c1a480bd00160ecc5c38b8d1c362e2c6458e5518e22efc66581810cc6097c13286810f7a1f4449880630cb621d444788810bd217bc2f28bcb1a7a2d8440d87191a1e162c5a58b9305de06ec0ed81e10b8e323c00782b907c2) (q (ReplayFast.packedGroup 6 0x29439683b70b0e093c34d43b7814a17aa0d3c1a70e5a029431285ea83f3161c30c869b0b6219520fac5870c3207d20d3c127014a17f43ab875d0f32195c48a85b50b663a0c0c982910cfe006431288a711ae21242f581fd03f200e400780e1076e0fdc1b1833508120c12093c0a51972162c2f28cb9014a049c3968dae824f16c465c811d0b16190c31685c700321eac0b0879b02c61934052864f024e1db400881310e7e069c14846a18a0a1c6c10289e1195e2ea44a48c24834f1f0426f8a711e422f046e889ff0d4223c444e88ed034d1a8626f8a711e422f046e88a01178a38345df8e1b0a2224c41d88875134a0d0435081a6853f34f45b08b9319260a7a0d3c4df1a3637445008fdf13fe085c4a08d3d16c22afc65881a713c212b411d46a194e2148c3e588f1110e203a340cb050ca919fe00c83e7014a0a4c53e828504f20f4428883e311aa177c4608dab0b66180c5e28c51111e383449888e111e219643938cee8cf321dc69e4675917e20ca309c3e30325182e3a28d348c0b0514109460386d61f042d985891065128e16d82d712f5117e49d8e1e881f2b4c71890070aae103c22f83111b6a128c1d645bb91460cfc2fc458192aa2e4c643457f88f627122bdc4cd054615647a0831c8aef0b64567457190c62aca2b1c06b08ca1fb22adcbcb068a399229cce8f0682327c72645278b86015402f83348a3736942a081610cb1129e2308e4c8113348c044897f00fd022604489e50a4e129a044ca7f1c3e022453f89c31b7a28543d587a50ce21c7a044ca7f0a36022470f451b8112146c4f285279b0219c448f451b94fe006445e8a4d119e373433584f58fc23602262c08914fe13142728f4289cf0a8c27a44c589ce131227bc2d708ca38ac55744e7811229fc7a189e70a4e28542738a4c81970cfc075820301962ce411c44f588e23d647148324874f0b5c16c83a707360e946808cc71caa2e02273c6df0f55131604484a794fe387a044c97f0111109e0cc81df168e26b41304411885a109c50a409b8822026a074c68101d10b7616e8bc08903229c1cb4475860a0cd2239c86b066910de6ff8329079510be811826287c31b8c32b85b5022a0c221bcc7430ea208e2184c1690c862674007429586120a521bac23d06e335ac1bf436f905625b46da436986a60d365bb882a8693279474a8a4b0eae1d8c4bf8983142a102c4ab8a0d09790d0e70e90611c490c3e391872e86131a0c14342dd9a3608fa15cc0ad06710ade34080ac855704c40a08914849f16c42f4421b8f2e1e8c34d41f59a6e1a6a0ebc2a50aee05d20daceb71aed067e20082d7100504a623882ab064903a633a8018815f24fc500409b85621064818409988da13342a7401b8002006433a801a807b298c17740359a5a2dd200dc001006a026c07280190a4604fc331803d00e602bc52a8a97132a1e3412084d717822f1468d8e351c0a08fc11e81810406018c05483e50132181440d88e10ae2006a057c0010cc600f407a4073953603d201ec663000200d404d803d15361cc4057807301d202b424b81d71c3a1b1421781b481d3000401a8299050d01ce04d803d0e62000454d86630a4604fc143801907ea375c4888d5b1ae6018c52e8128807b00d40008523007a386c0cf403d80e6298c01e407380020a1a01ec523027e00f41d8833f06820ecc3318001006a026c072801909a615545df8bc50346376471a85a30016060401f80e9121601cc46141ad9b1a0054184407389a615545e28e3503022f046e88f071a361e3403981f481d3134c2aa8bc51c6a06040318bc11ba23c1c68d80af003203a40d68d730f1a07d67ef823f1b1a00541ba41ad905a16cc2738d0f0bd100f63318001006a026c00c852311c206b401e87b91432288c14384d30aaa2f046e880af02fe35cc418882d0b66139c679417f8f1a27fa074c0e902fd06b600080350a46068c0cfcbbf033d00f601a80010a4600f47838bc1033f0a1c09bca63041500f601a813f0a46099410182670b46000400c803d07fa13640cf81ad026e0a1a0d6c1b9037a36340728bc1178a346c71a823f03021e240388630833f23f43318001006a026c00c8523033e0a1c40d8a630aaa16cc5e08d731ba21e34489403d806a04fc29182650406099c33180010136039400c81ad050e298c2698f2117822f1468d8e35030200f40fa881b061216cc00a8d73041b1e3411f41f580e2331a0d6c035027e148c132820320ca099c2d188fd11ee03940008019033e01f47a481bd037206ec6c68cc715fe406c6da81750af620aa0cfc13f0a46000404d88f701d2238414a817f87ea375a074c019152e01cc4ca409b80022b4201ac001003219e4331803480af3ebc71240358002148c147805714aa2a6c01a849f178a38d404d407381f61354253837b06fe019c039833f054e367c76d409b803204fc05480fb1e920a2201ac00100ae2a5c52a828f0a4604fc01a8821003217a40318129118e164201ac52300020a3c02b8a5515360a241778bc51c6a2efc70d8e19015e2a5c00c813f0b6a16c400780b7006a018c0c0812901c60f9404d86050d362384327864104321e441d840358b6a16cc29182ef1786293c6f28bbf03462f046e88f070002006409f809901f613540948ebd06f60dfc03880650542308c1cc8b2b035a06ec0de81db03c6) (ReplayFast.packedGroup 6 0x21242f586b9007107463008c791c11032e019872f024e006406587b90eae07e416685eb0bc2029c2d885b30c7e1eac34d8a710d7a177c0e88fc103d20d0c55483e88687074413f42ff93fe376c518421f94e2203c61c8c43187a37440518e0d1402301c7ac8931110a21e450441e9824e05dc23e843504fd074601980cb0eae07e4093872f059a17ac05380190bc216cc390863f0bbe16c434d86bd0d7e1a743d58a710f3631e405b808f1b96018c3dc876d03a20bfc0f4821f06be0d84419883510920d0c0bb888f08fa203c21a8c4307b614bc6ef890d07530b54191434386761db426f837107520ed4205845b08620d0c2808a8888b7103426f801914e21db422e848b086a156437c8bc1177e37440d18a0113fe254c63f8dfb1c4606e410389d704c6143473243b5803229c43b68433130614ec22d845d0ca610d42ac86f917823c1c6e88377140227fc151895318fe388c4eb8e6487530ed418187171306120c54489c2843f038410f84b708120c0c1e542cd8eae1b7c034891e83d3006439781270066032c3ab81f90f721c843b6859d0b6216cc31f87ab05fe1a6c53884df0d3a1acc35e85eb18f202dc0ee8827106a22141538833115a0384100821f03d212841d441dd8bd631e405b806309be0dc453881dd059a1be423a8cc319822cf47198e31037e3c846968ac115121a4c70e82070ca608ec250819903be2d1c28e826288eb137c1b88a0113fe0b9423a895318fe37ec71181b90292081c5678b4504c111d623882a303320c745b28d1b1e0e08ec1bb834107290b9616c8e151582274c34942cd89be203c61c8c431ba2028c7188a01155e3d647908953151231fc70e8e650942194a0eec177111e11f440783a7187a34b47068ec31261032e01986590cae16c42fe85ff0c021a6c63c86b31acd00ce3978127003204c40b08cb902c605746e5811d0b1636bc2f287bb0de616742d9864d0c862414316876d0f361eac359806914e2137c34d873f0eb60b340ee82e5006600e41508849019500ce2c587bb1b5e01a4359869b0eb60b3439f879b0f56137c00c8a710eda17942ce86f3002206540d88033081a20d43c385630f96330c50089ff08ea142411d820513c232bc6128403184621e403584f688eb137c5998b390346386c6b48edb1fc23b0c70a87991a5a09440358ac485cb0044413889b11ce0d044198edb10922e1c5c68e1b0072346c7838def18e2065411d8377101e24c418b861883bb0b3400882e50362077401c889b109220ca172c405058a123423a42cd8a461d9a0eec4df14e2077440787871872310c68d8dd11c6614245008267129a18c20eec4df14e21f143e582cd1ca62f045df8d1b1ba2068c70d8a0103ba1c6c28481990f3107764ff8a0103ba25341ca42cd951214ac74a41dd840a28044ff839513c2066c4a48caf184a100c47682e5086619fc182845d08c20fb419b40cb89be0064538876d0b160044166840d0f0e1f143e587670aee077463e8cc31402032c4ff41dd9706158c0ee837e8aef137c1ba80eb0aee28046618cc10ac606fc6c6457789be0dd4075857704be1e640dd81b9170e3c1c3f1457796822d1468d823b0d5e3634318806b0aed1d9e28185110ecd00ce2c585e50b6620cc44d87bb1b5e1acc34d875b0e7e1e6c3d584df003229c4034876d0de600440ca8033036210142068423060a0cd43c387c50f96158c63e8cc3140227fc065823b16662ce468d81a31c3635a45e08fe10f323c8428187668f33097c0dd81b90c621cec69689491d860ec2065c4df003208141ca89e1129232bc0658c2510f224c22b1cb3d014608ec12881ef0ac607b23c3c80f188638cc7188cc71e42140c291876795123a52397c72f0f0e1d9c65c811d0b161eec6a847678e5e1e1c32a85b50b623a0c2e387668f0f17f430d87759a1e17aa3b3c6570c5a161c72e472f9b96023c63c8cb91d06180432a85b10bb63542390c11d1d06188465c8f22884f25b45ca43a7837238b2166c2cd036200e21cfcbc117862f147838f3f1c1a0ddc4c58930864303f47c341e986e20ddc0f4823b16662ce40d18e0d12620e841cf41e9833207a463d8b6b12620e9c18f81e5064107a60cc8def037e203c3f1851d03d10ea65c08f07167637bc639823b101e24c437c81e90752109a1b8c2a501fa0dc462245f384c610f611381ee884f2cec72a8def047610f4213880e872b081c1ca40cb803223b4478876d0b1600447618b6117de2f7c6588c850b521c847b089e10be612b4065472d8b621942065c23b01962ce46968e15037201ac56747218e7e1a3c48f89530bce10342d882cd0d361afc01c439f873e0992376cac516351b1610187ed0c6206640f7425d96662cdc70d8de504ba07ba30cc25504ae094430c8eda8d4b2e2c1d6425d84b6097476d467f84aa095c12883b30c3307bc5918b8c8823081c3b9823c876f2eac61d880e849f406c5c984b1168e396c23884d915d201dc07e8ab083d307a40ef81e7032e098c8128b69168902fe0cb80be834f2ea44b88c24824f049c0d3824f0bfa0edc316858b0b121044301c7270cae16d42d98763001e20cc45680e08823093c2fe81a7076e18b42c4858b024e02940c9867f05260a4400c88a70c2237346ad860311ae20cc1fb8aab0bb207f448a84730ec2104416943b7814a3a0c2da8c4a849f)))) (q (q (ReplayFast.packedGroup 6 0x27444e68ecf10f20d4c4988c731e0e37441bb8a010832254a0d9c833106a0e5c0ee419d91c21c743e287cb0f7e12c45c98e5b19660b640a481bf171a33041d983af13fe145c0bbc8a113c105d6538888f08fa05dc4988c7318fa31ec6e880a31bde27fc763874b101d00960658175197200942f78bff0d662ec20bacdcb1f5100960658033024e006448a8e5d1d960b4434d87570ec61fc401280a70bca17a42c585890e7218440ba81210326229c1f1839711ae06742758249036610ac2468472833b101424282d308e505d605385e50c5203060c9829d07d900960128e83011e312a012c3610032032c48a8e5d05a21a6c3f88a650ec21d8c3ab873f024e3b2c3dc803311c218b42b9858b0b12229c30883970a46214443581d117621ce40c98233033a11dc238846505160f9c11a82a904c63c4c06082050292406c3f6807702ea065c07e80251c1d05d6114822d045e23340ba8b7c855311942388b45168638345c58de512620c6c18881ed0ed20eb40cb81490e7508d623284710a46299411a880f0efe3aa469a8db520520814217424f9c66098a11acc43187a028c7198e0d04c6099c49880c102920c6c49b4233836e06ec0dc81bd00c2003c05b80e107020d8c46b83f70942139454a828b142a363449d824f0efe0eda0cec0190a46299411a823303e22c8458d8de516d2068c6ec8bc31876098c1338a370aae203c060819d0efe0a2a119c06b00ee0d0c0f78195071a0a2c1f38d8d033208cc0a28ce2846b148c53282a9068607bc0ca8235071b0a741fb838d049108d6532852305520d0c0f7807700d61a3414583e70466203c6218c371c663764131902912ea1b12119c235045208cc1318b41168a3c1c706837f063224c21a1cb1d16422c6c6f28f071c1a068c5e18c3b1262098c2ab880f06320a2c1f3822d045e0dfa154c523068607c458e8b1b1bca3c1c0d18dd9178630ec1318f13205228dc2ab880f018225d4256828b07ce08b411781f9a0360dfa0e8c0cb122a0b4434d87f11d9600cc3ab862d0b1218442918361003239745328763024e1ee447085e900c631e4070833b03a21a340de81f908fa002c12280a3199d07e601980cb0c5a16243088019114e0e5c43388510a46299409388e103f2117423b8e2505162a543c2880f043e310c0518e3303da089c13141f98066032c31685890c22049c47081f1163a2c8458d8de51e0e2e2c0d18bc318760eb41318557101e0b5c1458785045a08bc46688d483a317a463c80b700c600cc065891505a21a6c3ab862d0b12184400c87f1114e0e5c43388511d96148c2c5857306c2397453281270f7223840e882a903f10d86065891505a21a6c3f887631d9639743dc8033024e0064379907b0e0a1be42f0802d0bd215cc2c48063011e31e43088e8301c222b41cb886703f10b4601988a705a10d6e43c8f6e860f24c400c42d18066032c48a86df0bc2162430880190fea0e5c4288ecb0a4617a463c80b7014e16e474180630ae600b472e8a650dd21b2409387b911c207440fc870505530aa41ad855705a22c7461c830686b71c145e18bc71bca37bc183c1f30d52203a168c70505a2194c183835b11ae2a5470f828b1276066c3bf86b085a31c1471289c5152a24ec3be86b103360a2a154c70508ba11dc71289c5152a24ec3be880f0516257c61c41f9819600cc3088523016e0064532812711c207e451b8cc9199e332c6e88ad31c1a24c416882a908ba11dc23883111c4a27141b083ad152a24ec5c986fb13f50b465698e3303760b5c13183ad04021e42154c0190066238430880cb14ca148c51b8ccb1c1a24c44428ccf1bbe38cc6668cc9072e214405b812705a212c45c98bdd17da2d842d485f5037e229472d833b069603845a382010552167c13242d18032299429188e1146e333c71885571c66028c6648dd11e0e346c66683610ca6128416843619c4a271454a893b0ee227e2168c0b70032101c168835b11ae0a2c786877306c10d6e20483e709c20d6c6d143618a46235414582070b461d54131814903be406c1bc823b01fa13643f141f980320e5c428852314ca23841d3819d16c62dac79f83610346386c6ec8b2318ea2f0c81489310aae22147678a951c4a194c25081f912f634d464689d9181107e629181bb1d1a098c0f581490ea63634740419d8a4600640ce81bb05ae0c7419188851d9e235415281f902921da20cec019076a06747678885025106761da83ff0a46006446a82a320ee0c7444282d903f206741f489d910563024646897b205233246678025081e03f414543e987fe148c69a8b930d2640a46438ccf12a2103c127828a876b006481d88d5076a276c4ee84b117262d84442850a876b41dc5a38e4d110a2e4c4ec8b60874f117423b847108ca389481d8a9486c32d8c5b58dd9164637bc8148aaf0c16203a1a1c1b902923efc0f841f9803232b46968ac1104e2214349850b139e23520e8c52314ca41ec447847d12620e9c63e8c7118ea028c6ef8dd9149e07cc1928a37136a007c357883f1959032e01985fd0bfe1924300864118f217946b385ef0b161624372869a8067049c3978033019617fc30081d103f231e432c8d670bde3cda065c0cb006619542da85b11d0618b42c58589059b161c301869a83f316d474185b30b6217f42ff86010d3620cc2c98c79001e) (q (ReplayFast.packedGroup 6 0x220c1bf837b1fc240d469e8d2d003e0abc11f853902fa1f5c0e489750db907d60b183d103250776026808b009e2384002801904822f147068931112212046aa404d809a022c4708019124e2a7c3c784d7012e2f045e28dd11c1a049e3f58005003224c400c888d1b022a1c411876d0b8e28044c0845e812f14446d5408b803207d414b8a6703663732027c019012e013c02a806905a2022c0ee81270fd507766148833052e06ce00c8a6703b9022e04b808d00d2022c0d98005003222444708229045e238411a42e5958620aa119c23300310b460348aa28553134c0f4422f8a2208ba12ec323064a0b6c20b801f145108d649382338a2a08be2948556845301a414b41b388ee0a5a065cc310fb5025e00280190cfa0a5c00c80cb0c02313c46480970bfe20cc47085df119e135453981e8819706cc065421f8a523ee20d9c069036507d600c8a7714e2299453e84c512ae37320d9c1851d0600cc002879f0b8e1e9472e89150dc21bac0d98e8300661e9c3d2879f00320a5c40f84d703ea223442141f591c200644538833108a24c470f8c7d08f62f220f4c529025906ce00c8a73052d017602780551229013602e80050032013402780550cfa323a026c5fd0d32001400c8e830099017602e80cb800a1cf4149405d80ba047465c812102463a0c4708005003201a4647805f052e032c6e689270366077600c8a7314f207064ab80888367134c07181b317822f147838e0d06fe24c41508891031e0cca0d9cf211545032e02e8123003201a414b8e83023a32e4647805f0242038c4708005019606cc4988c7318fa3c1c71884d30aaa04b478a837b0a060f5c19d83c083670064093ca67052d032e00c8891114e20cc1cb884901830f5c19940698e7a001202ec5fd0d32001400c804d806619f42e340338c5a229c012c8471065001600c81270066032c01285b50b6216cc327864b1d0601740f485c70f3601342f588a7000a01a448f88331aaa03043ae875b10920e5c0ce83351a2a26ec4df853714990676182844f08aa09ba026c1f50eba087a002c1b303ba006401285b10066032c2da8e8300ba07a42e38a710f361db432781930c9616cc2ce88e1024e229c2ef8d5b1066137c3798069123e20d439f875b000a013421a83f7025a249c5e080b30f86374407581d113fd013626f837114e209fc1ed855f0ade0e5c5268967009a06747f08d6b0a1101364078c39188630dc68d80a30a1218c40f881ef175e01ac6c6400589be0dc4419883514e2238423b847108ca09fc1ed855f0ade0e5c5268967038208bc4988317062208a400281b9029206fc0ce804d19822edc23a422989be0dc43f687e306ea2e040758def045108be26f837118e631ec68d8def0a1208a60ce880e83831194238806b06360c5411441b383ba006401285b10066032c2da8e8300ba07a42e38a710f361db432781930c9616cc2ce88e1024e1a7434d875d036601ac03b85df038211dc238846506360c541ed8229926239443f1421f8b1616240078833116203820e0c19b0e0a006453888e1114e177c41984df106a070413f83f7025a0eec5e1826f1bca06dc0f741c189be066c382829d07b607040f781bb043e203c61c8d1b1ba208ec500894d0fd9087e30c825d0475070658e8de51a3630ec11d8619101d06ce47081c1036507a631685d91ab506ce3be870514e2066c0f98de5178606cc13f84d7025906ce53881f31bca30ec407829d0f960f9c6e684df106a0dc40d941c194e211dc14583e704fe07041ed41dd8d5600920e0c46508e21dfc0cd870509be0dc40e0880f0ac631f449883170622077439d87ed1a0235ac11d41dd8372052437681ec838330e46218d1b014608ec25781ec80bb00942da8e830b6616c42ce80cb00662384093801900c6029c63c85dd0bb602dc316876d0b8e1e6c3d588a70bbe29c426f8833106a21141b8805d0e0a066c0ba827f03661174238847d08ca271470e896715121f2c0ee89d1139a203c5a38db5187634b4415887905c221920d9c8e103e62c746f28d1b187608ec40786190e3905d623b812d1bce07ca02ec127004a16cc2da8e830196176c2ef85b10c5a1e6c3d584df0b8e1db4053801906e200cc4538833106a29c463c80b700c623840ba805d04fe11dc0968bc117862f146e88de51c1a27fc50089310e96223c40581f11eb2070463f895280bb05d409380250b6616d474180cb0bb6177c2d8862d0f361eac26f85c70eda029c00c83710066229c419883514e231e405b806311c201740d989ff140207a413f801914e211dc21a87110df20b945c9857b190e254a0f4c69105ca274c0f4827f08ee04b42bd8bc312a63cfc63f832310f22f2a0f4c88f08fa378449841b3998638c4096827e80bb05d401285b51d06032c2ed85b30066229c4198845106a029c00c85df0b6218b43cd87ab09be171c53881270eda177463c806311c2249c0f4821f0df206cc4e782ff12ce387c4e28aa900b906ce05b81d1172627fc17f8cc312ce38c470f89c5201a01762ae86530ad601720bac127004a16cc2da8e830196176c2ef85b10c5a1e6c3d584df0b8e1db4053801906e200cc4538833108a20d45388c79016e1774031859d11c205d40ce81b3124e087c37c81dd139e07420eec9ff05fe330c4b38e311c3e2714120856c83a32e4c64384b116e6) (ReplayFast.packedGroup 6 0x196430e8e5d0fca064c2ca8329001e018422581d2836717f43ef8656835f015c22e8069154601b428a801914ce2a7c0268005105e20c42ff86570caa39743ef87e50b2a170c006805500be08741b1890f07ae155c5e28d23115222b470680f392621404446837480af00640368a6700d22a8c28a81b305920d8c54f84d30aaa2f147068bc31bca2efc6ec8bc11e0e0a7c4178293009a00140d78d55068623c4446805702b2195c32c85ed0bfa164c079804b1f223f8464f85d50ba20a020d7ca9f0526013408e8e83031e0cdc19c805f109a213c16386550cb206bc3108e5d102e1b1a1a1c01900da299c0348aa30a2a06cc1648363053e35544788235119d0b260d98069154601b428a801914ce2a7c149804d000a018c0c588c9011a0c5c05b86011cba1f944098819102e1954316859d0b8615cc360886d1c3a15fc4468713058b175c5f280a31c623c342618552853f06cc0348aa300da145400c8a67153e00141b184d30aaa2efc6ec829f05a20b146aa88f10592223402b42d1809a056432b86591e22003a02bc7b91032205c02b42c586c60a4c551804d1d06063c16283371066017c2ff8654859300640368a6700d22a8c28a81b306c60b4454f42c58b820ce417c865900c20b4c3f2840503a50a7e00c806d14ce01a4551851503660d8c54f84d30aaa2f147068bbf1c360014008811d1aaa23c414f82c505aa0cd2162c01907660eb40a48145068234b449888830cf10a7e036801911e2047453380691546145454f84d30aaa2f147068bc31bca2f0478381b305260014150803701e608d40258fe106ee220c43b85d50ba20d045b082819e1a11b425340f3809a001400c87a50c5a17f4498888d1b022a4c0ff80f31c3906ce0348aa300da145400c8a67153e04c465c8163030a0624478833905823c845df8e1b07660b5419b406d80d22a7c1498aa3009a00143f58317053e01b465c816303120b1414086510bfe0b24802804d106606cc2e387a5103e136a0d9c019036634e2164c5fd00321fac37988211b02223453c847b04122f0c52789b312ce294469284b90a82113c19b4281858a01b40c1815d02c632e403487eb062e2a7c14980050c860a042cb82c9068600e2140c2c500da06240c18163197201a454f87eb062e0a7c2698aa3009a00641b087a50502370404b43618c5a00dc19c42c580d22a8c03681630a2206240c1815d19722a7c3f58317053e134c026800508ba153c5e08bc31ba2293c0938281058a190c316803706c216f41cc43618b860c6e4388332858b11743f5804d000a006432885fd0bfe235c5418d390de636044468a791366259c5288d25088e279c28d41cf8896073a140c7eb00321db42e387a5103e29cc26d89ff1066272c2ff836d0ca1049e41682c9073101b603487eb009a195c31180690fd6056402686570bfe2e3c2fe8593153e0c5c14f84d300320a4c55180051aaa1444093800f00220c6c1b082a105920b14419885110da16f42e388d71506360c6928a790e2611ec10489e717822efc5e1840b1e0e379452784331fc20ddc1408d11068201b456087e3128a20aa1b0ca9f052600e42318833068720b42e183350d2a0c1420281b086371fac0ac800f0326013432b85ff171e17f42c9800500320cb401c842303621a543cf86b90b8634e441681b391ae2a0a093c0690fd60c5c6aa804d0cae17fc5c785fd153e0a7c269801905262a8c002803b0b8216fc419869b106a06cc34e8f21119e21245e08bc3178a149c68d8f071ba23794706845d1fc2049c4768ec31a5a03f403c86fd1ce10566026815702b10c5e026818502b2232214fc3e3024601a454f82931546013400280191aaa0d8c288813119720044160833908ba0c5c53c871305de0a7c5df8bc30346293c663826504ce34444a38ec8862f1fac54388d51a2a177c460897f0d6e27ac692429f88ba00644468a790e260bbc5e08bc3178a37445278e0d13661b5449888e711da23546b684d7053e1d046f6422f8c022322045c9590111013600280190cfa0c6c0028019011608bc448888d009a219c41683170f3e207c40e8e251c3e12344b24317953e2a8c14b831b000a0064045822f11222234026886910ce21ac4908925105a20c418b8c8f070e27b41a188190bc6232410e836106c60d942808375138a11cc1c0c42d12c90dd62428d150a9212f21b1c1230c250d8646482931546006434a8363138a12140e980611d060d840c94363803226f419b836191ae0f8a1a1c31b000a0064045822f111a0134433882d1062208c70f86451cba1b0431688d702450c6e0028019011608bc446804d10d2219c3d28a93062e0e1c41180f31c3d0c5e0028019011608bc448804d10d632e43248183030a062418ac62d006e0cca17fcaa511a908be1178069153d08d626a8234845f0134490892511c2006411782ff04510c4600c82ff8a260b4626982358a521552025c4df040a0cf48174047808e16bc36986d91471011e0258047076508be0268921124a238411488d5003214a40eec5130a65013600280190cfa2a8c00280190cfa0a5c034804c809f1abc11f404d809a006402784810965072610387450479013e54f804d0116013c47080050032135c0ee80e31d06048c01d824117822f145e38d1b1e0e38341bf8931054222442e885cb03920bc406041c990ee))) (q (q (ReplayFast.packedGroup 6 0x37645e08dd1038e01340d781b302ae01846c0815883a71c240cd81f282b300645398005006e22445f48515010611dc19182d5064a01345c981590f72074c51c844110c234d20e9c47706460b541928a7311e223a469e8129054e20fc1e889fb1d7e3aac81d8355086615120acc005003200dc4488be9010601340ac86570cb217fc2c9893111e223a450e8d3d0d3620d409482a7107e0b441e881f513f600a4755903b0d8e0d54219905e839f2a8c01b800501060a5c23b8019112203ac53984d7025a2f0c79f8323064a2f147068a4f17c637945e08dd11a36071c02681af171e167449881cf03a61c4c7c589b50bae01e424841d38fd62a1c0ff41cf90ba081c3bc89ff14023dec11d89d7083620fc6128f9f18d2241a0e3caa3052e03ac26b801914e600dc0028293036311dc041812d0dfa06f46f441af81d60a5c26b801914e6001401b88910262058465c81630096025c0088bc1177e2f147838dd10346386c706815d060e23c447681af0d2201bc0368205040606c45608cb51f5501b6036875e83630814101822d158234b44158c35036101be03782d9038e168456741b199662dd44f0819f13f6252c5a341af8032058c01b8005112203ac14b8a730262058465c804b012e2efc5e28e0d060e23c40d18011035e1de43c580cb04ce09941018631052506be00c8163006e001444880eb052e29cc0b08cb90096025c5e08bc51c1a0c1c47688f102ba2f0c6f28dd1002206bc1018207040a135c50089ff072a1a8438484770a6106be0b18019006e001444880eb052e29cc26b813102c2012c04b8bc1177e2f14706830711e2068c6e882650e3628044ff86af0e96032a0aec8e7126103ae14b804d0f4a06bc0d88037000a0a4c041847702ba006444888d509a603ac07e83730ab232945e18de51e7e0c9419182a3054e073c38981f303e230140cd804919c9073e46a8037000a0a4c0418019112211dc26987a5009a06bc0d8855917863cfc19282a705460c8c5df81a302ba0dcc63e89311a46233c419885101fa03ac0d98a931b022a8c0ff8d390f7223c428a88e3198e34f40228af702a106c600c8a5514ce29e43f581fe835f00dc0028293010611dc0ae8019112204c465c81630096004446a84d301d6153c5df8bc31c363cfc1929025054e239c76d415d82ba134c46a415d91aa00dc00c8005112205740988cb902c6012c008829308ee020c2a78bc1177e2f0c7838e1b1e7e31241bd832307363b6a0aec293009a06cc01b8019000a06bc0ae8aa2835f00dc002808308ee00643d288911b022a4c5518d391046348c4678a670a2a1ee41908c491dda20cc09682a310a22f045df8bc3178a3c1c0d18f3f1c1a0dec66383231262227c06180451d6905760418477112229e4389812d09ce05d45e08bc30336065c68d8f071bca3cfc5278c35048a07c45578323180a26cc0dc87ed0b022554430823d18fe1d0c5ab8dfb0ab62b6c0a282ec82af001400c803711220134071811d1d06048c65c829709a6062c149818f08ee020c079815714f21c4c09684e702ea2f045e1819b032e3c1c6f28f3f17c6293c61a82cf180a16744aa8fdb0bad055e00c804d006e001444880e30246047465c829709a60a4c0c7808301e61e9423b8aa3036604446c08a931a72299c0968bc31e7e0c8c16a812711e208ca093cd23096903ce23b8a73025a2f045e18bc51e0e3cfc706837b064624c419d82d507363aaa036c6d704c900de01b822880d324f410b89fb0e8a278202bc1b903e1012e0b0851102c500e61238b34806f0134002801900d22a8c1498a9f00da299c28a805708ba00e40988cb902ae058c0ae8183030a062409388f1039e155c5e08bbf17862f146e881a31c36293c70685a307660ec416a833b0096190c07985bd0666171c01b862c81e720cc2e18699043a0c5400c8a670a2a11742ab8bc51c1a23c43d288a901e62302025c04b106617fc40888130ca1012e16a801911e2117453381af1022186c02541af8032299c3b685c70f4a207440984d70de2301c4c2888d00c31c4c7f3404b803218b42fe8647126222344398d811372208a01cc05708ba01a4551806d0a2a0064533804d000a00e432a86590bfe18043dc8e5d1032205c4648557177e2f146ec8e0d053e00641eb832911e240a44b3893110e62234419895d1c3d00e6030805708ba01a4551806d0a2a00645338a9f052600140d7818f07c606441eb832d0aae134c4788bc117862f147838de51c1a074c01c85bf0b8e18b42ff88331fc224c446785d50ba2012c7864039800a170c34a87e502b2003c01c84230361074e0d783e3009a01a40d9806d153e001400c8831105a17042de81d30d36235c4c841af80c201a40d785c10b7a3a0c2e38193045e18b20d7c061009a01a400281af10660a0418b8657053f188c0c942818fca170c02a805f10920cca0d7c04d000a20bc2ff86570fca204c2e1862d0012015402f890f0245018602b806d00d201340028019050223240308363105e20c42ff81af0cae19544788e5d0fca0f5c2ca85c300be243a140c57300ae11740348aa300da145400c8a67153e0a4c0268005001a02dc300811102b2195472e87e51032205c2ce86c10b8621b470f888d0e26074c0c980630589074e00c888d14ce0f8c1eb88f10621018602681b305262a8c46485930caa) (ReplayFast.packedGroup 6 0x4b46eb8bc11216362468d8dd1106a0dd411f8a0107923d8216ec71105a61bcc387820f0a72152407087050aba16d408c82dd0ab61e0426a80e30ae6151c1f8812d1782346c7838d571ba208f41bf861714020a9c3a883c912a50b4e37987110e1e083c29c854901c2008c2ae85b5001e034406985b304da158c2f5840507e2046414e805b0ad6382c8008cf705a60e622b5c90b1232213c1cc45638e1e09b420280a68abb156c2f485e1013a3e4c4238833121622ac32a455b804622bc2f4809d1ae622dc48883891d8219522a4ca5514ea29a453e88af1ae6230c4bf85851ea914ee05385ea89cb118480743c989ca321a070c539041e1c3c38886f3080a071c40580e1152214ec4578dbb004632e42f485e10792029c2ab8bbf1bb215244ac89570b3515265488e1d1c3e15344b3844d0816107c18089cb146a290479243018bc2285446186bb1ea90386202870f0e22071c406820f0de6135407080a704da04b45e08dd1140224ec70e8e1f089a0c042f081910a8f375c423890a8a77071c20283df1b250f2628885131d610c062d885b30c5e36240c88dd6837f04041e440e1841e1354202870f0e22071c0118cb91016203429c87050de617ac2f481930b3a16d42d885b307e20f7c007826d025a0c0405b8bc1177e2f1c7838dd1034628044ff893b1c3a387c2a6844d081618bc2068d89108e20cc30488ad1e2e038439481bf0402098c0dd8b0913ae3af408086308a73071c00c45378c5217aa10cc5b30b6216d43cd80330c5a16242c3858b10661a6c00788a90432180c326876a8a67001400c8dcd00061842298c5e1005a311c2968ecb0c362452295c52d1d962452293c61d16fd147e70485fd0bfe2e4400285b10b6616d42ed879b0d3620cc05588450a3b00a4363451b91d6239469e441d90f2107228bc3fb030a36ba27bcc830bc1083e0e3820e89d704040778d2c89cb1c1437c8b9288af115c437830489c30e642d985e489b7029c161833889b309fc14381c7052d134643c888510550a4628b8d3a84f709ec14844af895e0d4a262c9e10bf62fbc65944b9838e2582064c0c906a112de44789df195e308c6128ba9128615f4633415184c6099c1018150896b0d44257cb771969129e0e3828689230c641bf40938126045a245c09d0bcd1216459865089070d0447383b0832b3c1c68d823f06fe0654150843088eb081411b4473827204cc69644718c0218b2237cab9001e05b43404093812602d214ac42d0bbd09ee14a827a88d7161c316446597fe3972231c8f5207d117e6fd8ae088b73e7c191445591c223c474a4035806a0d4a228c88f1e15113e50a88a913e110d65078e1e87bb131c11e823f040e0f72217ce5d104510b6490801b124910a64ab8e1c82a71364235855902a62ab216ec2dd0496066403984d90032040c2148bc11a363c1c11f87830e622ab405383f11e5910ae1ef8dd7122e1f1c48c42dd80e6136400c810305ba10ac1f983f108da15641518f0088570c540da42dd80321e340cc807309b2040c125846d05ba1562039c073085610b418a8b00885b0fac39888c71ab21642215c073084712945804073880a01ca20dc40504ed01ce33180e900e510663518a00882f0cc419c84570f5d0ae624b82b883a329640e8403994be00e2207cbf70d1110265fd8688862b00dc18a44058d062b421ffc8df105e236a1fbc547081215220d0c4d7034103ce26a80f281671e1405943ed94ae409a078c0f100310fa60728d2a8227295c08943e794ae22e217dca7f05f508d653982348613295c7f341d780b20c2203dc07b03ad0d2653f834887b71a645af43c38eb228b21dbc00920f90ed65438f7c874f391400c428187e20a02037c14900dd05fe26f817e873b03ec58f439594b2301a1c9ca5917d1014e28f8052871b01f481c4387911e0e721bcc7c708dd0dd652d8ff086e713547594365924e20221b0c9271189016e02d8272868729b466b40b194e202c20bdc0dd02f500de0748036838f1a0c0e3432d89a237f2194c3571bfd0c5e16a822991e208a201bc6710ce6199c01b43158cba0062188c08515350c1e25b83c285a314442ab42cf93c20b265b08cb0845b0a4c11681c78cd6071a163c7f11a4908b61498279045a0fac162c0851f0a006214fc511029e099a119ca7f142902ee11f823b01760852116c3e31a3e125c116823305032a6c69942339a3e125c1168232845f0f8c19c82c1045d08ce1f183390582006432f822f99720e4c0c9422d845a048c33b8292845b08b468f83e30526064c3358cb8845b125c68f83e31ff908a647088ef193a3aaa10ec8d10ce9018628e82d70d4a01820ffce8f1ad6131a026cdcd14a234946c789e313ca279c2a088330d36114402641cf94fe26dc724830e838f19dc00241af83762bb20afc06b029206e416c8ac482b313640abc199047d03ae6da8e4d0d260de42f8815e80c3147423281bb05ae2e7a002c019000a19f401b404d8b7a1bc2022c95b011100de54f8293009a06bc01b879f1cba1fe201bc005052e00dc23b8083003203ac53984d7025a2f0c6f281d311223cfc1918325178a38345df81a31782346c0e38aa3039e14545f480611c0a168c00e80b9008a1b9a030c0eb00320a5c53984d7006e04b45e28e0d000a22440e78be9154611dc0418bc31bca074c5278f3f177e)) (q (ReplayFast.packedGroup 6 0x346c7838dd11c6a1094702823d047e28041018505061600542ef81810cc616f4155439f9a3638d4166813900ca0602187c0190b8e187c18781d086db238447785cf0cad0c3e01b866302de1fda0f4ca7309ae11ec7498bc1178a37447068a011fda3f7c49e84b10226089c1cf41d195461e4c2308d0f03a210ec3d380190f4a29cc26b86250b8e207c149830f11c235c442285e11ab61bac0538e1f111e07a2187c7931a1e171c00c87a514e61e9c26b86250eda207c149830f0a0636ac5e08dd113fe272c1b685e083a310ec3d380190f4a18942e3876d103a00dc002853b0032135c36481d11e9e177a21dc43b052d118601b80188877187c3cf85c7003210b401b86630b620af4328442d8cc639721cfc875126107464778a730a2a1f641208bbf1bb228dc4e789d1178237441ca81a31a360e5c11a85091402223c2688879110a07445b086af129a393411f844301fa099c0a58ac0872f29cc12085150fb223bc6628bbe861f207c00c87a514e6171c3b6829b076a272c23d8e0286170dec4ff8a0111421abc21d8352859b08f411f8e051fb10af615e80330c82186c0e38ad88067001431680330b0e162c434842d0a550af631281c704af171c38c84e280071cdc12b80030a661844453839710d214c212bc737105e162423887ac80071cdc0028257161e0af430080030c5a176c29842578e6e001470482570bd636bc001858713e622ea15ec09f161e11bc30085db0c59095e70485e90bd636bc2d881d70599089e47188e916c100b65c88699123e001400c86950caa19443fa8ecb000205b455c802d001d077e2938654833f25fc4c085c282531fd43f8869b14aa09ec53d830f12b204a45208e1e8253295413d8a7d14f61fc418787f50d3625640948d891c8e292a094ca471c3d01362888a4f17c60b645608be11a5a2d4c02686910b46081c132825f0f721efc3e7874b0e8206dc0dd8ba30a9e2f045e28d1b1c6a08ec11e845f0332076c0ef800506b60c9408185950b5e0af45418839107e175c6028381028616c45cc404d8a22293c6f282d91a5a0134132825f0f7206f40dd86311b1a2e8c2a78bc1178a346c71a823b08be1db43c5877f0f121a9c34f8005180a1f6453f8cff1045013628882d91a5a067c2a78bbf178a386c71a8e0d08be04a47618edb126229f45398a7914ce0e04026866111a904a6288819f0a9e2f1471a845f177e386c5e08f07040a0b646968b750252089c16b830b0fda066412b8add06fe0e7c49d894b128a040c5338088844f0c7c1538802833f14446f282d91a5a2dd45a98c9309a6133c1138ba3198e0b5c0dd819f0ace07bc5ce8e1b104a1b2c5df84b10aae1c2c533897885b30b64035832288bf01f4072818082530c8c09482d71c99095e23b85110a9e2f0c102820300d634b45608b75033e200c3f6830b15ba253c349863104ae099a21ec26504be06f43ed43a59506278c0a18d251492264c3984239838e0a5c11c867b11e223cc3f588e1006e0ab663685c707861cb211cc43d04f623cc4788453038e0a5c03e80e5027e060457f8a4f1e7e379457d81a315fa346c47688e714d611f44478ea3048a0c8c19283a505b20ab43bc82071c0a109412f823909ba3e7c0ef8f8a855b032c7f482ac887b238447988f1087a071c3f5845f0f4a208c01b8c6d1a1e1c644f285fd1a4a292432885b31325117e0e3867b052d10f647884b8884b132c119c2050479073e391830f0f3a1fc44f281cf04650e060e383808757346c783823706fe065c15d4381806e1cc2026c2970fd629fc4118aa31b3a1e844c08e1f1c4a10944ab804c84af00dc36586d704ae11b410282030faa1f1412a87d70daa1ee436483ab05aa10f45e18de505c6117c22e847708f6029c3988a870a76208c70e8225066a212c1c08d9c88bf07c40f78015007e1fb2171c2d708c20b8c0f881ef002a117c043443d9b5636745418d390e6229e417743ab88da001434686c9087a167c7268db507562dcc6448e1b177e36ac2cb443d88c22e545df8b1b087a153a236c4cf033211b40f78de70a9d167e00286910d1a1b247268db516e632d464481770b2a165e6ce859715061cc469c459794f211ec1778bc1177e2f0c7838e1b149e200c4d884d3020634c44aa459589ae1e345398dbf1b5515fe081878d1a363c1c6e8823f047a0dfc0bf8a010ea61abc3328db3169115e647883d719010a0668f828089eb25fc2bf87e70fc213d42bc869a8aff25fc69289e51406360470f407b820201ea2bec0fd02a515ee51b885b146915de01188ba869316dc10e42fb92b629fc6c88d7114960d244f382fa8adb28441a4431b80120b0418d83988ad7029c1eb853b1b5e064c2c48e8305e2243a2b1ca9107be3b4a047c08f094b071c252455d85e2025419b455b91e60ec22a3c74718660bc41c283c08a1f029c7f98362880323ac4728b60811f101404743c985e608721aac4010a1e277c51942dd9b9a29fc65441058c1e17a2070c3cd02da0bc419b83331a2a0b0c1aa86111d55023e379870f011e038438786f3020a071c169c26d01e9083e22c81d5089627120c6cdff1d5619644389036820b1d1c1f180a71aaa17a40c985b3020a32e2070c1c701c1023e04780b481c31014169870f0de61c4410785390a9203842ae85b50ab61e0426a80e302320b742f5853b031a) (ReplayFast.packedGroup 6 0x11454384610e62029c29d8625048507163d28ef8826b198c09a414b9616155209ac019038e04d423080450e622a1c3f588230b8e1e9c2d88d7f053207dc21c413588c201143fd85390e62083c2e38981078616c437882690fed016623085b312421b8a022c53900b2011414b40d7814e366a022c0450eda000c00c88f10a26016400280d7029e1f6409a85c70f4e1e9436484d7072e09045e08bbf1a3637440d18e1b072a0a7c0a390650ab60ecc221804910c225ec6468c9516de001c58b8351188a072a09ac0590776001206bc4e300b3198c001801b008a14e42e384610e3e16c42984045808a14e414b8045000a04d43ec8003029e148c00c88f114ce052c02c80d71dfa2efc0d18e1b1bb21cac14f8291029a156c1d990291cd6031c3a981bd05b6128c0e28c8d1652001c2be821281af01640a581350a720114002800308c2029c6cd859d153e006453387d9029e148c4788f21177e068c70d8bf51bb20a7c2d1855b076618f481481bb037216ec4308bf080b304d40a5801914ce000c02280050fb2053c29188f100b23bf45df81a31c363764395829f0ab60ecc8148e6b0952031c0de84a3114232345b7835080b3011409a800307ee006453380050fb2118429c8731014e0f8c1b18daf1b36016454f800f01aa035c46a85df03ba21c45df83370666376468a83911cd6272c25e414b8a72011414941358a722a8c022c0030032006c229866308c214e439880030a26006c00c88f104fa39f44118277152636ac26b8bc1178a3c1c71a804500fa04d407b9035046a060420e837f1fc204ec6db413588c21cc423085df0b6614c2022c003003614e4230873104ee00642898e7d10462a4c6d58bc11e0e135c02285310b66177c1fc846f01ee0dfc1508399013a120423f404588c2025411140278102045a001c0450a72000c230802715421cc429786630615009e0138045800600b629c8296804f14e42308663004e171c3c985b1043200b2013c431004e000c13d80450a720a3c75090470a0901162308539000631b455087310cc610bc2c3862d0c7e2e42013c53900062a84230873109260f540e88e2519221724636400388c214e43988027008a000c1e385c68007000c29c802708c201140c58a870485011600c81350006011401380050a722a1c2308731002a208c3f387e11de618b445588d7105a2cfa09ac003008a14e40138a9f09ae00645398461150e1cc42ef892312fe1252013c0190a72000c01382ab150e33b2001c01914ce009c28a8003000a1f644778539026a23541df830f177e376451c8967146e118454f81a3028e2f147068bc11e0e2a4c17d82930e62389470f85170a9a256c2058433088e11244988879110a052c19d83c1079606446ad414b8fb20dec1bb80fd0546331c0a58ac12036276c41541358832000c09a83bf09aa006400288ef004e1f64533851508c2090411a8bc1177e3c1c6e881a317ea37647f68a37139a274420e84d117de2ddc0a3835308ea0dec1bb859d0c6603f41518cc706d511d65bb85f906a618f41bd814b210510660018539153d0efe23085390e62029c1df41358006118429c8731004e08b409a8a9f09ae00645338515000a23bc3ec8efd177e376451b89d1139a28e45e28e0d178637945e08dd108ee11840ef806318f202dc78686cf12622154442841d1d9e05f420c41df87a2048c2308ff8826b118429c87310a1d000e33184610a721cc400187a5152604d2001c4310032009c533851509aa15545e08bc51e0e374471a84750006038c1bf8c3505460a940ef811500da21e418c818108e6321c69e89cd072a27ec3c5895280db145453384d50aaa2f04783837f054a30d45e28e0d1c6a2efc0d18d1b046a0e4c474882b1a7a11cc0c080671582080c284806d02f9077e23085390b6a05b464781df043318442c48b7e8007006423a802708c214e400a8003057a0a6423087310a3e118410c8f2b0c5911d6013843108c214e423a848d0a0a0a6405645058a72141228ecc2305663092282c4610c521ab2246c539002a11ba23ac4610e6202043d3811508df118439880f10d5a404c31644318cc611d21dfcff30ad50eee335801884af11845ea846e804f14e45518663004d083e3f78a871045009e230800502de14e43988e7d08ea11fc308858904ae14c4356827d0b6216d432088cf04ee18b4013904710922114095820f019e09bc1ac83bf077612346a284310a0231b223fc4610e6206cc32b86590bfe382430085b10b6616d42c985c70d3620cc007895d0a3911d629c846108fd0bee2698a9e8537052c69641c18d3a12c2044c4b11c9a066c23a404581160704044804514fe29146b8856d0d36260414d8a0505f512be45084ae89c714e455140af9a9e02bc34944dd8966195a265c0c7165d12e647388ed10550d361a6835088e3233c6b8430f85263bf428a81c1011201145228d71061d030e696901b01fa0dfa05cc0c301720dea21dc6cf14710ed65278afe873f419480b8290861f2e5c6c589e71aa50c2e3f58927076a208a15bc2d71dd5074631580158b8e1b243cf87a50f4e1db400c861f0876135c53981d1061e039421682ab04822f045e2839f00290aae00c85c70f4e1e943cf842d14e6135c312861f0eda207c14c881d002a156422e906d1d660adc07485ea802b03943648bc1178a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0c79f8bc11a3611e44478a790116045c02a80511f1a0d846e68a3d02ba20d4137825d040208da03fc0cf000a14e413e807d08c239f4411800308f2006407380e3005229e455288d509a63a842ac9047178a17a471a8181026201fc311826880ff11842d9824300fd033e07384610a72011406785c70c4e16c424587f6819f039c022813d022e038c29c8e7d00320014014800314f2118413e882308f60494541836509ae15645e08f0707f20dfc1508121008a118429c83651cfa016409e8f170fee246c51e81d10142033c137819d03aa112c198413d8a7239f4230816a824b118429c8e7d10460114073800300322a9408a8269024314b404e8dae822b14e473e816f09b9039e29c8e7d00320014014800308c20244447847901ce171c3d285b109ae17a4759806317822f0c7838f3f002a0d6c276811501ee233208ac53908c2171c2d8861f0c4a177c55b8650821717fc48d865081cf000c00c8091111e14e473e8005005229e413e882300fa039c54184d7025a2f1471a8e0d021603dc0bc8181126204c447080f28217118407381b70bbe24840e285e081cf0244002853904fa01f42308e7d10460064014800314f22a9446788d501ee134c0968bc51c6a060409882590bfe20cc2d982bd0cb1024602285391cfa118412c81670a5a02846d74029805204843318539051e118401481150b6a049409080e3012214e4001801914f2039c3998d0f191e04c4296816d1e9237ac7dc40e78052118408a85b50a7211942308029022a16d42f4862300b900a629c8a9f0cc600a429c87a708c239f43ef8e5d055a0aac68780db8b0e18fc2f040bd8032000c53c888f0a2a23bc294849e80530c3c29c828f0122001429c828900fa09dc00c8003111e29e423c80291f7204fc5e18bc51e7e38d470683250302057400e80bd01ce409205ec5390f4e0254002802904ee04fc00c8091051201f40018a791f722f1471a8181111e11e45e18f3f064a007416c8bbf1c361444045810b1f6a02f41d888e1036e159432c409588c214e468785fd006618b42ec86508053000c04884790032001444785390f4e118404a81790052249c0d98d0f10460a24541807d06e62f0c79f832305aa0fbc0b681d70e0100a600c8091000a02540bc82fb000611e453c888f0a721e9c23085150556127c2ff85fd0c022f0c6878f3f10460a24552807d119e0c8c308883305aa0e8c2d9816d1266003c20980290492036c1838220812b0bec29c87a708c202544938a250366343c411808b150605ec09e41b388c214e42fe81b303ae194209ec13d0d3505ee04584610a7228943d380030b0e18b40db88d30cb205b400780290d8e24b420384f102f6092209ec461124e16c427b8658812b14e43d384610006006415585fd1a1e0bfc411409188c2024409e8121022a025433184610a721f7c72e85b51a1e161c2f3413d81220bec29c813d05b60ab629c800500361faa09ec0910a721e9c54f8663026b14e423087df1a1e0114155409185f611840488121022a025433185b5026a1b8c00d813c826b118404a85b502da04d448a4091855a0244187c53905b7198c54f409185f614e42308005003601642ef830f05f6001400d85390f4e1184019809105b50ab629c8a9f0cc614e423082ad061f17f46878044855b14e43d3846100660ab2185ca451ae2294474a89e913d620cc4c6840a8397118446085df12460bcc0e58d6685f714e413b416b8b6a05ac48a40d588c2029c31687bb0f550246230801b0032024437186570b6216d43cd81710c5a03542c385890d36235c454876a85b7024446780591e110ab61f086e30b621e6a048c46101210aae23080c30c5a161c2c58589193a1954301853484d3118400c8657122a16cc24042598186195a121c5ff1b2e195a111c8ab0c5908664f2876a83ef0bc417985c483c700bc1cc41d19e7a02041cc416581be059475541cb879a0d5c71b83cd04b1071623085870b163b2c2968658836f118432d413d98a6373209ac4611e3d03260b6801b02d5030e00c8461057902463f887f50f3611ac34d408b88c219ba022c4610bfe18040508d668007000c29c82970cc6000c29c828308c21cc40228a890fd6208c15685c70a6616c40484003808a118429c8731150e000c04581c4800704d429c8a9f0192134c0018aa30a2200140a7801911e629cc04b823502962f045df8341067e0cf47838e1b027a00840a680c3083904f60018019026a14e40228a87154614440648461000a23cc11a814f153e025c5df8e1b076621645e08dd109a629cc0a58341014e0e2c12188370eda2802064c8d5000604d429c8045150e2a8c2888005029e11841498a9f0e6200644798a73012e135c5e08bbf1786052c68d81a31c36379479f83b3039611dc0a6813d028e41940648f0d00ee0c4c72d804c827b135c00c8a73000a1ee43e787d510461db416680bd1ade3634009871b04a207aa064c019008a04d429c8a9f1546000c04b8bbf0346118414980050e560a7c10381bd03c603243f387e10d361a745d38c1d0e29032629c8135008a11841498a871546000c00c8a9f012e2efc0d18005053e06f40db814f20ca14440a388f31c36072c0a68bc31e7e2fd45e08d1b14e6135c0a5873110461db42e382cd1afe35bc2ce801d0c7a04f445180c916ee13420e5c1350a72) (q (ReplayFast.packedGroup 6 0x4cc014803304f603dc001801914be137c021813d032e08dc102824d02ce2c745908f071c1a302c0ae416783d607b422286ff172505761bd837f05660da209ec005026604e4014803304f603dc001801914be137c021809307d218c46b486ff12d60dec5db8035049d048601484df0006006452f800501ee00cc13d818115fa2bec6458f070346376463d837f198e099c1328931056606f410288e907d90146783837b006a014202ec0050052009c07b8019008a00cc23085390006208c141856114aa15bc4b08a8f0036137c155804300ba018c050809d016e034432b85e307822384308859d05aa20d404f893110ea0244092813516662ce459d8dd91ad233041bd837f1fbe0abc0908ead06d227444d14135806609ec014819709be001407b8003188a08dc3c5825304aa09341e28ccf014607ac4d581ec824b00cc13d8029032e000c00c8875000a03dc26f8043003606042d38afd15f61e2c68d8f071ba2376411b837b06fe08141578369024327344fd80db9332268a048c0030032001404f893110ea00a426f80f7012211cc5a98d3d139a036c59c8b3b1ad233041bf810b93f6250415d40db800a11cc5a9802901ee137c021800301b60aec1bf8d69197e3f7c04940db805200cc13d8003128206644fd8237047e32dc12982550f160762048c029000a00cc13d80f709be010c001818115fa2bfc71a8dd11fbe18c45648e5b012212c204fc029000a00cc13d80f709be010c0018c7318fa31c47068d1b1ba206ac6ec8fdf0302024c0cb823704a609541e24093800a04e4014803304f6000c1f4863101231bfc3eb896b1771017600280330a721184141882312c2011400d85370555014600c88e900520014019827b01ee137c021800306f60dfc02e8237166e2cec5278cc11fbe026c048805080bb001401480f709be00641bf837b11d200cc13d800303ca066402e8091927a0152028c005006609ec032801b0052000c028803500ba08dc59b8b3b149e33044d78a1f13f501760f381db136a326c6528dd11c6627ec5118260806b0814101803480a30014019827b00ca00a4001846903ca078439a82371666068c1308a2f04bd010e7028d4d1fd9009e013809101e60142019c005005200cc04980db1d42042c8238033000611e400c8005111e29e401480430a7201743f58515093e2f0c79f810b00c60c8c16a80db02f2134c5e28e0d17823c1c23080e5013e34fc1148930821714e402e84611cba161c3ef877481b7024c02e853908c239743ef8d0f022e16d45ff409388c214e402e8e5d0fca171c3ef8d0f00860ab406d82aa80bb000c019847900860064002802914f214e4230805d0de61ccc6878cdb0e7e1e4c04a806d09a604b40ba8bc3178a066c0cb8de51c6a3b1c099845e80db17f40028461022e16d414a865080bb00cc01480050086039400184610a7201742e387a50b62135c75982990bd22f140318b0f1c6a060409885e280bb017400180190066223c0218005005229e429c882305322a0c26b8eb3178a3834036809312622384311811481271184049406d808600a4002805d0a72208c54184d701ca006400180331d662f0468d8e05178a383471a8dd11e0e0a644478a7900da05e41bd837f12620cec15288e1021604fc476818100ce174a085c46104ae16d40eb818c80db00640018a7908c214e417b405d80060064019888f0052001402180e508c214e400d810b0b8e1e9400a85b100da045c310805d0bd1042e0218005003600a429c80030032208c14c8aa511aa042c31184b3022b001401484610cae02740668daf0255042e23082ab119e17fc30888330b66095a019c53908c200cc002802900860a6439940f19a46233c41985b317fd00ce01980050052010c14c8461015a14da067c4b30d561b8a013c461004d00ce0218019000a00a4230853901e6033c01985c7002a16c400083f905321b8c0858059015a0742019c04301e6033c022800508c214e400c80330c5a1b8c32b85890b6216cc0eb883301e200041d240f38a721f9415685c70269033e02180050052118429c80510b8e16c414c881a80a3011423080330c5a022c2ed86e2808700640028029000629e429c84611cfa014437987331a1e11ec39f87930bfa025409e80e3022e134c2ac8bc3178a379479f8a4f1c6a033c4478cdb02ea06044d981f10646066c22080430db63aea067c0510a7239f42308d0f0f2602542fe813d022e001400c80cf00b20d941fc80e70a5a02740f140e78a72118468785fd0cae24546e685d90bba212427040cf803200140018a790052118429c80510e6611ec73e8d0f0f2602542fe813d022e134c2ac8bc51c6a2efc70d80e30e7e1bcc1b680cf022a09a428983f9026214b41d98181005e0b541c640cf8032000c53c802908f6134c2ac8bc51c1a091c71a8bc3149e37945e08dd11e0e0dec1bf8fdf126221d403f894100aa07cc0f88181032e010c05c8af480ab01c403282bb00aa2d2a03fc9b113f6273475640559bf60d1c5e5405188c214e407380510b8e18842d887f7013a17a2028c0030032033c44780e701c614e473e8005005229e413e882300fa01fc54184d71d662f1471a8e0d030204c4028817901e623844984051819e001429c827d00fa039c0718019005239f4411807f1506000c26b8eb3178a38d40c081311c1a) (ReplayFast.packedGroup 6 0xe0a013c663000100164b4836e800314e400c8005006600bc0138283055a00043c78038804f006401380330052001413d802f0472000c447853914d60a0c09f85f708bd011600d8282805f00bc25980450a7200bc3d28033151e009c13d80050052118401c87df00aa3a848238d6480ab00bc29c87a508c200e472e8587055618fc56c40398a721e940198a8f08c2208c68785fd0d561942017c03304f6000c013847d0032223c00280290a7229ac01c89610fd6249c297828314a203944b38055005e188c32b811502621bcc7a483b51365015629c803312c21fac00a8095104500e6019827b000a009c03e800308fa00a400c888f14d63a8c02280f709be3e1c77682a70072015402184b10d16089c2fb8f48808b011423085390fbe343c17340458d9a011202ac2451cb23162022c539005e005404a853908c20b9a017c02f08c2045c04e8ce8805f118429c865b011628ec3284027800a00a423085390032009c68787df0f2617f404a803900da3a84017800120a2195c6e688cf007200640028029006609ec01780010a7211840138d0f0fbe1e4c04a806d1d424144073855f12c217f432b8dcd109201142b4833508ae29344e588e1027e038c379800314d6137c02a818115fa2bfc6458f071ba2379463d8fe11d1e27ec49889a71e19015601480270a72118468787df0f26025401c806d09be00640018a6b000a00cc13d802f00023a8482880e70abe25842fe86571b9a21240228569066a115c52689cb00b20c1421982d5106a238409f80e300e201940288b8718e60ebc4988341067e21d475a40519e0e37441bd89fb12821cea017c045004e14e42308d0f0fbe1e4c04a803900da1c64019802900060f54028802f12c20164493852f14a2264c22684fe80a3009c29c84611a1e1f7c0674045804e14e42308d0f0fbe1e4c04a80a10bba02742f1402f8052009c29c84611a1e1f7c3c98095007201b426f80450006006452f803307aa001407185fd0e7e1bcc13d862900a221d444085e50b3a00bc32b88e10c223484424845d09120ccc25082d500ba015403f80911e1a0494742813480ff04cc1a38ee3030101565b0805480bb00a4019827b0006066c7ef81f30146330a02acead096206f43eb824501462eda017c0030032220401480270a72118468787df0f26025401c806d09be0014071873f0de600cc13d8131019a06040958afd15fe00440178d1b1e0e37446f2838706fe3f7c7c0845d05763b1c1228b5302fa1422028c4610a72009c687879300521f7c04a803900da137c02280030032297c01983d50e7e1bcc13d805111c23484498845d18e631d47518dd1149e0172028c019000a009c29c84611a1e1f7c3c98095007201b407185fd0e7e1bcc01480030cae04c4066818102562bfc645802f149e31ec19c839308ba0c22022c0270a72118468787df019e118429c80271a1e17f43c98063000a00cc13d806500e2000c00c8a5f07aa1f7c04a803900da1cfc01484df008a21d4440805100fe195c066812b005e01541c3407f80a2000c00c8045110221d401480270a72118468787df0f26025401c806d09be018c002803304f601940388a5f07aa1cfc3088d211092015622e84890666128416a807f139a01545bc8d691bb232fc7ef89fb1282036a02ac029004e14e42308d0f0fbe1e4c04a803900da137c002803304f601c4071873f0de6000c1bd837f068e01544a0819913f6330c59e80a3047e07bc3c5863080ff00a4013853908c2343c3ef8793012a00e403684df01c600cc13d800310562d845aa8ac1040601fc1d58e4d0a4225b40d7407f8006006452f853908c2343c3ef8793012a038c39f86f3005200cc13d8941033208dc59b8b3b149e33047ef807e80a3006449780458052009c29c84611a1e1f7c3c98095007201b426f80630006006452f803307aa038c39f86f304f601144988c7318ea3c1c527837f05420ce422e848918b226cc02889b480bb0f5413d86111a4220d422e848900fe31644d980518942240a022c029004e14e42308d0f0fbe1e4c04a803900da137c2fe8063000a00cc13d806500e2000c00c8a5f07aa038c39f86f311c2238c32b8131019a04ac017833908ba0c240288c9a807314e40198282804f118429c8045004e171c3f285b11a6e1b8c06184610c4e122a013c4610a72017472e80f1008a118429c805d1cba00cc73e82ad07aa1a7400180190fd6297c07987b9004e059c03180a1013a02dc0688039013e16743258eab1bfe0b542818093110204841e280911992346c09a4121925e0062049c029000a03dc001801914be137c0218121126231cc0498efe824300644718120813f14e472e846117fd024e6398d1b1c1a00a426f80030032297c04f82b3012504860028139005203dc001801914be137c02188e111d219546ff859d0a0604f45998b391676068c6ec8d6919820dec0ae837e807300a4002803304f603dc29c8e7d000600643f58a5f09be010c72e869d055a1ee4230818115fa2bec6458f070346376463d812110ea22045ff864b1bfe140c797826704ca00e420681bd040a238c1f64121800a00a407b84df0032060457e8f0706fe322c63d8aff149e000c52f804312620e4c470809b1bfe140c09041678a72017423086851cb9057628e8b7106a608144e882631f4e340c51a413d800a))) (q (q (ReplayFast.packedGroup 6 0x1c00c8461004e14e400e87a500262a0c55185110002053c149800314f20bbc5df8e1b0ab600cc19f8483034600e45fa80a711e6208c3dc87e70fc2005434d8ef3037a1a742f381a500e900ce46a801d805a00640148007012e2efc0d18039178a38345fa8e1b1782374400088f3029e135c0018a790a22052c2308027014e007411a8483067e091c7ef887516c200cc2f4859d069e12c43ea863c807300a40038001040e1f3c395403388c2009c0038019005200b4288800111e6007411a8033012e2f14706800314f2091c43a8bbf1c36053c241882b15862d8426b8bc11ba23f7c0a5833f052200441d98bc31bca14e43798d0f1e1a1cfc01f84b105d606f4171401d8022001c00c8001005a053c47985110052025c5df8e1b07660b545e28e0d1782374426b800314f2052c2308027014e004c29c83e3052600e43dc87cf0faa007443a8881066e38dc24d843300aa20846d08fdf009101562308027014e0f8c0038019000200b40a788f30a2200a404b8bbf1c360ecc16a8bc109ae000c53c814b178a383429c8293002200e43e787d5003a0cdc71b849b089a111c219888110ea1ee46e880131ab63f7c52980498962272c5b089fb06962aea01cc539004e0a4c1f1800700320004016814f11e614440148097177e386c1d982d5178a38340d18bc109ae000c23080a704ca41941338147040e06f421f80491576363400e887506660bac1508b5915d6337a00ec0070032000c53c800111e624c2009c0070032000c53c800111e600a42898013003a00b43ec814f1f722efc0d18e1b1bb2168c0a39065029a156c0058e6b19ce228425b802f896a277a00ec003002611e400c888f000e144c53c800111e600a426b85290aa1004e00385130032000c53c800111e600a40098011003a134c2a88bbf178a068c70d8dd91c1a091c01687d9029e168c1488e6b19ce120c16489de803b004c46a40158006006453c8007000200a414f82111e41004e0038019000629e4289802909ae009c0088551178637945df8dd91c36068c5e08d1b000223cc29c8aa305260de40a78039072e0a7c2d1800b0a32051c7358ce707660f8c4b681b9157636344e68d05002635ec0d082b515d500460138539000611ec14940078a72009c14b8007002211c40018019003a223c23080070a7200445418027002a062c3d2829308f629e401488d509a615645e18a4f00aa359200ec0070022009c00a8183031e3a0c08888d505e211c40934015800614e40088027000e0a4c23d801914f200a446a84d30ab22f147068bc3149e233c6b88015111e015401781911262061400e40558a722a0c3d280030fc227944118ff71a4900be29c8a830f4a11846878ef30bd5007600180190022005444780070a721e944678d7108c2009c541829308f629e401488d509a615645e18f3f177e068c55180010326018c6e58c7906460c9416a82a71d56243428d88ad01be0d9c281862d003a3bcc3dc8218802b001c29c87a5119e35c454180270002118405383d703260fec2c580d5044633d42a5883310da1792008c003003229e401380010052135c0168055111e3acc5e08bbf178a346c7838dd1034638340088fdf126218e431a88e5002a038c7418c3506fe0dec01d8401054a016401a8b0d169208da00ac0110032009c00084610a72005401783fb02b6162c6e582230c5a235c67a882d0d323e8a017c01900aa00a401684d700063acc5e28e0d14f2223c008893111c2000431a863917863cfc5df81a317823c1c23c8027000e00bc190805d00b20ddc18f833b05aa0f2a02cc0010052006415182a7198e10041154011805200b400c805509ae000c7598bc51c1a2f0c79f8bbf034611e44478a79004e14e409180151262009c091853908c20a4c00380010052238402c813107f60614008858b044618b467a87650fc218d402e8e951042077a02ec503148a10346634059804e0f4409180030032223c230819300c631e419183571ee9015601484d70006006453c8027000e00042308539014e0f5c02a8059124635c42c485eb0f76179439985c500be11ec0ad83330ab23c140c9405980aa006401383d70052135c0018a790a7201640718e8302b60bc41498eab08f60cec35a40598032015401383d708c2029c0018007000214e40c9801507f6162c111862d11ae33d441685170fc220841ed4055804e0f5c23080a7000e14e40e585df11a6343c40b882105e638dc18540078a72009c14b802d000202f4003401d8006006444780290002051c82584510536331a003c055004e007423080a707ae001c0c98e83023a0bc4467890e800f00a4000802d0fb200cc28a8055000604dc5df81a3028e2f0c6f2847b004e118409883fb1afa168c1338011040a18c40dc80070e162b8c0438f0c80ab235400ec539003a009c0168033052e00e601480010fb2137c00c88ef0006145423d8397046a25ac44081e90f163772019c027005f14e4149402d804e138a00ec001003223bc0018a5f0052118429c802707a20a4c27187d9005a145426b847b0aa62f045df8bc31a36068c6ec8de5149e002c51c8a3712da273c4e680130342220418480bd0de6143a009c0031596273c4e880290002138c3ec814700263c3438584b1207636e40cc8aeb003a0422009c0290002138c0a3812300c6004c0c98d6f0262) (ReplayFast.packedGroup 6 0x41e13b801d047a3fb460384a90995037602280d9080a014400d819d04ed036620280510cc6037406c801b1232069206cc6630046101473e852d01b224640ae40d98cc60374202816d08f61b0c02280d909ae0074028851303ba2f045df8bc3178a346c6e88dd91bca38d410b8821013a011400e823f033616b411e80230102003c05b810500c6060409d8fad1a5a118c3a68107185636320b6c60f10350376331840500a2037400d816c81b3101402886630836006c578891901b2198c028841b003610140b6c1a112322bc41de8023030a05e42d98815015605b432c41a5877a06140bc85b31a1e02840b4872682f30ef4011882d02f1037605480dc81b30ef40118185105a16cc687881501f2194439380d9014106863998185877a20b42d9859081bb39f448c816f02b901a60f5841503e101460288065880a418a028c065013a011426b84051516061406e8051122e05dc5e0837300d105de00e8d1b1e0e37447028509084a0dec07b84af02ed014626b801d013a394c0ff8bc1178a346c7838dd11c6a08fc702837b06fe03dc7ef805102ee3d7c5a440dd880a1fbc0c28a8b00ca01143318d8902aa00c413e852d001e039c5c7865709fa181c06e85b10d6e11644c9853d04dd067626b801d013a0dcc5e08bc51a363c1c6e880011c6a08f407e80f71e923eb43a98b2d0cc90616202818482572a2c578407195160f941e9406580ca1014143827680cb01142028a8b04ee0a2423d818509aa15645e08bc51c6a014448b806500d30f646eb4065812a0a2413b8f490cc604c40958b8f0b62086a028c0951e0e0dfc1bd8dd1027e40d475e833f03023d24233806500e232cc5a9806905760ff44a0805114021d140bb4185951605fe33180f482d7183c1b0415d8da20ef2093c31b002901160bf866302ba049c019804515023b141fa840502d505fe0198d08808b049c02281678036106a093c03302ba049c52a8a7b14c6198c48b8dd7022e1fac1dc816682e3399c75f4141811e07c209acc890d2625ac4d981351361049e202803302ba01140ad87a9152e11e4144827700fa198c5788095024e0bbc5df8bc3178a068c6ec8de51e7e38d41228171030204ac0a081bb155e25b45ce86f30e160b7c41187b904c628d451c889d0ea6389a0a0c0450f5200cc54b82770cc62bc40ad828900fa02540ae812705de2f1471a8181025604cc09c8bc31e7e2efc6ec8bc11e0e24640bf8479099a1304726901b16ba0c9418e887d05d9049e2818515024d04ae098814115de1fac5c78657104616cc095417191121ec20aec405051e0116202804502ba00cc33187ef1506362408b826b02cd05760c2815d008a00cc33181708333101c2a04171950636243f582990e66050c34a86990b622e3c328801901b220bc58781710bce00260048014831f066c38581f282bb01140ae818508f200cc331891715061fac0c78af1024e134c281854f178a38d40cc87331046050c3ca85b1116e00620ccc45f0262059a0c2c03320c5049e4938126808b10140ae818500360114531809d0cc6144c24f8bc5006638d413e807d030204c473e8eb702cd01160228185880a00cc0c28663031f24640b78e7d02cd0616331803320c6298c0ae8a970a2a127c5e28e35177e37645e08f07013a246457884d302ff008c6b98851105a16cc07c837f06f603f403182a7030204c423981671a7a1ee444f88a1146d05f62bd8d3c82bb10140ae417b804635cc46181798b6603e20aec03302ba198c0b5cd890fd6008c6b988b7118616cc07c86510032181c050415d80662a5c0ae801b0cc6008c73e852d1d8a24d40b3c6d11ae50576019840502b70f6409eca971da504d641b8954825f21d44408d3c82570f6c68741279506045a092cdff01be22d4050800f200a20ca091c4f309d1048615f83c9066504762d885b307b6343c0a141178fd633445cb8d0f003204562d88142800315fc0004111841a0002084c5490001040e2ca8000820313ac00040ff8602000203dc07b000103f60df800081d703ac00040fb87fe000207cc543000103de0bf800081e70e2400040f196120002077c39d000103b66c9800081cf3e4c00040e59eaa000206dc60d0001035624e8000819f04bc00040cd932e0002061c7b3000102f63da8000813f2374000409d81f2000204ac0fb0001024e30a800081231e24000408b8ef60002043c777000101fe3b7800080eb03bc000406d81da000202ec57500010166080800080ab03fc00040498206000201fc929000100e63308000806719ec000402d8f020002014c7830001009e30b8000803b1e34000401999e6000200ac59b0001004e3e68753146d00460cc866505762d3c5954007952e232c507882280072a6c5784001800214e401382968003000c00c8011111e001c53c800111e6087c0164011804e001c00c800314f20004479802908c214e40088aa30526053c28882ef17822efc5e18bc51a36068c70d8de51c1a00e41d9855b0066134c1488483067e01243798f0d007e004c3ea81ad03de094411b80fd097624c2009c0070032000423080270a7200743d280131546053c47985110526000c53c802905de2efc70d83b300660a442ad833f00222f0c6f280490de63c3401f8d0f13ca205c5e28e0d048e120c5fa81a3002a09940de82010ed617b42b8863c8093)) (q (ReplayFast.packedGroup 6 0x27669e882b172636d437e8aae80d313547768c490aa20a8c5e08bc31e0e3cfc81a8ebd08b5019653184e512da41345e14033810e2e4a00dc96d02160d52003c0e9000d00464f28e47001100367238d24800f004400d8033000e04e2004cd89058d001e0088007006600240328a750036198c6c4809c8013006c0088033000e2954034806514ea003400482990cc63874712897f077a260c0118d890fd615dc422809f104622a427e82251d2a05a40cc84ee801338944bf89811c3a1fbc1078225017a1d6404a8b3f109600240724095804636242968656801b00cc003806500d2006c0088a550156123c1468487092e02543318d890aee039c6eb800d07ea0c0c522835f02d20f2a055c033000e019453a801b0022295404a8663004636243f582990a5a375c27e8155013e211c35680ab065d0256019800714aa05fa034c011000e02c4398401b802200cc003801b14d2092a00dc0110066001c398806514ba025413b82890036056c331802312322b9c0348d73026602aa04ac09500ca03fc0038a5d1425025609d806501fe13e40038a5d006600443988a551046230c0ae86e90c5e219c4368dd701ca17a42cc81fb012a0cba0aec00700ca2974008873114aa284470f40ff800e019452e80330022295407f8a070e62208c3b0813f0dd21a6c4ac8599089e35cc433886d1bae17a40fd854d065d04fe56a85851ac6039207fc00700ca297401980110e62295409f87a11b3a057437580ff12ae03920aec00700ca2974008873114aa10d209fc00700ca2974008873114aa208c50a8959085904ee019800700ca041e52e8d0880cb00cc0324095883e126203ec69712b2041a003c007012a004403e8033150a05fa04ec731150e1fac411821b0f2e16c44c08ca9090a1ada03ec007013a059c0198007012a00442028002800f004403e8007006604e62028137864e29fc27a8d72801300242e240ad8e6229fc3f5882302861e542d8898115aa373416e89e30031001e03e801100662a4400384050cc61cc483181b5004603d40568ae707ea02ac48c80691ae604ce41880f28223166400a400780fa00cc00884050cc61cc40ad8111036a006c1978e7d000d044600887310bd2198c457410b94661d2c51c4107889e15342cc40df822a17a2056c731152602b463b81fb0b3210a407240ad8e622a4c2d885b30b6a357c34d85850b32121c317407d815a106c2028107027e037c01980ad051201f40c08e35178a0a1c2888efc820f02b420d840500660a1c083891700222a1405687310006135424a89810cc6086c69c4107820e006c0854107820e042e056841a820f198c20280df002200cc18880f5015a041c26a85150aaa2f04783837f054e03f41bd8bc51c6a2efc6ec891901ce008c03482891e9204cc239810b106603cc42380ab0d59042e5ba889b09fa34f41a987b913a215ea083c28704e9037e33180ad00661014008824b0e622a6c07a804504ee135400d8e530fd636245e088231ba21db410d89ff139632a206ec4d506fd02b60088033015a101433187311536019407a84d701ba36243f58dd701ce0fd424a8983020e15dc13e800d02d205dc18186571782037c8338554820f135c0968299178214fc6e88d99139603da06ec663006600442028a9b01ea019406e810b003609f206ec663006600442028a9b01ea02b403284d70e62007406e857704fa02dc1208bc11a363c1c6e88111084a0dec5008c0706a61abc5938c1716e1037633180330022101454d80f5015a019426b801d00fa0dc40968bc1178a346c7838dd11c6a08f41bd8181020e301c09c8034815b004401984050cc61cc454d8023010203d402280dd092e02b477d8e251e66115c19a40dd8066004433184051536011412580230e62020400780f50216362468987eb01ce208c14c852d1e9613f430380dd1065042e26f801d003607745e08d1b1e0e3744088823d14023fb43328d311c863d8206ec0bd108e089419786ac81b32a6c022c3d91ee10046022801114de0d0c5358286819305a4194406982d20324007406781be036a008c033002101464e689cf0bf500460328051008a101406c809509aa198c033802300220f6448c80690a2a15545e08d1b1e0e355c1bf837b0542028406e8733015a0a242f5801d098e010c2b98525004d037623d80dc8143028467040dd812a135428a855517823c1c1bd833b06fe0a845e28e35178637945df8dd91ba202dc0b48dff1d5609c42a284070942126c19c80630302091406e82af003e0acc0f981eb0e16096c0dd8ddd2076393444f857b16c103762398b5316ea0d4c41389cd021501a602284d5012a39f40b786570cb213f42da809f001e211c42281650c0e037c6878dff200209dc2f58503003a140409b832b032a2f02008c06701b21014028801b05fa144c00d804509aa02542a88bc11a363c1c6e8837f00d200740008c45047e08f47f68217002101a600d827680cf037423c804501b2135404a840500a20dcc5e08bc31a363c1c6e88f3f06fe03f41bd82a7020e01a400e823d0a12131c6038369006a21f403382e1064501a60288045080a036404a84d508f203741b98bc11a3637445e18de51e0e0dec083851506fe0a9c07e8e63178a38d45df8dd90276025403e8f490d1611cc586806904b606ec72689d1068a05f209dc4050511) (ReplayFast.packedGroup 6 0xb43e585150aaa2f045df8bc71a363c1c6e881a31bde03f44ff8a01101e27344e8808f0d4603bc1bd8e631a62068401ac509047e08f480f8dcf006a0524727403b83aa02dc0b381390a2a011c01b800309aa0114024824117822f0c5e2804302a6346c7838dd11bca142411f823d084a03f41bd837f14021abc60382a7006a00ec6d6806f1b9d00ee23b8083013a21fc0344035867606640b18919006a0da46ff8eab0076214481b4047808e0752028c513003a000c02484d508ee15445e08d1b1e0e374411e8fed0cc9011e05b8139008e07a45e881ed17ce059c00184d5008a01241208bc11a363c1c6ab8dd10a1208fc07e837f01ee280402886af054e160c013404783aa000c09c8515014223c411a80b7008a04e405088f1008e075a050c0a1016f00740b340a1827201140508166816706ec5ca4047910a21e428a800309aa3bf45e08bbf178a3c1c6e88dd91c1a27fc5008395083a02cc023800309aa145477e8bc11ba227fc5e18de5155e05d41968e16816701ac18c810101b9028628a800309aa01241208bc1178a040c68d8f071c1a27344e88509186a0dec1b48879181501ce2da80f3105e03e2022c073008a06740b3802d0ce2071c0538023035e076c0be81a1021a046404785b501f2179442780a10302016e3e5880f0d0e310a022c0730006012400e804502c202ec33881c7014e008c09c81af02fa033c0b480b701a2016c04780d90992416c5e08bc71a363c1c6e88def047a03747f68a01101e085441f87c3166202bc05940d99232400205dc1d5008b0074001804900e602ec33881c70f960a1c0538023035e010c0ed817d053a033c06980d1008a416c5e08bc71a363c1c6e88def047e0374407832d003e0a843db82b8808b008c0ed81af008a24645538eab0cae125c39b82b90b923ccc4e240bb803a000c02480730176148c09c8f2100862f045df8d1b1e0e37446ec823f206a0374500832d0d5e007c41f82bb16962d4c5a88bcb1c462afc64288fd00163d845a440bb80e6000c09c816f0176036408981d682df04e428a801d000601240398103048227344e88bc11a363c1c6e881d7047e142462280dd06f62804196883f06a60aec5a78b708227145423d855317822f0c7188dd11bca293c08940bb9232058c0d980a71ee2008c0e280cf10323c0a039c0030083135426f819c8007000c252804100e6000c33882d28083000c25280730082000c0bc8671014e04144df81e480e7071c001c00300822a6c03940038006059a023c6a302dd000e00188f10272144c02081f509ae00746d5810317822efc5e289cd139e274401b80390702346c6e88e1b1bb238345008931106e043c43c841d16c239045ef8c85008e3d8411d823f00aa02ec10dc15f040634b2087c1d1014e001c04080d7863607ec0ed817c80070104001810f03a9001e00380d68433001c29d4211800e158a107c00709b508360038546840b001c2bc4151800e0542100c007050107ee003874683eb001c11641ed800e103a0f4c0070811079e003842a83cb001c11741e3800e07d2025c0070095030600380c083c3001c63c41df800e0eda0eec007189d076e0038cb883b3001c7e041d7800e0a4a0c1c00703050586003816083ab001c551411f800e047a0e8c00707c5073e00383d0811b001c04640a5800e0292053c007014d06460038190830f001c0c34119800e04620e5c0071b4906260038188838b001c6aa41bf800e347a0dbc007119106ce00383d6835f001c1f841ad800e0a5a0d5c00704fd069600383fa80b7001c02d41a1800e0a120cec0070515066600383de832b001c1f54193800e0fca0c5c007142d06160038b7a82c7001c0b14181800e09ca086c007021905fe0038dca8237001c08d417d800e064a087c167006e05f2070c0070e8e043c46480e082fb001c00e813909ae0104116851507a200e405a81f50482040c03180a71b9631e45e08bbf17862f144e88477016e0d5c6e88dd91bca3cfc7068a011e1a1a8c0b7892f075208a20b7c93110f2221476787d7087502d600387310e8e062c05a4169800e09e2020c04102722a9c0b4816e82f3001c580416f800e108a0b4c1c70083001c55180070272010455381c70845057623d808f1be901060038a9f000e0a4c09c84d70a2a11ec2a98bc1178638c46e88de5149e0104089c15d10f61c4c00e821714020f9c089899903761f5c2e6415d8e26374400e8c5902ba2b32020c007027201040b681691601041600380a7020905b626b801d0a2a11ec2a98bc11ba2085c5e18a4f177e37643ec88fb02da3164089416d8a2a135c23d8553177e37643ec88fb0346051c00e8bc11ba2085c5e18de51c6227fc4e689cf1796317c44b801d042e28041f381131d4e26940dd8aaf176e01dc5d0416990420612020c04102cf001c54f4041800e0a4c09c801d09ae145423d855317822efc5e18e311ba2068c6ec8de5042e059c43a8041022623c400541678272135c00e851508f6154c5e18a4f18b207a2020c007003a0e547f682171fbe3ab45008875025e26940898af70fae002c0de8bb7048a23bc020815082cb2154814415d88d23b820adc06d1a5904ee00380a706660b0c07c4139800e1362099c4071e39042e26a8a5d025903fe7238a7f1b12073c71240e990fe2d82055c01d09ae0b3204fc1bb079d)))) (q (q (ReplayFast.packedGroup 6 0x3c1c0d18e1b1bb200bc02484d300e624043ec814f19ce3e6a039c00500022a5c7628191000205ea029c1bb00a501960cc8ed2805f00040ca80f51da624043ec814f028e28dc1d885a320ca22840174005806e00140eb402b8092131c2848368800b07540058003111e11e400081cd17822f0c5e28d1b1e0e293c7068c59007200ac02484d3155a30d4498822711c63214032870b12aa12c44d78087098e0012032c003001607345e28e0d111e24c40248bc11e0e134c61a8227190a2ab423c8bc3149e316468d800100ca301467e83dc8057000c00581cd17863cfc44784790056238447881cf007a018c0f0817f06460d5c18b403d82c6078c0fd811b00e500ae001800b039a2f1470684fa801706b4005800115323d12005c1c70359000e0058003000219c404f400380060752005c003038e0752001c001001606bc01e8a91000606fc24b8d3280070004005803d152203e400184a502cd000e09c80030002002c01e8a9101f2053c3ec890101c6148c2698f21073e052c5df83410346386c6ec809b053e168c1d98e6b205206ec4ef8861005500f601e8315007a002c0d78001074e3b1201ec03d0272000c07180790342000458c81d680f3002c00080a0807b04e4001800b0002027401e867102cd00f63898523007a2f0c6f2847b035e01e41d38ec50a4600f45df8dd91c36068c48087d9029e0a7c47d809b00de0ecc0dd8d0481f306bc762409d8016000404e8167013f1294050409d8272000c291803d178e37bc0058001013a2a5c3e5808f0052203a04ec0e30272134c024800b0006148c01e8bbf1bb2386c0d18bc11e0e06bc0008ec512021f640a7829f1cd623ec04d806f076606ec1bf809d0566027a071c00b01b30004684401b814e07940fe81048017002c0e381668017002c0e381d68017000c47881390002002c00d804909a63c840e38bc1177e2f145498039006e0e047838dd91c1a001c1bf837b126216c441d834102860e2c3dc81648037002c001801b0f961f64063c03701831cc4087401b8002002c00d845d006e0744053820f06720b040e38a9302221ab200dc139000623c42918557177e37648148003038e259c0058001006e006a037c1451fd1006e05381d11526366c35688d10b0a049a005c139000600dc03788f10a4600f45e28e0d048e2efc6ec800b17823c1c68d80010092134c498837b10ea0d0469e8b611962006c1ee808701222e4a037c06f0fa21f64001813911e2148c01e8bbf1bb2002c5e18de51c3611ec05381d1017e0b541d98131028a052412d817d1b1a07bc0fd86f3010102fe05381d106660b040ed813b017705f405bc5b503f501be001813911e2148c01e8bc51c1a091c5df8dd9205200dc053806f133e24c2037c0030272148c01e8bbf1bb223c4814896d146e068c04d8ce703a2002c5e18de51c362f0468d847b00de0274098814502fa02fc07181ef049a08da04ec3b307620bac45082e480df000c09c8523007a2efc6ec88f1205225b40d1809b1786379470d847b0986133c2f9806f1af235ea04dc149070500ae1758b5b195d000e00184a5013606cc0008163123200ac0d58ee506b205c2015c00101360a1c04e81a103663b9468489191aee058c6b988c305e600ac0b98ebe8143029c0bd409d8006026c14385150f96000468481b3123235dc01484d302ba06fc338817a8137071c0014089837207ba03ac0011b6a04d2022c04902b100ee0d98333008a05f2001c1b3000204f401d8001035a000c01c803702ce029c26980490aaa2f04783837f054201d41c08a93000e02042d985b11abe03040a185c9027d01d601d81ad02ce012426980030aaa2f04783837b06760dfc5e18a4f1a362efc0d9803f03ae075423d808911c2238c49782051d56316416a82710a8a128403a804907ba021c048809b131102260d9803703ae06b423d803b02ce012426980030aaa2f04783837f05420dec5e28e0d177e376468d81d5014e24c4123800b10ea030419c82d504e2126c206806f0fa201a403ac1bb084d01a602483dd011202440348b6080df28e451b88a109560012034cb93068a2d1a01dc0011a1206cc01c8037014e00ec0f1405189e60afc0c281b703660482022c2c10349010e05381b302fa07ec10681730ab900ee0fd811b05e216d409d4003835a14540ea40018002129405b8003008a1354021805117822efc7838dd11c3637644ff8a01139a274401d804902cd00ee000803b120201142898003029a135402380fd1a5a398c69880f11db634f431b89728087000401c80450076144c480800309aa06bc0218a9b00a22f045df8dd11bb2280410b893f078a1f640ea4051800600ec02284d51e2900ee00083150002129401d816703ae00740018049008a1354000810b06e2054c5e08e311a363c1c6e8823d047e03741bd8fed140212a406386af054e301c1a98b71182e16942018ba9034e2c9c3e981c30dfe2eda01dc045000206cc053803b03aa059c0eb816d15361cc4796404780ea0cfc1bd4045800212940d640439bae039c495403b8072000602181810086000c09c84d5008a00ec0168049008e3c545e08bc71a3637440008def170a0dd40478051101e2cac3e18ba8808f010c001813909aa011401d81c70ce200b40b4808f025a2f1c6f7880f04da079a021c00302721354022803b038e) (q (ReplayFast.packedGroup 6 0x7ec03e805f80be208a03ec001014e20743928d0f13ca2854422821d12c60be471b40438002029c0d68a79002a059c0eb847b00860124269855917823c1c1bf82a1007200fc19987eb0396249c0e282f30b620e9432b805187b6034c06d4043835a00540eb80a700a2010c0c188bf11a200ec179883280bf029c40e8d9d069217a200ac1d5002a017c18a807c813b28044ff893f018901f60008da880f7000426a8a6f003a3c840248bc103fe346c7838dd1047e381481a80dd01ee085c196801f057627846538b4a80bf00dc00a404f800213540274015835a005402d805f00de059c038c00109aa11e42888a6f0aa22f04783804701fa2efc70d8dd11a36007402480f7042e07fc0e490351db627840a48cd880df00041e9405f835a144453784fb18fa38c404b8efd0511016e00081ad14de059c26b8eb317822f1470684fb0256013e0248176802b000405380150056013c68e8dd71212212442383990666017c2f2404f835a059c017c00109aa1444537801d1e4201240818235178207fc44088751a363c1c0e49035059d00ae00081ad0a2229bc0388167012e135c00e8bc1177e2f140818dd11c36383410b8039126221d405f82d507660eb40a288a109560d3200ac001035a29bc0b384d7000a075c23d8013009215640bb8bc0802700e4005c001014e072c05b81c4800b350c000c001000a002c4708a191436004c5318a6714ba07546bb8211032a06bc480816700b6075c001c47709a601242a78bc1177e2f0c78381a31e7e01e481a80028017075c0278001005e297400a8a6703aa002c108814f0056059c3ec839f0092134c28a84770a9e2f045df8f070346386c037809b1d1a07e2027c001005e299c083402f802a092c01c800a805700540058001035a299c52e81af1aee35cc4348315000d002e0008005001600ac0098a6714ba059c0eb804f005e0754269804908ee144c2a78bc1177e2f0c78381a31bca3cfc81a805b0106074c03c80030fae1f445c984b10a16222c0744003810601bc04d8003204901e60cb807a80d3020c55785d1056d016e0da873103222b9a015c005002b000452f8a6320c5002e000800b0026299c52e81af0369004e00281ac8017000452a8a5f14ae03e2002c00114d200045308a650495000600a84a50001000e445887f1d6900060ea8015094a075c0008005002a1f640058515000600ac108814f1dfa2efc0d18e1b1bb21cac480829f07620ecc51c8a37002612b40de88a10946277c6018c8c805700e400ac02b0ce20052017ca9102f100560028001005e005439b80a515cd005602d81810006002c01580790a2611dc2ab8bbf1bb200bc002802303b600043e5801511c235cc46185b30e4e196448f87ff0d2a039200ac02f000a008c0ed80011522002c03c85131472259c2c288c3121600546b985b30e4e2dfa02dc003001601a401580790a2611dc2ab8bc71bde2f047838d1b011e00a42698049059608f4407805b170a1c0a03cc02b000a00040e3821080d300ac0008053838e3422017c1c70057002c00280030002075428a802b005e075c23b8efd01062f045df8bc31a363c1c0d18dd91bca3cfc01b8167009e074c2698049036240d402982b70a1600cc1ee4053809240d4001888b10fe014c69e87d11725014e001887f111601bc04d8053146e23dc69e80fd1a59014e43f888b009207246568d8d00f5013e0cc81b4805f00ac0008005152600dc0bc402b80560004002816700a6012400584d303aa2a4c001851503ae3bf45df8dd91c362f0468d8731005e259c0278a390f721f5c411876d047a0f7412a8020809f23844788ae70322375a015c001000a059c02980490016134c0ea8a93000614540eb8efd178a38345e18de5177e37640d18bc11e0e346c23b8731042230d41bd80691262238c4748227005634f43b6808701222bdc41184b10f7206f403c86cf009d01a60058001000a0754001851503ae3bf45e08f0702ce014c02484d304220dfc1bd8aad186a2efc6ec81a31a3611dc43c830d005e259c03c87d70fa202cc034407980920dec0018aad01fa30d451c8cc7146a238c05c84ab06d101d6267815680a700040028a9303ae002c001802f00a63974409859900fa1134279849880e7130c119405395261cc40a185b110461e8446880e4809f07c40358150805f1cc45498ad50b0a397408a80e4800b013c0c08005094a013c0b4804f00160014014800300a6144c37a8bc71bde19c45e18a4f17823c1c68d802f08f2000404782cb015201242698045047a2e14336813480a700143388005005e00040328003094a09b2027c073034202740058515000a1f2c02780030dde2efc6ec8079178e37bc5e18a4f17823c1c029808f101e022c03f809300ea233204ec02f01b101e647e8ce680eb000c0058479099a130403a4073800a000c01780850f96002c014804f0dde2f045e384a50ce2346c7838def01ea203c02484d30e9d013e0028003005e02140008064805f071c002c16703aa00bc002807303ae000c449800b00923ee45e08f071c62134c02e84791786293c68d804f18ae0004041871300a60f7427389b5010e1602002c02f0002001418a807880bb0a9c698805d1819013e3838091009e26d203cc199152e3dc2039c00501b100be0ea8001000a2a5c032800b000614540e68bc1177e) (ReplayFast.packedGroup 6 0x11f444781cf002a0c8c16a8eab06ae00dc0f0803c802b018c0418014802f08c4009806b05d1004e02a815a801706b40008039000e000c53c847b001614441778bc1177e2f0c7838d570346293c009804909a60dec1bf83a1125e005c698884105620acc4da8cc70dfe1c2c0658749010e009a00bc001000e002c009807b150629e428882ef17823c1c02484d306fe3a3c0238bc31bca346c23d8039000612e47618b55002e1bcc37f870b1a722e4c3b68d4a802700e40058037000e008400080a703a200540ed87eb00062384009831b13c6279400c40218072002c01b80070a22040c4e58012802b000400188e101762e3a009c00103a2029c3f5800311c202fc00988210102035c2f4401380023494524886f08ae077c4c9400b8002001c23d8a7900721fac00188e102c6072c32b800b1d5e00dc5e080a70b6216cc02781c5074a2a0c028400b806e002a003c1670002001c01c803e800f0004543800311c2007401c87eb035a29cc26b8007025a2f0401b8dd10e6228044ff893b13963a5452486f70002000c47087eb035a29cc01b81630396013c05a85b5039e078c0c6835703c1001e0008a870006238401c81ad09ae29cc3f5801d000e23b44738511012e040c5e089cb1a363c1c6e88455149228042a084a1006e030402481c91a620b3a003c001150e000c47081ad14e61fac0b181b30cae001c0278bc10416140c6cc8dff11661d94033400780021fac00188e102c6195c0e58a87000e03840f1808d036e067c30386090d6d000e0ea81d7000206b4009802b0042016c28887eb0076059c2698049002a2a1c23b854f17822f0c68d8de51e7e01740568083000601a40e9805f10461db46ce86c907b9017e00086f31b0207c439f81bd01950176269804908ee14442a78bc11e0e40d45df8e1b1a362f0c00e8e0501ba398c75e80fd1fc208fc1538e1503363b6c3188149015634b40788d3d12ee2e7202dc001150e06647b8402183ae0004009802b035a059c00a8a87026e00ec26a8477003a01241b8805b0a22053c2a78bc1177e346c70d8045047a053401087ec80b700040cc8d42807700040ca8bf28057075c0008015035a004c01c8167007600fc00084d3009211dc539801d05523abc0158879110a2f0468d8f071ba2013c7029035059e03da01dc001007200540d68013150e00ec01fc037015900ee000847714e6135c00e812d07022f045e18bc51a3637446f28e0d140227fc498893b10f2221470f8e1d12ce260c24c840d083e108401d805b18fe3d844a9823f04761a8c01f805503de01ac65d405b979622844ea80611cc900fe26b801d14e604b45e08dd11402066c351817480770004066818503f607740f14015802a0752017c001123a261a00ac00100262a1c0d68015035e34740c58bf31a26375c48b89091a3220d44228849007600bc0b3403b892e0802017c049003a053c26a802f0a9e2f045df8d1b1e0e068c03a823f1c0a31141bf819b198e0aec3ea8b6c805f117420b9008802b059c00081ad002a14440098a87005e134c02480370e6208642b98039015a34e46d58103003a1aec05e8bc103fe1cfc68d8f071aae142481a84c5004d00be00a80130072031a00ac0370002004c00a8039015900ae02484d30a0e131c386854e802b059c00081ad002a29cc0d9804f17823abc105803908ba140c3f581630396249c32b80cd006e16cc0924015802600dc003c00103662a1c3988007014e086400a813314890056000800b02ce029c0d980150fce3bdc0fb858f0b1a0ccc19b803b034a35c41c28436802b000405381b310461aec05e86990eb607dc74a8333123a3cf2009c1d5002a00ac44981ad08f2004c01781950332075c38981670106144401f402f806e0052015c013002a00dc0d7401583aa00040098015150606440b381ad03ae11ec015802f00ca065428884d30092153c5e08bbf1e0e386c0bd814f004219a2017c02b035a075c0098a79111e017c15481ce805700040d680151506075c23d8013035e06cc0e880a714f2144426980491ca62f045e18bc500723c1c6f28e0d0fd6011c81a837f1d1e091c4988875025e20ac5aa80170de6037a00bcf0d002e34b415d81b908d900560b381ad002a29bc00984d71d662f1470684fb032a066403881d4803f005c00f81f2802b004c0d780fb03a1004e0ea8167000200545458a8314aa06b4009802f012e2f1470684fb006e00aa009c001002a2a2c01b8001035a005454184d71516295402d801303ae013c23d8e0080b7000400a805b1505005600a81d4808711e43898e60807f012426980030a9e2f045df8bc31c623c1c70d8de500f201740f8825b1db5005600080151dce010c01f805f835a223c53c821e807f059c0eb81ad0086223c53c82a9006e000402180150072033401f87eb0396249c2d985b1031a195c1d2835707b6036a021c001002a062c01b81ad14f2029c021851100be059c0eb82090092134c23d8bc1177e2f0c5e28f071c3637947068fe11d1e0dfc81a824712620a84097887506720ccc5b082d508920ecc24d8149081a34b47268017032e06ec0f5405f800206b4021851114f2075c1778bbf1c36017c01c87ea80bf06b4053801500fa05f409883b305aa017c00081d7014e343c4f28001066e38dc6d0849a80fb029c0fd807d02460e3c17a833280fb))) (q (q (ReplayFast.packedGroup 6 0x1e001800f09a6001a007c0010006002c01081610ff600a400984770032362401d8f2503b201243388155002216c42d98559004622ac6b988331782003c0618847108a346c303823f123e388434d401380160084001800102c21fec33881c702aa029c01181af02fa3b0404a400b8006007400c8287005611ec53d800b010a00840098fb917822f0c7838dd11bca009c00b87bf0f8a007c01b84d5000602bc07e8047158100de00087b91b123b140bd8d73030e1b4200bc00300160064143802b08f629ec0098fb9178637940138bc71bde2efc0d18511003a023c407808b005201fc00b84c100720d745c981bd048a00dc789403980060064143801d002e13040158a7b0016004c7dc8bc71bde023c407807f005211ec5e18de5004e2efc0d1851103762abc133803784c601dc0a28c2e802f000c0058019050e00ac53d80130a2200747dc8bc71bde023c407807f0052022c049847b178637940138bbf03462f04783803901fa0dec0238b2d0c620cf410982628027000c0008019004236240058085002d002e000800300320a1c0d780211b12002c3dc801f014e008c0ed84fd02fa03cc14e811880170004001801d00320a1c010818b09aa00b46c481af005629ec23d808f101e057461c8c430a06141c286851100963c1c6e880a31bfe085c500833b128224fc1158b4716a2002c009837c8017000c00c8287005611ec00e808f0092002a015c003000200640108d89050e00cc23b801d005e144401587b90f7e1f1400f80230022076c77e86570cb22efc2ce85b10b6a16cc0af800f1ae6181c26a869b00720702015c003004200cc00c803f005a00f40228003037a00fc03f802900320a1c0198477003a00bc2888037028200ac0a28149164237945b48bc30132153c2608213185e2cac152840305ae0c7201ec0030032008401f802d00fe022c0198287003a2ea42588b93165600f4260835d00860116031808302f5010e00181bb007e01fc0148019050e00cc23b802f0a22010c302802a807b0064143803308ee007401785110079010e001803300320a1c0178511011e06ec7df8aae807f000c0108019050e00fc3388010807f000c0198019050e00bc288808f1be63bf2008c00300022a1453a81090022247a01ec54f00722efc0d1809a8073153c5e08f07008e03f472d403780060064143803308ee00bc288808f037a3c4c7dd81f08067000400c81af0042344a017c003000200640cc8a8501d900ae001808f03e23eec13140278006023c0358056803b000c00e8019032a0b1200ec01d023e074400c801f014e05f4010802303b500862528002803f19c4001401d8006129c14e80028033071c00140158006001e0e3803a800707540eb81670002001c00e818b003200540158a8b0006007c0108ec5032205ea010c04909a611dc288854f17823c1c81a8bc31e7e379468d80431126020c0dd81bd0a1600cc04383dc803f0004003801d026d000e00080150092006401584d3000e00740c584770a22153c5e08f07206a2efc0d1800311fe053c07e8aad06fe233466382a7037618ec69e821b04bd00760b38001002a00ac26a80190a22000c024801d003e07fc1b8802708ee153c5e08bbf1786346c78381a31c0a011411f8509206a0dec1bf819b0c620e6c1d082a704ce1f2406586d3173a00845a3402b800e0a1a013c01d09be0dc4024814f11fe23e428884770a9e2f045df8d1b1e0e068c7028045047e14241bd837f119a331c0cd863107360a9c3e48b94803f00040038a8b000623840d78dd6803300040038a8b0006238400bc1991bad0056000800715160654037400783ae075400381668027007c15d400b957e016408081a90111001e0d68007001611f4447800314f200e400a88ed006e3ee45e08bbf1786346c79f8a4f05b200ac00b8013009200ba00bc001000e002c447847d14f2000c01c87eb002a00dc7dc8bc3149e00ac79f82d91bca2f046ab8d1b177e144447688e10986133c26b8a83022e00645a38cdf1b6a2f7c00b8c8d097216ac01e86910d1e25f407589af107a009a01ec001184e068c23e803300ee34b410d8145087900ce0c78bb280330004288843303760b5c2a08b9d13ce349a009c0070016223c23e8a79000600e400a80371f722f0c527802b1e7e0b645e08d1b177e23b40098019005f00bc019402b80021fac00188e10eda00745418d390de600aa019c51108fa01d411f823d00e62d1c103820303760b5c6c6896f173900be00087eb08fa000c4708bdf0b5600843b6801d010e02445418b931a721bfc015cd0f136627946934021847e08f40cb821a8033000441a800b000e223c23e801514f23ee45e18f3f05b22efc0d18bc11ba2000c01c87eb006e2384049805500da085c72d804d02622e3c2d885b3074a20ca009c0010016001c447847d002a29e47dc8bc31e7e0b646f28bbf03462f0468d8003007200dc28888e711da3b0c5ef8c27002616ac00c80771a5a086c0a2823d010e10f200cc47d05b2004c12e818f048a00cc11f40158002000c003800b00721fac53c847d11c2072c00a850300420064757402182c6195c0e780c9189a00bc75f81fb01b621c40f186990b86078200ac007001600e453c8efd17863cfc00a801980022f043f5800311c2058c32b81cb14f2013c01b8a830239005600188e102c6) (ReplayFast.packedGroup 4 0x2a010c07b0271006e0278138800f001c010801a806b001c09c802100690036010817a8003000400640098042000400440598002001c01080fe800700840008003000e04a2018c0210061015e168813880ab10440014053810a000a028c001000e10e2026cf210271012e7298138808f00840008d88808b000401089268087001c6f8403f800e0a3201ec007014900ee01080011e4900e600089e4806f000451f40338002062a017c02102c500b63e28002805700044f3402989a604e2013c02d0005009609c8a7b0005008e0588002803b000c53e8138802f008432b4013800e05a2008c1390006001c010802f1ca62f046e88011003e029400987bf0f8a20043518019140205ea009c003004204e4003801f014a00bc0fa8e53006600445df81a3178237447838d1b038e05ec50080fd01de068469886a300e640d40a9803506f500460018007000200840fa880f0f7219c40e380d50e6e008c6c48ae701ce17ac0ed84fd0049003e09c8003000229ec04e400b8342001e00080070042006454681931b51001e00581810006001c26b84d300a5001e0008003000e29ec0108029002611dc005808f003219c400780490ab22f045e18bc71a363c1c6f28a4f1bde2e1411e880f0e9a1f7436b86d5028212444d9400f8002002c00980a902d5)) (q (ReplayFast.packedGroup 3 0x624000801d0046000c003803a8003007402380230006009452a803f00560002003c01d004a008c52a804300a235cc34d886d00720022002c01300320034003801f005e066401e817d001601140188005019e034c0688017006e37fa003c01f000d003600f800d0032001e0ca800700a601ba006c0110032002c0068021006500360058049005201345e08f07206a346c5df81a31ba2006400f803d001a01240148055098e004410b8fdf1cc603f41bd800f005a00d200ac01f007a0032008c0111872310c71880130082002c00a801900360842020c0150096015c02684bf0082117400c80588023005400980110052) (ReplayFast.packedGroup 0 0x3200540138005004a007402380231aee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700251 : (runProg 6 (evenMask 217) (s700251,get4 s700251 0) p700251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h24 h40 h80 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z618,(R Z3184 u54 54),Z618,Z618⟩,⟨(R u25 Z1261 25),Z3699,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1901⟩,⟨⟨Z160,Z2639,Z160,Z160⟩,⟨(R u80 Z812 80),Z3292,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1425,Z3843,Z1425,Z1425⟩,(R u40 Z2049 40)⟩,⟨⟨Z266,Z2807,Z266,Z266⟩,⟨(R Z985 u81 81),Z3395,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1552,Z2234⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3031,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u118 Z1125 118),Z3533,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R Z1735 u33 33),Z2343⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u80 Z2480 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z670 u73 73),Z3223,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u89 Z1316 89),Z3730,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1959⟩,⟨⟨Z183,(R u49 Z2699 49),Z183,Z183⟩,⟨Z883,Z3309,Z883,Z883⟩,⟨Z1447,Z3862,Z1447,Z1447⟩,(R u41 Z2119 41)⟩,⟨⟨Z288,Z2830,Z288,Z288⟩,⟨(R Z1012 u24 24),Z3436,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1572,Z2258⟩,⟨⟨Z478,Z3061,Z478,Z478⟩,⟨Z1164,Z3566,Z1164,Z1164⟩,Z1774,Z2367⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2532 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u80 Z698 80),Z3249,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u25 Z1356 25),Z3763,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z2015⟩,⟨⟨(R u1 Z205 1),(R u118 Z2770 118),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z921,Z3327,Z921,Z921⟩,⟨Z1502,Z3878,Z1502,Z1502⟩,(R u105 Z2151 105)⟩,⟨⟨Z309,Z2959,Z309,Z309⟩,⟨Z1046,Z3462,Z1046,Z1046⟩,Z1600,(R u41 Z2277 41)⟩,⟨⟨Z521,(R Z3099 u116 116),Z521,Z521⟩,⟨Z1195,Z3615,Z1195,Z1195⟩,Z1810,Z2387⟩⟩,⟨⟨⟨Z139,(R u49 Z2590 49),Z139,Z139⟩,⟨(R Z746 u16 16),Z3270,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1400,Z3794,Z1400,Z1400⟩,(R u40 Z2033 40)⟩,⟨⟨Z244,Z2787,Z244,Z244⟩,⟨Z946,Z3351,Z946,Z946⟩,⟨Z1528,Z3907,Z1528,Z1528⟩,(R u105 Z2198 105)⟩,⟨⟨Z335,(R Z2994 u121 121),Z335,Z335⟩,⟨Z1084,Z3506,Z1084,Z1084⟩,(R u80 Z1642 80),(R u105 Z2314 105)⟩,⟨⟨Z573,(R Z3131 u57 57),Z573,Z573⟩,⟨Z1238,Z3651,Z1238,Z1238⟩,(R (R Z1865 u104 104) u116 116),Z2411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u40 Z2437 40),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z628,(R u118 Z3193 118),Z628,Z628⟩,⟨(R u89 Z1277 89),Z3706,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1913⟩,⟨⟨Z165,Z2643,Z165,Z165⟩,⟨(R u80 Z816 80),Z3297,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1431,Z3849,Z1431,Z1431⟩,(R u40 Z2055 40)⟩,⟨⟨Z270,Z2815,Z270,Z270⟩,⟨Z991,Z3413,Z991,Z991⟩,Z1557,Z2238⟩,⟨⟨(R u80 Z387 80),Z3035,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u118 Z1131 118),Z3539,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1750,Z2347⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2495 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z678,Z3228,Z678,Z678⟩,⟨(R u89 Z1321 89),Z3742,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R u118 Z1969 118)⟩,⟨⟨Z187,(R u118 (R u113 Z2712 113) 118),Z187,Z187⟩,⟨Z897,Z3314,Z897,Z897⟩,⟨(R u25 Z1464 25),Z3866,(R u25 Z1464 25),(R u25 Z1464 25)⟩,(R u41 Z2124 41)⟩,⟨⟨Z293,Z2835,Z293,Z293⟩,⟨Z1020,Z3443,Z1020,Z1020⟩,Z1584,Z2262⟩,⟨⟨(R Z484 u9 9),Z3068,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1168,Z3574,Z1168,Z1168⟩,(R Z1786 u33 33),Z2371⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u118 (R u113 Z2555 113) 118),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z722,Z3258,Z722,Z722⟩,⟨(R u89 Z1369 89),Z3769,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z2019⟩,⟨⟨(R u1 Z213 1),(R u118 Z2774 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z925,Z3332,Z925,Z925⟩,⟨Z1509,Z3882,Z1509,Z1509⟩,Z2170⟩,⟨⟨Z317,Z2963,Z317,Z317⟩,⟨Z1056,Z3467,Z1056,Z1056⟩,Z1604,(R u41 Z2287 41)⟩,⟨⟨Z531,(R Z3104 u116 116),Z531,Z531⟩,⟨Z1199,Z3619,Z1199,Z1199⟩,(R u40 Z1823 40),Z2391⟩⟩,⟨⟨⟨Z148,(R u113 Z2613 113),Z148,Z148⟩,⟨(R u80 Z755 80),Z3274,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1404,Z3821,Z1404,Z1404⟩,(R u40 Z2037 40)⟩,⟨⟨Z251,Z2792,Z251,Z251⟩,⟨Z956,Z3361,Z956,Z956⟩,⟨Z1535,Z3911,Z1535,Z1535⟩,(R u105 Z2208 105)⟩,⟨⟨Z342,Z3004,Z342,Z342⟩,⟨(R Z1094 u81 81),Z3512,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u80 Z1649 80),(R u105 Z2321 105)⟩,⟨⟨Z581,Z3145,Z581,Z581⟩,⟨Z1242,Z3663,Z1242,Z1242⟩,(R (R Z1869 u104 104) u116 116),Z2415⟩⟩⟩,⟨⟨⟨⟨Z35,Z2464,Z35,Z35⟩,⟨(R Z640 u9 9),(R u118 Z3202 118),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u25 Z1290 25),Z3716,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1924⟩,⟨⟨Z175,Z2647,Z175,Z175⟩,⟨(R u80 Z820 80),Z3301,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1437,Z3854,Z1437,Z1437⟩,(R u41 Z2090 41)⟩,⟨⟨Z277,Z2819,Z277,Z277⟩,⟨Z998,Z3420,Z998,Z998⟩,Z1561,Z2242⟩,⟨⟨(R u80 Z396 80),(R Z3048 u121 121),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u118 Z1139 118),Z3553,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1754,Z2354⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2511 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z688,Z3232,Z688,Z688⟩,⟨Z1340,Z3753,Z1340,Z1340⟩,(R u40 Z1983 40)⟩,⟨⟨Z191,(R u113 Z2720 113),Z191,Z191⟩,⟨Z901,Z3319,Z901,Z901⟩,⟨(R u89 Z1474 89),Z3870,(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2143⟩,⟨⟨Z300,(R (R Z2862 u24 24) u54 54),Z300,Z300⟩,⟨(R Z1037 u116 116),Z3449,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1589,Z2266⟩,⟨⟨(R Z508 u73 73),Z3075,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R Z1172 u24 24),Z3579,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1796,Z2375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z737,Z3262,Z737,Z737⟩,⟨(R u89 Z1379 89),Z3775,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R Z2024 u104 104)⟩,⟨⟨(R u65 Z226 65),(R u118 Z2778 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z933 u81 81),Z3337,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1513,Z3893,Z1513,Z1513⟩,(R u41 Z2174 41)⟩,⟨⟨Z323,(R Z2967 u57 57),Z323,Z323⟩,⟨(R Z1067 u17 17),Z3493,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1628 u24 24),(R u41 Z2294 41)⟩,⟨⟨(R Z560 u73 73),Z3109,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1230,Z3635,Z1230,Z1230⟩,(R u40 Z1835 40),Z2398⟩⟩,⟨⟨⟨Z152,(R u113 Z2617 113),Z152,Z152⟩,⟨(R u80 Z804 80),Z3278,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1408,Z3826,Z1408,Z1408⟩,(R u40 Z2041 40)⟩,⟨⟨Z258,Z2796,Z258,Z258⟩,⟨Z968,Z3375,Z968,Z968⟩,Z1543,Z2221⟩,⟨⟨Z347,Z3016,Z347,Z347⟩,⟨Z1103,Z3521,Z1103,Z1103⟩,Z1654,Z2332⟩,⟨⟨(R Z590 u16 16),(R Z3157 u121 121),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1246,Z3670,Z1246,Z1246⟩,Z1880,Z2422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u80 Z2471 80),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z653,Z3219,Z653,Z653⟩,⟨(R u25 Z1297 25),Z3724,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1955⟩,⟨⟨Z179,Z2652,Z179,Z179⟩,⟨(R u80 Z824 80),Z3305,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1441,Z3858,Z1441,Z1441⟩,(R u105 Z2106 105)⟩,⟨⟨Z284,Z2823,Z284,Z284⟩,⟨Z1005,Z3430,Z1005,Z1005⟩,Z1568,Z2254⟩,⟨⟨Z471,Z3054,Z471,Z471⟩,⟨Z1160,Z3560,Z1160,Z1160⟩,(R Z1762 u97 97),Z2363⟩⟩,⟨⟨⟨Z87,(R u49 Z2525 49),Z87,Z87⟩,⟨(R Z693 u16 16),Z3236,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u25 Z1345 25),Z3759,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R u40 Z1987 40)⟩,⟨⟨(R u1 Z195 1),(R u118 Z2763 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z906 u17 17),Z3323,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u89 Z1486 89),Z3874,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R u105 Z2147 105)⟩,⟨⟨Z305,(R (R Z2891 u104 104) u116 116),Z305,Z305⟩,⟨(R Z1041 u116 116),Z3455,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1596,Z2272⟩,⟨⟨Z517,Z3085,Z517,Z517⟩,⟨Z1182,Z3593,Z1182,Z1182⟩,Z1800,Z2382⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2579 49),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z741,Z3266,Z741,Z741⟩,⟨(R u89 Z1383 89),Z3782,(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R Z2028 u104 104)⟩,⟨⟨(R u65 Z233 65),(R u118 Z2783 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z942,Z3343,Z942,Z942⟩,⟨Z1517,Z3901,Z1517,Z1517⟩,(R u41 Z2184 41)⟩,⟨⟨Z331,Z2984,Z331,Z331⟩,⟨Z1072,Z3500,Z1072,Z1072⟩,(R (R Z1632 u16 16) u24 24),(R u105 Z2307 105)⟩,⟨⟨Z565,Z3119,Z565,Z565⟩,⟨Z1234,Z3644,Z1234,Z1234⟩,Z1846,Z2402⟩⟩,⟨⟨⟨Z156,Z2635,Z156,Z156⟩,⟨(R u80 Z808 80),Z3282,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1412,Z3830,Z1412,Z1412⟩,(R u40 Z2045 40)⟩,⟨⟨Z262,Z2803,Z262,Z262⟩,⟨Z972,Z3390,Z972,Z972⟩,Z1547,Z2230⟩,⟨⟨Z353,(R Z3020 u57 57),Z353,Z353⟩,⟨(R (R Z1118 u24 24) u54 54),Z3527,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1728,Z2339⟩,⟨⟨(R u80 Z604 80),(R Z3179 u54 54),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1251,Z3690,Z1251,Z1251⟩,(R Z1896 u33 33),Z2427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2433,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z620,(R u118 Z3189 118),Z620,Z620⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3701,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1906⟩,⟨⟨Z161,Z2640,Z161,Z161⟩,⟨(R u80 Z813 80),Z3293,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1427,Z3845,Z1427,Z1427⟩,(R u40 Z2050 40)⟩,⟨⟨Z267,Z2808,Z267,Z267⟩,⟨(R Z986 u81 81),Z3397,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1553,Z2235⟩,⟨⟨(R u80 Z381 80),Z3032,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1126,Z3534,Z1126,Z1126⟩,(R Z1736 u33 33),Z2344⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2482 u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z671,Z3225,Z671,Z671⟩,⟨(R u89 Z1317 89),Z3733,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R u118 Z1960 118)⟩,⟨⟨Z184,(R u49 Z2700 49),Z184,Z184⟩,⟨Z894,Z3310,Z894,Z894⟩,⟨(R u25 Z1452 25),Z3863,(R u25 Z1452 25),(R u25 Z1452 25)⟩,(R u41 Z2120 41)⟩,⟨⟨Z289,Z2831,Z289,Z289⟩,⟨(R Z1014 u24 24),Z3437,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1573,Z2259⟩,⟨⟨(R Z480 u9 9),Z3062,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1165,Z3569,Z1165,Z1165⟩,Z1783,Z2368⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2548 u54 54),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u80 Z700 80),Z3251,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u25 Z1357 25),Z3764,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2016⟩,⟨⟨(R u1 Z206 1),(R u118 Z2771 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z922,Z3328,Z922,Z922⟩,⟨Z1503,Z3879,Z1503,Z1503⟩,(R u105 Z2152 105)⟩,⟨⟨Z310,Z2960,Z310,Z310⟩,⟨Z1050,Z3463,Z1050,Z1050⟩,Z1601,(R u41 Z2281 41)⟩,⟨⟨Z522,(R Z3100 u116 116),Z522,Z522⟩,⟨Z1196,Z3616,Z1196,Z1196⟩,(R Z1815 u97 97),Z2388⟩⟩,⟨⟨⟨Z141,(R u49 Z2591 49),Z141,Z141⟩,⟨(R Z747 u16 16),Z3271,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1401,Z3799,Z1401,Z1401⟩,(R u40 Z2034 40)⟩,⟨⟨Z247,Z2789,Z247,Z247⟩,⟨Z953,Z3352,Z953,Z953⟩,⟨Z1529,Z3908,Z1529,Z1529⟩,(R u105 Z2199 105)⟩,⟨⟨Z336,(R Z2996 u121 121),Z336,Z336⟩,⟨(R Z1090 u81 81),Z3508,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R u80 Z1644 80),(R u105 Z2315 105)⟩,⟨⟨Z574,Z3133,Z574,Z574⟩,⟨Z1239,Z3654,Z1239,Z1239⟩,(R Z1866 u104 104),Z2412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u40 Z2440 40),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z633,(R u118 Z3195 118),Z633,Z633⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3708,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R Z1918 u97 97)⟩,⟨⟨Z172,Z2644,Z172,Z172⟩,⟨(R u80 Z817 80),Z3298,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1433,Z3850,Z1433,Z1433⟩,(R u40 Z2056 40)⟩,⟨⟨Z272,Z2816,Z272,Z272⟩,⟨Z992,Z3415,Z992,Z992⟩,Z1558,Z2239⟩,⟨⟨(R u80 Z390 80),Z3042,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u118 Z1134 118),Z3540,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1751,Z2348⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z679,Z3229,Z679,Z679⟩,⟨(R u89 Z1322 89),Z3745,(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R u118 Z1970 118)⟩,⟨⟨Z188,(R u118 (R u113 Z2713 113) 118),Z188,Z188⟩,⟨Z898,Z3315,Z898,Z898⟩,⟨(R u25 Z1465 25),Z3867,(R u25 Z1465 25),(R u25 Z1465 25)⟩,(R u41 Z2125 41)⟩,⟨⟨Z294,Z2839,Z294,Z294⟩,⟨Z1023,Z3445,Z1023,Z1023⟩,Z1586,Z2263⟩,⟨⟨Z498,Z3072,Z498,Z498⟩,⟨(R Z1169 u24 24),Z3575,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1788 u33 33),Z2372⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2556 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z724,Z3259,Z724,Z724⟩,⟨(R u89 Z1370 89),Z3771,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2020⟩,⟨⟨Z218,(R u118 Z2775 118),Z218,Z218⟩,⟨Z927,Z3333,Z927,Z927⟩,⟨Z1510,Z3884,Z1510,Z1510⟩,(R u41 Z2171 41)⟩,⟨⟨Z318,Z2964,Z318,Z318⟩,⟨Z1057,Z3488,Z1057,Z1057⟩,Z1605,(R u41 Z2288 41)⟩,⟨⟨(R Z536 u9 9),Z3105,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1200,Z3620,Z1200,Z1200⟩,(R u40 Z1824 40),Z2392⟩⟩,⟨⟨⟨Z149,(R u113 Z2614 113),Z149,Z149⟩,⟨(R u80 Z758 80),Z3275,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1405,Z3822,Z1405,Z1405⟩,(R u40 Z2038 40)⟩,⟨⟨Z255,Z2793,Z255,Z255⟩,⟨(R Z960 u17 17),Z3363,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1536,Z3914,Z1536,Z1536⟩,(R u105 Z2210 105)⟩,⟨⟨Z344,Z3005,Z344,Z344⟩,⟨Z1095,Z3514,Z1095,Z1095⟩,Z1650,Z2326⟩,⟨⟨(R Z586 u16 16),Z3147,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1243,Z3665,Z1243,Z1243⟩,(R (R Z1870 u104 104) u116 116),Z2416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u80 Z2465 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z643 u9 9),(R u118 Z3204 118),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u25 Z1291 25),Z3719,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R u40 Z1935 40)⟩,⟨⟨Z176,Z2648,Z176,Z176⟩,⟨(R u80 Z821 80),Z3302,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1438,Z3855,Z1438,Z1438⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z281,Z2820,Z281,Z281⟩,⟨Z999,Z3424,Z999,Z999⟩,Z1562,Z2243⟩,⟨⟨(R Z402 u104 104),(R Z3049 u121 121),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u118 Z1140 118),Z3555,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1755,Z2357⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z689,Z3233,Z689,Z689⟩,⟨Z1341,Z3755,Z1341,Z1341⟩,(R u40 Z1984 40)⟩,⟨⟨Z192,(R u113 Z2724 113),Z192,Z192⟩,⟨Z902,Z3320,Z902,Z902⟩,⟨(R u89 Z1480 89),Z3871,(R u89 Z1480 89),(R u89 Z1480 89)⟩,(R u105 Z2144 105)⟩,⟨⟨Z302,(R u118 Z2868 118),Z302,Z302⟩,⟨(R Z1038 u116 116),Z3451,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1593,Z2267⟩,⟨⟨(R Z509 u73 73),Z3077,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R Z1173 u24 24),Z3582,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1797,Z2379⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u49 Z2576 49),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z738,Z3263,Z738,Z738⟩,⟨(R u89 Z1380 89),Z3776,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z2025 u104 104)⟩,⟨⟨(R u65 Z227 65),(R u118 Z2779 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z934 u81 81),Z3339,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1514,Z3896,Z1514,Z1514⟩,(R u41 Z2181 41)⟩,⟨⟨Z328,(R Z2970 u57 57),Z328,Z328⟩,⟨(R Z1068 u17 17),Z3495,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1629 u16 16),(R u41 Z2295 41)⟩,⟨⟨(R Z561 u73 73),Z3113,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1231,Z3637,Z1231,Z1231⟩,(R u40 Z1836 40),Z2399⟩⟩,⟨⟨⟨Z153,(R Z2626 u116 116),Z153,Z153⟩,⟨(R u80 Z805 80),Z3279,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1409,Z3827,Z1409,Z1409⟩,(R u40 Z2042 40)⟩,⟨⟨Z259,Z2797,Z259,Z259⟩,⟨Z969,Z3376,Z969,Z969⟩,Z1544,Z2223⟩,⟨⟨Z350,Z3017,Z350,Z350⟩,⟨Z1112,Z3522,Z1112,Z1112⟩,Z1712,Z2333⟩,⟨⟨(R Z591 u16 16),Z3158,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1247,Z3672,Z1247,Z1247⟩,(R Z1892 u33 33),Z2423⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2473,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z654,Z3220,Z654,Z654⟩,⟨(R u25 Z1298 25),Z3725,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R u118 Z1956 118)⟩,⟨⟨Z180,Z2681,Z180,Z180⟩,⟨(R u80 Z825 80),Z3306,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1443,Z3859,Z1443,Z1443⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z285,Z2827,Z285,Z285⟩,⟨Z1009,Z3432,Z1009,Z1009⟩,Z1569,Z2255⟩,⟨⟨Z472,Z3055,Z472,Z472⟩,⟨Z1161,Z3561,Z1161,Z1161⟩,(R Z1763 u97 97),Z2364⟩⟩,⟨⟨⟨Z88,(R u49 Z2526 49),Z88,Z88⟩,⟨(R Z694 u16 16),Z3243,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u25 Z1352 25),Z3760,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z1994⟩,⟨⟨(R u1 Z199 1),(R u118 Z2764 118),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z907 u17 17),Z3324,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u89 Z1490 89),Z3875,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u105 Z2148 105)⟩,⟨⟨Z306,Z2946,Z306,Z306⟩,⟨Z1042,Z3456,Z1042,Z1042⟩,Z1597,Z2273⟩,⟨⟨Z518,Z3088,Z518,Z518⟩,⟨Z1183,Z3595,Z1183,Z1183⟩,Z1801,Z2384⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u49 Z2586 49),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z742,Z3267,Z742,Z742⟩,⟨Z1392,Z3783,Z1392,Z1392⟩,Z2029⟩,⟨⟨(R u65 Z237 65),(R u118 Z2784 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z943,Z3345,Z943,Z943⟩,⟨Z1518,Z3902,Z1518,Z1518⟩,(R u41 Z2186 41)⟩,⟨⟨Z332,Z2985,Z332,Z332⟩,⟨Z1076,Z3501,Z1076,Z1076⟩,(R u80 Z1635 80),(R u105 Z2308 105)⟩,⟨⟨Z567,Z3120,Z567,Z567⟩,⟨Z1235,Z3645,Z1235,Z1235⟩,Z1848,Z2403⟩⟩,⟨⟨⟨Z157,Z2636,Z157,Z157⟩,⟨(R u80 Z809 80),Z3283,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1413,Z3831,Z1413,Z1413⟩,(R u40 Z2046 40)⟩,⟨⟨Z263,Z2804,Z263,Z263⟩,⟨Z980,Z3392,Z980,Z980⟩,Z1548,Z2231⟩,⟨⟨Z354,(R Z3023 u57 57),Z354,Z354⟩,⟨(R (R Z1119 u24 24) u54 54),Z3528,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,Z1731,Z2340⟩,⟨⟨(R u80 Z608 80),(R Z3180 u54 54),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1253,Z3691,Z1253,Z1253⟩,(R Z1897 u33 33),Z2428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2434,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z621,Z3191,Z621,Z621⟩,⟨(R u89 Z1272 89),Z3703,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1911⟩,⟨⟨Z163,Z2641,Z163,Z163⟩,⟨(R u80 Z814 80),Z3295,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1429,Z3847,Z1429,Z1429⟩,(R u40 Z2053 40)⟩,⟨⟨Z268,Z2810,Z268,Z268⟩,⟨(R Z988 u81 81),Z3399,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1555,Z2236⟩,⟨⟨(R u80 Z384 80),Z3033,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1127,Z3536,Z1127,Z1127⟩,(R Z1737 u33 33),Z2345⟩⟩,⟨⟨⟨Z61,(R u49 Z2490 49),Z61,Z61⟩,⟨Z676,Z3226,Z676,Z676⟩,⟨(R u89 Z1318 89),Z3735,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R u118 Z1967 118)⟩,⟨⟨Z185,(R Z2705 u54 54),Z185,Z185⟩,⟨Z895,Z3312,Z895,Z895⟩,⟨(R u25 Z1453 25),Z3864,(R u25 Z1453 25),(R u25 Z1453 25)⟩,(R u41 Z2121 41)⟩,⟨⟨Z291,Z2832,Z291,Z291⟩,⟨(R Z1015 u24 24),Z3439,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1581,Z2260⟩,⟨⟨(R Z481 u9 9),Z3066,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1166,Z3570,Z1166,Z1166⟩,Z1784,Z2369⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u118 (R u113 Z2553 113) 118),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z703,Z3253,Z703,Z703⟩,⟨Z1366,Z3765,Z1366,Z1366⟩,Z2017⟩,⟨⟨(R u1 Z207 1),(R u118 Z2772 118),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z923,Z3330,Z923,Z923⟩,⟨Z1504,Z3880,Z1504,Z1504⟩,(R u105 Z2153 105)⟩,⟨⟨Z314,Z2961,Z314,Z314⟩,⟨Z1051,Z3464,Z1051,Z1051⟩,Z1602,(R u41 Z2282 41)⟩,⟨⟨Z529,(R Z3102 u116 116),Z529,Z529⟩,⟨Z1197,Z3617,Z1197,Z1197⟩,(R Z1817 u97 97),Z2389⟩⟩,⟨⟨⟨Z146,Z2600,Z146,Z146⟩,⟨(R Z748 u16 16),Z3272,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1402,Z3803,Z1402,Z1402⟩,(R u40 Z2035 40)⟩,⟨⟨Z249,Z2790,Z249,Z249⟩,⟨Z954,Z3355,Z954,Z954⟩,⟨Z1530,Z3909,Z1530,Z1530⟩,(R u105 Z2200 105)⟩,⟨⟨Z340,(R Z2997 u121 121),Z340,Z340⟩,⟨(R Z1091 u81 81),Z3509,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u80 Z1646 80),(R u105 Z2319 105)⟩,⟨⟨Z579,Z3134,Z579,Z579⟩,⟨Z1240,Z3660,Z1240,Z1240⟩,(R (R Z1867 u104 104) u116 116),Z2413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u40 Z2446 40),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z634,(R u118 Z3199 118),Z634,Z634⟩,⟨Z1288,Z3710,Z1288,Z1288⟩,(R Z1922 u97 97)⟩,⟨⟨Z173,Z2645,Z173,Z173⟩,⟨(R u80 Z818 80),Z3299,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1435,Z3852,Z1435,Z1435⟩,(R u41 Z2085 41)⟩,⟨⟨Z275,Z2817,Z275,Z275⟩,⟨Z993,Z3417,Z993,Z993⟩,Z1559,Z2240⟩,⟨⟨Z391,Z3043,Z391,Z391⟩,⟨(R u118 Z1136 118),Z3542,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1752,Z2349⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2506 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z680,Z3230,Z680,Z680⟩,⟨(R u89 Z1323 89),Z3746,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R Z1972 u104 104)⟩,⟨⟨Z189,(R u118 (R u113 Z2714 113) 118),Z189,Z189⟩,⟨Z899,Z3317,Z899,Z899⟩,⟨(R u25 Z1466 25),Z3868,(R u25 Z1466 25),(R u25 Z1466 25)⟩,(R u41 Z2126 41)⟩,⟨⟨Z297,Z2840,Z297,Z297⟩,⟨Z1026,Z3446,Z1026,Z1026⟩,Z1587,Z2264⟩,⟨⟨Z503,Z3073,Z503,Z503⟩,⟨(R Z1170 u24 24),Z3577,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1789 u33 33),Z2373⟩⟩,⟨⟨⟨Z113,(R u113 Z2557 113),Z113,Z113⟩,⟨Z735,Z3260,Z735,Z735⟩,⟨(R u89 Z1371 89),Z3773,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2021⟩,⟨⟨(R u65 Z221 65),(R u118 Z2776 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z931 u81 81),Z3335,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1511,Z3885,Z1511,Z1511⟩,(R u41 Z2172 41)⟩,⟨⟨Z319,Z2965,Z319,Z319⟩,⟨Z1058,Z3489,Z1058,Z1058⟩,Z1606,(R u41 Z2289 41)⟩,⟨⟨(R Z538 u9 9),Z3107,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1228,Z3632,Z1228,Z1228⟩,Z1828,Z2396⟩⟩,⟨⟨⟨Z150,(R u113 Z2615 113),Z150,Z150⟩,⟨(R u80 Z760 80),Z3276,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1406,Z3823,Z1406,Z1406⟩,(R u40 Z2039 40)⟩,⟨⟨Z256,Z2794,Z256,Z256⟩,⟨(R Z962 u17 17),Z3366,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1537,Z3915,Z1537,Z1537⟩,(R u105 Z2211 105)⟩,⟨⟨Z345,Z3006,Z345,Z345⟩,⟨Z1100,Z3515,Z1100,Z1100⟩,(R u80 Z1651 80),Z2329⟩,⟨⟨(R Z587 u16 16),(R Z3152 u121 121),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1244,Z3666,Z1244,Z1244⟩,Z1871,Z2417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2467,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z644 u9 9),Z3207,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u25 Z1294 25),Z3721,(R u25 Z1294 25),(R u25 Z1294 25)⟩,(R u40 Z1939 40)⟩,⟨⟨Z177,Z2649,Z177,Z177⟩,⟨(R u80 Z822 80),Z3303,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1439,Z3856,Z1439,Z1439⟩,(R u105 Z2101 105)⟩,⟨⟨Z282,Z2821,Z282,Z282⟩,⟨Z1003,Z3427,Z1003,Z1003⟩,Z1563,Z2244⟩,⟨⟨Z459,(R Z3051 u121 121),Z459,Z459⟩,⟨Z1142,Z3557,Z1142,Z1142⟩,Z1756,Z2358⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z690,Z3234,Z690,Z690⟩,⟨(R u25 Z1342 25),Z3756,(R u25 Z1342 25),(R u25 Z1342 25)⟩,(R u40 Z1985 40)⟩,⟨⟨Z193,(R u113 Z2726 113),Z193,Z193⟩,⟨Z903,Z3321,Z903,Z903⟩,⟨(R u89 Z1484 89),Z3872,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R u105 Z2145 105)⟩,⟨⟨Z303,(R u118 Z2870 118),Z303,Z303⟩,⟨(R Z1039 u116 116),Z3452,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1594,Z2268⟩,⟨⟨(R Z510 u73 73),Z3078,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1175,Z3589,Z1175,Z1175⟩,Z1798,Z2380⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u49 Z2577 49),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z739,Z3264,Z739,Z739⟩,⟨(R u89 Z1381 89),Z3778,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z2026 u104 104)⟩,⟨⟨(R u65 Z231 65),(R u118 Z2780 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z936,Z3340,Z936,Z936⟩,⟨Z1515,Z3897,Z1515,Z1515⟩,(R u41 Z2182 41)⟩,⟨⟨Z329,(R Z2971 u57 57),Z329,Z329⟩,⟨Z1070,Z3496,Z1070,Z1070⟩,(R (R Z1630 u16 16) u24 24),Z2300⟩,⟨⟨(R Z562 u73 73),Z3114,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1232,Z3639,Z1232,Z1232⟩,(R u40 Z1837 40),Z2400⟩⟩,⟨⟨⟨Z154,Z2633,Z154,Z154⟩,⟨(R u80 Z806 80),Z3280,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1410,Z3828,Z1410,Z1410⟩,(R u40 Z2043 40)⟩,⟨⟨Z260,Z2801,Z260,Z260⟩,⟨Z970,Z3380,Z970,Z970⟩,Z1545,Z2228⟩,⟨⟨Z351,Z3018,Z351,Z351⟩,⟨(R Z1116 u24 24),Z3524,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1724,Z2337⟩,⟨⟨(R u80 Z596 80),Z3165,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1248,Z3680,Z1248,Z1248⟩,(R Z1893 u33 33),Z2425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u80 Z2474 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z666 u73 73),Z3221,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1314,Z3726,Z1314,Z1314⟩,Z1957⟩,⟨⟨Z181,(R u49 Z2692 49),Z181,Z181⟩,⟨(R u80 Z826 80),Z3307,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1445,Z3860,Z1445,Z1445⟩,Z2117⟩,⟨⟨Z286,Z2828,Z286,Z286⟩,⟨(R Z1010 u24 24),Z3433,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1570,Z2256⟩,⟨⟨Z473,Z3056,Z473,Z473⟩,⟨Z1162,Z3563,Z1162,Z1162⟩,Z1765,Z2365⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2530 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z695 u16 16),Z3246,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u25 Z1353 25),Z3761,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z2003⟩,⟨⟨(R u1 Z200 1),(R u118 Z2768 118),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z908 u17 17),Z3325,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1497,Z3876,Z1497,Z1497⟩,(R u105 Z2149 105)⟩,⟨⟨Z307,Z2957,Z307,Z307⟩,⟨Z1044,Z3458,Z1044,Z1044⟩,Z1598,Z2274⟩,⟨⟨Z519,Z3091,Z519,Z519⟩,⟨Z1186,Z3613,Z1186,Z1186⟩,Z1808,Z2385⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2588 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z743,Z3268,Z743,Z743⟩,⟨Z1394,Z3787,Z1394,Z1394⟩,(R u40 Z2031 40)⟩,⟨⟨(R u65 Z238 65),(R u118 Z2785 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z944,Z3347,Z944,Z944⟩,⟨Z1519,Z3903,Z1519,Z1519⟩,Z2195⟩,⟨⟨Z333,Z2986,Z333,Z333⟩,⟨Z1078,Z3503,Z1078,Z1078⟩,Z1639,(R u105 Z2309 105)⟩,⟨⟨Z568,Z3121,Z568,Z568⟩,⟨Z1236,Z3647,Z1236,Z1236⟩,Z1853,Z2408⟩⟩,⟨⟨⟨Z158,Z2637,Z158,Z158⟩,⟨(R u80 Z810 80),Z3284,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1414,Z3832,Z1414,Z1414⟩,(R u40 Z2047 40)⟩,⟨⟨Z264,Z2805,Z264,Z264⟩,⟨Z981,Z3393,Z981,Z981⟩,Z1550,Z2232⟩,⟨⟨(R u40 Z357 40),(R Z3025 u57 57),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1120 u54 54),Z3530,(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z1732,Z2341⟩,⟨⟨(R u80 Z610 80),Z3181,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u25 Z1256 25),Z3694,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1899,Z2430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2435,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z622,(R u118 Z3192 118),Z622,Z622⟩,⟨(R u89 Z1273 89),Z3704,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1912⟩,⟨⟨Z164,Z2642,Z164,Z164⟩,⟨(R u80 Z815 80),Z3296,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1430,Z3848,Z1430,Z1430⟩,(R u40 Z2054 40)⟩,⟨⟨Z269,Z2813,Z269,Z269⟩,⟨Z989,Z3412,Z989,Z989⟩,Z1556,Z2237⟩,⟨⟨Z385,Z3034,Z385,Z385⟩,⟨(R u118 Z1128 118),Z3538,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1749,Z2346⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2491 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z677,Z3227,Z677,Z677⟩,⟨(R u89 Z1319 89),Z3739,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1968⟩,⟨⟨Z186,(R u118 (R u113 Z2708 113) 118),Z186,Z186⟩,⟨Z896,Z3313,Z896,Z896⟩,⟨(R u25 Z1459 25),Z3865,(R u25 Z1459 25),(R u25 Z1459 25)⟩,(R u41 Z2123 41)⟩,⟨⟨Z292,Z2833,Z292,Z292⟩,⟨Z1018,Z3441,Z1018,Z1018⟩,Z1583,Z2261⟩,⟨⟨(R Z483 u9 9),Z3067,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1167,Z3572,Z1167,Z1167⟩,Z1785,Z2370⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u118 (R u113 Z2554 113) 118),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u80 Z713 80),Z3256,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u89 Z1368 89),Z3767,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z2018⟩,⟨⟨(R u1 Z211 1),(R u118 Z2773 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z924,Z3331,Z924,Z924⟩,⟨Z1508,Z3881,Z1508,Z1508⟩,Z2169⟩,⟨⟨Z315,Z2962,Z315,Z315⟩,⟨Z1052,Z3465,Z1052,Z1052⟩,Z1603,(R u41 Z2283 41)⟩,⟨⟨Z530,(R Z3103 u116 116),Z530,Z530⟩,⟨Z1198,Z3618,Z1198,Z1198⟩,Z1818,Z2390⟩⟩,⟨⟨⟨Z147,(R u113 Z2612 113),Z147,Z147⟩,⟨(R Z749 u16 16),Z3273,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1403,Z3806,Z1403,Z1403⟩,(R u40 Z2036 40)⟩,⟨⟨Z250,Z2791,Z250,Z250⟩,⟨Z955,Z3359,Z955,Z955⟩,⟨Z1534,Z3910,Z1534,Z1534⟩,(R u105 Z2207 105)⟩,⟨⟨Z341,Z2999,Z341,Z341⟩,⟨(R Z1093 u81 81),Z3510,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u80 Z1648 80),(R u105 Z2320 105)⟩,⟨⟨Z580,Z3135,Z580,Z580⟩,⟨Z1241,Z3661,Z1241,Z1241⟩,(R Z1868 u116 116),Z2414⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R Z2458 u16 16),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z639 u9 9),(R u118 Z3201 118),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u25 Z1289 25),Z3713,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R Z1923 u97 97)⟩,⟨⟨Z174,Z2646,Z174,Z174⟩,⟨(R u80 Z819 80),Z3300,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1436,Z3853,Z1436,Z1436⟩,(R u41 Z2086 41)⟩,⟨⟨Z276,Z2818,Z276,Z276⟩,⟨Z997,Z3418,Z997,Z997⟩,Z1560,Z2241⟩,⟨⟨(R u80 Z393 80),Z3045,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1138,Z3543,Z1138,Z1138⟩,Z1753,Z2351⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2507 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z681,Z3231,Z681,Z681⟩,⟨(R u89 Z1324 89),Z3752,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1977⟩,⟨⟨Z190,(R u113 Z2719 113),Z190,Z190⟩,⟨Z900,Z3318,Z900,Z900⟩,⟨Z1471,Z3869,Z1471,Z1471⟩,(R u41 Z2127 41)⟩,⟨⟨Z298,(R u40 Z2846 40),Z298,Z298⟩,⟨Z1032,Z3447,Z1032,Z1032⟩,Z1588,Z2265⟩,⟨⟨(R Z506 u73 73),Z3074,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1171 u24 24),Z3578,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1791 u33 33),Z2374⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2558 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z736,Z3261,Z736,Z736⟩,⟨(R u89 Z1378 89),Z3774,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2022⟩,⟨⟨(R u65 Z225 65),(R u118 Z2777 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z932 u81 81),Z3336,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1512,Z3886,Z1512,Z1512⟩,(R u41 Z2173 41)⟩,⟨⟨Z320,Z2966,Z320,Z320⟩,⟨(R Z1065 u17 17),Z3491,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R (R Z1627 u16 16) u24 24),(R u41 Z2293 41)⟩,⟨⟨(R Z559 u73 73),Z3108,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1229,Z3633,Z1229,Z1229⟩,(R u40 Z1831 40),Z2397⟩⟩,⟨⟨⟨Z151,(R u113 Z2616 113),Z151,Z151⟩,⟨Z776,Z3277,Z776,Z776⟩,⟨Z1407,Z3824,Z1407,Z1407⟩,(R u40 Z2040 40)⟩,⟨⟨Z257,Z2795,Z257,Z257⟩,⟨Z967,Z3372,Z967,Z967⟩,⟨Z1538,Z3916,Z1538,Z1538⟩,(R u105 Z2212 105)⟩,⟨⟨Z346,Z3009,Z346,Z346⟩,⟨Z1101,Z3519,Z1101,Z1101⟩,(R u80 Z1652 80),Z2331⟩,⟨⟨(R Z588 u16 16),(R Z3156 u121 121),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1245,Z3668,Z1245,Z1245⟩,Z1879,Z2418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u80 Z2468 80),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z646,Z3211,Z646,Z646⟩,⟨(R u25 Z1296 25),Z3722,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1949 u54 54)⟩,⟨⟨Z178,Z2651,Z178,Z178⟩,⟨(R u80 Z823 80),Z3304,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1440,Z3857,Z1440,Z1440⟩,(R u105 Z2102 105)⟩,⟨⟨Z283,Z2822,Z283,Z283⟩,⟨Z1004,Z3428,Z1004,Z1004⟩,Z1567,Z2247⟩,⟨⟨Z470,Z3052,Z470,Z470⟩,⟨Z1148,Z3559,Z1148,Z1148⟩,Z1757,Z2359⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u49 Z2524 49),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z692 u16 16),Z3235,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u25 Z1343 25),Z3758,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R u40 Z1986 40)⟩,⟨⟨Z194,(R u118 Z2762 118),Z194,Z194⟩,⟨(R Z904 u17 17),Z3322,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u89 Z1485 89),Z3873,(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R u105 Z2146 105)⟩,⟨⟨Z304,(R u118 Z2881 118),Z304,Z304⟩,⟨(R Z1040 u116 116),Z3454,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1595,Z2269⟩,⟨⟨Z512,Z3081,Z512,Z512⟩,⟨Z1178,Z3591,Z1178,Z1178⟩,Z1799,Z2381⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u49 Z2578 49),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z740,Z3265,Z740,Z740⟩,⟨(R u89 Z1382 89),Z3780,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R Z2027 u104 104)⟩,⟨⟨(R u65 Z232 65),(R u118 Z2782 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z941,Z3341,Z941,Z941⟩,⟨Z1516,Z3898,Z1516,Z1516⟩,(R u41 Z2183 41)⟩,⟨⟨Z330,Z2983,Z330,Z330⟩,⟨Z1071,Z3498,Z1071,Z1071⟩,(R (R Z1631 u16 16) u24 24),(R u105 Z2303 105)⟩,⟨⟨(R Z564 u73 73),Z3115,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1233,Z3641,Z1233,Z1233⟩,Z1842,Z2401⟩⟩,⟨⟨⟨Z155,Z2634,Z155,Z155⟩,⟨(R u80 Z807 80),Z3281,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1411,Z3829,Z1411,Z1411⟩,(R u40 Z2044 40)⟩,⟨⟨Z261,Z2802,Z261,Z261⟩,⟨Z971,Z3388,Z971,Z971⟩,Z1546,Z2229⟩,⟨⟨Z352,Z3019,Z352,Z352⟩,⟨(R (R Z1117 u24 24) u54 54),Z3525,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,Z1725,Z2338⟩,⟨⟨(R u80 Z597 80),Z3168,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1249,Z3689,Z1249,Z1249⟩,(R Z1894 u33 33),Z2426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u80 Z2477 80),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z667 u73 73),Z3222,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u89 Z1315 89),Z3729,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R u118 Z1958 118)⟩,⟨⟨Z182,(R u49 Z2694 49),Z182,Z182⟩,⟨(R u80 Z828 80),Z3308,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1446,Z3861,Z1446,Z1446⟩,(R u41 Z2118 41)⟩,⟨⟨Z287,Z2829,Z287,Z287⟩,⟨(R Z1011 u24 24),Z3434,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1571,Z2257⟩,⟨⟨Z475,Z3060,Z475,Z475⟩,⟨Z1163,Z3564,Z1163,Z1163⟩,Z1770,Z2366⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2531 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z697 u16 16),Z3247,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u25 Z1355 25),Z3762,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z2014⟩,⟨⟨(R u1 Z201 1),(R u118 Z2769 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z920,Z3326,Z920,Z920⟩,⟨Z1500,Z3877,Z1500,Z1500⟩,(R u105 Z2150 105)⟩,⟨⟨Z308,Z2958,Z308,Z308⟩,⟨Z1045,Z3460,Z1045,Z1045⟩,Z1599,Z2276⟩,⟨⟨Z520,Z3097,Z520,Z520⟩,⟨Z1192,Z3614,Z1192,Z1192⟩,Z1809,Z2386⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2589 49),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z745 u16 16),Z3269,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1399,Z3793,Z1399,Z1399⟩,(R u40 Z2032 40)⟩,⟨⟨(R u65 Z239 65),(R u118 Z2786 118),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z945,Z3349,Z945,Z945⟩,⟨Z1520,Z3904,Z1520,Z1520⟩,(R u105 Z2197 105)⟩,⟨⟨Z334,Z2988,Z334,Z334⟩,⟨Z1082,Z3505,Z1082,Z1082⟩,(R u80 Z1640 80),(R u105 Z2313 105)⟩,⟨⟨Z569,(R Z3130 u57 57),Z569,Z569⟩,⟨Z1237,Z3649,Z1237,Z1237⟩,Z1859,Z2410⟩⟩,⟨⟨⟨Z159,Z2638,Z159,Z159⟩,⟨(R u80 Z811 80),Z3291,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1416,Z3842,Z1416,Z1416⟩,(R u40 Z2048 40)⟩,⟨⟨Z265,Z2806,Z265,Z265⟩,⟨(R Z983 u81 81),Z3394,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1551,Z2233⟩,⟨⟨(R u40 Z366 40),Z3030,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1121 u24 24) u54 54),Z3531,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,(R Z1734 u33 33),Z2342⟩,⟨⟨Z615,(R Z3182 u54 54),Z615,Z615⟩,⟨(R u25 Z1257 25),Z3697,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1900,Z2431⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700251 ok700251)
