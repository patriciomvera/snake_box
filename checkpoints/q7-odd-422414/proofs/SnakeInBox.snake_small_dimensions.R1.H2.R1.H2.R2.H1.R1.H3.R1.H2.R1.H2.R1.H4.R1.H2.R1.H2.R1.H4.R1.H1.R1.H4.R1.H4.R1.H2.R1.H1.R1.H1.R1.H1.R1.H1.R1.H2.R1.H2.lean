import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2398169 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10200989720) (lf 90119) (lf 90119)) (lf 7046897705) (lf 12322848423588720590862) (lf 64329148555347)) (node (node (lf 112710479126669) (lf 16107044910) (lf 112710479126669) (lf 112710479126669)) (lf 91882494582086001678942224) (lf 52232775720983) (lf 3195139)) (node (node (lf 47830433718279) (lf 136354475212896) (lf 47830433718279) (lf 47830433718279)) (lf 136351858458792) (lf 123709890928797) (lf 3506491)) (node (lf 1319067) (lf 963883583378350214) (lf 108807456308923179341512744) (lf 3309929))) (node (node (node (lf 4765048839) (lf 10469425180) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 62127843418129) (lf 66528306159701)) (node (node (lf 13892706443) (lf 13825065018) (lf 13892706443) (lf 13892706443)) (lf 133602810945683) (lf 118211594469526) (lf 3457297)) (node (lf 31338296188951) (lf 33539064438813) (lf 53332555735073) (lf 3342661)) (node (lf 6509830161) (lf 1663051) (lf 59930565173323) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 1335350) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 133605092925651) (lf 66528306077785)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 51133398278219) (lf 3227941)) (node (lf 1269787) (lf 581699) (lf 128658297348258) (lf 3408215)) (node (lf 417827) (lf 129206375243915) (lf 1941613) (lf 3473785))) (node (node (node (lf 13624254603) (lf 16107044899) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 6241853525) (lf 16376496348)) (node (node (lf 14161240211) (lf 128657222615126) (lf 14161240211) (lf 14161240211)) (lf 3825655861) (lf 1810525) (lf 3506479)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 127558852821190) (lf 3473761)) (node (lf 30239724216359) (lf 5436448781) (lf 1974385) (lf 9664151568)))) (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (lf 12416524455) (lf 113813011087502) (lf 1666395641519816786)) (node (node (lf 1171471) (lf 548918) (lf 1171471) (lf 1171471)) (lf 131953275011240) (lf 52232641372183) (lf 3326211)) (node (node (lf 10256632912558071889926) (lf 16241279077) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 33539064487963) (lf 14832803997) (lf 3375425)) (node (lf 1269911) (lf 1646665) (lf 132506789404873) (lf 3441003))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (lf 58827831861259) (lf 50033618231379) (lf 13724918087123332661300)) (node (node (lf 44531361882121) (lf 827450) (lf 44531361882121) (lf 44531361882121)) (lf 133052920774802) (lf 53332287348809) (lf 3293463)) (node (lf 84628054252200188107210772) (lf 12685058205) (lf 106390194929471084095471648) (lf 3342663)) (node (lf 15100813469) (lf 58829979639883) (lf 1630362445917470794) (lf 3424627))) (node (node (node (lf 756688309946753158) (lf 13825761358) (lf 756688309946753158) (lf 756688309946753158)) (lf 90673421238059478307651596) (lf 133604958691475) (lf 13872528070710125199416)) (node (node (lf 5570224147) (lf 119860592590926) (lf 5570224147) (lf 5570224147)) (lf 16443187381) (lf 52232909840411) (lf 3162407)) (node (lf 50031738707987) (lf 630857) (lf 860261) (lf 3539287)) (node (lf 1466531) (lf 129207314768011) (lf 62129722466349) (lf 3359103))) (node (node (node (lf 11476885643) (lf 16643981347) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 102762974726248130400632852) (lf 134156258083004)) (node (node (lf 15944596496403) (lf 123159932829786) (lf 15944596496403) (lf 15944596496403)) (lf 8120639543) (lf 53332555767837) (lf 3277107)) (node (lf 103914386186389) (lf 98530627489893313900199942) (lf 127558852591782) (lf 3162467)) (node (lf 56628540203047) (lf 13758980237) (lf 62129454063665) (lf 119856431841296)))) (node (node (node (node (lf 89070240874630) (lf 126454038577176) (lf 89070240874630) (lf 89070240874630)) (lf 11879653513) (lf 53331750412365) (lf 134706483716307)) (node (node (lf 43433863536651) (lf 15033172022) (lf 43433863536651) (lf 43433863536651)) (lf 63225878454323) (lf 12617996333166656798742) (lf 3514795)) (node (node (lf 10268893319) (lf 133056342933606) (lf 10268893319) (lf 10268893319)) (lf 1414163272303001626) (lf 6510338135) (lf 3506497)) (node (lf 1318945) (lf 5973352521) (lf 136905372803273) (lf 3178861))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 94569476931722) (lf 63228026216531) (lf 16443662549)) (node (node (lf 79724190736521) (lf 16241279034) (lf 79724190736521) (lf 79724190736521)) (lf 7852171315) (lf 48934106505241) (lf 3391773)) (node (lf 101715631349911) (lf 4094107681) (lf 15101296800) (lf 3359055)) (node (lf 88521223381137) (lf 99739700883462732043010058) (lf 130307900334283) (lf 3178869))) (node (node (node (lf 1812062219) (lf 14631067738) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 133605361344659) (lf 16712106216)) (node (node (lf 10134659219) (lf 128656685744206) (lf 10134659219) (lf 10134659219)) (lf 31339772796967) (lf 12765570287955624935450) (lf 3195179)) (node (lf 10537361547) (lf 1679561) (lf 57731273482311) (lf 3473755)) (node (lf 1384611) (lf 1053962173263995018) (lf 132507057873101) (lf 3473791))) (node (node (node (lf 1155085) (lf 548910) (lf 1155085) (lf 1155085)) (lf 3288719377) (lf 16443482325) (lf 8658034801)) (node (node (lf 117108525670547) (lf 131956025983066) (lf 117108525670547) (lf 117108525670547)) (lf 8120639541) (lf 123709890977997) (lf 3424567)) (node (lf 121508719730837) (lf 127007486189767) (lf 62129454243913) (lf 3359079)) (node (lf 88859811120682653817520134) (lf 1695823) (lf 13577380161131920359472) (lf 128652524994576)))) (node (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 53331750412305) (lf 134156727894194)) (node (node (lf 113809185431691) (lf 16107044918) (lf 113809185431691) (lf 113809185431691)) (lf 63225610002451) (lf 118211594469526) (lf 3162383)) (node (node (lf 14429642887) (lf 136355146301546) (lf 14429642887) (lf 14429642887)) (lf 4094124085) (lf 6376054863) (lf 3195205)) (node (lf 6509830173) (lf 15638012103) (lf 1080992019110232232) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 136349911810076) (lf 40133852274697) (lf 40133852274697)) (lf 3288703019) (lf 102157552558725185994768402) (lf 16712114357)) (node (node (lf 792713258540826760) (lf 14630469699) (lf 792713258540826760) (lf 792713258540826760)) (lf 7852236853) (lf 66526963769417) (lf 3244321)) (node (lf 828750302635278484) (lf 1441222253529727024) (lf 106993846205060452603936802) (lf 3293523)) (node (lf 1008894837687255184) (lf 129206509478091) (lf 1062978719843958954) (lf 3252619))) (node (node (node (lf 5033385995) (lf 15435874339) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 1089990970819895442) (lf 136905574121656)) (node (node (lf 10403111059) (lf 119861129461846) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828630) (lf 120960977617098) (lf 3359023)) (node (lf 14698111123) (lf 1630279) (lf 1612345848116297766) (lf 3342685)) (node (lf 1482921) (lf 6241755211) (lf 130307900154029) (lf 85771570872336))) (node (node (node (lf 95117487743115) (lf 15033172014) (lf 95117487743115) (lf 95117487743115)) (lf 7583703085) (lf 1761367) (lf 1056881)) (node (node (lf 954862087519248530) (lf 126458870415456) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279021593) (lf 14832853197) (lf 3359035)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 57731273269289) (lf 3506535)) (node (lf 3825541159) (lf 52232104534031) (lf 16175169712) (lf 85772107743256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201022488) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766601) (lf 12322848423038629232654) (lf 64329148555315)) (node (node (lf 112711552966797) (lf 16241279022) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 48934106488855) (lf 3227907)) (node (node (lf 47832447000599) (lf 15435874405) (lf 47832447000599) (lf 47832447000599)) (lf 136351858458776) (lf 15101305037) (lf 3522875)) (node (lf 10805764239) (lf 1035941177416278150) (lf 108807751456828358694338600) (lf 3342697))) (node (node (node (lf 11208302727) (lf 10469457948) (lf 11208302727) (lf 11208302727)) (lf 32438747488267) (lf 62128917192777) (lf 66528306159669)) (node (node (lf 13892706439) (lf 14362001466) (lf 13892706439) (lf 13892706439)) (lf 98968060313746) (lf 53332287348821) (lf 3490065)) (node (lf 48929945329673) (lf 4094074909) (lf 53332287299617) (lf 3162439)) (node (lf 10625756950164750401552) (lf 50033081294923) (lf 59930565173291) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 475171) (lf 92919001391241) (lf 92919001391241)) (lf 3288702989) (lf 118211795902611) (lf 66528306077753)) (node (node (lf 5570207763) (lf 16241279043) (lf 5570207763) (lf 5570207763)) (lf 16443154611) (lf 51133398278171) (lf 3260709)) (node (lf 32437539397651) (lf 614467) (lf 133056343859362) (lf 3424599)) (node (lf 811043) (lf 129207314800843) (lf 62129722712141) (lf 3187075))) (node (node (node (lf 10403045515) (lf 16107462768) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 7852466261) (lf 16376496316)) (node (node (lf 14161436819) (lf 131955757547606) (lf 14161436819) (lf 14161436819)) (lf 66524279136309) (lf 53332555817045) (lf 3522863)) (node (lf 85837127663781805736280076) (lf 47834057990151) (lf 127558852821158) (lf 3490145)) (node (lf 56628003282983) (lf 7315628109) (lf 62129722695761) (lf 9664225296)))) (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 11342766217) (lf 13893189774) (lf 1666395641519816754)) (node (node (lf 25839664226315) (lf 13825065014) (lf 25839664226315) (lf 25839664226315)) (lf 1466419) (lf 12617996333166656897094) (lf 3350935)) (node (node (lf 10256777027746147745798) (lf 16643981413) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 33539064422427) (lf 14832738461) (lf 3408193)) (node (lf 1269903) (lf 5436416071) (lf 132506789404841) (lf 3457387))) (node (node (node (lf 13355835527) (lf 119857237147676) (lf 13355835527) (lf 13355835527)) (lf 90067113590792198824411146) (lf 63227757764691) (lf 16712114419)) (node (node (lf 82209907429036952849072140) (lf 15435874362) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1482805) (lf 66526963769431) (lf 3424537)) (node (lf 84628054252200188107210760) (lf 12684992669) (lf 106390194929471083827036192) (lf 3162443)) (node (lf 10805780625) (lf 50033081278475) (lf 1630362445917470762) (lf 3473779))) (node (node (node (lf 900812294115631238) (lf 14362001443) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 133605361377491) (lf 13872528070710125068344)) (node (node (lf 3422773267) (lf 123159127523406) (lf 3422773267) (lf 3422773267)) (lf 12685058197) (lf 50033349713947) (lf 3309863)) (node (lf 50031738707979) (lf 696393) (lf 893029) (lf 3359067)) (node (lf 1859747) (lf 1053962173398221003) (lf 13429720636300764741676) (lf 3383707))) (node (node (node (lf 13624369291) (lf 16644333688) (lf 13624369291) (lf 13624369291)) (lf 3288719405) (lf 14832804051) (lf 134156258083004)) (node (node (lf 29139004497941) (lf 14630559834) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136297) (lf 53332555702301) (lf 3391797)) (node (lf 121506572230805) (lf 98531217785703672605851654) (lf 127008761233574) (lf 3260771)) (node (lf 56628003266567) (lf 15906611405) (lf 13577380161132188991568) (lf 123154966773776)))) (node (node (node (node (lf 1105927) (lf 128653061865496) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 62127843434573) (lf 134706483716275)) (node (node (lf 43433863536647) (lf 827446) (lf 43433863536647) (lf 43433863536647)) (lf 63225475784723) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 14429659287) (lf 136354877866086) (lf 14429659287) (lf 14429659287)) (lf 1414163272302936090) (lf 6510338127) (lf 3522881)) (node (lf 18143888220177) (lf 7047094345) (lf 136905372803241) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 128653330300956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128654404575394) (lf 50033618214931) (lf 16443662517)) (node (node (lf 97316511015053) (lf 16643981370) (lf 97316511015053) (lf 97316511015053)) (lf 4094107701) (lf 66526426882073) (lf 3490077)) (node (lf 101715631349897) (lf 4094042145) (lf 1843360) (lf 3457359)) (node (lf 123705863938201) (lf 99740291179273090748661770) (lf 130307900137643) (lf 3277173))) (node (node (node (lf 2885804043) (lf 15033172003) (lf 2885804043) (lf 2885804043)) (lf 11879686285) (lf 1089990970954121427) (lf 136905574121656)) (node (node (lf 10403094675) (lf 131955220676686) (lf 10403094675) (lf 10403094675)) (lf 31339772796951) (lf 12765570287405265141786) (lf 3309867)) (node (lf 14698127515) (lf 1745097) (lf 57731273482279) (lf 3490139)) (node (lf 1417379) (lf 1053962173398212746) (lf 132507057873069) (lf 3506559))) (node (node (node (lf 24740957921293) (lf 13825065006) (lf 24740957921293) (lf 24740957921293)) (lf 7583703087) (lf 14832803989) (lf 8658034785)) (node (node (lf 99516339658901) (lf 133055537627226) (lf 99516339658901) (lf 99516339658901)) (lf 3825541145) (lf 15101305051) (lf 3473719)) (node (lf 121508719730829) (lf 113812943986823) (lf 62129454243881) (lf 3408231)) (node (lf 92370185240710) (lf 44535523139655) (lf 132507057856689) (lf 131951059927056)))) (node (node (node (node (lf 4764852231) (lf 10469269532) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 62127843434513) (lf 134156727763122)) (node (node (lf 9731956871) (lf 16241279030) (lf 9731956871) (lf 9731956871)) (lf 63225878437907) (lf 14430126230) (lf 3211535)) (node (node (lf 963853893275631750) (lf 133057014022256) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094124077) (lf 1843297) (lf 3227973)) (node (lf 2214797329) (lf 13490512009) (lf 1117020816129196200) (lf 3375473))) (node (node (node (lf 9740205152083657170950) (lf 376867) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094009387) (lf 102158438002440724053245970) (lf 16443416757)) (node (node (lf 792721505079378060) (lf 15033172035) (lf 792721505079378060) (lf 792721505079378060)) (lf 93091568025198314593337364) (lf 53332287234073) (lf 3293473)) (node (lf 828746454143238280) (lf 1441222253529727008) (lf 106994141352965631956762658) (lf 3342675)) (node (lf 1335331) (lf 113813212455051) (lf 129758144315562) (lf 3375481))) (node (node (node (lf 5033517067) (lf 15436374118) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 1744981) (lf 16443613405)) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (lf 1396146674501730326) (lf 120960977617050) (lf 3408175)) (node (lf 14698111115) (lf 47834058006599) (lf 1612345848116068390) (lf 3318163)) (node (lf 1482925) (lf 7315497035) (lf 16175177933) (lf 10939924496))) (node (node (node (lf 112709673787531) (lf 827438) (lf 112709673787531) (lf 112709673787531)) (lf 3288670225) (lf 52232775721043) (lf 1056865)) (node (node (lf 1237015) (lf 128657893703776) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 121510733389981) (lf 3391803)) (node (lf 8117414157133615939724) (lf 118211393151111) (lf 66528037642313) (lf 3539303)) (node (lf 7046766631) (lf 52232104501263) (lf 16175136944) (lf 10200834072))))) (node (node (node (node (node (lf 1138823) (lf 10201096216) (lf 1138823) (lf 1138823)) (lf 89464347826477860678582280) (lf 113813078204559) (lf 64329148424243)) (node (node (lf 918828891648401546) (lf 16643981358) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030800529) (lf 52232641470487) (lf 3285391)) (node (node (lf 47832446984211) (lf 15704342629) (lf 47832446984211) (lf 47832446984211)) (lf 136351858360472) (lf 123709890863261) (lf 3277117)) (node (lf 1319063) (lf 1035945575462789254) (lf 108807751488355205353373736) (lf 3359083))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (lf 58827831894059) (lf 62128917192721) (lf 64329148440629)) (node (node (lf 927820697673220230) (lf 14630469690) (lf 927820697673220230) (lf 927820697673220230)) (lf 133052988022946) (lf 66526426882133) (lf 3162391)) (node (lf 48932092911641) (lf 4094009373) (lf 106390194929471084095537232) (lf 3211591)) (node (lf 10805813401) (lf 58829174317131) (lf 59930564976683) (lf 3359091))) (node (node (node (lf 110511187435657) (lf 1335354) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 133605361361107) (lf 66527500640313)) (node (node (lf 1812127763) (lf 16643981379) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 51133398212635) (lf 3309861)) (node (lf 32437539397643) (lf 680003) (lf 133056612294818) (lf 3473751)) (node (lf 1368227) (lf 120410416439435) (lf 62129722712109) (lf 3219847))) (node (node (node (lf 11476787339) (lf 16241279011) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 5973385237) (lf 16376365244)) (node (node (lf 7748434236364146507923) (lf 133055269191766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825655849) (lf 53332555817037) (lf 3211569)) (node (lf 85837127663781805736230924) (lf 56630151012359) (lf 1044962122311188646) (lf 3514795)) (node (lf 56628540153895) (lf 14832738507) (lf 62129722695729) (lf 113259361976336)))) (node (node (node (node (lf 1335435) (lf 123155503644696) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 13893157006) (lf 1666395641519685682)) (node (node (lf 25839664226311) (lf 14362001462) (lf 25839664226311) (lf 25839664226311)) (lf 32439284441139) (lf 12617996333166656897046) (lf 3449251)) (node (node (lf 10268893331) (lf 128658296356966) (lf 10268893331) (lf 10268893331)) (lf 32439015923739) (lf 8265136760400524181660) (lf 3440961)) (node (lf 1237135) (lf 5973286983) (lf 136904835915977) (lf 3506539))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 90068884478223274941366282) (lf 63228026200147) (lf 136905641320661)) (node (node (lf 82209907429036952849072136) (lf 15704342586) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3825639475) (lf 53332287348761) (lf 3244315)) (node (lf 84628054252200188107194376) (lf 103915929829532) (lf 1843420) (lf 3244363)) (node (lf 15100813465) (lf 58829174300683) (lf 1630362445917274154) (lf 3506547))) (node (node (node (lf 900812294652502150) (lf 14362632278) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 120410953375891) (lf 13872528070709319761976)) (node (node (lf 5570256915) (lf 13825253454) (lf 5570256915) (lf 5570256915)) (lf 16443220149) (lf 12765570287955625001034) (lf 3457321)) (node (lf 10404368996933625331722) (lf 696397) (lf 958565) (lf 3391835)) (node (lf 434217) (lf 981897982156300426) (lf 13429734148748914294828) (lf 3408255))) (node (node (node (lf 13624500363) (lf 442414) (lf 13624500363) (lf 13624500363)) (lf 62125695688749) (lf 16443416787) (lf 1056863)) (node (node (lf 46731190542357) (lf 126458467762266) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136281) (lf 12839352759550854397980) (lf 3359031)) (node (lf 121508719730843) (lf 98531217821732469624815622) (lf 1908841) (lf 3309923)) (node (lf 56628540137479) (lf 15906480269) (lf 13577380161132188991536) (lf 9664503824)))) (node (node (node (node (lf 2617319431) (lf 131951596797976) (lf 2617319431) (lf 2617319431)) (lf 12416524425) (lf 53331750412361) (lf 134706483585203)) (node (node (lf 9961593089371192508422) (lf 15435874358) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 32439284424723) (lf 118211661586583) (lf 3383707)) (node (node (lf 118207768879239) (lf 131957099724906) (lf 118207768879239) (lf 118207768879239)) (lf 1414162721943142426) (lf 6376087639) (lf 3547567)) (node (lf 2214830105) (lf 7047159881) (lf 132506789159081) (lf 3309933))) (node (node (node (lf 13745036271623) (lf 131951865233436) (lf 13745036271623) (lf 13745036271623)) (lf 1053936882281627786) (lf 63227757748243) (lf 134706483601589)) (node (node (lf 6493974569610265067656) (lf 13825065027) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825639445) (lf 66526963769429) (lf 3522845)) (node (lf 6789122479188201341064) (lf 3825606689) (lf 1859683) (lf 3490127)) (node (lf 123705863938193) (lf 99740291233316286277107722) (lf 129758144512202) (lf 3309941))) (node (node (node (lf 5033287691) (lf 15033720928) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 981902380739747986) (lf 16712106168)) (node (node (lf 12013707411) (lf 133054732320846) (lf 12013707411) (lf 12013707411)) (lf 30239992635415) (lf 121510733439179) (lf 3391789)) (node (lf 120407060603027) (lf 1745101) (lf 57731273252903) (lf 3539291)) (node (lf 1482915) (lf 1679437) (lf 15906726093) (lf 3539327))) (node (node (node (lf 42333143965709) (lf 14362001454) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688721) (lf 16443416725) (lf 1056889)) (node (node (lf 117108525703317) (lf 136354072559706) (lf 117108525703317) (lf 117108525703317)) (lf 8120639529) (lf 14832853205) (lf 3506487)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 66527500755017) (lf 3424615)) (node (lf 1384489) (lf 44535523139599) (lf 16175169768) (lf 133050571571216)))) (node (node (node (node (lf 2617434119) (lf 10940022812) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 62128917192781) (lf 133605831098546)) (node (node (lf 113809185431687) (lf 16643981366) (lf 113809185431687) (lf 113809185431687)) (lf 92487031301390908245950482) (lf 118211594469526) (lf 3293455)) (node (node (lf 1253401) (lf 136355548954736) (lf 1253401) (lf 1253401)) (lf 4094124061) (lf 53332555800657) (lf 3260741)) (node (lf 53328528744465) (lf 15638012041) (lf 1117024664621220008) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 1335342) (lf 84122371432583) (lf 84122371432583)) (lf 3020251149) (lf 102158438020455122562727954) (lf 1117027414004367540)) (node (node (lf 792721505079378056) (lf 15435874371) (lf 792721505079378056) (lf 792721505079378056)) (lf 12416622771) (lf 66526963769369) (lf 3178789)) (node (lf 828750302635278472) (lf 1441222253529661472) (lf 106994141370980030466244642) (lf 3391829)) (node (lf 319523) (lf 129207314784459) (lf 1062978719843958954) (lf 3424633))) (node (node (node (lf 9597722763) (lf 15704342563) (lf 9597722763) (lf 9597722763)) (lf 26941189349415) (lf 6241820755) (lf 16443482301)) (node (node (lf 14161207443) (lf 14362124374) (lf 14161207443) (lf 14161207443)) (lf 1396146124410372118) (lf 120960977551514) (lf 3440943)) (node (lf 981870491076804746) (lf 56630151028807) (lf 1612345298024710182) (lf 3375457)) (node (lf 98967590600866) (lf 6241787981) (lf 16175177901) (lf 9664053264))) (node (node (node (lf 95118293049483) (lf 15435874350) (lf 95118293049483) (lf 95118293049483)) (lf 7583703081) (lf 48934106587159) (lf 3162371)) (node (node (lf 30238247673875) (lf 131956428636256) (lf 30238247673875) (lf 30238247673875)) (lf 136901614182553) (lf 14832853149) (lf 3440955)) (node (lf 8117414155484147122316) (lf 127007486173319) (lf 66528037642281) (lf 3211625)) (node (lf 3825606697) (lf 12322848423588720623686) (lf 132506990739632) (lf 10939990040))))) (node (node (node (node (node (lf 1204359) (lf 113259898847256) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 13893189830) (lf 63228563054643)) (node (node (lf 918828892453707914) (lf 475190) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318323159184) (lf 47834326425623) (lf 3293443)) (node (node (lf 47832446984199) (lf 16107044965) (lf 47832446984199) (lf 47832446984199)) (lf 33539064487979) (lf 15101304989) (lf 3350935)) (node (lf 1319055) (lf 1035945575865442438) (lf 136905372803303) (lf 3391851))) (node (node (node (lf 10134610055) (lf 113260167282716) (lf 10134610055) (lf 10134610055)) (lf 58827026554891) (lf 1728595) (lf 13724904574675183108148)) (node (node (lf 44531361898509) (lf 15033172026) (lf 44531361898509) (lf 44531361898509)) (lf 1089970077883973778) (lf 48934106603545) (lf 3211543)) (node (lf 84626873552489231146975240) (lf 11658617006051033448476) (lf 106390194929471084095537184) (lf 3293511)) (node (lf 10805813393) (lf 58829979623499) (lf 58830516477995) (lf 3391859))) (node (node (node (lf 110512261177481) (lf 13825064995) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 120410819158163) (lf 13872528070710125199448)) (node (node (lf 3422740499) (lf 117661569302606) (lf 3422740499) (lf 3422740499)) (lf 12416622741) (lf 52232909905947) (lf 3326245)) (node (lf 50031738724379) (lf 811075) (lf 827491) (lf 3490135)) (node (lf 1400995) (lf 129206509461643) (lf 59930564993069) (lf 3416479))) (node (node (node (lf 13624270987) (lf 16241680498) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 7852499029) (lf 15839494332)) (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (lf 3825655833) (lf 53332555816989) (lf 3162419)) (node (lf 86322065875085) (lf 56630687883271) (lf 1044962122311188646) (lf 3539297)) (node (lf 30239724199943) (lf 15906480331) (lf 62129722499121) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 10201374744) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 113813011087502) (lf 1666395090623021106)) (node (node (lf 43433863553039) (lf 14630469686) (lf 43433863553039) (lf 43433863553039)) (lf 63225610018867) (lf 12617969311018801217558) (lf 3482023)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 1414163272303001642) (lf 6510338139) (lf 3473729)) (node (lf 87971266216078) (lf 7047028807) (lf 136904835915945) (lf 3539307))) (node (node (node (lf 13355901063) (lf 10469810204) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 63227623530515) (lf 136905641320629)) (node (node (lf 82209907429036952849055752) (lf 16107044922) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094074931) (lf 66526426882121) (lf 3375389)) (node (lf 84122774184073) (lf 4094107697) (lf 15101296800) (lf 3342667)) (node (lf 15100813457) (lf 58829979607051) (lf 1630361895557480490) (lf 3539315))) (node (node (node (lf 1138699) (lf 14630469667) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 133605092909203) (lf 136905641238713)) (node (node (lf 5570453523) (lf 126457662455886) (lf 5570453523) (lf 5570453523)) (lf 16443154581) (lf 12765570287955625000986) (lf 3162411)) (node (lf 10537361555) (lf 11953940565911115726914) (lf 1892455) (lf 3440987)) (node (lf 10773348927599370633250) (lf 1053955576194228362) (lf 16175177963) (lf 3441023))) (node (node (node (lf 7453250302387237781643) (lf 475182) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288719401) (lf 14295916693) (lf 25636634718)) (node (node (lf 86321931657363) (lf 128657491050586) (lf 86321931657363) (lf 86321931657363)) (lf 3825639449) (lf 123709890978005) (lf 3408183)) (node (lf 121506572181645) (lf 118211393167559) (lf 66528037642343) (lf 3342691)) (node (lf 88859811084653856798556166) (lf 1062970472097464460) (lf 13577380161132188794928) (lf 126453501706256)))) (node (node (node (node (lf 1543626759) (lf 133051108442136) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 62128917192783) (lf 134156727894226)) (node (node (lf 9731956875) (lf 15704342582) (lf 9731956875) (lf 9731956875)) (lf 63225878470707) (lf 14430126278) (lf 3293449)) (node (node (lf 14429642899) (lf 133056611369066) (lf 14429642899) (lf 14429642899)) (lf 1548349) (lf 6376087631) (lf 3178821)) (node (lf 2214830097) (lf 5973286921) (lf 136904835670185) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 133051376877596) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 63228026183699) (lf 16712114389)) (node (node (lf 720655664502898824) (lf 14362001475) (lf 720655664502898824) (lf 720655664502898824)) (lf 7852204085) (lf 53332287332377) (lf 3178785)) (node (lf 720660063086346376) (lf 1441184869865881632) (lf 63229100089443) (lf 3162451)) (node (lf 123705863905425) (lf 120410416455883) (lf 129758144512170) (lf 3342709))) (node (node (node (lf 2885902347) (lf 1335397) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 1089988771796639890) (lf 16712007864)) (node (node (lf 14161191059) (lf 136353267253326) (lf 14161191059) (lf 14161191059)) (lf 1396146674501828646) (lf 120410684874907) (lf 3457325)) (node (lf 120407060603019) (lf 14228750536) (lf 1612345848116297798) (lf 3244381)) (node (lf 1417385) (lf 5436448843) (lf 15906726061) (lf 83572547584016))) (node (node (node (lf 86321394720907) (lf 14630469678) (lf 86321394720907) (lf 86321394720907)) (lf 3288702993) (lf 1098999269653364884) (lf 8657969249)) (node (node (lf 954862087250813074) (lf 15033213024) (lf 954862087250813074) (lf 954862087250813074)) (lf 8120639513) (lf 121510733455517) (lf 3522871)) (node (lf 8117288054694580748428) (lf 118210990497927) (lf 66527500754985) (lf 3457383)) (node (lf 3288670247) (lf 44535523106831) (lf 132506990739632) (lf 136349106503696)))) (node (node (node (node (lf 4764917767) (lf 10469359644) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 53331750395921) (lf 2007157)) (node (node (lf 13892722831) (lf 548922) (lf 13892722831) (lf 13892722831)) (lf 92487031319405306755432466) (lf 14430027926) (lf 3375377)) (node (node (lf 31337759301653) (lf 136355683172466) (lf 31337759301653) (lf 31337759301653)) (lf 33539064504349) (lf 53332555800609) (lf 3293509)) (node (lf 6509830169) (lf 127556839325832) (lf 1925227) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 442403) (lf 92918464454791) (lf 92918464454791)) (lf 7315234859) (lf 120410953392339) (lf 2039929)) (node (node (lf 792721505079361672) (lf 15704342595) (lf 792721505079361672) (lf 792721505079361672)) (lf 12685058227) (lf 1794139) (lf 3195173)) (node (lf 828750302635262088) (lf 1441222253261226016) (lf 133606435250403) (lf 3359063)) (node (lf 352291) (lf 120410282221707) (lf 129207784521898) (lf 3449251))) (node (node (node (lf 10403029131) (lf 15704809578) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 7852433491) (lf 15906611389)) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 120410617757850) (lf 3457327)) (node (lf 1286173) (lf 56630687899719) (lf 128108608643271) (lf 3440993)) (node (lf 1368103) (lf 7315529805) (lf 1080994218401956012) (lf 9664118800))) (node (node (node (lf 95118293082253) (lf 15704342574) (lf 95118293082253) (lf 95118293082253)) (lf 7583703057) (lf 52232775721031) (lf 3187075)) (node (node (lf 30238247673863) (lf 133055940280416) (lf 30238247673863) (lf 30238247673863)) (lf 101716906541208) (lf 15101305045) (lf 3473723)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 62129453998121) (lf 3228009)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 1990771) (lf 10200924184))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172a490c44b092d 0x9cc3ee49238a96 0x144c1fe492584fe 0xd1c2ab4927882e) (w 0x70c2ac49298682 0x1f2c3b8492b837a 0x24be3df86dc925b 0x15bc48049318eea)) (q (w 0x1f2c384493391f2 0x23f425e8814926b 0x1a4c3894937923a 0x24e63df87bc8e27) (w 0x14fc2b0493b8e1a 0x24fe3e586d8927b 0x1d7e3de87bf0ebd 0x19ba3dec56f0c8d))) (q (q (w 0x1eea34ac6950f92 0x1f2c3e449418f96 0x2516337875d1287 0x24b43dd49478a56) (w 0x15bc3de85571293 0x1be63e586f89297 0x15744a6c68f0eed 0x250e4a187ba929f)) (q (w 0x24d436c49518cde 0x25064a086ec8db3 0x16724a9c3c309b1 0x9c2064955841a) (w 0x25663e5879a92af 0x1b044adc7b90f25 0x256c38d495d8b96 0x1a8a2e5c34f0b96)))) (q (q (q (w 0x7a413046a38eca 0x257e139833e92b7 0x258647884e71069 0x20d24b1c7d30cdd) (w 0x45424f4965863a 0x143c28888d892cf 0x236c28a88e892d3 0x894131496992d2)) (q (w 0x25b632285f092d7 0x1d743cd833f0a56 0x1f0c373496f8e12 0x1b9e0e7829d0d7a) (w 0x1dc24b8c2e905ad 0x25ce2f5895992b2 0x198a4bac2bd0545 0x1c224bbc24d049e))) (q (q (w 0x173c2fa49798df2 0x25f6315861a92f7 0x424bfc5910ca1 0x44c09b4981909a) (w 0x26163b287629307 0x1e8439949878e22 0x1cd63b287349313 0x1a34378498b8dc2)) (q (w 0x1d2e3e5874a931b 0x1a44380498f8eba 0x1bee3e386fa8d23 0x229a348c6910ea5) (w 0x19ec47449918cf6 0x214642880109327 0x4242ac8550021 0x53c0a88845908a))))) (q (q (q (q (w 0xd3c3458720932b 0xde420349978d8e 0x266e3e7866e9333 0x267628184ff06ad) (w 0x267e27c83b709b9 0x268628b851911b1 0x268e42880a11191 0x9944d2c68f0dbd)) (q (w 0x28446549a78e1e 0x28400849a990aa 0x144442688c71357 0x146446d49ad9352) (w 0x26b64d689af8a26 0x26c643c851110e9 0x26ce0ac815b0021 0x1c24376c7cb0dd9))) (q (q (w 0xc424dbc2db136b 0x13cc29849b98516 0x26f63df87429377 0x4239fc7cb0e7d) (w 0x1e843e848419082 0x1b7e33786df137f 0x1a4c37149c184ca 0x223417488e68dc7)) (q (w 0x271627c83569387 0x224444684ab1139 0x22441748900938f 0xa7c34286e89393) (w 0x21340ee429f8d86 0x213638b834e8d0b 0x1a2e0e7868b0d8d 0x1b1e1a782b50e42)))) (q (q (q (w 0xcf24e5c62b0ca9 0x144445149cd930e 0x25740e749cf914e 0x274637d86ee92bb) (w 0x16da4e9c62b0c31 0x1f2c39849d58a7e 0x1d324ebc75d0e63 0x2674296474d8f8e)) (q (w 0x195c4edc59113b3 0x277e3ba855a93bb 0x19424f0c67511cd 0x1a344ef49e38c56) (w 0x238c2c388de8d1b 0x27962ed85f893bf 0x279e33d86751201 0x2672378c92f0de1))) (q (q (w 0x24d43e4492f8b12 0x20c249ac66f067a 0x22c24f4c8ab063a 0x156a4f5c837063a) (w 0x20f400849ed8ade 0x2126424801093df 0x27c6285832b02f9 0x17ea4f9c4430935)) (q (w 0x1f4a4fac207041a 0x1a3c3cf47d38eca 0x21d4255888493ef 0x27ee2c4839e93f3) (w 0x27f612682590b75 0x10323c2c7cb0f09 0x76418149ff86fa 0x9c419f4303860a)))))) (q (q (q (q (q (w 0x9c44d3833e860b 0x1efc3d44a018cda 0x1e92502c6fd1407 0x281e38487a58f96) (w 0xc02504c37b0819 0xa1a505c1d703b6 0x28043f44a0d841e 0x232443b809f03d2)) (q (w 0x283e04485130a1e 0x284644781e911d9 0x1932509c1e91401 0x45c0084a158f76) (w 0x25e41884a178232 0x6845004a198676 0x232c28b88e89437 0x287e3e1867c943b))) (q (q (w 0x28860e780030d7a 0x1922113c21f044e 0x18843254a238ada 0x228404f87e0944b) (w 0x28a625e864a944f 0x99a515c7c70f4d 0x1f1c3b94a2d844a 0xba448c47738f4e)) (q (w 0x98c36c833c8f4f 0x19fc33e8002945f 0x19fe017840c8cfb 0x1932518c15910a9) (w 0x20624a0c2db1282 0xc4a519c2e705d2 0x22124bcc33b12f2 0x21b251ac8b3044a)))) (q (q (q (w 0x144c46a4a3785d2 0x144c4454a3991fe 0x144c46b4a3b9122 0x144c4644a3d9202) (w 0xb6a50eca1d0a1e 0x1941184a3f83d2 0x1a4e34987029483 0x28a2381c2e71011)) (q (w 0x7a42ae4a2985da 0x150e0e585429487 0x16fa522c68f0de5 0xb5a523c06900d6) (w 0x14444634a498aa6 0x25a41e18a4b9196 0xba419f4a4d935e 0x28562b78a14949f))) (q (q (w 0x1c3a528c5cf0b6d 0x187c330468f8d1e 0x19b418e8a1894a7 0x1a3e347879e9433) (w 0x187c52ac3170cc9 0x29662e7866094af 0x183a52dc2971431 0x13d44e24a5d852e)) (q (w 0x292a52fc4d9138b 0x26d416c49af935e 0x43c24c4a4b8676 0x18242e08a5294c3) (w 0x299630f866494c7 0xc3a533c36f1389 0x1e843c54a6993a2 0x1982536c6ff14d7))))) (q (q (q (q (w 0x1dda537c667059a 0x157416b8a45948a 0x29ce14b831094e3 0xc4a53ac2250b59) (w 0x1e1a536c5ad14da 0x16bc37787878f8e 0x2154289884894ef 0x29ee236845694f3)) (q (w 0xc5c53ec5c10ccd 0x2a060d587e694ff 0x1ea63d487bf0f11 0xc3a541c6090b52) (w 0x16242fa4a858d26 0x2a260ef8564950f 0x28c4d4850f1345 0x229a4d1ca1d07e2))) (q (q (w 0x17d2545c8a50a1e 0x9a42fd4a8d8b82 0x23e428788ec951f 0x23ec28788ee9523) (w 0x2a5623886669527 0x2a5e47c8513119d 0x1cda51ec2e91479 0x2a6638b87378f86)) (q (w 0x27ba395c7c30e55 0x18dc3324a9b8146 0x220413887f2953b 0x2a86259864c953f) (w 0x2a7a551c273153d 0x15b43284a9f924a 0x2a9e39f879a954b 0xd5c554c3710819)))) (q (q (q (w 0x2ab61b7849e9557 0x2abe1ab846b0a59 0x137a558caad0936 0x1efc3ba4ab38896) (w 0x984498855a956b 0x18e031840a956f 0x137a278c4f106ad 0xdbc2034ab99366)) (q (w 0x2af61f284da9577 0x17d42fc82130b35 0x2b061bd84a0957f 0xd5a561c6f104c1) (w 0x13bc2784ac588d6 0x13c60c3840a89df 0x14ca563c4b30c95 0x83c17f4ac9830a))) (q (q (w 0x298e53185a89597 0x1e6a566c1850a5d 0x291416d4acf8dda 0x187c3284ad18ab6) (w 0x2b562b6865695a7 0xaf417f4ad785be 0x195410b859895b3 0x25642ad4adb8ca2)) (q (w 0x16b24acc66d0be2 0x6342064add94d6 0x1ff63fe801095bf 0xd3c0018a1f0e2d) (w 0x3a401c80350e2f 0x64c094812b01da 0xa3414a8a208073 0x7460e880108327))))))) (q (q (q (q (q (q (w 0x287e44785171115 0x2b8640385171015 0x231a571c5350c31 0x26864d088c90a2a) (w 0x199a4cbc997039d 0x146443a4ae5862e 0x14544524ae790e6 0x2b0c16e4ae99146)) (q (w 0x237c28a88ec9587 0x2b0e0f48ac295d7 0x2bb643a851510ed 0x2bbe40485151015) (w 0x2bc643682e70ffd 0x2bce471851511e1 0x23f444882731585 0x144c47d4ac390f2))) (q (q (w 0x144c43c4af591a2 0x27342934af790e6 0x2be6212852a939b 0x126a3d1c7650f45) (w 0xef426e4afb8896 0x11c430b4afd89f2 0x2c0622284db15ff 0x1942581c3c3080d)) (q (w 0x85c32a4b058b2e 0x26d419f4b078ca2 0xa7c0e749b585b2 0x9642d885de853f) (w 0x1994330861707ce 0x2af655e84de9613 0x250e33789430c95 0x1f32585c9450a4d)))) (q (q (q (w 0x19bc2668b0d8e9a 0xdc17c812a961f 0xe8c1d5871685f3 0x2c4e29f86169623) (w 0xf3a58ac2590cc1 0x2c5e26d84d900d6 0x1984162825903b9 0x183a58cc655160e)) (q (w 0x11da58dc5af061a 0x187c3234b1d892a 0x2c7e2b086170ada 0x105c1ff89d70a49) (w 0x941cd804c93af 0x17ea591c2151643 0x10a438b4b258b0e 0x15b42fd4b278866))) (q (q (w 0xcfc32682691653 0x1d944b14b2b85ee 0x1e843a84b2d8ea6 0x1e2e2d784cd0f16) (w 0x10fc1e64b2f8752 0xde42504b3186ae 0x18e03580629667 0x263e267898f0a4d)) (q (w 0x1d4c30487650f59 0x2cde10a804a966b 0x1cba59cc925067d 0xc1d986890e0e) (w 0x2cf62ea85b49677 0x27c2064b3f8772 0x1d8e3d187629683 0x1e8e2b884230bd5))))) (q (q (q (q (w 0x2b6c15e85d303b9 0x22025a1c655160e 0x2d1e3388b458b9e 0x14aa5a4c4170bd5) (w 0x12f42934b4b882a 0x19bc3e98746969b 0x1f363e6866e8fa7 0x2d3e3ff80fb0271)) (q (w 0x1ffa390c721069d 0x2d4609081910272 0x14fc5a9c6310c2d 0x19bc4df877696ab) (w 0x1dde440856f0aae 0x126c06d89750ca9 0x2d5e2968878937f 0x15bc2ab89490c99))) (q (q (w 0x155a5acc87d1102 0x284205497392e6 0x186c24d80db0022 0x19ba5adc83d0c62) (w 0x1e7c3d08b5d8fa2 0x101a5b0c5eb16bf 0x155a5adcb5b070a 0x1f3c3df8775154a)) (q (w 0x21f41b085170cde 0x18b430b85350c5a 0x15bc20b897296c7 0x1d1e3b2874692e7) (w 0x17041b089731689 0x18c430b853512e7 0x2d625b2c88510ea 0x185c29a8a370b9e)))) (q (q (q (w 0x21f443983610c62 0x125c43a8b63110a 0x21dc5ad88730706 0x2da60d6852e96cf) (w 0x6dc2994b6b88e2 0x17ac20d87dd036f 0x155c3b887cb0f36 0x185c29a8b450ade)) (q (w 0x2d9c25987ff16d6 0x21e444283610b82 0x125c43a8b6316ca 0x21dc5ad88730706) (w 0x1a4c3ea477190fa 0x2d8e337831516b7 0x1dc24d9c83d1365 0x2d4a3b8c83d1572))) (q (q (w 0x25443de4ab98b62 0xa8a5b2c88116a7 0x2ae43b84b67907a 0x1bde38a86f68ee3) (w 0x2ae633782d90faa 0x126a5b5c10305da 0x101a5b6c497005e 0x67c5854b6f86b2)) (q (w 0x102c015840696e3 0x2dd64a2852496e7 0x2b6a5bbc1db0545 0x21cc4b988850b9e) (w 0x21d443c887d16e6 0x18c430b853516da 0xafc15149738ee2 0x2de641e899d0cca)))))) (q (q (q (q (q (w 0x18c430d800712e6 0x18d45b349738ee2 0x25cc2d886170c3a 0x1ffa31ac771000e) (w 0x6442984771835a 0x18d65aa863492e7 0x185c30d853f1685 0x18d45a388850c5a)) (q (w 0xe0c24b4635907a 0x27c3ee4b4396da 0x125a5bdc42516cf 0x2dcc1c24b7d86b2) (w 0x2dcc4d54b7f880e 0xd5a5c0c83d0816 0x18d631a8b838baa 0x19325c2c4170bdd))) (q (q (w 0x1f2c3dd8b87946e 0x14b25c4c66f0f92 0x2e361ab8b8b87d6 0x26aa5c7c0690461) (w 0x102c5b98b7f089e 0x11b456d49ab907a 0x18d42ea83571723 0x26ae4d586349727)) (q (w 0x26ac439841716c1 0x15bc33b850f0b82 0x21e45c9887d110a 0x2a9c24549ab9102) (w 0x19dc20b83610bd6 0xb7c07d8b50954f 0x1d84326848d0a56 0x1e7c3d087c10e8a)))) (q (q (q (w 0x2dfc43947618bd6 0x173c4d547c1954e 0x2d465c886349357 0x252c5ac82b70c4d) (w 0x1db43da83590a7a 0x1c7c04e875b081a 0x109420e834f0fba 0x21ec41d88710846)) (q (w 0x1d84440867710fa 0x2a9c43983c70022 0x2d4444289f90ade 0x17fc41e88810cee) (w 0x143c21385c10b3e 0x21d4237844908b6 0x18d41f383570882 0x21e44d585cf10fa))) (q (q (w 0x18445c785be8ec3 0x17641f584dd107a 0x21dc222835707ce 0x174456d86350ec2) (w 0x1d8443b844506ae 0x15bc3e0494b8c6a 0x22044a5888513f2 0xd5c28883e70ba2)) (q (w 0x21dc225844510ea 0x109c2e088790ec2 0x2e323b0c87d0c6a 0x1f4c24547c18882) (w 0x2abc5c587609297 0x195a3b0c6350ec2 0x26ae2c785630412 0x18bc1ab85d903b9))))) (q (q (q (q (w 0x26ac32a8aa788da 0x8c42df4aaf8a7e 0xf9c2ec800b16a3 0x19925acc35708aa) (w 0x18ac1ab846b1632 0x2e3c26e4b198baa 0xf9c1f585d90b7e 0x21dc29f844506ae)) (q (w 0x1c6e38d834e8bb3 0x2a9c30c80e312e9 0x1d8429f89ab155e 0x102a553c83d0c6a) (w 0x105c5ba4aaf813e 0x158c1be81f296c3 0xa8a5c5c59d0ac2 0xe025c5cb8b03b2))) (q (q (w 0x2e362b085630062 0x14fc5c54b8f8ada 0x1e843a2848a9717 0x17ac2b5879f06b2) (w 0x2e342b6859d041a 0x18645c58873082e 0x1104236887513f2 0x170441e8b830892)) (q (w 0x1d8429f8635084e 0x1d162878aa71102 0x1e7e2b089550ad5 0x18d441e87450bb1) (w 0x1f0431a47458ec2 0x18d441e8b588f83 0x1d1443c87c1097e 0x18623e0c7610a7e)))) (q (q (q (w 0x1f04224846d16f2 0x14fc3a288790c6a 0x18d441e85d90ec2 0x161c32845d98ec2) (w 0x16fc520840a8e8b 0x1f0629f8011078e 0x15ac4aac0290819 0x1f0629f87c106fa)) (q (w 0x15aa553c3cd16a1 0x2a9c002838103e6 0x2a9e29f8b8d0b16 0x2a9c2e9883d0f81) (w 0xd5c22484450882 0x20f42ec85d30ba2 0x22122ecc7610c6a 0x20f42ec8b471632))) (q (q (w 0x18ac33045d98c6a 0x1d86032840a8c6b 0x1f723e0c83d142d 0x2c5c04aa78342) (w 0x2d0c24d83b90f82 0x267431a4b1986ae 0x124a5a3c67710f2 0x7b45938b11020a)) (q (w 0x1d6c3b6853d0aba 0x128c1d5834f0e3e 0x1ccc29289270952 0x1e843ae87430eea) (w 0x1f3c3e887cb0f7e 0x105c1b085110f92 0x1d0e1dc8b7e8e67 0x1ccc33747d186ae)))))))) (q (q (q (q (q (q (q (w 0x21dc576887910e6 0xf944e2850316fe 0x21c4436863509c2 0x167c2ff887b1076) (w 0x2c6443a835707aa 0x21f42ec8881168e 0x1dd45be85568e67 0x14d433787cf0f7e)) (q (w 0x17641ab83b90b6a 0x1c7c1a74b198a1e 0x20f450b849a8e3f 0x187c29a8616942f) (w 0x1dd43de8557168f 0x1f3c3e587bf0f76 0x19bc2b786710f92 0x1f264a8864c8eeb))) (q (q (w 0x2c6443c47cb85da 0x1dd633887748f9f 0x2546440850f10fa 0x15bc33887cf1685) (w 0x21f44408733110a 0x102c02e82308f9f 0xee42dd89fd07de 0x1f3c4ce86671686)) (q (w 0x1f3e1ab85d9107a 0x254258cc3bd14bd 0x27e43a1887306c2 0x21d443b888510fa) (w 0x1dd444249519632 0x12cc3b8852e8eeb 0xd8443a88850eea 0x21e43e8899d10e6)))) (q (q (q (w 0x1f3c43a8aed12a2 0xd5c43e8b1910ee 0x172a297c8810e66 0x28dc19d4733848a) (w 0x15740fd85848ee3 0x6845b347758aae 0x126c08787fe8f9f 0x164c0ee47d1897a)) (q (w 0xf9415f89fd0bea 0x18ac31a861b0cc6 0xd5c2ec883d157e 0x2a641a7452f8a5e) (w 0x26fe41e89be92a3 0x17d254cc2d910d9 0x1d943a94b198ada 0xc4434884d08ea7))) (q (q (w 0x21bc4fe81470742 0xafc583881f03ba 0x198c2708509062e 0xa2c316883d0c6a) (w 0x2d4625f8aed0bb2 0x14cc5acc1ad05fd 0x186c4df8b5096cf 0x18d24dfc52f0c5a)) (q (w 0x2d6c3374b5189ea 0x26fc5a8887696b7 0x21f24dfc52f0bb2 0x2140be47778eee) (w 0x2de655f877696a3 0x14ba5b2cb6510f9 0x62426d4b7d8c62 0x21e25c0c50f10ee))))) (q (q (q (q (w 0x2b3624d8b81159a 0x2b34576895315cd 0xd845bc8884959b 0x51c4374b7990fa) (w 0x2e2e07a84769703 0x2e045adcb5b0621 0x142418b881f10de 0x14bc2ec86610cc6)) (q (w 0x2e465be861b0516 0x21d25c9c18109b5 0x2ddc1184b7996f2 0x16ec26f806901be) (w 0x2d0c5bc4b778786 0x2e4443b8b7710e6 0x186c4df85d9107a 0x2de65be86170a6a))) (q (q (w 0x2862573cb4315cd 0x1ffc40f8b81032a 0x44c4378a370a02 0x143c43c849b159a) (w 0x2b9c5bb887715da 0x2df430d828b16f2 0x221429785d9107a 0x1b41e64acd937e)) (q (w 0x102a573c5b70b6a 0x24ec19d4b778f9e 0x13fc3304b798c9a 0x21e45c8c63116fb) (w 0x13843304b958ce6 0x22145ca8acc972f 0x14be2ec852f137e 0x26fe3378b0d099d)))) (q (q (q (w 0x2b3651b819916f1 0x249a586c56d0bed 0x9341184b7986c2 0x2e661f2852c972b) (w 0x15b43234b9b86ae 0x2e764428b8d13f2 0x14ba5cfc379092d 0xf943334b5596aa)) (q (w 0x1b45ca8b5506ae 0x14bc4ea853f0b6a 0x17d2297c83d0bb2 0xb9c19f483d8b0e) (w 0x2e56189886e96ab 0x2e862678b81103d 0xa9a2a0c1cb0a81 0x7140f942a78392))) (q (q (w 0x15160e5854483e7 0x8ca118c1c70461 0x71c11a4233838e 0xaa60e482a8846b) (w 0xa8a152c1c90549 0x7244ba42a38392 0x2a6e0508a9a92eb 0x1ef2116c1bf0459)) (q (w 0x15242c047bd8ce2 0x189e2a686268b03 0xed21b6c34106d9 0xd0c1d943b58686) (w 0xec61a183b08767 0x160a117c1bf045d 0x15242c245838a92 0x18a62a686288b0b)))))) (q (q (q (q (q (w 0x173214ec1c10539 0xd1421e45cd8a96 0x10e61a28438887b 0x8aa21dc3450875) (w 0x6f40f8422b837e 0x7be0de81ee83e3 0xda21b5c34106d5 0x70c29d43698682)) (q (w 0x14e60e185388a77 0x27ca29ec1c30a79 0x20c4f84ba3821e 0x27c61b889fa8107) (w 0x2be24fdc6731451 0x7043734a298cee 0x29060e38a408dcf 0x2cea4ebc67713ad))) (q (q (w 0x6fc1134af98686 0x2c461a18b10844f 0x2c9a4e6c67b1399 0x143c4c74b27868a) (w 0x25be33a896e931f 0xa343c6870005 0x1a0400146898d12 0xe34180028d03)) (q (w 0x73a341c6bd039d 0x1b040e746bd8d7e 0x1b0636181ce8d7f 0x8120e7c6c5039d) (w 0x1b5c12442058d9a 0x92636a82488d87 0xd3a15dc6eb0575 0x1c741a746c58e32)))) (q (q (q (w 0x11a639e8468869f 0x1ac2337c7d50cdd 0x1f1c12446b18f8e 0xaee3e382ba8493) (w 0x1aaa234c7c708d1 0x1e8435046ab8f7e 0x8163d082048d43 0x1aca361c7a10d85)) (q (w 0x1c5435a46b38eca 0x1b363e187688d6b 0x1a6236ac7c30e45 0x1f0c35246998f86) (w 0x1b263e186c88d4b 0x1b42367c7c30d9d 0x1f1434046d18f8a 0x1af63e286bc8d03))) (q (q (w 0x1dfa362c7c50d89 0x1ee400146d78f72 0x1afe3dc86be8007 0x1daa375c7b90e35) (w 0x1e6436047158f32 0xd3e3cc834e8d83 0x1a7234bc75b0d2d 0x1d6c354469d8eb6)) (q (w 0x1aee3ad86ba8d53 0x1ce238cc75b0e4d 0x1d6c343471b8eb6 0x1c763ad871e8d0f) (w 0x42344c7070d11 0x75400841c5838a 0x72e0e5801083ab 0x420ddc1bb0021))))) (q (q (q (q (w 0x72400841c7838e 0x74e0e980108393 0x42383c8570021 0x219c008471f90b6) (w 0x1c9e43180108e47 0x4239cc81d0021 0x217c008473d90d6 0x463ed80108eb7)) (q (w 0x772004c00903b9 0x3c0ee400d801a 0x7761a3853a801f 0x14f229cc3470a71) (w 0x151c0ee453b868e 0x14e62a3853883bb 0x275a29dc5470a75 0x129438e453d8a26))) (q (q (w 0x1da62458765895e 0x27ba3b5cb81137d 0x19523bfc40b00ca 0x19d4442479992ea) (w 0x1ee62a086168f43 0x1efe00680090391 0xcea3e1c3e50815 0x38c30c47c5863a)) (q (w 0xfac2fc47c788aa 0x1f6e2ed8abe8fab 0x20762ba8577132d 0x192a42bc6950e11) (w 0x216e34a87bb146e 0x27ba42fc10310d9 0x11ac57f48638776 0x1864236861c90cf)))) (q (q (q (w 0x101c03383d090d7 0x52411549d7881a 0x2cee27f852c95ff 0xafc1514ba586ae) (w 0x1b4c57f867c974f 0x8fc1f1871d109a 0x134c029836306b6 0xff42d485af099a)) (q (w 0x2624535875307fe 0x21c443d8b5d12c6 0x177a57fc3a91076 0x2eae3328ba984b2) (w 0x1c5a5d6c3590f3d 0x16a25d7c36306b6 0x14d45c74bb18a6a 0x2ece12a8a0c971f))) (q (q (w 0x14c25dac6890edd 0x215c19f4bb7836a 0x2eee344873a9773 0x34007800913dd) (w 0x2efe17a86e6977b 0x2b8a5e0c0fb031d 0xdfc4f74ae38516 0x2f160a9881e9787)) (q (w 0x2f1e08b844f0941 0x12825e4c40d1536 0x2f2e4f7811906fe 0xcea5e6c5db0be9) (w 0x61424d4bcf8e26 0x13343a9877897a3 0x2f4e1d483610aae 0x126a5eac8570675))))))) (q (q (q (q (q (q (w 0xa5c4364bd79592 0x2f6e1c2840c97b3 0xf445eec067000a 0xd643b44bdf96fe) (w 0x14d429c879f0eda 0x258c51587470c12 0xcfa3b4c54f0f9a 0x11b43324be1946e)) (q (w 0x2f963cf887c97c7 0x2f9e1ff805109a5 0x2fa61b1835b1621 0x1e025f5c61f0c11) (w 0x1a243c14bed8e3a 0x191a5f8c58117df 0x2b9a5c7c609171e 0x1c743ca4bf38b9e))) (q (q (w 0x1af43be858097eb 0x2fe65da853897ef 0x2fee20680a107a1 0x27ba5fec06713dd) (w 0x2ffe24d8b6d01b2 0x300626c84db00d6 0x2f644374c03887e 0xd641b08be4980b)) (q (w 0x18c5b989ee97cb 0xc745ea4c0789ae 0x298408a89ee97ab 0x302e1628bbc9813) (w 0x195433086650bae 0x17d2606c637160e 0x2eac3304bb39766 0x1982608c637181f)))) (q (q (q (w 0xe8426c4c138c6e 0x305e213849a982b 0x1a3e19f868f0be1 0x18f260cc2cd0ccd) (w 0x2cd42664c1b859a 0x307658c8646966b 0x2e3a60fc74f1272 0x2d944cd8a031272)) (q (w 0x307e60f84cc971f 0x306e3308c1b0ccd 0x2e5c33285d91751 0x2ea61ab863109c2) (w 0x220420b888316ea 0xd8c0298b2696eb 0x2bfc2d7892707fe 0x105c41d887b0752))) (q (q (w 0x258c39a87cd0f0e 0x21fc29f8b9c95ff 0x1c743b681dd15fe 0x191c292857b09c6) (w 0x266c4b18939130a 0x2214438887b10ea 0x153c43984171106 0x1b14392836c9843)) (q (w 0x249c1ff857b0036 0x258c49c87350c8e 0x21ec27184171336 0x153c1ea888110e2) (w 0xea423c888516ca 0xd2c21d4c2390ee 0x1a24394873b06da 0x134400d8051019a))))) (q (q (q (q (w 0x1cc43a58927099a 0x308c292853d0eba 0x105c41d88710752 0x153c43b8b751102) (w 0x14f623c888516ca 0x16d43cf83c11785 0x1764297853f089e 0x2d94610853d10fe)) (q (w 0xf544408883110a 0x14f6439887716ea 0xea405d808907fd 0x17bc43f8269153e) (w 0x2e5c2e083ed0baa 0x1cd44c2879b0a4a 0x220420b89630d2a 0x2f0e21384968e63))) (q (q (w 0x16d2610c4cd06b2 0x187c3984c2387ca 0x21dc4398b750a7a 0x7741af848a8a7b) (w 0x73c36684270e3a 0x14d417886830c2e 0x21bc2d685a90442 0x21ec2728b970b82)) (q (w 0x886441883b10e2 0x1df42a0854f0b01 0x104421386c50c2e 0x88429284cd0726) (w 0x2f341ab845b0c62 0x2614323856d0402 0x26f449c874d0f0e 0x266c3e689631286)))) (q (q (q (w 0x21c443d887f0752 0x1784441887710e6 0xcac11885b68443 0x2e5c333881f0c22) (w 0x307a398c4e109ce 0x14fc55f4b758742 0x1cc45ba4bcd8bb2 0x2f3457385b50782)) (q (w 0x8842ec852f084e 0x21d44418877110a 0x122c0a48bae8443 0x185c14584270622) (w 0xd5c114853510d6 0x21bc18b85ad0b52 0x2e5c33285c10bb6 0x21ec27084e508ce))) (q (q (w 0xea430f883b10e2 0x16a411f85cc96eb 0x14d43c98baf8b5e 0x105420886170dd6) (w 0x133429284270852 0x1d343c3898516ea 0x1f344b18693137a 0x21ec1d4866f1336)) (q (w 0x2dd630f85e110e2 0x2f3452c8c2315cd 0x187c5ba887f0bb2 0x21dc43988750442) (w 0x162c2fa42219106 0x199c319832b177a 0x207c27085db172e 0xbdc5e74bcd89ce)))))) (q (q (q (q (q (w 0x16a43ff878f033e 0x170418b853501ea 0x2e5c332861708ee 0x2f341ab86310882) (w 0x307e27084e7103e 0x207c13481991399 0x198c28583170bf2 0x2ef2612c5db0cc2)) (q (w 0x17d42fc858b04a2 0x254421d4c278cc6 0x33420a84110877 0x261426684d10a4a) (w 0x17042d4878d0ea6 0x18441e085b492a3 0x22121e0cb970e62 0x307c3dc473190b6))) (q (q (w 0x21fc1ab83a90882 0x13845cb8a590bb6 0x22144398c250f73 0x198c15f8c269853) (w 0x14d42a083a912a2 0x14bc30b861b10fe 0x30a41ab845b0882 0x11e4398861f0f72)) (q (w 0x21c443d853d0442 0x220c43b8873110a 0x21f429f8be48443 0x14bc213848b06c2) (w 0x1cc65298b8e8a7b 0x15c3dcc0c50d11 0x25461d485ad09a6 0x31c5888be70d11)))) (q (q (q (w 0x17044a885390c1e 0x1c74390876d0e62 0xd8c27084e509c6 0x1234292836106b6) (w 0x1e1c39a89850916 0x258c4de8a030e9a 0x220420b899b0f9a 0x21cc41d887110f6)) (q (w 0x1c82398c8750862 0xd6c1b184e512a2 0x1e1c245848d099a 0x266c3e689bd0e9a) (w 0xd5c43f845b0752 0x21ec2e085db0b9e 0x12325c7c83b10e2 0x26f416f82f7169e))) (q (q (w 0x294c23a899b1286 0x17fc2708b971836 0x21cc4428431171e 0xea4587447590f2) (w 0x13341f98524961f 0x26f43a689850916 0x2d3e4cd87cd12c6 0x21d4218873108ea)) (q (w 0x11d6442887310f2 0x249c398c01b06d9 0xc4a5c7c41707fe 0x73c43783170472) (w 0x21ec30f86230cca 0x18225f2c4e11076 0x131429c8be50982 0x1c943b68b8f0752))))) (q (q (q (q (w 0x15f42bd86c50e3a 0x21ec2f585ef0ade 0x105c27184e510e2 0x266c501866f0d26) (w 0x1a543cd89630e6a 0x2f9e529885a97cb 0x11e44428be50b82 0x77c2b14c2789c2)) (q (w 0xa5c32689710ada 0x21f44368a3710de 0xea42e085a90a6e 0x30a62ff859f0a8a) (w 0x2f9e2708be71109 0x2f9c2e78c2910fd 0x1f3437b89390f0e 0x2204442866f1336))) (q (q (w 0x11d44398879184e 0x2f9e100858088eb 0x14dc30089430c8e 0x2ebc613c99b1272) (w 0x1b14375877d0f26 0x1e1c1d48b0f085a 0x15b45c34c298f9a 0x30a443f85cf0bea)) (q (w 0x261429284150822 0x21ec4cd89631272 0x22145b0888110e2 0x30ae602860e970f) (w 0x2e1a616ca371109 0x11d6439887908ea 0x21fc1d485370b51 0x2d3a5c3c5c10b9e)))) (q (q (q (w 0x11d41104c2f8862 0x1dc2110c87710f2 0x221423ac667062e 0x14dc398477189c2) (w 0xea42d483ff07fa 0x2f9444085cf10fe 0x1e1c39a87710b82 0x19bc3e689630e26)) (q (w 0x14743628725110a 0x21c443d84e50a3e 0x221425a84ab0972 0x6c34487288ee3) (w 0x2e3c21b805717cb 0x16b4268892707fe 0x1e1c3a683a9161e 0x105c4b187350f9a))) (q (q (w 0x10dc0288be49863 0x134449383ff171e 0x126a5f2c417099a 0x30d62138c338226) (w 0x1db429c8c378c12 0x30c45f283a30e3a 0x21ec2f586410ade 0x12ac25c883b10e2)) (q (w 0x280c25e87ff096a 0x1cd43e6874d1336 0x105c34a879b12c6 0x142428583569863) (w 0x63a61dc6671873 0x133c20081410112 0x30cc24f842706b2 0x1ffc20b8c3d8226))))))))) (q (q (q (q (q (q (q (q (w 0x1cd43e6874d097a 0x30d45874c3f92c6 0x173c621c87f1883 0x17e41348be0988b) (w 0x30f62918c3c97c3 0x30fc4408c4517c2 0x1c4c25e87ff10e6 0x1cd43e6874d0cde)) (q (w 0x142c5734c3f92c6 0x312629a860e988f 0x21dc4398771187d 0x310a61fc88513f2) (w 0x310e25e87ff0bb2 0x1cd44c28c3d0a51 0x30f63e689630e9a 0x16d4625c3a10999))) (q (q (w 0x3136297853f084e 0x1ffc43b84171879 0x11046194c4f897a 0x2f82628c5db06ae) (w 0x19bc61e87130a46 0x21cc25e87ff18a2 0x21dc4398c4f1102 0x30fc441888513f2)) (q (w 0x249c2a885ea97c3 0x1cd43cd85a9171e 0x1f344b186950f0e 0x176443f83a9189f) (w 0x314625584b90b82 0x220c5d483c10a5d 0xcec17881ce8783 0x19bc62787130b8a)))) (q (q (q (w 0x7d41e0887f0752 0x18cc18b832b177a 0x22046288b970cce 0x138444184ab1076) (w 0x139c40f851d0a3e 0x139438e86c50e4a 0x12e425a887110f6 0x18c42208b8a8783)) (q (w 0x13842ed84749717 0xf045c5835710ae 0x138428f84e7103e 0x1ffc61f888317c2) (w 0x21e411089f9097a 0x88643b8873110a 0x198a1e0c68b0f2d 0x66430f881f0652))) (q (q (w 0xa0c2b68bbd0c8e 0x1f742fc85f5050a 0x261449c85250832 0x11d64b1899b1616) (w 0x2ef25c5cc4d157d 0x187c42d4ba98506 0x134a61fcb9717c3 0x1c943984b1b9636)) (q (w 0x147436283ff07fa 0x67c3ff4c4d8972 0x10542088c2898a7 0x67c19d4c298a4a) (w 0x10c42608c4c98ab 0x188c17886091286 0x1c743b681cf0a72 0x15bc2be857b04f2))))) (q (q (q (q (w 0x1cd420b85eb0bde 0x27dc4cd8a0312c6 0x315e27184e516ba 0x12fc28d83f10441) (w 0x6c4492896e98b3 0x139c25e881f0ffe 0x24960c885290a56 0x14e41ba8bc30c11)) (q (w 0x17c42b7864110fa 0x1e4c3b68923048a 0x21c443d86eb0e3a 0x30844934c5b8712) (w 0x105c62d83a31843 0x310444289f9096a 0x266c50187530e6a 0x261434a892518b2))) (q (q (w 0x12f43ff841712c6 0x27dc5b089f91862 0x1dc4618c88516ba 0x306c2e08c5698b7) (w 0x249462c83530bfe 0x105c34a8963130a 0x20ec4428c3109c2 0x73a62bc87b10e2)) (q (w 0x17c43118c5d83ee 0x15bc29b87bd0ab2 0x105c6278b8f0b8a 0x27dc4cd8939156a) (w 0x1443dc4b8f96ba 0x2e3c218848d09a6 0xea449383ff0036 0x1c843928c5b18ae)))) (q (q (q (w 0x139427186c50e3a 0x249462c83891862 0x1cd43a38753130a 0x21ec20b89630d2a) (w 0x1ee6442883b10e2 0x127c24b80dd08b1 0x150c618c375171f 0x173c1a8835315ce)) (q (w 0x17fc4fc851b0442 0x313e43f888107e2 0x14a420c81ab0fb9 0x16242b04c578322) (w 0x31046274c5986ea 0x27e425e87ff18ae 0x258c4c287b9097e 0x173c23a4c4f910a))) (q (q (w 0x11d4614887e88eb 0x21ec4b18985189e 0x1ee4440888510e2 0x30a61a98c3088eb) (w 0x11d2618c02d03e5 0x2cac3ff47718ee2 0x14ac20c87dd0362 0x3164627c2210322)) (q (w 0x173c5c3854510fa 0x17fc25f851b07e2 0x2e1e4428963130a 0x88462bc3531835) (w 0x317e28d819118b7 0x10643ee81b118b5 0x146c1f88c5f0a56 0x1ffc0cf8b2a98b7)))))) (q (q (q (q (q (w 0x17fc25f8b8718b6 0x2e1e4428963130a 0x17042e7895110fd 0x313a4a8c83b10e2) (w 0xd6c390895118ae 0x10c4246848b06c6 0x24e43c38b8710ea 0x1d1c3a989850e26)) (q (w 0x258c337899b0f9a 0x146c1f8887110f6 0x138444285ff097e 0x139c40f84e309ca) (w 0x1dc43dc888108ea 0x1dc61ba856088eb 0x15bc43e87b98a7e 0x27dc43f85eb0ada))) (q (q (w 0x310c20b8b5d1882 0x254625e87ff0b82 0xd645c3c113093d 0x14d429f87771887) (w 0xd445738c4110fe 0x2614492887f0442 0xfc44b186951882 0x12f43ff84bf0a36)) (q (w 0x27e44408951082e 0x254644284751106 0x21fa627c35115cd 0x14fc62c4c578752) (w 0x12f462287fe98b7 0x317e1cc85f4988b 0x1d345c5cb8b170e 0x310443f88830f9a)))) (q (q (q (w 0x254462284bd0ffe 0x2546442847513f2 0x1762620c24b0461 0x1cc41fe4c4598b6) (w 0x25445b0473187fe 0x67c61987fe98b7 0x21fc5878b0b084e 0x2e2c5784c618b9e)) (q (w 0x22142fa856d0c9a 0x266c3e689390e9a 0x316c4408c611106 0x3072578c47512a2) (w 0x1054208843b08be 0x26142688525019a 0x1f344b189390e9a 0x21fc1d48b0f1336))) (q (q (w 0x21ec23c8c6115e2 0x254423a888510e2 0x100a21dcc5b1102 0x2c4433e84d100a2) (w 0x14ec248855d003a 0x104438e884d0eda 0x1d3439a89850a4a 0x1f344b189bd156a)) (q (w 0x2d3c21484331336 0x316c5a24af186c2 0x124400b8402968b 0x10445938b8b86c6) (w 0x16b42928057082a 0x1e1c39a898509a2 0x1f344b189bd0e9a 0x2d1443f83a91336))))) (q (q (q (q (w 0x2d3c41d887b0b82 0x2d164a8843b10ea 0x2b9c578853f10f9 0x167c29783510712) (w 0xfc441d887110f6 0x2d3c2138883097e 0x16bc1b081dc95e3 0x19f402880570806)) (q (w 0x1c74426876d1716 0x134429284150822 0x1d343c38735130a 0x266c3e68963137a) (w 0x2d14578887f0752 0x21d45a784330852 0x20ec438887b0876 0x21fa21dc95108ea))) (q (q (w 0xdd41d48951927a 0x15b42b7887d189a 0x2d7439a89f70bd6 0x14742558c5112c6) (w 0x21ec25c86c50e4a 0x170427184e510e2 0x694089818e95e3 0x22461a84d30282)) (q (w 0x258c3a6873507fe 0x173c43f83a90f9a 0x139c40f8af11102 0x2bc625e87ff0a3a) (w 0x24d25a2c53f0b69 0x52414e4b4f84d2 0x73c11c8313061e 0xcec19e82f105d2)))) (q (q (q (w 0x7d433787130d26 0xcac194886f177a 0x20ec5788667062e 0x147c273881f09c2) (w 0x1c7423a888313f2 0x221425c834f0dd2 0x138c272887110f6 0x1ee42ec429d8876)) (q (w 0x1c9439883a910fe 0x17ac2b6857b0d8a 0x11e4438887b0b82 0x2eb449346e990fa) (w 0x16d457383a106a2 0x1cc462b83f10a7e 0x12fc442887d0dd2 0x1c94440841708f2))) (q (q (w 0x1ba6438887b0d8a 0xade32682b70c4d 0x1ecc374856f0f7a 0x24941108389069e) (w 0x24e439a898513ee 0x266c4b18b5d0d2a 0x21c443d8881082e 0x12fc28d888507e2)) (q (w 0x220c21d84e309ca 0x185a110c29d08ea 0x316460f46e98882 0x21fc1d485a90a6a) (w 0x1e1c61f85c1188a 0x11d444188850f9a 0x1ee621d8221053a 0x191a374c6310dd1))))))) (q (q (q (q (q (q (w 0xae419d42b7856e 0x19bc38989430c4e 0x15441fe8521146e 0xe241a787b3056e) (w 0xea42d486e906ae 0x173c2ed887f0a82 0x220c438887b0b82 0x266c49c84e309ca)) (q (w 0x258c39a87cd0f0e 0x30b44a1455190fa 0x1ee42a88b970c3e 0x11d421d88850442) (w 0x13044934221853a 0x2bfc4a845518916 0x1db4441887d03ba 0xd84438887b0e3a))) (q (q (w 0xd3c3d982b70ada 0x1cd42a8835906b6 0x266c4b189bd1272 0x138c272887110f6) (w 0xe245ba8b9c8f73 0x14d40ee876d0e3a 0x173c43f83a90b52 0xfc4438887b0b82)) (q (w 0x21f444184e309ca 0x88443a87b91102 0x221423a843b053a 0x1f343c3899b1272) (w 0x221421d829d187e 0x173c2d6887e924b 0xc5c5ca49518b82 0x2c9c02989510cce)))) (q (q (q (w 0x2e2c1fe8403082a 0x1cd424584c10986 0x258c34989bd0f0e 0xd84337899b0f9a) (w 0x21d43dc8881124a 0x221441d887b0442 0x11d421d84e509c2 0xdd42b44221853a)) (q (w 0x10ee2ed8b16853b 0x1ee61f884758b9e 0x122c21384e110ee 0x24961b0899b137a) (w 0x28de1ee83d907f9 0x2214330861f1839 0x15400b868895e3 0x2bc257fc40107fa))) (q (q (w 0x8844cd8939124a 0x24964fc887509c2 0x73410086271285 0x1df43da82b70b02) (w 0x266c49c86c50e3a 0xfcc5d88560839b 0x122c5bac58906b2 0x73422d845d06ae)) (q (w 0x21f42f0887110f6 0x1f343c3899b137a 0xc9417a81ce972b 0x2ef419e833f0556) (w 0x20ec43d8269050a 0xc3c30185aa972f 0xcf417a82810472 0x187c332831710de))))) (q (q (q (q (w 0x17ec2b686470c9a 0x1b943ab84ed172e 0x21ec36286eb0e3a 0x1f742f084e110e2) (w 0x2e76169886c8c07 0x1174512860d091a 0x2e543018bad8c42 0x17742e785db10fe)) (q (w 0x26f433786930e26 0x1e1c4cd89391406 0x106429085c10f9a 0x88444284150822) (w 0x180e49289f910ea 0xe241ab84450f71 0x1784438887b039a 0x21b23dcc8830bb6))) (q (q (w 0xeb43438b95820a 0x160429a87810b52 0x7c1ac82010ac2 0x122c4a186470b12) (w 0x11742338357091a 0x21c43dc845b0696 0x21f42f084e11076 0x1e1c4cd8939137a)) (q (w 0x21fc2ed85c10f9a 0x10d457f434b8b9e 0x1bac1ad848b0922 0xeb627687570eb2) (w 0x21c443d834b175a 0x280c4de88771076 0x66439a899b1272 0xd2e4b189850a56)))) (q (q (q (w 0x15843d8856d056d 0x14d443e81dd0d9a 0x10d45f78c2688bb 0x1ec60a9818e8eb3) (w 0x11743ac848d01f6 0x16a41ac808900a6 0x28dc1ff8b8b12a2 0xd2c1a4834d07b2)) (q (w 0x173c43f8199103e 0x178443b883b10e2 0x1e1c4cd8939137a 0x6442e087350f9a) (w 0xd2e4b189850a56 0x32421e8aff0e75 0xd2a1a6c48b0922 0x21d411088850c06))) (q (q (w 0xd321a5c92513f2 0x1ec221ec41506b6 0x180e07d81910112 0x24e44fc84e115e1) (w 0x24f21a5c34b1336 0x2ef41ab858b18be 0x9341668631077a 0x199c33089d5168a)) (q (w 0xf2426e42cd8b9e 0xd5c222852e8eb3 0x1ee61418b968f63 0x24963238be70c95) (w 0x27ba4a8c6c50efa 0xcd42f74b8b81ba 0xeb45d6c3e3172f 0x20ec438887b0332)))))) (q (q (q (q (q (w 0x6641d64bb1882e 0xeb641d887110f6 0x2a625f3c3291779 0xffc301848d0c0a) (w 0xeb427583d9103e 0x1bdc43b8bb11286 0x1cd44cd89bd0cde 0x26142958b5d13ee)) (q (w 0x1ffa54cc41712c6 0x3ec09082df027a 0x15b41ce848d0c9a 0x14f458f8561084e) (w 0x220c1a6853f06b2 0x26f441d88711532 0x64439a899b1272 0x105c4b189850a56))) (q (q (w 0x21d44fc834b1102 0x1232090c221110a 0xffc2d486030c02 0x13ac1f183d9103e) (w 0x21dc5d88943075a 0x1f343c3899b137a 0x14ac5ae89f70e6a 0xeb620b8963130a)) (q (w 0x13b6375875709d9 0xf8c1ec845d0b51 0x21c443d819909da 0x14f6213861688bb) (w 0x10f41a6835908b9 0x21f4090887f075a 0x24e44de883b10e2 0x1cd43e687871336)))) (q (q (q (w 0x105c4b189850a56 0x21d44fc834b1102 0xd32090c221110a 0x1ef43bb848b0c02) (w 0x21c4090854f06c2 0x21d411088851076 0x24e44de841713f2 0x22044b187351336)) (q (w 0x2e7430641218696 0x484233885a8697 0x10e2090c88513f2 0xd363058609019e) (w 0x2ffa1d6c76d0a71 0x10f626c84db0792 0x11762e883bd0b69 0x18062e78c031835))) (q (q (w 0x1374226815713dd 0xefc5ff475789b2 0xed23dec4d909b6 0x2a6620083fd00aa) (w 0xca58fc3e9016d 0x46404d83770082 0x1f742ae81df1366 0x664295841907e6)) (q (w 0xe841d284dd09da 0x14dc30485a90c42 0xd5c1c48c5910fa 0x151458b8427087e) (w 0x17042e785db10fe 0xfc4438887b15e2 0x2ad409084e1110a 0x1e1c4cd89391406))))) (q (q (q (q (w 0x21dc4b189850f9a 0x13b2019c5ff0442 0x191c2bd8199175a 0x24e4438887b1286) (w 0x14ac5ae89f71336 0x1cc2020c963130a 0x9e40e7856f0e32 0x15ec0cc84ed07b2)) (q (w 0x17042f585ef0afa 0x21ec020862314a6 0x1cd4270883b10e2 0x105c2958b5d13ee) (w 0x2e5a020c963130a 0x116c5128c1b0b82 0x220420b852b0082 0x138444285ff0066))) (q (q (w 0x266c49c812108f2 0x2d744fb8963130a 0x1ee42fe40338442 0x15b44bd8b170bb6) (w 0x13b438e87b5056e 0x21dc270887110f6 0x1042748bc48083 0x106429088810fba)) (q (w 0xfc420a84170822 0x112c27084db110a 0x1282020c8771106 0x1041fe83590f82) (w 0x136426d83a100d6 0x1cd401988830896 0x266c4b187131272 0x21dc09084e10cde)))) (q (q (q (w 0xdd44b340338442 0xef41e4835713de 0x1ee622689ee8083 0x15142ed8c5906ad) (w 0xdb25cbc6011836 0x1cb41da8a990002 0x1b143758c4d0e4a 0x628e84b50972)) (q (w 0x207c1ac89670ead 0x10400084eb146e 0x21ec2cf843d089a 0x12f43ff847910e2) (w 0x138443b887d1806 0x127c1bf89b28003 0x31341d084dd0226 0x11e4270887110f6))) (q (q (w 0x1cd425e87ff096a 0x8aa1b6c87d12c6 0x183436881cf0522 0x1c9438c80530472) (w 0x16b421386410afa 0x17ac2f783ff0e62 0xf541f183d9162e 0x2204000887f06da)) (q (w 0x21ec43e8c03172e 0x12e423c83f11076 0x1e1c4cd8a030a3a 0x27dc4b187350f9a) (w 0x17fc442803316ba 0x88443b84e10242 0x17c41f187328003 0xdb62b7822b8bd6)))))))) (q (q (q (q (q (q (q (w 0x16dc12683c90461 0xed62e786670b6a 0x21ec2cf836d1102 0x150c270888510e2) (w 0xd6424f46d18a9e 0x190408985570e33 0x176c58b84270c12 0x17fc4428c031836)) (q (w 0x16a2398c87f0a6e 0x21da51bc3e307b2 0x266c5018ab50e62 0x17c42e28c5c8e63) (w 0x156439888810bd6 0x1cdc1a686230c82 0x14dc51b871d109a 0x27dc00086d110fe))) (q (q (w 0x2d7455a8a030f0e 0x21ec2ff899b0f9a 0x13841f8883b10e2 0x88443b812108f2) (w 0x1ffc28e84b50972 0x64428033097a 0x220a019c44b1801 0x138409080330002)) (q (w 0x1e4a000c22110ee 0x162c5d441218dae 0x1a24114886e8da3 0x20ec438887b0e42) (w 0x18841a58a248daf 0xfcc2d68b950dae 0x109c245848d06c6 0x173c2ed887f162e)))) (q (q (q (w 0x10542088af10b82 0x24e43c389850a4a 0x1f344b189bd1406 0x21dc44283f11336) (w 0x2d8444088750442 0x66440f434b8002 0x2c2c398c4fd0daf 0x411088770696)) (q (w 0x1cde34587828697 0x122c1ab85c116e9 0x187c22f8c250cc2 0xb3422d887f10b6) (w 0x21c443d887d039a 0x1e1c4cd89bd1106 0x149420884150f9a 0x2d844408963130a))) (q (q (w 0x180c60a8402839b 0x12442138199103e 0x2c2c0e683610916 0x258c39a899b137a) (w 0x21d41a58b0b0e62 0x41108877110a 0xefc06f8bca839b 0xb3658b84d909b6)) (q (w 0x29644bd85891389 0x27146018b968697 0xd2c2a2860398b2 0xd2e442885b0c3e) (w 0x4f221dc43b15e1 0x10ec4e280450226 0x21fc29b8609084e 0x191c16f856d12f6))))) (q (q (q (q (w 0x24e450188851286 0x67c3ff81911336 0x28962ff834b10fa 0x15b418b8acd103d) (w 0x29644bd866309fa 0x109c6154acd8b9e 0x21fc29b87310876 0x21f4512861f159a)) (q (w 0x280c44285ff0696 0x125a1a5c99b1272 0xb344e2843b86ea 0x2b3430b861b0a82) (w 0x220c225885b0c3e 0x149420c87dd0696 0x22044b18b0b130a 0x444283f116c2))) (q (q (w 0x7361108877039a 0xb3619d89870a4d 0x2e1a1a5c43b0a5d 0x81c0f9473186ea) (w 0x17e44b3856910b7 0x18044e283750b12 0x93411846018b9e 0x302424c4a258cce)) (q (w 0x126651289c518be 0x126421f84d51835 0x150c2da85b70792 0x2eea24cc5cf0c02) (w 0x1824305834d019e 0x1574027864103da 0xd644f7886d0aae 0x21c43e8849716da)))) (q (q (q (w 0x180625a84ab1076 0x1a0c1d285c70b51 0x13c344867d0e42 0x21b44f7829903ca) (w 0xd641b2849f022a 0x190431185570ab2 0x109c22686090c1e 0x20ec438887b0c02)) (q (w 0x1ffc43b84b50972 0x45643e8537097a 0x2ad450187870c06 0x21fc2a2899b0f9a) (w 0x1ffc4fc88830932 0x21dc44281cd097a 0x112c61944998442 0x21dc4fc84990c07))) (q (q (w 0x73425e87ff0442 0xdd44e24499910a 0x10f624b843d0fa3 0x17ac1ab856d0ee1) (w 0x28962da85c10baa 0x170460d87311389 0x14d430486410bd6 0x113421f8041144a)) (q (w 0x12f43ff843d084e 0x1064fc8883110a 0xf2449387c10e31 0x17ac2e085b50742) (w 0x10443e85430ade 0x734110887713f2 0x1cd44cd8a03110a 0x105c4b18b5d13ee)))))) (q (q (q (q (q (w 0x1b5a020c4991102 0x249c4e283a10eae 0x2e1c1ac837f06ea 0x1ffc110887713f2) (w 0x14a439a81cd097a 0x220420b8963130a 0x45444280010932 0x27e4441804110fe)) (q (w 0x2ad444281cd0442 0x1f343c3899b1406 0x1060ab8ab28003 0x21dc4fc86030001) (w 0x73425e87ff0442 0xb0c1514001910a 0x54c04d818e822b 0x1ffc40f87dd0222))) (q (q (w 0x6440cf81990342 0x15ac1cc856282af 0x88632d8616839b 0x14fc5a283e515cd) (w 0x12661bf849e887b 0x180e2e78c5f092d 0xcfa398c6110cc5 0x3bc07247578e12)) (q (w 0x1cc63988ae6944b 0x2b3626e80e108ad 0x7ca578c00116ad 0x168c1874b5793ea) (w 0x2dd60d485328b47 0x21e242fc85f0ffd 0x18325cbc0010a66 0x176c60d4b9d884e)))) (q (q (q (w 0x3841e784dc9753 0x2eb658b84570016 0x25ec57385890a85 0x34407c4bb18b9e) (w 0xcea068c13d027e 0x21ba5ddc94314ae 0x1ffc17b833b063a 0x207c0c88885035a)) (q (w 0x2bc433787130a0e 0x60008879172e 0x2240c781111715 0x13741d083c907fe) (w 0x207c3ff815309b6 0x2bc60c88199033e 0x220420b8b5d1312 0x13ec27b83569717))) (q (q (w 0x2f1630f8652972f 0x127a5e5c1190931 0x27bc1bb8c018232 0x14a2601c3c91662) (w 0x173c41e4c09928a 0x30762c68ad2982b 0x2bf421383570c1a 0xc7440f4c1f89b6)) (q (w 0x307c0a081530622 0x1f3450186fb181a 0x21bc43682971336 0x9a419e4c1f8002) (w 0x173c33383170bf2 0x2a64395884c984f 0x2de4254836107b2 0x300a615c461082e))))) (q (q (q (q (w 0x136c26e8afd089a 0xa5c18e831095fb 0x1832601c86f10da 0x1cb430f80030536) (w 0x100454c8adb00aa 0x109c1ac8377124e 0x2db4275886f093e 0x54c009881f0232)) (q (w 0x30ac43a8afd1366 0x220420b85290a56 0x26244c28713184e 0x2d744b1866f1406) (w 0x21ec60f887d1336 0x220c1f8883b10e2 0x2a66000859f10ee 0x2bf60008c151715))) (q (q (w 0xed4440841715e1 0x2bf42a18b5d1312 0x25ea1dac8771532 0x2a6620b88810b22) (w 0x2a64578c1990a51 0x13f440f8963130a 0x41da84e1138a 0x2d5a1dac87710f2)) (q (w 0x161c2b085630062 0x2bf65f685829533 0x1982018c03103e5 0x187c58b8b578bb6) (w 0x2e2e307860b084e 0x137421383a114c5 0x30145c54a6389b6 0x21f429b899b1406)))) (q (q (q (w 0xfc420b88811532 0x15825c5c00110fe 0x182a018c5630062 0x199c30f83170b46) (w 0x22042f585c10cc2 0x21bc018856d0b0e 0x1bec4fb8c051356 0x266c3e68b5d1406)) (q (w 0x207a2d1c0011106 0x298c0a081531806 0x1f3450186fb0f0e 0x168c43e85371336) (w 0x21fc2a288831716 0x168e1da887910ee 0x16345c5c9ab0061 0x258c4c28af0983f))) (q (q (w 0xdd424f4af1882e 0x307e60f8000984f 0xcec615c2df0ca9 0x182c18e81990c3e) (w 0x266c5018c0510de 0x21f429b866f0e26 0x271427e881f183e 0xed443f85450b46)) (q (w 0x21dc43c88830002 0x168e2e885f4876b 0x8c260fc5d10b69 0x16342b0406980d2) (w 0x1dc62c68770985b 0x136261fc20f1779 0x27f43334acd959a 0xbf45de4c458bae))))))) (q (q (q (q (w 0x15b432886570c72 0x12b425487ff0456 0x21ec294852b08c2 0x1a42df4c4d90e2) (w 0x1ee424b4069988a 0x2bf60ff8afc8f73 0xcea628c15509b5 0xef459e4ae595ca)) (q (w 0x1a603484dc967b 0x315e4cd8a030c11 0xed462dc4f30a59 0x2bfc24943b590ee) (w 0x2c444408363082e 0x183c30f80cb0e8a 0x20ec2a785390c12 0x1c743b687210862))) (q (q (w 0x3176438887b0746 0x2ef2630c56d0ab5 0xcac3334c639356 0x2faa633c5d718cb) (w 0x15b43b686510a72 0x15441ad822b0e3a 0x207c6338c4d0a3e 0x138427284e309ce)) (q (w 0x153c2cf887110f6 0x305444084170862 0x12a42518c5c8aa3 0x154461784cf099a) (w 0x1cd43a387531406 0x258c4cd875d0f36 0xed400084310d2a 0x154643c859f1106)))) (q (q (q (w 0x26aa5f5cc150001 0x18e43048bbd0a6a 0x2c1c5f34c5d8c3e 0x17545724be78cca) (w 0xdd434a83570e12 0x8243ff8569033e 0x163c32b82df05fa 0x319c5f38639177a)) (q (w 0x13842738c0d103e 0x31a631b865095cb 0x2d840cf8c3d0ffd 0x1a543ae85290322) (w 0xed42a8887515ca 0x2fac44084170002 0x2e5457f455190f2 0x124c28e84a90e42))) (q (q (w 0x21ec21883610916 0x138c272883b10e2 0x17dc107865695cb 0x2fae2e78b958b26) (w 0x73c1578a490c15 0x1ffc0cf82790676 0x15b432b82df05fa 0x17bc2f5886d0e3a)) (w 0x21c443d85c10f46 0x2fac44081f51076 0xf47 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116963082640941102),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(24,127558852821160),(25,1094495670428688430),(28,3122240455364105195389349438561857214248787978),(32,8966104026352293486731),(49,13892804747),(52,1058470172011749578),(65,923333041904107668),(104,64079857652130375701569672),(138,16443138194),(144,2990441),(171,986362541938950177),(201,16616688732438838669006218255830958086),(219,15100747921),(221,80273610948643),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,127008761258150),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(238,194621209362531),(247,10847144907794660253702),(248,10847144912192706764806),(249,11275657350),(258,128452205509049651562856456),(272,1094505016747335890),(275,2170465435547780508135207559380998),(277,500916914047728736808782219252895958237250),(278,10994736874783114616842),(279,10994736881380184383498),(280,11544125578),(281,15704883371),(282,128654404575370),(292,126034501461787381667807244),(334,1044962121573015718),(335,2312442300355490579888528234397714),(337,12081062034),(338,16241819827),(339,133052988022930),(340,16241811602),(347,931043344366741608341088960596),(349,126034796609696959604080660),(358,316941969976585270537314828320),(380,693282995252667918627511648273),(385,16644513944),(386,11806492698715896414225),(421,8966176092743297286190),(422,916177787583101432530488442964),(423,14794739153262386675778),(436,12027664488512367419398),(437,12027736546106405347334),(438,4103511361208363789542352484517682080536657986),(470,222108463186019),(472,12175256455500821782538),(473,12175328513094859710474),(474,8928800644110813356078),(480,13466573562360965169186),(540,12470404365078758055954),(541,127008023134409),(542,73450951463264434129682638),(558,1085496717980950733),(564,126034796753829742013726740),(570,8892398117600668303566),(588,127008022642823),(630,247616118703174372530829410332),(631,123709890977992),(632,13893189793),(663,1094503916161794094),(668,194620672491619),(669,194621209395299),(670,134156727894099),(672,15705358563),(673,16242229475),(674,16242262243),(680,599234011929431051260587008046),(704,13282160193960348811304),(705,13282196222757367775272),(706,13282196226605859799080),(721,132506923630797),(741,269902968788159846498022473772),(742,1639371844329504812),(748,1094505017351143470),(768,4126125181804858057416418292803265232854786094),(769,1085496717242679497),(787,1675403390463148084),(788,1675405039931916340),(794,136905507045596),(823,28992077918),(830,14351864145614343323654),(831,113809588076679),(832,14499438098204019736582),(833,14315123789751604543522),(834,963869287847886934),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,1896072624640409638),(839,38689795660247137419395104),(840,2842939),(841,3547451),(842,27717009502),(843,3318025),(844,3186959),(846,3318031),(848,3481873),(849,3514641),(850,3186967),(852,3318039),(853,3449113),(856,3416349),(857,3514653),(858,3547421),(861,3318049),(862,14499591230488700059682),(863,14647165183078376472610),(864,14794739135668052885538),(865,128452353101016640017219596),(866,14499591248083033849922),(867,16617053857906804222971012032785301525),(868,3186983),(870,3187043),(871,3186987),(872,72846377854950238275641390),(874,3187015),(875,85768416903201),(876,2629935),(879,20335034462),(881,3547439),(883,282280554095039643588122443794),(884,133605831139541),(885,14647165200672710262850),(886,3383607),(888,2548015),(891,3547447),(892,3383611),(893,3416379),(897,963853888912826423),(899,80273610948709),(905,3547457),(906,3285347),(907,2028448957264014187361744988487686),(908,14429634631),(909,3318099),(910,14942313105852063088706),(911,1035908187906162790),(912,15052993570294320398402),(913,1089951383434608754),(915,1080944184179867760),(917,3187019),(920,601710194387003692096840892604),(921,269902968788159846498022473777),(922,3514703),(923,13318999609771288756258),(924,702641815480746012),(926,1116972981198831736),(927,3383639),(929,8671005660219421860040),(930,136905574195431),(931,3514711),(933,3383643),(934,3416411),(937,3514715),(939,1855553418979311648),(940,1058466873409224843),(941,1053922586415644778),(943,3088737),(944,113813010866315),(945,3023201),(946,122408203798455938494070850),(948,1520415186962817106571511853606216649854713179204422828098),(949,38689094629935189986754589),(952,1121523315976626377),(953,3039591),(954,7302553858654636807934968194465862),(955,594280736814521845436060844078),(959,7637861867658526375982),(962,3383659),(963,3416427),(965,264948790558054204299589271594),(972,136905573687442),(975,9150666051479267770566),(976,16644055086),(977,152227653301546821882980470722188315605771868473890323876448665646),(978,3383667),(979,1117021357562339383),(980,3039595),(984,8966176086145489240110),(988,8080642287065581535278),(990,8117553798962191376430),(991,810746350761476242),(992,118207634554926),(993,121509928083598),(994,11806492700365767835677),(995,73753441132045579415355603),(996,4722911475605470642232),(997,38690090808160015501156377),(998,27918336094),(999,932323744457015329),(1000,1040453024656056519),(1001,23019389022),(1002,132505983885488),(1005,1117025214175748296),(1022,684627416971264024),(1038,20106703344301110340738612848971055138),(1054,136905372827879),(1056,80273610948662),(1058,80273610948666),(1060,927821796849270862),(1062,14315123807345938333762),(1064,981864992377716826),(1066,1008886590141939808),(1067,21542994014),(1069,11879637126),(1071,83568722558999),(1073,7637875396049594531886),(1075,133605831188693),(1077,133605831123122),(1168,133605361377478),(1169,1639370194860736556),(1170,7627077366491404415415201427030088),(1171,12322934001327489499206),(1172,196819561537603),(1173,196819561537571),(1174,3383655),(1175,1085495618804916445),(1176,2941231),(1177,9150621011627119288416),(1178,576512433376854048),(1179,9150666047626010296409),(1180,3449209),(1181,3088705),(1182,1094503917638443206),(1183,3383599),(1184,316949223900419807795522879510),(1185,4722911482202540408888),(1186,23690477662),(1187,4722803383716452892704),(1188,3088743),(1189,4722789869618968805446),(1190,3481959),(1191,1914086473058533414),(1192,4192714342002547144192284552566689011404963906),(1193,1058466873409683663),(1194,113812742398087),(1195,113812742267015),(1196,279805884750263087619675389990),(1197,11142297321521979711530),(1198,269902968788123804504984715298),(1199,11806492730052581908512),(1200,8855419025868775497821),(1201,28723642462),(1202,1080949679992578107),(1203,118210788794503),(1204,123159933796447),(1205,11142315338119512449038),(1206,911162559004888571988586995760),(1207,1020099166546597750554042433568),(1208,1396182408629731366),(1209,15101296673),(1210,12416606354),(1211,16375980203),(1212,38687840102700145896063002),(1213,16175161576),(1214,136905506832562),(1215,136905574195401),(1216,963850593868234838),(1217,968361891083747464),(1218,3514721),(1219,2892097),(1220,3481935),(1221,2744623),(1222,3449143),(1223,316941969902793790644325449754),(1224,15033442362),(1225,123159933100122),(1226,86322065752122),(1227,2028448957264014187371642338213922),(1228,127008023109834),(1229,28186771550),(1230,15101305032),(1231,120410416455834),(1232,119861130412127),(1233,1008926173097484383),(1234,3481903),(1235,1445681871819423758),(1236,8264798949191549976654),(1237,136904701657257),(1238,8265105195616082903135),(1239,123159665295455),(1240,123159664386094),(1241,120406926213166),(1242,38687692510729859577937942),(1243,1445686270402805782),(1244,1414228693312036890),(1245,15101288608),(1246,3449175),(1247,4722789871818260496410),(1248,4722789847626051534862),(1249,136353803845689),(1250,14832853192),(1251,1117015867252219958),(1252,136354475016249),(1253,16712097976),(1254,29319919527920163138961440),(1255,123159664386106),(1256,2580791),(1257,136905506963634),(1258,1094504467595583658),(1259,1053962173465329862),(1260,1843400),(1261,136905372803297),(1262,136905372737720),(1263,9187528005075795230806),(1264,136353804197974),(1265,16712098024),(1266,16174915760),(1267,16644833409),(1268,126454307012669),(1269,133051376877629),(1270,13208413754460270542886),(1271,80273610948654),(1272,1085494517682479240),(1273,118211795402899),(1274,16174620839),(1275,3481969),(1276,1117010361842343982),(1277,13872496542762679066649),(1278,129206173802669),(1279,127007485706375),(1280,28714054462873773724016654),(1281,3449203),(1282,3039547),(1283,3039553),(1284,118211392684167),(1285,16644513965),(1286,101716705247376),(1287,539785080026943203427597344800),(1288,1035947767102824487),(1289,255044362147287244147764895758),(1290,124524082331787358871683128),(1291,118211593977902),(1292,28714165183877209697525786),(1293,29319956259256182507708430),(1294,123159933730911),(1295,119860592631862),(1296,2028404384168011861222355525255174),(1297,13873000952519625441336),(1298,63475173277808086433841299),(1299,78620316352528),(1300,106389641527148872540094481),(1301,3416435),(1302,11142315338119445266446),(1303,38687840053155602192662542),(1304,8265127718561686536288),(1305,136349642858551),(1306,136347495784491),(1307,1630361895557636173),(1308,1089994268951330911),(1309,123159127515190),(1310,9150593980132542062647),(1311,11437445227251558113302),(1312,11544125583),(1313,13208332681418425950255),(1314,2941239),(1315,129207784136843),(1317,38687840089188797795008534),(1318,1058469072097337439),(1319,11806492734450561318944),(1320,132506923581610),(1321,15839494261),(1322,16376365117),(1323,14764908605),(1324,134156593750236),(1325,284754923200821343185275166746),(1326,13651108582383788974135),(1327,120410617757896),(1328,968389381894381715),(1329,916185044975410292786373419106),(1330,14765490293),(1331,995415928602222791),(1332,1400652473420890154),(1333,3481963),(1334,32644945066126123295129626),(1335,15839494325),(1336,31133455732197912253710374),(1337,11585073225236054728730),(1338,13355929156954310008879),(1339,1400678314561585194),(1340,8265069166818728394847),(1341,1103514963975757970),(1342,14765490285),(1343,14764843069),(1344,963858841211682832),(1345,35063092006408789468790858),(1346,1950091627960090666),(1347,132506990731465),(1348,1044962122311188519),(1349,123159932821562),(1350,16175136877),(1351,16175136817),(1352,1035951074228093023),(1353,1053965472737607775),(1354,134706013839548),(1355,1035951073422786655),(1356,136905372786914),(1357,113809252540462),(1358,136903963353276),(1359,16107307057),(1360,113643749955250747422998553),(1361,131951059410991),(1362,16712106089),(1363,79171347136545),(1364,127007486189710),(1365,1040448076048334990),(1366,118211393167510),(1367,13893189777),(1368,1013428127551553686),(1369,1094495120404332698),(1370,3449191),(1371,31435871654537908059455526),(1372,4722789852024635015190),(1373,118211393175753),(1374,120410617782426),(1375,1117025214578606280),(1376,968389382498336903),(1377,72543813782146313894576150),(1378,121510196510920),(1379,113643749955257344492765209),(1380,1843351),(1381,101716906614936),(1382,8929215044004330766538),(1383,3023159),(1384,31435871654542306642804758),(1385,16712007797),(1386,16711614569),(1387,16710967353),(1388,101716839432344),(1389,1121530463741853896),(1390,1914089222441615402),(1391,13893157015),(1392,981897978665754648),(1393,134156726853683),(1394,465561775549399987643544616427402581106734),(1395,8707921672962785788108),(1396,119861129502778),(1397,1035947775424774239),(1398,119861129502766),(1399,981902376712265752),(1400,38689795628729639025369117),(1401,1080983771698561119),(1402,1053965471932301407),(1403,123159127515182),(1404,262466865186225991416331452422),(1405,133605361377430),(1406,2434149150677748508063339809095729),(1407,67963555842068352477073370509482319890),(1408,1094498968963555482),(1409,129207314800838),(1410,136905573867689),(1411,16712106153),(1412,9003105614635873222859),(1413,4722803383716721393696),(1414,132506990280809),(1415,38689574254288856049926223),(1416,2028466290842674116885172300431366),(1417,1099011915513651410),(1418,134155184087213),(1419,8634067138824709456076),(1420,16175169641),(1421,503678057627796674783938580335646133010491),(1422,73752592532275843088703636),(1423,7564079388915934544008),(1424,109412682498185),(1425,109413823348873),(1426,136905372786864),(1427,2028466291749516060052333485178886),(1428,16174678121),(1429,931027632500082307864784535577),(1430,23287824478),(1431,264948790558054204299589312554),(1432,64987548258139110620332170),(1433,1040449725517127830),(1434,287236849347507371761057022026),(1435,900821639964467334),(1436,11806564795896782323744),(1437,1843413),(1438,129207784661197),(1439,129207784562893),(1440,13893157009),(1441,1035946125889749192),(1442,1094504467595583690),(1443,133604756594787),(1444,111225898279994892219064399),(1445,871548476862227118711013711904),(1446,871548477747684348347361263641),(1447,797207509097480224),(1448,4462635249165255837419295248351370),(1449,38690090862213657397018712),(1450,11806492698166207709209),(1451,134156593627341),(1452,1013411633064902817),(1453,4722789854223926706202),(1454,28455207006),(1455,24764219486),(1456,38689795628729639025442895),(1457,4722789853673566847002),(1458,594280736814521855331665641518),(1459,123707474739368),(1460,15101296793),(1461,38690090763120168722120729),(1462,14430126215),(1463,13893189703),(1464,4722803383716721393689),(1465,13893189767),(1466,1843357),(1467,932356180050034721),(1468,100949475365906288218857546),(1469,7637596123391385542702),(1470,134156258123989),(1471,1035945575932575944),(1472,50030866309147),(1473,130307900211400),(1474,111225898279994891749154864),(1475,14430027929),(1476,4722911475605470642222),(1477,136904768807138),(1478,8560329705974331457736),(1479,1089990971021230278),(1480,133606502310101),(1481,120960977617057),(1482,136905372827817),(1483,121510733349021),(1484,15101173963),(1485,123709286867144),(1486,1666447868389384242),(1487,127008023134415),(1488,104577839204205369607471150),(1489,118211795427475),(1490,15101165768),(1491,12685041810),(1492,9150675064175678095565),(1493,9003092102188663275724),(1494,599233709292125307270466224332),(1495,110025605532102609328504906),(1496,73148904475794366099194057),(1497,1085495065961701520),(1498,13097485548602093813766),(1499,123709823361169),(1500,576512433108418592),(1501,792348120785633650647557931040),(1502,98967590600750),(1503,2454453842596057850413397265711122),(1504,87971266150423),(1505,14430027859),(1506,136904768422005),(1507,133605092802707),(1508,1094492920844173358),(1509,15503908999),(1510,601711705396645648318730035246),(1511,1950129011422593056),(1512,14430126241),(1513,17780534069267299817583672046115242063),(1514,4722789853673969418269),(1515,15101255890),(1516,63225878437934),(1517,8486466158039527440518),(1518,8486466158039729242251),(1519,70730646931632093518201032),(1520,9039481123396746149934),(1521,120960574972092),(1522,2121223767536190012285094666074478974222569455955999211554),(1523,9187577547974258171950),(1524,2028466291749552967052931537059858),(1525,136905372819625),(1526,13318999627365622546498),(1527,13318846477486608433158),(1528,18611321846558736760168833117537255430),(1529,8892389113699881304268),(1530,13466573579955298959426),(1531,2271889873848535090615370251567138),(1532,262474119589653374185372729350),(1533,8634058125027982270662),(1534,914310998302703662),(1535,968389379008577582),(1536,14430027911),(1537,1414193508000178202),(1538,7717937198),(1539,8080624277616015327278),(1540,4722803383716721328160),(1541,851282045942693934),(1542,1121525514597212206),(1543,1099010266179010764),(1544,9187559541275551768780),(1545,136905037152469),(1546,136905372819687),(1547,14429634643),(1548,134706013896885),(1549,1117025764334338260),(1550,136904701452405),(1551,1085496717980836042),(1552,57495885674853603787220624468131569738),(1553,1062978719844114637),(1554,604187584515499326626541010990),(1555,127008023060630),(1556,1089998118048161993),(1557,16712106041),(1558,1121523315976511686),(1559,2596433184796368979650289248952399),(1560,11275657367),(1561,14430126233),(1562,14429659219),(1563,13651558972585377947746),(1564,14832697501),(1565,129755795390621),(1566,292669423215448388224642398668644244127823),(1567,833264898989719598),(1568,11879669898),(1569,14429659207),(1570,129207381868717),(1571,71335294344912791248945309),(1572,1666456664415027250),(1573,12766061181414587195474),(1574,33618462928715526959949982496084658149095914192928),(1575,8707921672962785788105),(1576,990912328638898323),(1577,83569393647649),(1578,11806492721256757395481),(1579,4722888963654916227154),(1580,1085494518957662409),(1581,1843419),(1582,916150893743397436288798441518),(1583,132506990485703),(1584,1612416766616059942),(1585,9187519004478174232622),(1586,129757137445021),(1587,129207381631133),(1588,16712007893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398169,get4 s2398169 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398169 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1314367822d0625 0x248c49387910756 0x15b411585eb06ba 0xcf416f82790cae) (w 0x1394438887b0676 0x4f2115c41709c6 0x1f7408982fd0086 0x6440cf81a10ffe)) (q (w 0x199c43783170456 0x2fac44084170f46 0x2f9c30f8639177a 0x207c6338ae510ea) (w 0x138427284e309ce 0x1c2400088790b3e 0x1d1c39a86950f36 0x266c501898d12c6))) (q (q (w 0x220c1da87cd0df6 0x25ea115c55110fa 0x156c440822d8ada 0x2c4457f801d082e) (w 0x128c06283a30e42 0x133c26684930952 0x21ec2188361185e 0x1d1c39a883b10e2)) (q (w 0x266c55a89630ea6 0x2ef23d1c883076a 0x29641258a498c72 0x2b9c2db83e50bf2) (w 0x2b962e78beb0b6a 0x2ef4617c2fd18a5 0x15b432886570c72 0x31ae2e085d70bd6)))) (q (q (q (w 0x248c25b84bb17e9 0xd5c12287ff07aa 0x165c2f885eb187a 0x1e6c438887b0ada) (w 0x14a40c88b610002 0xed434a875d082e 0x2fd4617865697eb 0x1d7420b8529177a)) (q (w 0x431c86370d2a 0x150c627859897eb 0x207c6238c66985f 0x31ac2cf8bf515e2) (w 0x220420b875d0a52 0xfc425f854315ca 0x1e6c11587a310ea 0x154443e83b50d2a))) (q (q (w 0x30ba3d1c00110f2 0x31ac3d18651160e 0x2b9444084170a52 0x1a543ae879b0456) (w 0xfc443c85510a86 0x8ae1da84bf0002 0x182412685350b6d 0x199c330861f18ba)) (q (w 0x15465d2899d0baa 0x18242eb853515cd 0x1634328861f18ba 0x266c501855106a2) (w 0x411584bf07e2 0x15461da88830862 0x18e432a82fb10bd 0x2e942cb8bbc8f47))))) (q (q (q (q (w 0x21b2572c5d50bae 0x2bc630f860d05aa 0x25dc5d2c3a10b79 0x2c1c2708bbd099a) (w 0x1e8c5728af10cc2 0x2b962b6855b0862 0x134a42fc2fd10bd 0x21bc2de81470742)) (q (w 0x199c633824d103e 0x141c5d045bd8bae 0x217c5de85bd09c2 0x2b9421887a30cae) (w 0x1d4c55a8a030926 0xd844b1899b0e8e 0x10c42a8887d0a86 0x41158883076a))) (q (q (w 0x2e3c1cc89d88aa3 0x8ac59d83b5097e 0x2ce22a8c55110ea 0x1c242998191035e) (w 0x432b82df0d2a 0x8ac2a8897b1102 0x15462fa88808457 0x16f6194832b1779)) (q (w 0x1384273881f0cce 0x10c41c68be48f47 0x17043d18b0f16c2 0x220420b89270bd6) (w 0x21c42a785870b1e 0x21e41d480011076 0x1cd434a879b0ada 0x8ac43f89630ea6)))) (q (q (q (w 0x1a2242fc883076a 0x21bc58d8229086e 0x21ec27284e30e42 0x2b962d7883b10e2) (w 0x21d45728bc3161d 0xd641b0836506ba 0x217c43e85370aae 0x1d4c55a8a030f0e)) (q (w 0x220c4b1899b0f9a 0xed4115887f0752 0x318a1aec56d10f2 0xe3c57e485f8bba) (w 0x105c49385ef0bd6 0x21ec2e0885f1102 0x217e2a7863f10e2 0xd643d182090acd))) (q (q (w 0x217c2fa8881124e 0x139432886570c72 0x2f64305456789c6 0x1e8e43786510c3e) (w 0x280c2b3887d0a6e 0x258c4cd879b0e6a 0xea42a288830d2a 0x21e41da822b10fe)) (q (w 0x15422b3c35d0002 0xd5c1ea885f1842 0x10c421688751852 0x2c3c3cd87350ea6) (w 0x220c25f869512c6 0x8ac43f83a90a8a 0x18dc2b38879076a 0x41ae86510c72)))))) (q (q (q (q (q (w 0x182c186886e885b 0x13442d786510c3e 0x1f343a98a030f0e 0x21f429b89631336) (w 0x41ae8567085a 0x8ac43f83a91106 0x2e3c43a435d876a 0xd72216c35906c2)) (q (w 0x2e2c000858d13b2 0x159e000822b0a8a 0x8fc3ba81210b99 0x16bc1c983df0bc6) (w 0x1e1c1fe85570b52 0x266c3e68735156a 0x21f429b842d12c6 0xea41ae8b3b0ace))) (q (q (w 0x18fc43d822b10fe 0x220c1da84bf0002 0x139c633881e8243 0xe6424b422b89c2) (w 0xa0c3ee435d8a5e 0x2e2a1dac4190bf2 0x271431a442d8a7e 0x217e14185fc8acf)) (q (w 0x139c33285bd103d 0x17043314af189c2 0x2ce62de86d695fb 0x2cee1f583e709b1) (w 0x21fc2a0853d161d 0x2ef417d8c529743 0x2d603f80b497b3 0x17d42fd85d3187d)))) (q (q (q (w 0x17ac59c8afc8ba7 0x2bf63ae879b0a52 0x2c1c43c84170d2a 0x48431586510ada) (w 0x17743314be58002 0x30865ec8b3917eb 0x2f9444085871741 0x4090862b0ca2)) (q (w 0x198c1da8c0a985f 0x176c31a43b58b9e 0x11144e28c3d86ae 0x30fc6178876987f) (w 0x14a41da85410c2e 0x161c2c88c21128a 0x2c1c43c8be51102 0x48431586550ca2))) (q (q (w 0x96460543b58002 0xed427086350cca 0x4843158b070caa 0x1f1c30b43b58002) (w 0x2f9606286868f8f 0x1daa3b8c53f0ee1 0x141c40f835d084e 0x194429684f310ee)) (q (w 0xed400081210c56 0x14ec366868286bb 0x155c192832303ee 0x2ad419d833f0ab6) (w 0xd8434a899b0e12 0x20ec43d835d10ea 0x195416f856d0bfe 0x14cc0c8858d10fa))))) (q (q (q (q (w 0x19442968507103e 0x409089d90c56 0x21dc5d0859f076a 0x19442c6852d09e6) (w 0x4841da89d90c56 0xed429684e10002 0x4861d08b6e8003 0x1d2c1aec48b099a)) (q (w 0x62c26f43b58e7e 0x1d7439f848b084e 0x102c1ac87cf0a4e 0x1dae0008873080e) (w 0xd725b7c3790ac1 0x21cc4b187470ea6 0x2e86218835d8002 0xd5a605c3b71599))) (q (q (w 0xd241b54c2f8772 0x3143448af90e52 0x1334267801f00b2 0x285a57cc48d0916) (w 0xe841e384cd084e 0x311e1278230942f 0xd6443e85370aad 0x314e2038999189f)) (q (w 0x109c5cf8c4f092d 0xa0435e86e4989f 0x1b9656f849e8503 0x255c24f4c5d86f2) (w 0x45c24d495786f6 0x31ae31b8ada98c7 0x17542e78c6d86ae 0x26641b785430b6a)))) (q (q (q (w 0x14246064c6f880e 0x207c1b7835718e3 0x13442138b81092e 0x31bc1d083b9099a) (w 0xe8462784cc98e7 0x30143054c4f98a6 0x187c43e8537180b 0x313c2b6865116de)) (q (w 0x21cc639887f0a8a 0x2ad44b187530002 0x31ce441899b1406 0x21b2635c35318d5) (w 0x30c42b541ed83da 0xde45b7858f093e 0x301630f8c0498eb 0x31de04e809913dd))) (q (q (w 0xeca63cc2c50659 0x14a21d9c84d0e56 0x167c1d983d716ee 0xe84439887110f6) (w 0x41c436472b80b2 0xd6424980c50cfa 0x21cc41d8871080e 0xac43144c7b8002)) (q (w 0xd5a63ec6090c1e 0x31ec4264c7f8c6e 0x21ec395887f074e 0x128c254800110e2) (w 0x2e843a386950eba 0x133426780590742 0x220c21889630ea6 0x1cae1d08b76874f))))))) (q (q (q (q (q (q (w 0x2f6459c85d70cc5 0x2abe1d08aae98f7 0x17e2640c7cf0819 0xf1c1184c838506) (w 0x31cc1d38874990b 0x63420743a790f2 0x31ce00088730786 0x127c639854518e9)) (q (w 0x4439887506f2 0x27146068acc98e7 0x21cc1e1840706e2 0x21dc63984790002) (w 0x9f43454c0d874e 0x3046608835698eb 0x3044605c3551815 0x2e2c2c68587138a))) (q (q (w 0x11e46068c878a8a 0x21dc000887318e6 0x29042054c0d874e 0xf0c2da85bf049e) (w 0xf141ac87b89483 0x255c29b8c530aae 0x27143de83568f73 0x1824213849706de)) (q (w 0x15b4328861f0c6e 0x220c43f85370f72 0x29044cd8ab51406 0x21dc000887310ea) (w 0x314e32d86508f7b 0x101c1a98399159a 0x150c1e185b516fe 0x2714609835698e7)))) (q (q (q (w 0xc5c59c833c9827 0x1c2457e86630bce 0x22046028c898b82 0x170460985910b2e) (w 0x101c1d083b70b52 0x21cc2b6855706b2 0x280c55a85370002 0x1a543e687871336)) (q (w 0x266c50185370f46 0x32223d1c88310fe 0x31cc3d14c058d2a 0x21f42a187bd08f2) (w 0x3034000887310ee 0x10321d3c879074e 0xde44cc895717fa 0xece02c83b28f47))) (q (q (w 0xdaa3decb9709b9 0x2ff6246848b003e 0xde43d180dd093d 0x27e45d047a3973e) (w 0x21e43d18ba190ea 0x220c0008873074e 0xd5c2ea8c1a981b 0x2be62188af898e7)) (q (w 0x2e0a606cc0d10ed 0x6344f7849b0886 0x16d42df836f00ca 0x21cc4ab84070816) (w 0x44398a170002 0x127a50bc9630ea6 0x285c5d04b838f82 0xe9c43c8c0d0a86))))) (q (q (q (q (w 0x2e3a50bc8771106 0x16fa5d0c35306de 0x1a2606c3c70ec2 0x101c2a1836f138a) (w 0x443983c31332 0x322e1b884069913 0x27e43b5c76b10e9 0xe9c00088730786)) (q (w 0x285e50b8c8910f2 0x322600087a310e5 0x27ba60fc3b9183d 0x2a6a646cc0d12ae) (w 0x301a647c953089a 0x254c26e8c0781c2 0xa40f94c918786 0x83464ac40d1927))) (q (q (w 0x2dbc1bc856b192f 0x21cc50b85451933 0xde464a4c9b8002 0xf543624c95841a) (w 0x1c9432383d10c42 0x10341b5856d00ce 0xd641c5801f0ac2 0x1d3c4de848b091a)) (q (w 0x1eec2a783a1099a 0x14945bb8431076a 0x21ec1da875d0a4e 0x10c4000887310e2) (w 0x83464943b590ee 0x21d43b583b496ef 0x15823b5c8830a8a 0x1b5a649c56b192e)))) (q (q (q (w 0x271421384db02aa 0xdf41b8848b13de 0x258c3a38c9306b2 0xed400088731616) (w 0x325e0ac84da8daf 0x32761ab8447138a 0x21cc3b583c50dad 0x151443a83b50002)) (q (w 0x21e464d89f91106 0xed650b83a7110a 0xda236bc75f0a4d 0x156436280210e4a) (w 0x15bc211841d0c42 0x21ec440877716ca 0x2ad443e800110e2 0x109c250475f9336))) (q (q (w 0xe8403384cd0f82 0x16a23b5c407081a 0xdbc55f85c10e56 0x14943af876b0e57) (w 0x14dc00088731616 0x258c3a986950eba 0x221443e87cd0f0e 0x190461b47c188f2)) (q (w 0x1f0425e87ff189e 0x14dc000887310ee 0x280c55a89630ea6 0x220c442887d1336) (w 0x101c1e28b828f83 0x14943af872b1707 0x14dc00088731616 0x1f343c386950eba)))))) (q (q (q (q (q (w 0x1cae23c888510fa 0x109c30486410f71 0x1f0425f872b0c02 0x2ad429b800110e6) (w 0x221443e899b1406 0x8e42d546019106 0x7e40e785c50bda 0x188c32685590e3a)) (q (w 0x15bc211841d0c42 0x21c443d888116ca 0x1eec3cd85371076 0x1e1c4cd8ab50d2a) (w 0x1c5a395c87d0f9a 0x16a42d583d700b6 0x15b42ba85f50b82 0x155c2158435003a))) (q (q (w 0xd642ae848b0922 0x2c2c292872b1902 0x21ec300887513f2 0x4439883b10e2) (w 0x1d1c34a875d0a6e 0x1e1c4cd8ab512c6 0x21fc442887d0f9a 0x21e450b83b51106)) (q (w 0xd4c28643a7874e 0x10ae13c8c74876b 0x7962bb81e50ab1 0x102a156c2ad0dcd) (w 0x14ba300cc770742 0xdc429746e786de 0x14bc22483568e2f 0x1d7e1be837113de)))) (q (q (q (w 0x2d123dcc3591681 0x1ba42ec83570772 0x31ea3b8c53f0ee2 0x25142938655160e) (w 0x96c05b47c18c56 0xe74227866318ee 0x2b6c30b8bd91672 0x150432a8651160e)) (q (w 0x64421287a30fba 0x21cc4a285270a4a 0x1f0431588810002 0x285e43c83a7110a) (w 0x103459cc55f0ca1 0xd742138617013e 0x149421287dd0c56 0x251400088731102))) (q (q (w 0xdc44e28c1097b3 0x27c4d9840d133e 0x21cc5ec887702ae 0x1f7429387c10002) (w 0x22044a28525084a 0x252e1ac894a97b3 0x30de0008873081a 0xedc26a8bab0c69)) (q (w 0x31dc61b4bab8c56 0x185c30c842701c6 0x10943ee8bd90a82 0x285c43a89450a4a) (w 0x21cc442862b0f82 0x22041d388790002 0x1dae3a9876a8f83 0x323250bcb8310ed))))) (q (q (q (q (w 0xd2e29f834b089e 0x21cc1bc876b12c5 0x21cc1bc8a170002 0xee42da476b8002) (w 0x324c1b8875f0bb2 0x4439853f181a 0x178c55785a8942f 0x1b343d981dd056e)) (q (w 0x108c3ee884d069e 0x1e1c2928425083a 0x1f34214875d0f76 0x285c43f835d0d2a) (w 0x22042ff887110f6 0x21d400088730a9e 0x2cf464587b0869f 0x136a1aec53f0786))) (q (q (w 0x18c4222861b01be 0xedc4e2835713de 0x102c1be8371078a 0x10943ee809f081a) (w 0xd3c43b89450a4a 0x21e400088730ed6 0xd3e1d387c11102 0x220443e856f1711)) (q (w 0x2d945a387768ed7 0x1f041a7876a8f63 0x1dae16f82d6869f 0x27bc3e0c3c70815) (w 0x255c3ee8a1798ee 0x1b9c24b4aaf884a 0x3bc08681368dcf 0x1f1c2358634968f)))) (q (q (q (w 0x1dc41ae8b130bb2 0x1dc6315858d0a7e 0x21cc34a8b7b15f9 0x2b6c1cc840d0002) (w 0x21e400088730ee2 0x19442b68b071102 0x1dc644283a70c56 0xb6416b810703dd)) (q (w 0x1c8434586cb055e 0x107413e833b0e3a 0x2bf44c685ed0a46 0x266c60287090f36) (w 0x20ec438887b0d2a 0x12a4328856d05be 0x2ef411b886d0946 0x195425687ff05f6))) (q (q (w 0x153c6448875160e 0x18ac1a7888110f2 0x21da365c885074e 0x10241d08bab099a) (w 0x1d4c21287dd18ee 0x21cc34a896315fa 0x109c31588810002 0xe6430b861901c6)) (q (w 0x1dc43658adb0a82 0x18ac3288b070ada 0x10261d38879110a 0x12f43ff8379170d) (w 0x4439863f13f2 0x13341ed83b28d97 0x1e6c3a985eb099e 0x102a1d9c69512c6)))))))) (q (q (q (q (q (q (q (w 0x2abc1d947718772 0x109c225844f10ee 0x21c443d859f0dce 0xece2b7800110e6) (w 0x21b62ac802106d1 0x109c26685a10eee 0x170c36287251866 0x15bc438887b0bd6)) (q (w 0x1a543cd888110fa 0x266c55a89630ea6 0x180426645a18002 0x1f746198427089e) (w 0x21fc25585a1084a 0x12e425a887d0766 0x1ffc4b187531102 0x21cc31f89f9097a))) (q (q (w 0xca1d9c6cb0002 0x21da2d0c92114ce 0x18fc4fc85a10766 0x4439834f0812) (w 0x1dfa1a7c3a710f2 0x113c2ec85bb12ae 0x113c24d43b38dce 0x16861a887428813)) (q (w 0x194432b862f0ba5 0x16441e383b28ba7 0x113c4ab85d313de 0x83c2fd43b38dce) (w 0x2c1c6108b0a8ba7 0x198a300c62b0caa 0x2ef4365c5f904a2 0x18641ab82bd0bb6)))) (q (q (q (w 0x19541d985410dd2 0x19442c88745160e 0x177436543b38c56 0x12b43ff82fb177a) (w 0x2c1c30083b310ea 0x21e4442862b0caa 0x4439834f074e 0x27bc014856a8767)) (q (w 0xde45fd89988c03 0xd441b789d68e87 0x1124300840c8eff 0x307c60683570ebe) (w 0x180655f852f0a7e 0x1d7e0008bc910e5 0x176c2a086e906ad 0xde455f85d914cf))) (q (q (w 0x18fc00088730ebe 0x18062e786008bb3 0x2c2a3afc5090cc9 0x18fc2ec8aaf93f2) (w 0x31dc2278a608bb3 0x299c55f4a61881a 0x299e3008a6106f2 0x17e455f86330da1)) (q (w 0x27e42ed8c250bea 0x207c15f875e8da3 0x17741428199177a 0x185c2af85f50bf6) (w 0x312a3afc6310c36 0x21dc3a0840b0e9a 0x1124222848b18ee 0x1d7c2a04afd884e))))) (q (q (q (q (w 0xd5c3188afd0c2e 0x27e45a083590da2 0x1f743008a6710ea 0x17640cf81a10ffe) (w 0x176600088730c7e 0x21cc2ec836f0dc9 0xa8430d46018002 0xa45de89ef0c66)) (q (w 0x17d42b485dd13ea 0x18fc55742a18b12 0x14f461b46018c02 0xa145de87cf0c66) (w 0x25ec2fd85dd0a82 0xe6462f887513f2 0x1144f88c8106de 0x67c0d087ff0fba))) (q (q (w 0xecc31f85d90c02 0x21e40008873069e 0xf94562434f874e 0x1cfc3a58af8874f) (w 0x19421d9c5270eba 0x1c743da45d98b1a 0x2dbc64a856a8c03 0x1d2e647840e8da3)) (q (w 0x21cc1a784e11921 0xe4c4a8475f8002 0x1d743dd852b0c8e 0x27c622384da92a3) (w 0x3142533c5870061 0x25542b44aaf88a2 0x27bc1ab837d0b12 0x136c1e283b7088a)))) (q (q (q (w 0x3745cf495589ba 0x21d2562c379093e 0x31dc5044af99912 0x187c23b4a17942e) (w 0x3c4638888516ca 0xee41b783570886 0x285c04f840b081a 0xd3c273881f09c2)) (q (w 0x28a43ee800110e6 0x21e444086950eba 0x1564010855688ef 0x13042d48ae50bc6) (w 0x21f429b872b18fa 0x28ac3c389630ea6 0x1ed44cd8ab50f9a 0x21ec44084230e3a))) (q (q (w 0x21e427284e310e2 0x11dc43f472b869e 0x1a543ae852b0e56 0x16da23bc87510f2) (w 0x173c11585b5190a 0x10dc01086888e57 0x8a42ac85570f2e 0x21bc2b685cd1636)) (q (w 0x16a42d785f5047e 0x101c4eb83a10bb6 0x21dc272883b10e2 0x8a643f85370bc2) (w 0xa2c58e814f01c9 0x183c22180f10c3e 0x13042058a9b0c12 0x176c2d483570742)))))) (q (q (q (q (q (w 0x155c2b685f50b82 0x2ad4114835906de 0x266c3a987871456 0x21fc29b89630f9a) (w 0x21f42a184770e56 0x207c43a888315f2 0x138443c887709ce 0x3960008873069e)) (q (w 0x3c628e84b906d9 0x2e841ab83b918dd 0x1e6c078888518e2 0x150c39588810d2a) (w 0x21ec2cf87a310fa 0x139c40f84e310e2 0x21cc1a7887910ee 0x83461844778002))) (q (q (w 0x2b923d1c561093e 0x187c30484c103da 0x22142b683950ca2 0x21e43bb85570aba) (w 0x258c3a98537069e 0x2ad43e68a2b0f0e 0x31f20f6c87d1336 0x842ac856f1786)) (q (w 0x1c7436a87b506d2 0x7b41ac838d109a 0x1394438887b1102 0x21d443c834f09c6) (w 0x1f3451585370002 0x8643e899b156a 0x190430484c1175d 0x1c743c087950eea)))) (q (q (q (w 0x8a41ac8557072a 0x28ac55a80210bc2 0x1f344cd87530f0e 0x326443e853712c6) (w 0x39423b887f0a8a 0x21cc438887b10ea 0x220c27184e50002 0x8643c834f10ee)) (q (w 0xe7c5de820b0ad1 0x2f9c1ab86390b1a 0x207c270822b18e2 0x1eec32340e589ce) (w 0x2ff4578873f0c3e 0x158436a856d041a 0xe242d8884d0ad6 0x21c443d8c731836))) (q (q (w 0x10c427184e509c2 0x7b6442854f1106 0x1e7c2d88a530ed1 0x21c443d81ed06a6) (w 0x21e41a784e509c2 0x21dc44180210862 0x39444280010b3e 0x443984070772)) (q (w 0x39643c834f10ee 0x7b642686d517f9 0x392114c3170679 0x220c01084311296) (w 0x187c30640e590ee 0x1c4c134822888ef 0x18242c587af0bee 0x14d4333861f0b7a))))) (q (q (q (q (w 0x39439585cf14b2 0xd3c273881f09c2 0x220c010843110f2 0x396000887310ee) (w 0x28a424587b90fb9 0x1a544b1875d0e8e 0x3942a1872b1102 0x21e41a7800110e6)) (q (w 0x21dc44180210862 0x14ac21181ec81cb 0x1a544b1875d0e8e 0x4438887b1102) (w 0xdf442d85fa8ed3 0x1dde2c385610ac6 0x2a3a529c3551751 0x199457882290b16))) (q (q (w 0x1cfc38989510c3e 0x275c1ac848b0e92 0x1384438887b14a6 0x1da43bb88850bc2) (w 0xd3c27284e30a9e 0x21dc21880e50a8a 0x21cc43c80211106 0x17745de47698002)) (q (w 0x2bc41ab86670c76 0x13842c585890b7a 0x1a223bbc4e7103e 0x31c3908ae5075e) (w 0x122c307801f06be 0x1d4c3c38a2b091a 0x14dc4b187cd0e8e 0x39443f876910fa)))) (q (q (q (w 0x139441d887110f6 0x10c443c834f09c6 0x39643b88830042 0xd7e2c782fd0cad) (w 0x1da61158a4915e1 0x1a543cd8a7d0bd5 0x15b41a784e11102 0x1da42a28b8b0b0e)) (q (w 0x139c40f835f0b7a 0x31323b4c879069e 0x220434a875d0f36 0x21cc2cf822b0e56) (w 0x25461a788790002 0x14dc3e68a2b18f9 0x21f42a1895110fe 0x1c743ff87b50ed2))) (q (q (w 0x12ac4fc84a9095a 0x11e421880e50a3a 0x21dc27284e30042 0xd3c43c887110f6) (w 0xf0c3a540219106 0x21cc1bc834f09c2 0x151436840e58002 0x21cc010837901ca)) (q (w 0x1d7c01040e58002 0x1d2e1b88c2c8da3 0x136a3b4cc0309d9 0xd3c27084270316) (w 0x4439840d0042 0x25441be89b292a3 0xd3c270842709b6 0x254600088730042))))))) (q (q (q (q (q (q (w 0x15824d9c1591535 0x1b442a2856b16ee 0x252c0008873081a 0x252e4a880e510ea) (w 0x1b444a58c8713f1 0x21cc010887901ca 0x178c2a840e58002 0x17041ac85570ada)) (q (w 0x14ac4d985a9081a 0x266c3ae8787156a 0x21fc29b86950f9a 0x136426d89530742) (w 0x21cc1a784e110f2 0x39443e80210002 0xf0c03445519106 0x28ac6038a6280d3))) (q (q (w 0x21fc29b87cd0f0e 0x841a784e100d2 0x21f42a1800110e6 0x1a62a8888301ca) (w 0x2ffc43a84a90ed1 0x21c443d8c0700c6 0x14dc51b8461097e 0x1bec03488790282)) (q (w 0x28ac29b878714c6 0x21fc1a784e10f9a 0x220c072887d0da2 0x8600088730042) (w 0x27c21387170819 0x28a421187dd03da 0x258c3ae87470a56 0x1394438887b0d2a)))) (q (q (q (w 0x1cac440854f09c6 0x21e41a780210a7e 0xd2c43a800110e6 0x8443b800110e6) (w 0x1cac3088a5880d3 0x285c3ee84251102 0x39627086e7089e 0xd6431587b11109)) (q (w 0x27c205840d1612 0x21cc4408a290fba 0xd3c01084e10002 0x16542de41ed90f2) (w 0x7b42e786670bea 0x207c01084e10a5e 0xd2e43c834f09ce 0x61c54d80d702ed))) (q (q (w 0x27c1e380850316 0x122c1ac840d080e 0x21d42d0834b084e 0x1d743a3852b01ca) (w 0x4439869512c6 0x8ac273881f09c2 0x3960108879069e 0x16f4297859512f5)) (q (w 0x173c52c86670c22 0x139c40f84e10e56 0x21dc03480e48457 0x179c114866680d3) (w 0x7741d085a90b82 0x213404f86cd0816 0x14ac51484230fba 0x1f344c287090f0e))))) (q (q (q (q (w 0x21ec44089630d2a 0x1384000887310e2 0x138c27280210bfe 0x39643f8879069e) (w 0x2f34000874310e5 0xd3c034854f01ca 0xd2e43c88770042 0x109c26189b90c35)) (q (w 0x1c2437c873f0916 0x199418b822910de 0xdc413483570c62 0x21cc4eb85fb06b2) (w 0x2f343bb84e10002 0x84034854f01ca 0x21d443c834f10ee 0x218c1ab40e58696))) (q (q (w 0x1ba4227836f06f6 0x102c1ac848b10ea 0x109c3ee809f081a 0x8444081ed1452) (w 0x7b643c800110e6 0xd5c2ed8635157d 0x1504374877f0453 0x2f741aa83d08697)) (q (w 0x8a61a58b7f0452 0xcf4159823b0d15 0x16b4134894303ea 0x17ec4428bbd0982) (w 0x18cc24585c10bba 0x317c1cc861f0c56 0x275c3e3872106b2 0x8a41a883530712)))) (q (q (q (w 0x1e1c0f6834b10ea 0x1f343a389850e12 0x3942a089630d2a 0x21cc41d887110f6) (w 0x139401084e10002 0x21fc43c834f09c6 0x2212034c87700d2 0x39630f862b16ca)) (q (w 0x7b63158b0715e1 0x21dc0f68c8913f1 0x21e4034834f0042 0x24b443685568a5f) (w 0x12ac078853b0f36 0x1a2a078c56f0972 0x187c0fa864905e2 0x171433386610b7a))) (q (q (w 0x24e43cd85eb0b82 0x15bc078899b0d2a 0x1384000883b1102 0x139c40f80210bfe) (w 0x1b3443e87210a3a 0x21c425c884d0daa 0x21e427284e310f6 0x8ac1a540f1869e)) (q (w 0x22144fc852f01e2 0x1384000887303da 0x21e41a788770042 0x17a419f406980d2) (w 0x24e4384852b0c9a 0x258c4cd8695130a 0xd3c270803281e3 0x2cea019c0690042)))))) (q (q (q (q (q (w 0x9642ef899f180e 0x18ac31a81ed8cca 0x7b4330434b86ba 0x301c26c41ed86ba) (w 0x136a1aec3b7133e 0x1f7463b84511366 0xdc420689451452 0x138443c835d06ae)) (q (w 0x21cc0348021069e 0x22040f686310002 0x1a4010834f09c2 0x2e9a0f6c00110e6) (w 0x147626d861b01be 0x14742288c0712a9 0x1844150451d8cca 0x101c2068561078a))) (q (q (w 0xd741ab83710b12 0x13840f6851d0c62 0x44398069069e 0x1d141a541ed8042) (w 0x21cc0f689f90c56 0xd3c27088790002 0x7b601980690042 0x185c30c8451174d)) (q (w 0x15041a784e10cca 0x7b403480210ebe 0x18ac5f0888480d3 0x17c2034c02100d2) (w 0xdcc20641ed8ec6 0xbec12c832c8543 0x19543ff86650b7a 0x12b43158635160e)))) (q (q (q (w 0xcc034887513f2 0xd3c27088790042 0xce218848c8043 0x63a034c6f70ed5) (w 0xd7607d834b829e 0x2ec05b82110b79 0x18c03b817b0a3b 0x1546218848a8a5f)) (q (w 0xf9c1f4851d0ccd 0xdec4f78ba306ae 0x14bc2a8887506de 0x27c205840d06b2) (w 0x644270819f0ffe 0xd3c273881f0a3e 0x443988790042 0x21dc44189630e8e))) (q (q (w 0x21e40108aa70a3b 0x178e1bc8a608b7b 0x27bc1ae87d30921 0x1034297835906fa) (w 0x178c43a851f0322 0x21e4010819f0ffe 0x4439834f09c2 0x139c40f80210f9e)) (q (w 0x4439834f10f2 0x9a43e780bc86bb 0x1e6c2e080430bde 0x39434a866115e2) (w 0x13841ae819f0ffe 0xd3c290851f0322 0x443988790042 0x842de8aa71102))))) (q (q (q (q (w 0x8a2072c87910ee 0x8ac2708351179a 0x14bc1e8422990ee 0x8ac11487cf0816) (w 0x3940d087dd0a3a 0x21cc43b84e7103e 0x840c884e10002 0x27ba072c879069e)) (q (w 0x13740868229878a 0x6440a9818f02ae 0x4439819f0ffe 0x841a784e101ca) (w 0x21e401087cf10f2 0x66440f800110e6 0x14ca010c8790042 0xdbc5e340e5836a))) (q (q (w 0x6d634a8a1482af 0x1032115c6910625 0x314c2fa434f830e 0xe84278435d8b22) (w 0x13842998b8109a2 0x21cc2968507103e 0x258c3a980210002 0x60108c5b10ee)) (q (w 0x1992010c6390ca9 0x18cc331451d8c66 0x16f634983128a5f 0x155a2f1c6f705b5) (w 0x19ec00045e7948a 0x19e41ae88808c23 0x21e4000852d133a 0x600087a10c22)))) (q (q (q (w 0x1e7a308c147099d 0x3740e246d18a7e 0x1b3c11746e7805a 0x30d426746cf8d06) (w 0xf8423286c68e2f 0x58c0b081fd0486 0x90e0a7884082c7 0x1134250840509bd)) (q (w 0x119617b889c87c3 0x271c25e81131001 0x16fa363c51b113a 0x135c207472b8a7e) (w 0x90a26bcac106f6 0xbdc166424382a2 0x9bc34142cd897a 0x14041ab474384d6))) (q (q (w 0x1732280c52d0a0a 0xbbc19d450587be 0x142454e42ef8632 0x9ac13781ce8ebf) (w 0x2c8c10c86568ed3 0x34420476b9642 0xa442d4777801e 0x1dde00487768eff)) (q (w 0x13623cfc2bf0cc9 0xf323d0c4dd01c2 0xada3d8c5b707ce 0x84459042b78c02) (w 0x156a300c0b70176 0x5fa3e7c64d1292 0x17e2069c17b01a6 0x95c042417f84a2))))))))) (q (q (q (q (q (q (q (q (w 0xd5a3e9c17702f2 0x207e4cf87dd86e2 0x104c1fe83db0bd5 0x24b43cd87790e6a) (w 0xdec04e840c8827 0x20ee4e284da8bd7 0x182242dc2970c15 0x1afc39648638ee6)) (q (w 0x125c373849e8e5b 0x15b40ef894090db 0x1572437c5610ad6 0x287243dc2db148a) (w 0xb9c525487d938a 0x221618e887f8cda 0xcfa4a0c2e71369 0x46442a4945936e))) (q (q (w 0x252e06d81c89293 0x45630e81150c2d 0xc7417389b70675 0x112c30e49518cda) (w 0x185c161861c92ab 0x8ec51049b38896 0x26cc151861c936b 0x19b44a049b38896)) (q (w 0x56c0ac8a789283 0xb9c4a249b7943a 0x46408b8850928b 0x15ac10681f29373) (w 0x79c51049f98ac2 0xacc172831b0446 0xcfc19e826304ca 0x183c3d787130dc6)))) (q (q (q (w 0x9c414b89f90a6a 0x113c3f488f30342 0x268c04f80a30182 0x2ccc213840d0112) (w 0x23ac43b88e90cda 0x28741bc88b9109e 0x1a1a50ac88f12d2 0xb6c3b4829503ce)) (q (w 0x1bdc19f82ef05b2 0x8942d7878f0e26 0xb9c1d083c711de 0x13c2078535033e) (w 0x26e40c689f91016 0x285407d81190226 0x19b41bc888f114a 0x21dc4748969143a))) (q (q (w 0x285645c884f11d6 0x2f250bc3e70815 0x17ec3f4859b0432 0xa5c5da853a8b37) (w 0x8941118017018e 0x99416d82d70aba 0x24fc376892d04c2 0x7a4336833f0e12)) (q (w 0xd5c5d188509453 0x2f41f380610ed6 0x1fa420585f90176 0x9a4139827111e2) (w 0x22e44278a0f1452 0x28de1b7837b06b2 0x214407c8151031d 0x11b406b82cf1346))))) (q (q (q (q (w 0x202c0898c330272 0x223c16f82e70caa 0x28744b486e506f6 0x3840a88850948b) (w 0x27c0898c33031e 0x6643f4880b1056 0x23c2524c1a1033e 0x9a413982710b36)) (q (w 0x213c51b8a0f1452 0x166e1b783591172 0x166c1748a4511e9 0x2294372837b1492) (w 0x23a44b48a1d111e 0x166e50a8a9110ee 0x982507c19f1015 0x17ec47e4a15844a))) (q (q (w 0x65c19e4a378ada 0x3bc09c4a45863a 0xb7c173880d1493 0x113c5124a4b9122) (w 0xa5c0cd88ff101a 0x292c16b8a010516 0x26343848a45105a 0x19b413286dd127e)) (q (w 0x25a408b88a71122 0x1fac138818b0112 0x143c43c8a1d013e 0x2b1447c46dd8b36) (w 0x21e450e86dd03d2 0x25a42cd850f1122 0x63c070849a8dbb 0x1b764b481170dba)))) (q (q (q (w 0x1034031837b10a9 0x143c36e89a3031e 0xdee4b48a1d0b36 0xb9c138819b1451) (w 0x102c03086009403 0xde45488a010fd6 0x214c45d8a1d06b2 0x21544d188a710f2)) (q (w 0x44c40686dd0232 0x143c448896906f6 0x1b744d1840d0b36 0x56c518437b943a) (w 0xfac22383568b37 0x16ec26e84df06e2 0x89447d83c31606 0x7344e246dd8436))) (q (q (w 0x183c18b853502f2 0x35c47f8297061e 0x268e1bd842708a2 0x23ec2b585350b5d) (w 0x137c1d083c3080a 0x1c24522882d1346 0x24fc37d87871456 0x229c36e82630db6)) (q (w 0x28c3f589a904e2 0xdec3368089013e 0x7a447c81df07e2 0x20ea36ec8791122) (w 0xdc41e2885501ba 0x63c206840b06fa 0x7a447c837b0dba 0x27fa36ec8791122)))))) (q (q (q (q (q (w 0x1b742cd89a38146 0x21e41bd81e911f2 0x9cc51b46dd9122 0x2534130855b04d2) (w 0x89418986ff134a 0x10341e1835911f6 0x50436e887916e6 0x229c0a9882d063a)) (q (w 0x166c05189ff11f2 0x2245e04a2586f6 0x24fc376826505b6 0x11414280bc9463) (w 0x2404285df0146 0x96c42a835701ee 0xf1406b846f059e 0x5ec33286670786))) (q (q (w 0x13f426d84dd02f2 0xc5c18e882d133e 0x28941bd866d0672 0x4341e28854946f) (w 0xdec0c7840b0222 0x2914524882c9497 0x28c0c687eb1352 0xb9c4068a4b013e)) (q (w 0xfc43368a3705be 0x20324d4ca251122 0x99417380891496 0x26a4384893f1462) (w 0x289436e889110f2 0x10345258b208dbb 0x17ec04f80bd0432 0x9cc13888fd0fd6)))) (q (q (q (w 0x289443c86dd04d2 0x113424d46dd914e 0x26c04b88551353 0x2972512c18d135e) (w 0x16fc51c84270a6a 0x28c64d78ab309be 0x28c403384990149 0x98c10d822511f6)) (q (w 0x1c2447c893f0f4a 0xb9c0cd833f1426 0x229c51d89af0cda 0x1fac138818d0112) (w 0x259a51bc879144a 0x20344d78a4b8056 0x28de1bd86dd146e 0x19b452284fd1059))) (q (q (w 0x298643c8271114e 0x298e518822515e9 0x1c2449f87a504c6 0x19c03284dd14c2) (w 0x1fac1388a37014a 0x21e41bd8089144a 0x289645386dd1476 0x28c410d85cf1585)) (q (w 0x14dc47d83c90b6a 0x183c29a89f9152e 0xa5c16c86ef1456 0x109c22584951472) (w 0x45c53c80fb114e 0x44c40682e70232 0x27e2518ca3b135e 0x21f447c8a3786ea))))) (q (q (q (q (w 0x1bcc53585af0a6e 0x28e42a2829705b2 0x2bd41128a3b135e 0xce2530c8a710f2) (w 0x1a1c3b481cf0636 0x7840f38295051a 0x1c4c37b82db05b2 0x26cc29a85af0f1e)) (q (w 0xf2457a822514c2 0x28c426f84db0742 0x203453c82e7009e 0x3ec08c8113022e) (w 0xdec3368a25031e 0x21e442988f71176 0x229c36e8a3b135e 0x1da41118686944b))) (q (q (w 0x1c4c34983390626 0x29c43bd8295051a 0x28c60f4866d0aba 0x15aa530c49b135d) (w 0x77c0f488f906fe 0xb7c32a89c894e3 0x14d430f8a7105ae 0x2634501860f0c1a)) (q (w 0x28e414b83110dfa 0xc7453084270896 0x54c4db8189105a 0x28ec4538a250282) (w 0x1b744d7887906f6 0x16fc62385b48dbb 0x89418e8a2e8dfb 0x231c015849e944b)))) (q (q (q (w 0x298636e85130a22 0x28bc18e84fd104d 0xd5a54ec2710cda 0xfac2a18aa7984e) (w 0x89457a85bb0b7e 0x1f9426e81a1153a 0x212404b806700ca 0x2241bd843f089a)) (q (w 0x22844398511118e 0x298436e85130316 0x231c1bd849b0896 0x62e36e85110a26) (w 0x62a530c2711281 0x45c3fe418b831a 0xde42b54a9d9012 0x714509871f1583))) (q (q (w 0x2a6c4d681cb0022 0x28c04f80a10112 0x4f41b7804a9537 0x68454d82df093e) (w 0x74404f80110dba 0x210405080a3135a 0x6340c580a30142 0x62c05180a10ffa)) (q (w 0x27141cd8136935b 0x10143d084df01ae 0x238451288289587 0x101c26a83c30fa6) (w 0x35c3f382710cda 0x28961db84068fa7 0xc74562c4fd1051 0xf0c4708225145e))))))) (q (q (q (q (q (q (w 0x9c433684df09b6 0x2b0c51287d295cb 0x273c0d08ae51012 0x5641f089b10fce) (w 0x1b74288837b135a 0x62c04f80a10112 0x88c5fc47d3831a 0xa5c131860f044a)) (q (w 0x1c24472893f0f4a 0xcfc213845103ce 0x1c0c5728a1b1426 0x22344e7819d04e2) (w 0x26c442588b70fce 0x19b4060815907c2 0x22436e851106f6 0x4740c6818b013e))) (q (q (w 0xb9c54d43e18fa6 0x67405180a11082 0x28c3e983e10022 0x1b740c580a1013e) (w 0x4e421f80f88317 0xb7c17387fd1866 0x6740cc8a5a833b 0x72c0ea89b30e46)) (q (w 0x67642088450e72 0xd641bf8a31152d 0x112c4d984a10a6a 0x28ec0098a5b1472) (w 0x9409e43e1863a 0xb9c403849f0fa7 0x209c0cc83e105be 0x211c4398a3b1142)))) (q (q (q (w 0x67426b88cd116a 0x54c0a086dd0a26 0x62c1bd818f02b6 0x1c0c3e9840c833b) (w 0x56c4c089af05be 0x1444446837b031e 0xd642ae43e18dba 0x103c29a88df03c2)) (q (w 0xf0c2df853f039e 0x87411188e10d0e 0x24b4189821b044a 0xa3414a87090df2) (w 0x296c50c833b11ca 0x4c0cc831d07c2 0x21d444689cf1052 0x212c45b88dd1302))) (q (q (w 0x54c0ad819d135e 0xdec336818f0282 0x6760c586dd0a22 0xf864d7818b0cfd) (w 0x260226bc3c50815 0xdec4d784d707c2 0x6740c586dd0a22 0xb6c29b8a7687c3)) (q (w 0x26cc17382250e46 0x21040f481cb108a 0xe841e1871f0eb6 0x7140e5840f0ad6) (w 0x2e5c39c440f89ae 0x211426d819f12a2 0x125438f81e90312 0x3ec207837906de))))) (q (q (q (q (w 0x21042888113153a 0x135c4f7811909ae 0x125c1f041898232 0x1dc27e817a881f) (w 0x298441383170fca 0xd5a3e9c88510fe 0x1504238887f86ea 0x136c55e840f0792)) (q (w 0x112c55989b30c36 0x1f4c14582971472 0x28ec40388a1033e 0x6244398849136e) (w 0x3ec1f081130232 0x1b74289837b033a 0x11c455541898316 0x67630e861b0a82))) (q (q (w 0x239414b88851589 0x2af40cf83c3033a 0x223440484df09b6 0x36c06e89cf135e) (w 0x63c07d8117021a 0xdec0c5818902b2 0x27e20c4c6dd0a22 0x9cc43c418b86f2)) (q (w 0x7ac0f18a20833b 0x198c1f5850c86f7 0x14dc30443e18cca 0x1b7614b860c881f) (w 0x6223e9c5c10b75 0xd645144885830a 0x282426b87fc92a3 0x26b6405849b089a)))) (q (q (q (w 0xedc1ab836f170d 0x26de24d843f0816 0x21024f7c2731289 0x2824205844d078a) (w 0x143c44781850936 0x183250cc1891122 0x1b8c1304a1b9456 0x1fac28787e8944b)) (q (w 0x2034287880a9463 0x21e4287887694b7 0x126c226884494ef 0x112c3914a9b9412) (w 0xa5c4d48a090936 0xcfc38486ed05ae 0x2a6e54d819105ce 0x2a6a555c29705ad))) (q (q (w 0x12fc4db89ad09ae 0x22944a886e4935b 0x24fc13081bf1172 0x644336833f0e12) (w 0x8124a8c1e90312 0x1a0c04a8573006e 0x19f410e828d0d36 0x22ec47b88a70d02)) (q (w 0x6fc02989510a1e 0x1bb4130826505ae 0x3fc384870f127e 0xb9c4f7833f01fa) (w 0xfc40c481910cda 0xb6a01bc27303d2 0x73c35382e50216 0xa5414686810d0e)))))) (q (q (q (q (q (w 0xc4410e8223011a 0x1bb437c826104ca 0x29140a38709127e 0x214c453882d063a) (w 0x19b428788bb11ee 0x23d456a895881fb 0x109416f82e906b2 0x3f447489510dca)) (q (w 0x296c0d281ab1462 0x7a413989ad006e 0x286423c81890cda 0x11341144037910a) (w 0x282443b849b0816 0x221401b88790a1e 0x1c7c0e281cc806f 0xedc1e2854506ae))) (q (q (w 0x112c21f844d0786 0x614504849b0816 0x2d5207ec0370312 0x143c447420584e6) (w 0xde420642299122 0xdc07e8a910d4f 0x23f428788f0806f 0x1b9636c826081fb)) (q (w 0x21e647f850f11e5 0xb9c51881ab14b5 0x19b419e833b04e2 0x254653b81890322) (w 0xba44e4850f11e9 0xb5c14b887892b3 0x156c2b6865112b2 0x254438486ed125a)))) (q (q (q (w 0x1104236846b14aa 0x21e653b81e91516 0x894134856d156d 0xf9c54985f90bea) (w 0x21e41ab840b0772 0x126c24f835906de 0x2a2c3538a9103d2 0xdc07e8a770452)) (q (w 0xd1c2a38a20806f 0x6240c2803681fb 0x10fc5568356806f 0xedc20542298936) (w 0xde01b88850452 0x28f2114c399093d 0x28a443cc2df0cae 0x127c1ac8375152e))) (q (q (w 0x21f411485fb04d2 0x137451d8af70322 0x22d450e81890302 0xdc28988a1108e) (w 0x1c2437682d692a3 0x144c4a888d292b3 0x86c5314951806e 0x287449f87a504c2)) (q (w 0x28ec0c4818115ee 0x21e643c8a3a935b 0x7a429a8563152d 0x26b44dbc60f03be) (w 0x21e419f87090f4a 0x21f411485fb04d2 0x254447e88a7052e 0x137426f8a39084e))))) (q (q (q (q (w 0x28740c8866d1566 0x28ec0c4818115ee 0x26dc16b487d806e 0xcfc38486ed0f4a) (w 0x6240c8866d10f2 0x28ec453829715ee 0xc3c52b860c90f3 0x98436d86fb1456)) (q (w 0x151457a8a71044a 0xd5c1df83bd14f2 0x109c57b88790452 0x229c14b84d5087e) (w 0x287424d844b1472 0x97418749519476 0x1bb437c82d7135b 0xb9c18e833b0e12))) (q (q (w 0x69c406882d136f 0x254413887eb0356 0x64433688a7052e 0x112c51c8a3b15ee) (w 0x254650e81890936 0x69c40389b7104d 0x64413887e50356 0xd5c1df8848936f)) (q (w 0x2a5c2b58c5906fe 0x2bdc50e81df03d2 0xb7c32a8a3c93df 0x14d430f89ef05ae) (w 0x1bb43d2860f0c1a 0x201c0d2882693df 0xcf41738a19863a 0x26dc4f78709067e)))) (q (q (q (w 0x144c45088d3052e 0x644336887d12a2 0x10fc2138a3b15ee 0x62424d844b1472) (w 0xcf243ec037143a 0x9cc0c882051432 0x17042db8af4936f 0xc3c2f7821b044a)) (q (w 0x209c3f2831d084a 0x62433681a50356 0x27be2898af704e6 0x21241df89c509b9) (w 0x15ac0e6837f06ae 0xb5c0ef81e9152e 0x14d44f7880705ce 0x1be43d289f70c1e))) (q (q (w 0x26dc384870f0dda 0x19b428988a1052e 0x28e421f84271476 0x6240c0849b0896) (w 0xdc57b887d143a 0x137411489c4877f 0x9cc1df895110f2 0x109c2258a3910fa)) (q (w 0x28740c481810936 0x9921dfc03715ee 0x26a41df4879811e 0xde4428037143a) (w 0x195458382c505fd 0x21f630f8c2a877f 0xa6014802b0ad5 0xda442c4050df9)))))))) (q (q (q (q (w 0x26c401bc189030e 0x1f4e3e985ee92a3 0x11b406b82cf01ed 0x1c4572866902fa) (w 0x54c0d284fd0b82 0x1a8c41485ad0156 0x1b8418b831d0f0e 0x8941318a2f0db6)) (q (w 0x19b41d083c311c2 0x13f426e42cf8322 0x1f4c47046a382a6 0x1c3c10d822513ee) (w 0x20a418e8a45145e 0x19b44e782cf0d46 0x25a44d781890322 0x254413a8511006e))) (q (q (w 0x29342054275884a 0x28bc11288e1059f 0x6240c8866d063a 0x25441398037135e) (w 0x27c0d388291146 0x26bc0c482750fce 0x46a13ac511006e 0x2dca08dc0050016)) (q (w 0xc4c11288e1149a 0xc7419e87090df2 0x56c0ac88291302 0x644336814102a6) (w 0x9cc4e78969135e 0xdc0c489510a22 0xdc16789ae8db7 0x207c2238980859f)))) (q (q (w 0x136c50088df13fe 0x69c27e88090fce 0x212c18e8829034a 0x1b864468359116e) (w 0x32c14685c501f9 0x640f087d380a2 0xc4c18785ad0b5e 0x24fc37c878504c2)) (q (w 0x2234370833d0e12 0x102c1d083c5081a 0x25a44d781910cda 0xb3c47082251096) (w 0x273c13a80890db6 0x6244a8851104e6 0x275806e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,770094),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,16711614645),(20,127008760782983),(24,127558852821160),(25,103367400751576146292432918),(27,15034146911),(28,3122240455364105195389349438561857214248787978),(32,8966104026352293486731),(49,13892804747),(52,1950160347168391206),(65,923333041904107668),(90,53199119357155448965939336),(104,64079857652130375701569672),(105,8117414157133615882380),(114,15100780689),(120,316949224232501754411876810784),(126,245127845437653925773738852358),(138,133605831098514),(141,117657945956491),(144,13892149319),(171,1094492920844198035),(177,212523165492200682788326650029407069528578917757329434),(191,132506990387373),(196,15033696351),(197,1040455773166624902),(201,16616688732438838669006218255830958086),(206,123152886399025),(218,38690090848697360352739384),(219,15100747921),(221,80273610948643),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,127008761258150),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(238,194621209362531),(242,13208413748962376736809),(246,13023977838920633810992),(247,10847144907794660253702),(248,10847144912192706764806),(249,11275657350),(258,96718788444590201238716441),(272,1094505016747335890),(275,2170465435547780508135207559380998),(276,128107534688406),(277,1562782060006162458),(278,16175161449),(279,10994736881380184383498),(280,11544125578),(281,15704883371),(282,128654404575370),(289,86322065752118),(292,126034501461787381667807244),(314,123152886407263),(320,2271877479334687806636249575604240),(334,1044962121573015718),(335,2312442300355490579888528234397714),(336,113812943519879),(337,12081062034),(338,16241819827),(339,133052988022930),(340,16241811602),(342,282280554205729115229634494482),(347,511805949951477851509452113648690531991618),(349,126034796609696959604080660),(358,316949223642192432152898175001),(359,129207649812575),(375,11806492700365566509081),(380,693282995252667918627511648273),(385,16644513944),(386,11806492698715896414225),(421,720662262109593742),(422,916177787583101432530488442964),(423,13893157025),(430,136905372704969),(431,136904701190297),(436,12027664488512367419398),(437,12027736546106405347334),(438,4103511361208363789542352484517682080536657986),(445,17115838850114959986196219847254360074),(467,121510196502728),(470,222108463186019),(472,12175256455500821782538),(473,95791477029214716358744270779437351454098361927614496),(474,8265136760399987286172),(479,136905573769368),(480,13466573562360965169186),(496,9003020034147788226716),(516,133605092409491),(519,13651113095330943262802),(521,888879638002563292213115723846),(533,15089945614031377539106),(534,1121529913650512103),(540,12470404365078758055954),(541,127008023134409),(542,73450951463264434129682638),(558,1085496717980950733),(562,136343267491865),(564,126034796753829742013726740),(570,8892398117600668303566),(571,1666466560019677234),(588,127008022642823),(619,120410415939723),(630,247616118703174372530829410332),(631,123709890977992),(632,13893189793),(640,15101132957),(642,1639371844329545772),(654,133605428265141),(663,133606502006965),(668,194620672491619),(669,194621209395299),(670,134156727894099),(672,15705358563),(673,16242229475),(674,16242262243),(680,103367400751576146292432966),(691,1121529913717514440),(704,13282160193960348811304),(705,13282196222757367775272),(706,13282196226605859799080),(717,1008926723457204320),(720,1058472370632253645),(721,132506923630797),(734,1950091627960025114),(741,269902968788159846498022473772),(742,1639371844329504812),(745,132506721919145),(748,136905574113481),(753,1950089428668301334),(755,1400676665629884486),(757,118211392708743),(768,7342524800849396482188),(769,1085496717242679497),(776,104575551798932480008347677),(787,1675403390463148084),(788,1675405039931916340),(794,136905507045596),(823,28992077918),(830,14351864145614343323654),(831,113809588076679),(832,14499438098204019736582),(833,14315123789751604543522),(834,963869287847886934),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,1896072624640409638),(839,38689795660247137419395104),(840,2842939),(841,3547451),(842,27717009502),(843,3318025),(844,3186959),(846,3318031),(848,3481873),(849,14698496157),(850,3186967),(851,127008023109774),(852,3318039),(853,3449113),(856,3416349),(857,3514653),(858,3547421),(861,3318049),(862,14499591230488700059682),(863,14647165183078376472610),(864,14794739135668052885538),(865,128452353101016640017219596),(866,14499591248083033849922),(867,1116975727226069046),(868,3186983),(869,134156593758381),(870,3187043),(871,2150183023526277184971203076702218),(872,74962367014719950362837190),(874,3187015),(875,113945981302062516437450784),(876,2629935),(878,13651113095329265180727),(879,20335034462),(881,3547439),(882,1445681871819456550),(883,116009685147786),(884,133605831139541),(885,14647165200672710262850),(886,3383607),(888,2548015),(891,3547447),(892,3383611),(893,3416379),(894,129207784521866),(897,963853888912826423),(899,80273610948709),(905,3547457),(906,3285347),(907,104580016185719544928231450),(908,14429634631),(909,3318099),(910,14942313105852063088706),(911,1035908187906162790),(912,15052993570294320398402),(913,1089951383434608754),(915,1080944184179867760),(917,1094503917571096746),(918,12212194965348715659298),(920,601710194387003692096840892604),(921,269902968788159846498022473777),(922,3514703),(923,13318999609771288756258),(924,702641815480746012),(926,1116972981198831736),(927,3383639),(929,14315123789751940145186),(930,136905574195431),(931,3514711),(933,1121523315976560841),(934,3416411),(937,3514715),(939,1855553418979311648),(940,1058466873409224843),(941,1053922586415644778),(943,136903493386397),(944,113813010866315),(945,3023201),(946,122408203798455938494070850),(948,14905419600110645796898),(949,136902553567369),(952,129206509478030),(953,3039591),(954,7302553858654636807934968194465862),(955,98967590600758),(959,11879637135),(962,3383659),(963,3416427),(965,264948790558054204299589271594),(972,136905573687442),(975,134155184021683),(976,120960977551507),(977,1040455773166551207),(978,3383667),(979,1117021357562339383),(980,3039595),(984,71032730812578762820239498),(988,13892722759),(990,986399382491603098),(991,810746350761476242),(992,129206508961931),(993,121509928083598),(994,11806492700365767835677),(995,9003105606939157643476),(996,4722911475605470642232),(997,38690090808160015501156377),(998,27918336094),(999,316949223900487379383126261798),(1000,1040453024656056519),(1001,1260140484609390284934398676636494671382700038),(1002,132505983885488),(1005,1117025214175748296),(1006,1040448076048335047),(1022,684627416971264024),(1038,20106703344301110340738612848971055138),(1039,8523382166934332694682),(1053,120410617741466),(1054,136905372827879),(1056,80273610948662),(1058,80273610948666),(1060,927821796849270862),(1062,14315123807345938333762),(1064,981864992377716826),(1066,1008886590141939808),(1067,21542994014),(1069,13651113095330338922551),(1071,1085497268139040913),(1073,1616856045618741330),(1075,133605831188693),(1077,133605831123122),(1078,118210788909194),(1079,4685796227187843842207020426387478),(1084,11142189231282564939793),(1085,31133455732197912253612054),(1086,16711065657),(1087,1040449725651321031),(1090,8670987641972084301962),(1168,133605361377478),(1169,1639370194860736556),(1170,7627077366491404415415201427030088),(1171,12322934001327489499206),(1172,196819561537603),(1173,196819561537571),(1174,3383655),(1175,1085495618804916445),(1176,2941231),(1177,9150621011627119288416),(1178,576512433376854048),(1179,9150666047626010296409),(1180,3449209),(1181,3088705),(1182,1094503917638443206),(1183,3383599),(1184,28714017582901922745229334),(1185,4722911482202540408888),(1186,38687655585709916623675414),(1187,4722803383716452892704),(1188,8265109701964690702432),(1189,98416425255046),(1190,3481959),(1191,1914086473058533414),(1192,15033163822),(1193,1058466873409683663),(1194,1094498968963571890),(1195,14430101639),(1196,1445686270402904102),(1197,11142297321521979711530),(1198,269902968788123804504984715298),(1199,11806492730052581908512),(1200,8855419025868775497821),(1201,28723642462),(1202,1080949679992578107),(1203,118210788794503),(1204,123159933796447),(1205,11142315338119512449038),(1206,911162559004888571988586995760),(1207,1020099166546597750554042433568),(1208,1396182408629731366),(1209,15101296673),(1210,12416606354),(1211,16375980203),(1212,38687840102700145896063002),(1213,16175161576),(1214,136905506832562),(1215,136905574195401),(1216,963850593868234838),(1217,968361891083747464),(1218,3514721),(1219,2892097),(1220,3481935),(1221,2744623),(1222,3449143),(1223,316941969902793790644325449754),(1224,15033442362),(1225,123159933100122),(1226,86322065752122),(1227,2028448957264014187371642338213922),(1228,127008023109834),(1229,28186771550),(1230,15101305032),(1231,120410416455834),(1232,119861130412127),(1233,15503843463),(1234,3481903),(1235,1445681871819423758),(1236,120410952876179),(1237,136904701657257),(1238,94902890714777104454901799),(1239,123159665295455),(1241,1094498968963571858),(1242,16616688737389691836617105506075492358),(1244,981902926401323098),(1245,15101288608),(1246,3449175),(1247,4722789871818260496410),(1248,4722789847626051534862),(1249,136353803845689),(1250,14832853192),(1251,1117015867252219958),(1252,136354475016249),(1253,16712097976),(1254,29319919527920163138961440),(1255,123159664386106),(1256,2580791),(1257,136905506963634),(1258,1094504467595583658),(1259,1053962173465329862),(1260,1843400),(1261,136905372803297),(1262,136905372737720),(1263,9187528005075795230806),(1264,136353804197974),(1265,16712098024),(1266,16174915760),(1267,16644833409),(1268,126454307012669),(1269,133051376877629),(1270,13208413754460270542886),(1272,990912328840200339),(1273,118211795402899),(1274,16174620839),(1275,3481969),(1276,127008761233542),(1277,13872496542762679066649),(1278,129206173802669),(1279,127007485706375),(1280,17115737447974693725267195275279278097),(1281,3449203),(1282,3039547),(1283,3039553),(1284,118211392684167),(1285,16644513965),(1286,101716705247376),(1287,981868288160776225),(1288,1035947767102824487),(1289,255044362147287244147764895758),(1290,11142315338119512449062),(1291,130306021105806),(1293,1878064824006098994),(1295,119860592631862),(1297,13873000952519625441336),(1298,1950085030084952102),(1299,78620316352528),(1301,3416435),(1302,11142315338119445266446),(1303,38687840053155602192662542),(1305,136349642858551),(1306,136347495784491),(1307,1040455773166575750),(1311,11437445227251558113302),(1312,129207784661199),(1313,13208332681418425950255),(1314,11806492700365230940177),(1315,129207784136843),(1316,6789122481387425939603),(1317,118207768813703),(1319,11806492734450561318944),(1320,132506923581610),(1321,1117025764669882573),(1323,14764908605),(1324,134156593750236),(1326,13651108582383788974135),(1327,120410617757896),(1328,235225232039128047529291333649),(1330,14765490293),(1331,1121528813870399656),(1332,1400652473420890154),(1333,3481963),(1334,32644945066126123295129626),(1335,15839494325),(1337,11585073225236054728730),(1338,13355929156954310008879),(1341,1103514963975757970),(1342,14765490285),(1343,14764843069),(1344,963858841211682832),(1345,35063092006408789468790858),(1346,1950091627960090666),(1347,132506990731465),(1348,1044962122311188519),(1350,16175136877),(1351,16175136817),(1354,134706013839548),(1356,136905372786914),(1358,5608490317826732245016),(1359,16107307057),(1360,113643749955250747422998553),(1361,131951059410991),(1362,16712106089),(1363,1040449725651320982),(1364,127007486189710),(1365,11437499272096421175334),(1367,1094495670428213395),(1368,1013428127551553686),(1369,1094495120404332698),(1370,3449191),(1372,4722789852024635015190),(1373,118211393175753),(1374,120410617782426),(1375,1117025214578606280),(1376,1040455773166624934),(1379,113643749955257344492765209),(1380,1843351),(1381,101716906614936),(1382,8929215044004330766538),(1383,3023159),(1384,31435871654542306642804758),(1385,16712007797),(1386,16711614569),(1387,16710967353),(1388,101716839432344),(1389,1121530463741853896),(1390,1914089222441615402),(1391,13893157015),(1392,981897978665754648),(1393,134156726853683),(1395,8707921672962785788108),(1396,119861129502778),(1397,1035947775424774239),(1398,119861129502766),(1399,981902376712265752),(1401,1080983771698561119),(1405,133605361377430),(1407,67963555842068352477073370509482319890),(1408,1094498968963555482),(1409,129207314800838),(1410,136905573867689),(1411,16712106153),(1413,4722803383716721393696),(1414,132506990280809),(1415,38689574254288856049926223),(1416,2028466290842674116885172300431366),(1417,1099011915513651410),(1418,134155184087213),(1419,8634067138824709456076),(1420,16175169641),(1423,7564079388915934544008),(1426,136905372786864),(1427,2028466291749516060052333485178886),(1428,16174678121),(1429,931027632500082307864784535577),(1430,23287824478),(1431,264948790558054204299589312554),(1432,64987548258139110620332170),(1433,1040449725517127830),(1434,287236849347507371761057022026),(1435,900821639964467334),(1436,1121530463137849543),(1438,129207784661197),(1439,129207784562893),(1440,13893157009),(1441,1035946125889749192),(1442,1094504467595583690),(1443,720662262310920328),(1444,111225898279994892219064399),(1445,871548476862227118711013711904),(1446,871548477747684348347361263641),(1447,797207509097480224),(1448,4462635249165255837419295248351370),(1449,38690090862213657397018712),(1451,134156593627341),(1452,1013411633064902817),(1453,4722789854223926706202),(1454,28455207006),(1455,24764219486),(1456,38689795628729639025442895),(1457,4722789853673566847002),(1459,123707474739368),(1460,15101296793),(1461,38690090763120168722120729),(1462,14430126215),(1464,4722803383716721393689),(1465,13893189767),(1466,1843357),(1468,100949475365906288218857546),(1470,134156258123989),(1471,1035945575932575944),(1474,111225898279994891749154864),(1475,14430027929),(1477,136904768807138),(1478,8560329705974331457736),(1479,1089990971021230278),(1480,133606502310101),(1481,120960977617057),(1482,136905372827817),(1483,121510733349021),(1484,15101173963),(1485,123709286867144),(1486,1666447868389384242),(1487,127008023134415),(1488,1089990971021189321),(1490,1062978719843696715),(1491,12685041810),(1494,599233709292125307270466224332),(1496,73148904475794366099194057),(1497,1085495065961701520),(1499,123709823361169),(1500,576512433108418592),(1501,792348120785633650647557931040),(1502,98967590600750),(1503,2454453842596057850413397265711122),(1506,136904768422005),(1509,15503908999),(1511,1950129011422593056),(1512,14430126241),(1513,17780534069267299817583672046115242063),(1514,4722789853673969418269),(1515,15101255890),(1517,8486466158039527440518),(1518,8486466158039729242251),(1519,70730646931632093518201032),(1521,120960574972092),(1522,122406174359336165880971270),(1524,2028466291749552967052931537059858),(1525,136905372819625),(1526,13318999627365622546498),(1527,13318846477486608433158),(1528,18611321846558736760168833117537255430),(1529,8892389113699881304268),(1530,134156593365165),(1531,2271889873848535090615370251567138),(1532,262474119589653374185372729350),(1534,6937391252185562137352696987500616),(1536,14430027911),(1540,4722803383716721328160),(1541,8929215044004330725581),(1542,129207784562827),(1543,1099010266179010764),(1544,9187559541275551695048),(1545,1121526064285843656),(1546,136905372819687),(1547,14429634643),(1548,134706013896885),(1549,1117025764334338260),(1550,136904701452405),(1553,1062978719844114637),(1556,1089998118048161993),(1559,1058462474557808840),(1561,14430126233),(1562,14429659219),(1564,14832697501),(1565,129755795390621),(1566,9187573055922724569288),(1567,9187573055922657452232),(1568,11879669898),(1569,14429659207),(1570,129207381868717),(1572,1666456664415027250),(1577,136905104359645),(1578,11806492721256757395481),(1579,4722888963654916227154),(1580,1085494518957662409),(1581,1843419),(1582,15503909071),(1583,132506990485703),(1584,1612416766616059942),(1585,14430126227),(1586,129757137445021),(1587,129207381631133),(1588,16712007893),(1589,136905305669845),(1590,1121528264047296712),(1596,103916265373852),(1599,136905641001160),(1601,132506990256273),(1605,127007486197961),(1611,120960977617043),(1612,127008761372879),(1614,120410215088275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398169 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64433682051121 0x1b6e13a89510312 0x1c243c28a7d0b59 0xf0c47d82250db6) (w 0x13f4351880d0742 0x62418e882d034a 0x9d44a88969135e 0x23ea36dc317006e)) (q (w 0x9941128089059e 0x1c2449f895104c2 0x64413a819d067a 0x1b8633686db0312) (w 0xc4c2d787d30b59 0x1be43c28263061e 0x79c0f08225127e 0x1b841d088fb0e12))) (q (q (w 0x61c20582cf067a 0x6240c8866d1122 0x214c4a88037135e 0x273c36d8275033a) (w 0x144447e419d806e 0x9d60ce803711c6 0x17da36dc1e911f1 0x170413489c313be)) (q (w 0x16b419e833b0a6e 0x1be453587090b5e 0xa5c0c8830f0dfe 0x177406b8b508dc3) (w 0x199426d866714f6 0xc7441481a709fa 0x1b8647286e1062e 0x18cc2ee80f716a1)))) (q (q (q (w 0x136c3338aaf08da 0x6940d384fd0cca 0x1f4e18b831d1052 0xcec1388a810e05) (w 0x6240c8866d067a 0x1c0e01b888d12a2 0x11441ab82a11301 0xa2c29a861d1602)) (q (w 0x1be43c2830f0b5e 0x89437087030e12 0xf1416788e112a2 0x61c20583a1076e) (w 0x26bc0c089cf111a 0xdc4b4819d04ea 0x1b843e9866d0312 0xedc1e288e1044a))) (q (q (w 0x223420582cf0742 0x9d40ce89510cda 0x6044e78187135e 0x67601b89690312) (w 0x1b861ab84451075 0x11442a0822109b5 0x103442a881f18be 0xb3c37083530542)) (q (w 0x144420583c5076e 0x6040c38275033a 0xdc4d789690312 0x88613485f88303) (w 0x1c242d6833d0b82 0xc3c37f86f914d6 0x102c1d081910cda 0x23ec11289af04ea))))) (q (q (q (q (w 0x25440c48187059e 0x273c0c088ff052e 0x6742888891006e 0x13d45f1883a84eb) (w 0x40c53042cf86a6 0x6940d3880d0fd6 0xa5c13a831d105a 0x1444448818111fe)) (q (w 0x6240c889cf033a 0x158a01bc951006e 0x40c4a241818b0e 0x1fa457782710cda) (w 0xdc0c881af035a 0x14cc01b41898a2a 0x2bca13ac189033b 0x19b42b685870bda))) (q (q (w 0x186c47943c58cae 0xd6424784270c0a 0x193430f856d0ad2 0x145433684b30c96) (w 0xa5c574448f8516 0x16344ce863511e6 0x23d41e285c10cae 0x40c4a08515091e)) (q (w 0x1c3449c87090e7e 0xb9c19f870f13ee 0xdc33681ad15de 0x6bc3f482710322) (w 0x77c0f48aeb033a 0x223c28a803704ea 0xdc44ce42758a2a 0xd5c29f8866878b)))) (q (q (q (w 0xf941b888f307a2 0x2ba4205840d052e 0x7a416c8aeb030e 0x2bbc4d081890206) (w 0xcfc38486ed035a 0x14540d787e904e2 0x9d416f81910cda 0x223c01b819d0a5a)) (q (w 0x7a444741898a2a 0x123e081888e84eb 0x1a0a288cbb30bf5 0x3a42f7867d0b92) (w 0x4a4210803501d6 0x1bfe33680390256 0xc0e01b81ad0605 0x213c475848f0dfd))) (q (q (w 0xb7c02785151172 0x1d421080ae8e07 0x40439fc6890e42 0x4b409580ed01d2) (w 0x23ac38182030afe 0x13c28a88b9109e 0x23439f410185be 0x7ec093826501d2)) (q (w 0xc8c0b2412d8406 0xf8c2e481230d7a 0x1d421085ef015e 0x4b42c1877d0d8a) (w 0x40425384b10902 0x23ac2a783030c7e 0x62402788b9109e 0x6b457781a91056)))))) (q (q (q (q (q (w 0x1c2c3588709127e 0x1a844fb870d0d56 0x19b416f833f0e1e 0x6bc3f482710322) (w 0x92203ac0370a2a 0xc9410f80730b8a 0x74093407384e2 0x29c054868904ca)) (q (w 0xaec0b281610196 0x24fc34580eb0646 0x1aac38586b10e12 0x9c4336833f0e1a) (w 0x11a424286fe814f 0x29c39080ed094e 0x1944296861f09c2 0x213c47585ef0842))) (q (q (w 0x6b4577804f1172 0x1c3c4fb870d0d56 0x2843e088ef00e6 0xcfc38589a10312) (w 0x1fa413881910cda 0xdc0d4882b035e 0x11ec01c40738a2a 0x2df43e340a7890a)) (q (w 0x2b4c20740a98c56 0x170c05380a911e6 0x23bc2a080730b82 0x15cc2b888f50f82) (w 0x23ac03a8aeb0ade 0x28402788b9109e 0x2bbc0d4882b0312 0x1aac38487a5035a)))) (q (q (q (w 0x19b416f833f0e1a 0x14543f482710322 0x26840d7851115e6 0x11fc01c4073806e) (w 0x14dc47740758912 0x2842ab87c1014f 0xdc44ec40af9342 0x26840508037081a)) (q (w 0x2bac13a855a81db 0x17c4210807501da 0x23ac2888af300e6 0x62402788b9109e) (w 0x6b457781a91056 0x1c343558709125a 0xb7c19f870f13ee 0x1fa413881910cda))) (q (q (w 0x1ce01b8515035e 0x1d405780a911e5 0x2f7203ac5c10b86 0x153c205840d0732) (w 0x1cc4d081890142 0x2a63368aa080e7 0x62403980ed15d5 0x19b403a85ec80e7)) (q (w 0x22e442788eb006e 0x2f6a03ac04f0a2a 0x150403a8af30b22 0x3b457587c111de) (w 0x1aac4fb80a911ea 0x1c34387892d1272 0x14336833f0e12 0x6444d081890142))))) (q (q (q (q (w 0x6b457781a91056 0x14540d787e904e2 0xe1203ac56d006e 0xb9c44740af8732) (w 0x14540d68aef00ea 0x1cc32b4075806e 0xd45f8407380ea 0x4ac37f834901d2)) (q (w 0x123c17c80390252 0x22e442788eb0a9e 0xe6259804f0a2a 0x16b42d4821f01f9) (w 0x3ac0748035151a 0xe8424781290256 0x15dc4778af30816 0xe457587c10ade))) (q (q (w 0x624050804f109e 0x1d40d4882b1342 0x1aac38487850966 0x24e4054870f13ee) (w 0x644336833f0e1a 0xbdc0d787e904e2 0x2bbc28a807311ea 0x2bb40ce8037035a)) (q (w 0xe629b860a806b 0x1e62039c5910be9 0x1d630c861701c6 0xf9c2df40a98c56) (w 0x106c2f840e98b6e 0x3b636d889081d7 0x234c48783610805 0x40613985ec81fb)))) (q (q (q (w 0x19ba091c6771691 0x243914127950a 0x244224129801a 0xe02095c00f001a) (w 0x14fc2b5412d839a 0x62629f856282cb 0x18f20cec46b08a9 0x109446941fb952a)) (q (w 0x12f43fc42038832 0x12f440542499072 0x173c2fb427591ea 0xbe61d483fc8577) (w 0xf3a181c3a907fd 0x198a1a4c4df157a 0x14dc44a43858c56 0xeac1d18b26881f))) (q (q (w 0x19941f585de8757 0x256419c44218cc6 0xe5c00a803a88d3 0x5434b81ce802b) (w 0x5605580ad047a 0x14a201dc32b0cc5 0x219c29640ab882e 0x8f62b785ec815b)) (q (w 0x27d42b1439784e6 0x11409b447b8b2a 0x173c60c8a5888ff 0x12162c385f68903) (w 0x2dc2244ca030c1d 0x146c01b848f8cf6 0x12c62e78662894f 0x1342288c6e30e91))))))) (q (q (q (q (q (q (w 0x218c2ab45718752 0x2e3c00383828aff 0xca433245c988b2 0x98c02883128bbf) (w 0x19b6112893f0df2 0xc234bc2250b55 0x992350c1d70b3a 0x16241ab46ab9316)) (q (w 0xf0c20546c58ba2 0x30e4195866a8db7 0x19ec1738bb88dff 0x253c5ae4703833e) (w 0x12cc401470b8a6e 0x12cc406473f9166 0x12b448047998956 0x20223ccc7991032))) (q (q (w 0xa9a3e9c8db097a 0xa9e161861501c6 0x18562ab87730c1d 0x1dce3cc87d311cd) (w 0x1e6624b83991685 0x102a042c3ed0109 0x218e1a887d387a2 0x250624b83990cad)) (q (w 0x222a4a2c5d50ccd 0x21a4a7c899082e 0x3ec09e495180c2 0x18ee31d835692b3) (w 0x25a608681111081 0xd24c0c1af0a61 0x3c3df403588f2 0xce28a80328f7f)))) (q (q (q (w 0xe5a055c6770155 0x19ec62a43978ce2 0x26be3388b529317 0x2d824d8c517165d) (w 0x19cc16649b78cee 0x40633b8100859b 0x20721bdc1bd06f5 0x14645e9481d8a92)) (q (w 0x277e33a8b2a939f 0x15421d9c50f0765 0x144c05545158a2a 0x81633c82048157) (w 0x2c3a2a8c513136d 0xd445d849b78a2e 0xb360cf82cc93df 0x24d21b6c67106d9))) (q (q (w 0x138426d4a19863a 0x28861238996943b 0x156a514c5370ab1 0x1dbc29d4a3186c2) (w 0x28ee1c1849e9473 0x28f62b181cd0b39 0x16dc2da806d0461 0x2d140368c40949b)) (q (w 0x1cdc2c14a5593aa 0xa8605182a08e6f 0x296e3f5841b1195 0x2986486856f1231) (w 0x24006800f0e79 0x4b6096856a94c7 0x19322b5c3a90b5d 0x11b424d46d78dae))))) (q (q (q (q (w 0x1361ce804c94e3 0x1822043c3ed010d 0x7ec5fa4a778862 0x3c0e541fb8bba) (w 0x71253cc009001a 0x1b043824a7b801e 0x2a062b786488e0b 0x1c82542c44b16d9)) (q (w 0x109c50e4a8b8856 0x2a3614b82d8943b 0x2ac2548c4f3006d 0x61c0c2840b07ca) (w 0x2bbc01b8533006e 0x60c24f41879522 0x60e1b78533081a 0xdc0c384f315c1))) (q (q (w 0x11e408c8a9c830f 0x269e4d383389523 0x24006800f0ff9 0x2a5658a86649527) (w 0x3c00680090eb5 0x98c36c8338952f 0x3c00481c68db3 0x3400488489537)) (q (w 0x24c41324aa1801e 0x1a5c3d4860a9263 0x194a3d4c2970a6e 0x8945364aad8c56) (w 0x2ac65f6858494db 0x225a55bc1e915a1 0x302255ec887044a 0x12f45854ac38ce6)))) (q (q (q (w 0xdc45388030ce6 0x3c0048854958b 0x19cc4a34ad1801a 0x225c181888a95cb) (w 0x3c004871e8607 0x1bc45554ae9801a 0x23e411281e904c2 0x23fc44888a711f6)) (q (w 0x4a600781288de3 0x2bae2e083a10b59 0x244a512ca250cdd 0x26d2576c89d03d2) (w 0x26d6132826100a6 0xce2577c94b0935 0x187c57146e58dca 0x2ad432489710ab2))) (q (q (w 0xcf2571c939131a 0xa5416e4af184e6 0x279a57ac0c515e7 0x10c436e4af78c72) (w 0x20a427e86648dbb 0x6b42994af991b2 0x225c0f4890c95fb 0xa22580c26512d6)) (q (w 0x19d448e4b09841e 0x8441444b0f8cf2 0x2ee2144c0bb016e 0xd842004b1585d2) (w 0x8ae11584d09637 0x2c7612d82550175 0xce2590c2f71315 0x10ac3db493b9276)))))) (q (q (q (q (q (w 0x2c8e25c8b4a8857 0x984131801903e1 0x7be00e81ee83e3 0xb8e17582e30d15) (w 0x7c2595c1cd06ad 0x27fa0f8c6830d92 0xf8c2e5409d813a 0x27fe53585aa8b97)) (q (w 0x4b2597c3c30f41 0xf0c5b940298052 0x16f62de866e9677 0x3aa5a4c3b90b75) (w 0x21ac22a40eb84fe 0x1dcc5724b4b8c3a 0x2d4646d803711ce 0x2d4e194832b0d09))) (q (q (w 0x17e25aac58b0575 0x187c5114b618bba 0x2a2e20e8a8a9447 0x14765a9851d0d09) (w 0x18a2342c4e70c21 0x1b243414b5388be 0x19ac0d880848d93 0x76c161817902fa)) (q (w 0xa9400580df01aa 0x96c04242a58552 0x3540bc817d0362 0xa9c08a800b01be) (w 0xa9433286670c26 0x5f630f8b9c810b 0xa9616f89cb1385 0x1992153c14b16c5)))) (q (q (q (w 0xc8434142a98c56 0x184e2738c088643 0x1a5a5b2c2230cf9 0x89429d4b6f8a6a) (w 0x5c00f82670aba 0x1d0c36686a50216 0xb6c555828d052a 0x31825b8c1e905ae)) (q (w 0xe3c2c24b7786b2 0x2d6a2c2c5590aba 0x19bc37b829515ea 0x2dee2c6865695eb) (w 0x6442994b7d86ae 0x2e0e0d785329703 0xda25c4c2710fce 0x2bf4404436987f6))) (q (q (w 0x187c42d43fb85ce 0x2e2c32888e50a6a 0x10b64468587085a 0xb5a42dca6905ad) (w 0x2382175c2eb03c2 0x7840c94a69844a 0x2e7610e822303ce 0x49a5d1c4b90a49)) (q (w 0x28e40f24127844a 0x79614a81930d12 0xce243cc1e910f1 0x1bdc55a8b2116e2) (w 0x19bc4cd87130dc6 0x173c2fc4a398cf6 0x9a413988e31753 0x2ebe33d83391757))))) (q (q (q (q (w 0x237447389c31471 0x223446d80371096 0xce44c58b709473 0x14d40544bb18cf6) (w 0x18ac329856d0ab2 0x22344cd8ab503d2 0x2ed615d88e29767 0x156c13482730ada)) (q (w 0x1a1c00b801f04ca 0x2384111821d039e 0xa5c093830f05ba 0xb941708bb311ca) (w 0x1bdc55a8bb105be 0x2bd437d87130dc6 0x22dc3e6866f1336 0x19ec01b884b11ba))) (q (q (w 0x28e444681e911b6 0x275251cc8751146 0x86c11288e10b9e 0x1aa4085801704ce) (w 0x9ac14688e3039e 0x25c416d827304de 0x1b8c37b8b210672 0x23743378af50e26)) (q (w 0x21d444688a31096 0x2bd646d867b006e 0x239455586f70cdd 0xdc44688a315ea) (w 0x238257ac8db0cf6 0x1b340ee8baf0b5e 0xa340c9874300b2 0x9ac12e830f0626)))) (q (q (q (w 0x1bec3c387130672 0x22dc2ff87cd0cde 0xdc451884b11ba 0x7840f388db0cf6) (w 0xce2590c875111a 0x1c4c1878baf84ba 0xa5c3e6866f0df6 0x228c57a8b2111ca)) (q (w 0x19ec01b8875111a 0x239c4e188df11b6 0x12144714af59472 0x9842e0826904e6) (w 0x14fc47082250b56 0x1b8c05484858a6a 0x2ec63e6866f0f0e 0x237a5d9c5db06ad))) (q (q (w 0xb7c4e54bb19762 0x236c33d8bb11642 0x2c864518875006e 0x2d4e3058b530c1d) (w 0x1a2c36687b70a72 0x2ee61708bb18d06 0x2ebc16b4bc185ca 0x1bdc187821d1782)) (q (w 0x19bc37d8a2b0e26 0x239414b81270f9a 0x228c42588dd1642 0x19ec01b8875111a) (w 0x2a2590c63f11b6 0x2c8457a4baf8a7e 0x119c3134a399472 0x2dc425e89fb091e)))))))) (q (q (q (q (q (q (q (w 0x984137868b0f6e 0x2ad44b88aab060e 0x266c37186f71272 0xc6c33d81e90cde) (w 0x12f44ef49fb8632 0xccc47186a50216 0x98400b82730e86 0xb6c14a830704ce)) (q (w 0xc6442588dd12e2 0x1864511856295eb 0x9cc4b54a238a7e 0x16ac1ed80550b9a) (w 0x64c51188e10b5e 0x1e5c45b828b060e 0x212c18d88dd0d16 0x2143b94b218632))) (q (q (w 0x7342b68c390c9a 0x19ec29f8a230ac6 0xc74414831711b6 0x270c47388a31472) (w 0x2d8c02c8be4810b 0x21447082250b5e 0x1b340ee8b211572 0x79c0f081cf0d06)) (q (w 0x1bdc49c8af503be 0x266c3c387130dc6 0x19ec2ff87cd0cde 0x27ec46f83190636) (w 0x236c51c88e71386 0x228c4468875006e 0x21645b88dd1096 0x10e43438223054d)))) (q (q (q (w 0x182c30786210192 0xa9e38d87cd1456 0x2d4410285050b59 0x1a1c08e819f00b2) (w 0x8945b180c50216 0x1b343cb82a70a72 0x73c341868b0d52 0x1bdc55582eb03ce)) (q (w 0x19bc55c87870e26 0x21447282970f9a 0x212c46e88b713f6 0x19ec01b8875111a) (w 0x28e418c831b11b6 0x2164e188e71146 0x7a41cb8acf12e1 0x14d45528558823b))) (q (q (w 0xaa428484fd0f8e 0x263a153c1e90c56 0x18a457c846308ce 0x1a1c064860d0c3e) (w 0x1edc111830b002e 0x73c345826104ca 0xb741728331065e 0xa9c47282971556)) (q (w 0x28ac37186f7156a 0x7a43e6866f1336 0xdc42588dd116e 0xc6c18b88db0cf6) (w 0x18fc18e88290632 0xa9e2ec8c388193 0x176646f862b0552 0xb5c1978a151781))))) (q (q (q (q (w 0x29f2354c2970636 0x16446c85ad09fa 0x11dc57c48d98296 0x23643438149019a) (w 0x2d4c29c822516c6 0x1a0c34586cd0f6e 0x1aa40f381e1039e 0x1e1c51586e30dee)) (q (w 0x239414b87cd0cde 0x237445b80c90bb2 0x236c33d80371096 0x20a418c831b062e) (w 0x28e4042863f063a 0x21643a888d1146 0x9a42b6856f1769 0x5c00f82650ab6))) (q (q (w 0x11de2e286968193 0x17042b685ed11c5 0x14fc4ea856314a2 0x14e4311860a8bb3) (w 0x64a354c76d039e 0x87413048d9802e 0x27ee07182a2931f 0xb6a50ac6310cc9)) (q (w 0x1bb449681e50192 0x1c24111821d127e 0x23845d583390dca 0x19d442588dd116e) (w 0x2e2437240c983d2 0x7a433a80c9044a 0x216c5d58a688193 0xa5c06441e588d2)))) (q (q (q (w 0x3260f4867503ca 0x216e1388bb70fcd 0x24fc3848973067d 0x19d4183885b04c2) (w 0xc74414850703d2 0x474471485b8192 0x47633385c10b9e 0x98413889810fcd)) (q (w 0x269408e88e1044a 0x141c42d89710de6 0x32418b831d1052 0x15f446c40c983d2) (w 0x294432482db11c6 0x87430f86ed1272 0x1c24386821b0446 0xce44d386e50c32))) (q (q (w 0x237445b8bab0a7e 0x239414586751096 0x26744c0411d852e 0x238c3f385fb0b12) (w 0x1b94134827304e2 0x19d408e88e1044a 0x239c4e180c911be 0x228c4468875010a)) (q (w 0x2eac49d8a22823b 0xfe41d847e78cea 0x1a5c2d785c70992 0x1a243b6872f03ba) (w 0x1a5418981930d0e 0x1c2437c87850cda 0xa5414b83390db2 0x1a4c0a2831287f3)))))) (q (q (q (q (q (w 0x267428e878f1052 0x17742c4858b0d2e 0x7742fc85fb0b82 0x1d0c47181930d9a) (w 0xfe4134827304d6 0x7845ce87e711c2 0x239408e81df03ce 0x22dc1458297051a)) (q (w 0x237c33a884b11ba 0x21447389c30192 0x476451888d10ea 0x1a1c35485d911c9) (w 0x31410d8223043a 0x27dc16c8311061e 0x1c3c37686f90f4a 0x23845d583390e12))) (q (q (w 0x237c42588dd116e 0x7840f381df0192 0x14c20f2c67503ca 0x64447185fb125e) (w 0xce419d826904e6 0x89418786f90e12 0x237c33a811d03ca 0x21447389c30192)) (q (w 0x326451888d10ea 0x47629f86311655 0x79618e8b751051 0x32604288a30192) (w 0xc7415485071051 0x2ebc47044c9862e 0x78446f83f90a3b 0x22dc37281e903ce)))) (q (q (q (w 0xfe6446884b11ba 0x15742bc872906d1 0x237c0c986890ab2 0x269c16d848501fe) (w 0xfe4111821d173a 0xa2c14a89d30a6a 0x223442588dd116e 0x1e1449686ed127e)) (q (w 0x3fe19c87090d2a 0x7a4112851d11bd 0x3fc234830f06d3 0xce438486f9111a) (w 0xfe6116855881ff 0x14d424288df0a82 0x7a43a288de890b 0x18ac14589d3090a))) (q (q (w 0xda416b448591c6 0x24b43c28485061e 0x1c2449f86ed0df2 0x3fc33c8b81066e) (w 0x13241528afd1012 0x2145c4888d1146 0x10e207fc8750192 0x182c3078625098e)) (q (w 0x2ec43b6873b0a72 0x88c10e86870d12 0x29cc18780c5044a 0x1be43d28695151a) (w 0x7a40f381e10dda 0xa5c19c84690e12 0x237c21688e0854b 0x2aac18781e9044a))))) (q (q (q (q (w 0x1c2437686f90f4a 0x19e44718b81066e 0x212c46e88b7054a 0xa5c43a8b890c7e) (w 0x23941fd81e5111a 0x21444688a301fe 0x14fc09640858192 0x92c12a85ba8193)) (q (w 0x4b6112830e81ff 0xc4c18780cb0559 0xa9603f80ba83cb 0xab616482c50cc5) (w 0x189a08ec5d50239 0xda6324864d08c6 0x17321e0c3c10b99 0x16242fd43fb87b6))) (q (q (w 0x10e65438c3a885b 0x14dc3e687870b5d 0x1a2c3c1858488c7 0x12161d48a7488d3) (w 0x2082263c08f04c5 0x162c2fd44c985d2 0x1ddc2c988988a3b 0xd041a284928af3)) (q (w 0x128c20f87208b17 0x9ec19f45c78952 0xc9a2ecc2e504f7 0xd8452143278e0a) (w 0x165e2cb86568c4b 0x1fca336c39d0095 0x80e10187e5082e 0x1b662c982850bf5)))) (q (q (q (w 0x119651984651001 0x2a6a372c2731269 0xbec32a46ed801a 0x18ac3e346f98c72) (w 0x1c3e2ea8b488e0b 0x2702397cb5f0be1 0x81c018473b83d2 0x128c2758996840f)) (q (w 0x23c517476d8952 0xba43ef478584e2 0xcec138878f8fee 0x9cc5c247a5867a) (w 0x2ac3b181228fcf 0x105c0f680aa8ec7 0x2ac4c3895e83db 0x13ac27487209053))) (q (q (w 0x22e44db88be89d3 0xc8c34544eb868a 0x216e19d87211097 0x19f243ac67b11b5) (w 0xfd426884cd019a 0x156a1fac0930122 0x1aac58d488d9262 0x51c41346ab83d2)) (q (w 0x152432348b99192 0x161c32b48d98a9a 0x171e34585c691b7 0x1342152c2830549) (w 0x1f34604874d07ae 0x1fc0bd48df89ca 0x239e18b8b4e91cb 0x2392496c08102ed))))))) (q (q (q (q (q (q (w 0x3cc09a48e58656 0x3cc1948178925f 0x24c651a891881e7 0xe1249dc31d0fb1) (w 0x2c5249fc5d70656 0x14724b9c67504e6 0x1dc05b451d850a 0x1b9633c86e4934f)) (q (w 0x1f624e0c29716b5 0x2e8a4e1c1990342 0x18bc32a4a23882a 0x7a45184a2f85f6) (w 0xba4255864c9463 0xd842ae4a358cf6 0x29a604482669473 0x235a264c4c91071))) (q (q (w 0x298a53ac88b05d2 0x194a53ec77705d2 0x4aa54dc2fd0b1e 0x199a567c32b0652) (w 0x3c3934af589fa 0x209a57cc00d0012 0x10c43074b218332 0x66450c4b2b852e)) (q (w 0x38c4ba4b498cf6 0x5240a58686969f 0x104420a8b2696a3 0x2dc612586ec96bf) (w 0x7a45144b858426 0x22bc54088b29713 0x89448c4a819156 0x25ac4684ba39166)))) (q (q (q (w 0x89448a4bab9142 0x67c40a4bb5915e 0x2f061b0890e976f 0x2f0e40384bd11ad) (w 0x2f1e40184bd1165 0x14a45e18417126d 0x3da49bc51b0a4e 0x11ce0ba817b08e6)) (q (w 0x274a5e4c3c30df9 0x119c15b4bcd8f7e 0x2f4e2e78a4c856f 0x127a5ecc417128d) (w 0x2453d437986f2 0x29c431e4a7b801a 0x107421182b68c7b 0x2b9458589af0f76))) (q (q (w 0x201a15bc56f0d2a 0x18c0e94a71882e 0x1cbe2b7872e97b7 0x238a5f0c1c70b7d) (w 0x209a5f1c815095a 0x2f964158833090a 0x1325f3cac51165 0x96c043404d8432)) (q (w 0x2a460898a90810f 0xbe228cc5191635 0x19e407542f98a2e 0x143e287868481d7) (w 0x2c8a342c67912bd 0x19c411e495f8a26 0x288e3398a22847b 0x7ea39bc5490e6d))))) (q (q (q (q (w 0x152c2e541fb83b6 0x2c6e0e08b9c8b97 0xf02591c1b10a65 0x7040c943c18a96) (w 0x20a633d88288327 0x521fac51707e9 0x19cc4af4015837e 0x144e2898a2292bf)) (q (w 0x7b22b8c5170ae1 0x19e43f341ed8cee 0x288e33a8b148fcf 0x1bb258ac23d11e1) (w 0x51c419424f849e 0x16ba5cec12716b6 0x1cfc4514bed8c0e 0x162e2c588b68e7f))) (q (q (w 0x2e760938b9d11dd 0x2fc6418814711d9 0x228e45184ab114d 0x1b5e45986d7114d) (w 0x1362124c2491059 0x10ec1ab44d98896 0x23b458a88f48877 0x238c25588fc962b)) (q (w 0x228c4594bf5923a 0x2ffe0a3857097f7 0x19a2601c19f1005 0x2643e046698b82) (w 0xbc42a58a20980b 0x1074494892b05ea 0x25bc55a8685072e 0x266c37287090f36)))) (q (q (q (w 0x28862b782730d2a 0x12d415b8621135d 0xe5c4948a210a96 0x1cbc3cd8ab50846) (w 0x15bc13986951336 0x3bc0d88134872f 0x5e4194800e826b 0x10c0228c3911ca)) (q (w 0x10ac1b4462181de 0x26be220861a8857 0x136a510c1b102e9 0x11405b4c0789fa) (w 0x215e42b83049833 0x28ee22c83531475 0x307e0e081c30c1d 0x126a3b0c06d0ec1))) (q (q (w 0xbd413d4a3b9476 0x30863ed835684f7 0x2f4c528824d03f5 0x72c0e38a50984b) (w 0xd441f38abe984f 0x2eea615c9d7080e 0x2f4a5ddc6950e12 0x17e2616ca51049a)) (q (w 0xb0c3cf465f8cbe 0x6840cf87d68587 0x3084114897a8f3f 0x1ce60cc87389863) (w 0x233a61bc29106f5 0x1fa2620c8ed0a2e 0x18c44d74c478a2e 0x312e4ec8036935f)))))) (q (q (q (q (q (w 0x4da49dc93b0fc1 0x5644f84c4d88de 0x24ee49d833a93e3 0x309a38cc7190ab5) (w 0xe641c143c7878e 0x1f0605087c08707 0x145e439851710ed 0x29ca439cc470fc9)) (q (w 0x8c0f94877940a 0x16242b4839f13ea 0x4cc10a82fe93eb 0xe7c32b86510592) (w 0xdc29983710b1a 0x28161b7899c8267 0x25c2613c1311395 0x65c3eb4c4783d2))) (q (q (w 0x313e57e84648faf 0xa3c4b84c51806e 0x318662d803698ab 0x11161aa8445162d) (w 0x2c5e0ca819b0fb1 0x243a637c0a1031d 0x1022623c899188e 0x1f5c3fc4c71822e)) (q (w 0x31ce5eb80368faf 0x31d62a089a30395 0x31de0e281d11479 0x31ee1ba8185093d) (w 0x22d44238a011141 0x127c5098359011e 0x268450f81850a2e 0xdc0d788730322)))) (q (q (q (w 0x2b8463d85179882 0x26846288afd0a66 0xc4a439c0371896 0xc7411287851172) (w 0xdc0c188728f0b 0x60e01a80851896 0x1d62439c1850451 0x31840c1475982b6)) (q (w 0x220662388808307 0x1862500c87f1241 0x284e32a8b0715b2 0x19444d088731339) (w 0x14b4315803709e6 0x101a56cc183006e 0x4cc1cc85410b62 0xefc5098663133a))) (q (q (w 0x18ac01b81ad0ca2 0xdc2968ad90306 0x267461485168267 0x61c50f89a105ce) (w 0x22ba0c1c037035a 0x61e3f088a101d6 0x222c3ef80eb1131 0xdc279818281d7)) (q (w 0x60e01b852d0266 0x2e8463983a709e1 0xd404281330306 0xdc296803709e6) (w 0x2b6a01ac0370a66 0xde2358471173e 0x3e2099c297115d 0x60e09b813d058e))))) (q (q (q (q (w 0x29ca278c34717f1 0x1f5a28bca8d13a2 0x65441145b1962e 0x9c24f47d79006) (w 0x9d4253402b8056 0x1f92253c8e91016 0x1fa24d0c8cb0342 0x6843f849d18342)) (q (w 0x1fe43e58820943f 0x204a3e5c0351072 0xbb44374ad9833e 0x2b86596861090df) (w 0x1d1250fca1f11f5 0x66c3f54b178c5e 0x8aa3cfc79f101a 0x1b7c133422b8752))) (q (q (w 0x2afa36fc03503d2 0x3fc3ea4b2d87d6 0x25c3ad40ff87ca 0x2fe611885ba973f) (w 0x23c229ec53d136d 0x25e2620c8c9082e 0xc740ca82f7044a 0x22e4413880711a2)) (q (w 0xdd44ce497991ae 0x312e2998185093e 0xd44db86111065 0x3186638811498a3) (w 0xd43e6874d18a1 0x23bc3c287e898a3 0x1f3462886fb1056 0x312c2a08c61084e)))) (q (q (q (w 0x13842998191035e 0xd4283800112f2 0xdd44fa478595fa 0x201c17b8bd49897) (w 0x2f5601a88d7104e 0x8aa639c67511ad 0x24644988147063a 0x8ae01a86751072)) (q (w 0x8aa63dc67511e9 0x259a63ec50709c2 0x31f463d496786ee 0x143a3c2c78518e6) (w 0xc4c21387010ea6 0x25e418e82251866 0x232445c882711a2 0x1a52380c9e71196))) (q (q (w 0x9243e54979806a 0x279c2328339063a 0x20ac5a488e88493 0x924619842718a2) (w 0x1f542fa82690ada 0x279c4bc870907d6 0x2082124c03509c2 0x11945ce8ab9063a)) (q (w 0x126c619828b01f6 0x924286846b135e 0x1c0401a800113ce 0x30e2124c0350002) (w 0x2d3440947cb9896 0x26dc4c288fb1232 0x2c2a3eac03512c6 0x9d601a88e904ea))))))))) (q (q (q (q (q (q (q (q (w 0x1f2e3c287cb0491 0x17ec04482691755 0x6940898229031e 0x2f0c2478806969b) (w 0x133c0a08b4d091f 0x1f34337874d0dc6 0x138446588c91872 0x1f525a6c03513ce)) (q (w 0x2b6447d47d589c2 0x129c3ea89b715b3 0x1fc23eac9e709c2 0x10641bb818f173e) (w 0x133c2948c390282 0x26dc3a6898511f6 0xd427087cd12c6 0x9ac18c881c973b))) (q (q (w 0x12d4208833b0ab6 0x14a417481e91446 0x23a4476888f0a4e 0xd645ce884f11ea) (w 0x258c4c284e109d6 0x266c55a866f0e26 0x2e7a40ec03513ce 0x30e450f818f06ee)) (q (w 0x13844db84cf0282 0x9ac0c94b9f806a 0xb5c049809104de 0xba40f486df144a) (w 0x23bc476888f044a 0x20745cf88eb11ea 0x1f34337874d0dee 0x694089849f09d6)))) (q (q (q (w 0x31842138b4d0faa 0x412487cb0a82 0x31c43c289e709c2 0x1c040004249806a) (w 0x2ffc41644eb806a 0x1d344c2893711f6 0x279c01a87cd12c6 0x30cc2138c508e03)) (q (w 0x1c0627589e70e02 0x23a447884171585 0xd4275870111ea 0x20d4493882c8e03) (w 0x15c424b814706b2 0x31443a68735084e 0xd41d487cd12c6 0x109c6198ad88ae3))) (q (q (w 0x23a22b8cc510ae2 0x1c042b8882b0332 0x209a275c9e709d6 0x15c646588c90a1e) (w 0x9243c284e109d5 0xdd45c3848e89d7 0xd427088cb1872 0xdd45c38ad8891f)) (q (w 0x23ec48a8c390156 0x13844b189b7130a 0x10ec21389e7006a 0x123e247850b0a12) (w 0xdd45c38a0f04e9 0x138424788e91872 0x13ac124878513ce 0x235c1cb800084eb))))) (q (q (q (q (w 0x21221cbc03511a6 0x2e1c0c78377012e 0x26840cf88070226 0x133c0a083970322) (w 0x233c61c87cd0e9a 0xd44f384e11196 0x2e743a68b9e872f 0x44c24f80350f9a)) (q (w 0x279c1cb87d5034a 0x13ac1248c710f0a 0x9d42a08c61084e 0x5bc04b80b684eb) (w 0x30244c1885113a2 0x105c0d2839b06ee 0x23c42538c39170e 0x13ac13a88c911d2))) (q (q (w 0x279c2708c710492 0x4da124c0350f0a 0xd5a087c0ef021e 0x2f2c1f586e9146e) (w 0x2f5213ac43d0a7e 0x123e01a88b90e2e 0x129e299887312f5 0x119434289650675)) (q (w 0x2bf401a866f0e26 0x13fc1ab8001094e 0x13ae01a82490a06 0xad406182e9177d) (w 0x8e40b086110676 0x24d4358874d0e26 0x1f343378b5b0b7a 0x24044168147063a)))) (q (q (q (w 0x17fc27084eb11ee 0x129c4ce40c3806a 0x92406189e7161e 0x23f4499842a8187) (w 0xcfc18c82691752 0x240442988f70676 0x1a5438987bb1392 0x9242ff82750cde)) (q (w 0x30c01a850713ce 0xfac374850c8187 0x211cc43d0a7e 0x267425388f10dca) (w 0xd4283882b063a 0x30e12480c311d2 0x18440558c211069 0x258c3a68985091e))) (q (q (w 0x2d0c213846b0f9a 0xd428d89e709c2 0xed61a883b4856b 0x261461880ab11e1) (w 0xcec40587110226 0x223c18e82e9059a 0xad446488f51056 0x2d0c23589e709c2)) (q (w 0x146c1248239076a 0x1cc215ac0350186 0x173c3018ba911ce 0x2c2405f42cd806a) (w 0x260c09e816f1416 0x6940b7c113008a 0x261416689370406 0x279c2708c0912c6)))))) (q (q (q (q (q (w 0xb3601a850b0a36 0x30e2215c8290001 0xad40618249059a 0x2cb4235850c8187) (w 0xed215ac99d1686 0x173c21e82b50a66 0xb362998238856b 0x267401a8ae11059)) (q (w 0x123e2708b43084e 0xb342478b810769 0x123e06181910492 0x9a418b89c90671) (w 0x173c3018ba90e62 0x1cbc1fb89ec89d7 0x2244139873b03d2 0xd44cd8ab50002))) (q (q (w 0x1a5438484eb11fa 0x240461c827511f2 0x123c283850b1196 0xad21fbc0350492) (w 0x123e4f38b0f0a0e 0x123c1fb853311d1 0xfde12480c30322 0x12d409187330be1)) (q (w 0x144c20b85510ade 0x20bc41288351062 0x1d4c30885711072 0x1a544b1875d0f36) (w 0x20aa275c0350a36 0xf5427585138332 0x2d0c213846b0a1a 0x138415a82cd076a)))) (q (q (q (w 0x30c0c8848f0b3e 0xad61fb851b0492 0x844142813f0f3d 0x5c41958a79041e) (w 0x180c5d487310652 0x6442e78ae706ae 0x5c6284850b0a36 0x1e7c166c0770c01)) (q (w 0x2db46198a9d031a 0x64423c849b092e 0x13ae139833888f3 0x63c0898bb708ca) (w 0xe842dd823100ca 0x133418b816d0656 0x138423c84270e62 0x4285851b0322))) (q (q (w 0x63a0b6c035033e 0x44c0f4830d14d2 0x243c5db88991102 0x133c3f38141123a) (w 0x5b421385c1072e 0x146c270819f08f2 0x1a543cd870918e2 0x1bdc37189630ea6)) (q (w 0x9d40c8848f0cde 0x30c1fb82b502e2 0x5b601a82490002 0x5b4507816f13a1) (w 0xfdc15a81711872 0x30e06181910492 0x15042998c271425 0x19444ce858d0452))))) (q (q (q (q (w 0x44c17f416d8c56 0x157c1f0849f058a 0x272c4ba89d3135e 0x31c43158b070ca2) (w 0x15044ba861882df 0x272c3158c7102de 0x25d20b7c0c302da 0x15043cc8619089e)) (q (w 0x272c0b78c390b1a 0x5be061862b0ca2 0x267415acac90451 0xcb21cbc62b0ca2) (w 0xf841d382c513fa 0x272c3158397076a 0x296c347439788d6 0x30221d3c8fd0cf2))) (q (q (w 0xd41d382030cf6 0x5d403b8aa30f3e 0x72c19482c702a2 0x40c280a905fe) (w 0x113c16f8b870232 0x16441cc8229006a 0x1e641cb85071872 0x272c270816f175e)) (q (w 0x18ac328856d160e 0x10ec2a040c38186 0x1e8c0e6416f98c2 0xd5a1cbc53f06ea) (w 0xe9e2e787310c06 0xf861da82391659 0xcfa1fbc2690671 0x105c5db443b88ca)))) (q (q (q (w 0x123e2358b4288f3 0x15c63f781e90fbd 0x1a3e14182850255 0x10041d484171229) (w 0x2b1234ac0350806 0x2b8a358c8a71806 0x7a444c470185d2 0x19d44db4711921e)) (q (w 0x2294270816d1166 0x13fc0b78427115a 0x6dc3eb416d8a06 0x1c343ce833f030e) (w 0x22bc2b782730e02 0xe5c45581e9094e 0x22cc33a82e90002 0x19420b7c035110e))) (q (q (w 0x26740b7862b056a 0x30c450816d0a0e 0x26dc61a86b082db 0x228445684e11166) (w 0x150429e416f9322 0x10ac4574187915a 0x6644e5874505be 0x18ac45384e11046)) (q (w 0x18ac0c382a7006a 0x2294270899102de 0x5be061816d1142 0x12d425c871310b5) (w 0x1b5c3b3827904fa 0x22bc2b780ab03da 0x210c27083d507c2 0x19cc44f88a91142))))))) (q (q (q (q (q (q (w 0x229c41181991166 0xd406182391156 0x61c247850c830f 0x5bc0b683b50472) (w 0x30c459888705d2 0x2e1c5e389cc830f 0x317c0b8831704d2 0x13842e783a71752)) (q (w 0x30c61c85090a16 0x1c043ce4171806a 0x105c2b782730be2 0x40f48171115e) (w 0x22ac45986731142 0x221c01a80c304ea 0x5b4453816f030e 0x9445d441718186))) (q (q (w 0x173c1c282ad065a 0x18ac1da89cb15b6 0x300c3b188ae830f 0xbec2b685910b82) (w 0x29e44e58651055a 0x61c61c893f160a 0x2a431588a709c2 0x5b40b78171175e)) (q (w 0x1fca061c0c31142 0x232a0b6c90f10f2 0x66447e416f9642 0xd44df4171906a) (w 0x7b62e78abe830f 0x172211cca791799 0x9d60618b43091e 0x14aa153c0350915)))) (q (q (q (w 0xd429342b5806a 0xe9e01a84d0872f 0x13321f0c035099d 0xd4294442b806a) (w 0x123e01a85248917 0x124a248c0350921 0xd42464493806a 0x129e01a84d2891b)) (q (w 0xffa266c03512dd 0xd420043ff806a 0xff601a83fc8803 0x2c2a201c0350805) (w 0xd455c44cf806a 0x134e01a8b6a89a3 0x19ba292c0351285 0xd44cd4527806a))) (q (q (w 0x14ae01a87cc8a53 0x2d7229ec03512c5 0xd459a466f806a 0x1b5e01a8afe8d63) (w 0x238bc03516c5 0xd43c54001806a 0x1cce01a8bfc8e63 0x251a07ec03501f9)) (q (w 0xd42094763806a 0x184601a86108827 0x315a385c0350e15 0xd43814767806a) (w 0x1e1601a8a188e07 0xc0a3c5c0351811 0xd45ad4303806a 0x1e8e01a8a228f3b))))) (q (q (q (q (w 0x2b0a3e5c03515c9 0xd409347cd806a 0x1f5601a8934824f 0x118a309c0350c25) (w 0xd45124463806a 0x1cee01a873a8faf 0x237a355c0350d55 0xd42de481d806a)) (q (w 0x209601a8b488b7b 0x1b92414c03512e5 0xd44e046e5806a 0xade01a82b69057) (w 0x1f220dac0350369 0xd42c547c9806a 0x215e01a88568b17 0x3c242dc03517b1))) (q (q (w 0xd439740f1806a 0xd601a8bba8e5f 0x1cc296859118a5 0x13bc13a487393b2) (w 0x13be3a3849084eb 0x21e6315897f1879 0x2672440cacb0bf9 0x22e631586510b22)) (q (w 0x17c42f782470e6d 0x237e03b81769193 0x12de25b84bb0e41 0x100225dc2c905fd) (w 0x261c15a48e786b2 0x122c1f185ee926b 0x107620e875d0f36 0x24de20884e50915)))) (q (q (q (w 0x9822ccc2290b31 0x17740bf41f983f2 0x251e31b87449287 0x95641e82551649) (w 0x248a49ac9350609 0x80439b4963844a 0x7e60fc81f08e6f 0x73c17083190671)) (q (w 0x79c10e82230d0e 0x1b8c132826303c2 0x85c094496f8e26 0x2c419481350bf6) (w 0x30e4077817702f2 0x246c077847f16c2 0x149c4b7826904e6 0x3040a7818f0112))) (q (q (w 0x19ec43288c31212 0x1fd444188b11136 0x205c0cc88370342 0x1c8a441c191033e) (w 0x1d724b9c09b012e 0x2da4c1c48f12f2 0xf409b899b82ce 0x25cc0c781510e46)) (q (w 0x20dc0d087f51106 0x6440cf88170332 0x26be1e486a29107 0x30e2097c12f016d) (w 0x4bc0bb89bf9832 0x25cc391807702a2 0x1fd4441810d0222 0x6640d08817106e)))))) (q (q (q (q (q (w 0x260a391c191033e 0xe9a3fac6730956 0x2644d348838756 0x1c8c5c088fe92e7) (w 0x1dc0a881768e47 0x27060a98c069307 0xd24e6c2250e2d 0x14d44d840358cea)) (q (w 0x1d043a6842a9363 0x1d3621881868e83 0x19924f6c431094d 0x284e31c8655058a) (w 0x1b7250cc2ad0ca9 0x14dc4e7487790ee 0x288e1f283cc939f 0x21a288c5110925))) (q (q (w 0x18620580b900c2 0x44c09d80d701f1 0x126a043c1b91866 0x3c08b808301ae) (w 0xedc3514083829e 0x2e422c8bd08173 0x2b42041c0870106 0x2bdc04140878cf6)) (q (w 0x5ec0698bda8107 0xb9c37840b98a16 0x34433d880d1122 0x250c1298a510172) (w 0x21c12580010106 0x2bdc4ab83570096 0x19542c885930a86 0x27744e5865711b6)))) (q (q (q (w 0xf1c4eb404b84d2 0x2e840ab8abb06de 0x255c2798503133a 0x2672041c9e70a5a) (w 0x14b427988b91742 0x194457b80868173 0x34603985910bba 0x1b2c0418a0d0095)) (q (w 0xd5c2ed85f50c9e 0x12c05c820f01a2 0x16445d9404b8106 0x20c02585fb0bf2) (w 0x19c33c87268097 0x3744ab840d080e 0x23f2069c497093e 0x34a07cc67b0cf2))) (q (q (w 0x12c07c852d140a 0x4c41df86648097 0xdc29983790caa 0x2c3c07c8c6b0c6e) (w 0x250c043403786a6 0x173c156866301a7 0x18dc32a8b070172 0xbfa098c0370106)) (q (w 0x1954162846b1866 0xdc0418637160e 0xb1404385dd0cc2 0x18dc32a8b070172) (w 0x55e02580370106 0x20c31b846b0cc9 0x179c54641b9806e 0x23ec47f88910a6e))))) (q (q (q (q (w 0x15b44c8867b11f2 0x3ec32a82df0ca2 0x6e424d849706b2 0x4c42a086e902ae) (w 0x20c05c8637128e 0x22ca01bc04b006e 0x317c1a7404b8cea 0x2c3c2968533133a)) (q (w 0x19d448f408393ce 0x3ec09d88188173 0x124c16f80e7023e 0x1ad44de833702c2) (w 0x18443aa874f0e26 0x19d441c831d028e 0x14cc0c8850709c2 0x9a41cd835918f6))) (q (q (w 0x13cc4eb83990bf6 0x279c296899d0a06 0x247a073c085161e 0x39c21886750f8e) (w 0x150463d84ff010a 0x140c27989d706e2 0x12c4f3852d133a 0x20c2e7865b006e)) (q (w 0x20e58789e70a5a 0x39e12587610469 0x2dfa08fc67b11f1 0x1d842ed859107a2) (w 0x4c659285f90bf6 0x20a09dc6791235 0x10c447841578ca2 0x2fba0b0c67911c6)))) (q (q (q (w 0x15743ba8493003a 0x1eb41d7894d0e8e 0x14dc30487310f56 0x241c4788915121e) (w 0x19e447188611182 0x4ec0ab861f02c2 0x71c1c480c113c6 0xd645b98b7f015e)) (q (w 0x18fc3b089d707a2 0x14b428184e10436 0x20c073813101f2 0xb143764157806e) (w 0xf144eb41b98caa 0x3e4296850302ae 0x20c01b80e70262 0x8c40eb8b5881cf))) (q (q (w 0xe6432886570c72 0x1d84041899d069e 0x4c607c852d0a66 0x25dc3318b070371) (w 0xd5c41e85a082af 0x18dc0ab41b980e6 0x173c01b80830372 0x23ea073c0e70262)) (q (w 0x164c2e941318cf6 0x176c2c88bde82af 0x2ea42fc8b250bf6 0x250c16280868373) (w 0x17cc3278662846b 0x177414342538372 0x8d412985f505ff 0x20c0ab80370372)))))))) (q (q (q (q (q (q (w 0x267417f8072866f 0x6e40ab83370a5a 0x224217fc0370106 0x17cc32b43378cf6) (w 0x199c53780d2869f 0xf441f2852d01a7 0x150c2c98bdd14a2 0x1cc41e85f516fe)) (q (w 0x6e417f89cb069e 0xbfe0738083006e 0x195c4eb83991339 0x3e429685030106) (w 0x2dec2a1434f85fe 0xd3c2eb85b7133a 0xbfc07c852d01ce 0x2be2073c0831396))) (q (q (w 0xc7443b434f8cf2 0x165c4ce43bf828e 0x14b404180e7069e 0x20c01082ff01f2) (w 0x994044840c81cf 0x7a416d86f3134a 0xe644878001153e 0x226408186510b1a)) (q (w 0x20c31c82fb102a 0xdc47180e705be 0x19e427f850306ae 0xd3e17f80f90a5a) (w 0x1d2400086f7147d 0x4ec48781610926 0x278c081835906e2 0x85c44c8815073e)))) (q (q (q (w 0xd3c57c82fd042a 0xdc33c88e306ae 0x14b428184ff0106 0x39c16f82ff01f2) (w 0xbfc5b380f885fb 0xbf40eb81db01ce 0xb14296808681cf 0x19945838655152a)) (q (w 0x271217ec63709ea 0x55c32b42ff86ba 0xd5c2c880d1069f 0xbfc43c8acd076e) (w 0x3e217ec2fd18b6 0x23fa17ec2fd18b6 0xbf4073435d8cf6 0x246201bc0370106))) (q (q (w 0x55c11a40838cea 0x19d441c40e793ce 0x22ba0d4c1470352 0x19e441a42fd8cf2) (w 0xf1e33c88f0878b 0x238a27ac6791029 0x260401b45a18cf2 0x199407386548ba7)) (q (w 0x34c2ee808715ee 0x174c4f380f90db2 0x2bdc50c40e7806e 0x1b642fc8283010e) (w 0x174e4f3803701f2 0x1dac2f9809f00c1 0x21c4eb86510df2 0x17742ed85cf0cb6))))) (q (q (q (q (w 0x34417f8c390ba6 0xdc07c86d901ce 0x2e0c01b40d193ce 0x19ec465403781a2) (w 0x19ec47b40d1806e 0x18ac32d8bac81cf 0x274c5a786168ba7 0x89409845e793ce)) (q (w 0x3e418b8c2d0626 0x40c44e43139322 0x12a35ac6751032 0x6a453646cb8352) (w 0x140c52941a98096 0x1bc633a889c8db3 0x243a379c6751225 0x19e446947318cf2))) (q (q (w 0x40c44c4749806e 0x1dd629680f88ed7 0x63a43bc1e90001 0x5b444c4879814a) (w 0x454f877b0dc6 0x163429a87310aae 0x2c3c4f187050ada 0x2e0c27f84f3133a)) (q (w 0x1c1607c87750cf2 0x2264081851102d9 0x5845c18001153e 0x13d438284f30276) (w 0x168407c867915fa 0xefc44c41618eea 0x1634328861f05fa 0x2c3c382813b02c2)))) (q (q (q (w 0x141c1e284f3078e 0x19e43ba899d0b42 0x8c024416181f2 0x195c1cf8569042a) (w 0xd641b087310b1a 0x2c3c5c18afd02c2 0x168407c8775133a 0x100c10d8ba48047)) (q (w 0x454f808f04c6 0x280c3048537122a 0x1d443a786e31312 0xbf2024c7f30eaa) (w 0xf1c27080490c22 0x1cc409d8507078a 0x187c1ac8c290a86 0x2e3c1cc86510cb6))) (q (q (w 0x13fc27980370186 0x1dd45878023133a 0x12607c86791706 0x14cc024842717a1) (w 0x2202011c0f90046 0xb9c28b40498cb6 0x26444068337063a 0x30cc24d80fb1592)) (q (w 0x21ea07cc67b010a 0x47c173853703d2 0x19ec40683370262 0x10c421380f88277) (w 0x173c3018c3a81f3 0xc5418b82250262 0x2a3437786fb14e6 0xcdc41682e7052e)))))) (q (q (q (q (q (w 0x3ec5eb8991101a 0x3e40428c330936 0x8c0008431084e 0x1e6432840f98cf6) (w 0x14ca0b6c74502c3 0x12217ec9e70d96 0x18e44ee852d0c9e 0xe7e41e8b428093)) (q (w 0x4ee3018c290275 0xd642ff8001073e 0x5b402480fb092e 0xe7e24d8c33006e) (w 0x125c1ac85ff0275 0x5b4024849b01f6 0xe7c5d98001006e 0x2140b68c330c6e))) (q (q (w 0xdc21880f905fa 0x3e625f84270046 0x3fc2dd800b0799 0x173c52c897712ea) (w 0x186c2a082bd0f7e 0x18ac30b85930b0e 0x21cc1ae89cb13c6 0x1ad455b413b806e)) (q (w 0x25ec2b686f108ca 0xaf64f38533035a 0xaf41dfc22b0095 0xd842708b750002) (w 0x27844ce8a870de6 0x279c011852d0186 0x4ec05c8037097e 0x8c21384bf01f2)))) (q (q (q (w 0x14b427083be857b 0xaf44f38b750b9e 0x109c25f80f90276 0x13cc5c940f98046) (w 0xaf64f38c7b0a66 0x26742c880490ca1 0xaf2024c1ad0a5a 0x8c21380f910e6)) (q (w 0x199c4a1832c877f 0x136c0a9847514de 0x1cc4e243c5806e 0xefc4c983c7878a) (w 0x8c21380f9057a 0xf144e2859118a6 0x3e415e83bf1326 0x279a07cc023084e))) (q (q (w 0x16446298023078e 0x279c01183c5138a 0x187c29b8a82857b 0x115c62c8651023e) (w 0xd7409885c106a6 0xe844f389e30a8a 0x173c2ed83cf0016 0x31a41ab43bf806e)) (q (w 0xefe4f385db077e 0x18dc3328c790cb1 0x1a8c4f38357138a 0xf1e32889e6878b) (w 0x47c19b87a90001 0x187c2e98c591322 0xefc1e28353078e 0xdc4f1835d0a8a))))) (q (q (q (q (w 0x176c2ee85c113ce 0x18521dfc5cf0262 0x21d44c88361052e 0x10fc1ae8537066e) (w 0x161c1ab8c3f023e 0x4c41df856d0b22 0x3e401185db0b9e 0x30da19bc2bd13ce)) (q (w 0x15642d780cb00b2 0x25345358313061e 0xd043d787ab0d26 0x42bf8609044a) (w 0xc5c29b82371322 0xd7430f8131010e 0x2d5c22e8a6f0cce 0x271461f8543023e))) (q (q (w 0x16442c985871826 0x17d407389e70ada 0x8c07c82bd066e 0x39e2fa80228197) (w 0x18dc15ec5c908a5 0x32c01b86350cc2 0x8c07385870b22 0x8d41c2431393ce)) (q (w 0xc4c23582bd1396 0x39c2c885930b0e 0x32c4f38023006e 0x279c2f389ca81cf) (w 0x129c1b28b50846b 0x1ed42ab892b1252 0x1e343148ab50ea6 0x14dc2d48a830f12)))) (q (q (q (w 0xaac4c8823506ba 0x47c2a0845b0c6e 0x164c2c38357010e 0x18fc011856d0b22) (w 0x8d609883a913ce 0xea429b8ad31505 0xaae4f389e306ba 0x15841ab837508a5)) (q (w 0x1514155811f128e 0x173c098823513c6 0x39c2e085dd0bb6 0x264c4f380f90046) (w 0x151454c40e78196 0x17fc11ac83d0b9e 0x32c4f380e70276 0x2e5406942bd8046))) (q (q (w 0xdc2da8bf307ca 0x2c342bf40d393ce 0x187c043836104a2 0x199c3308a6f10ea) (w 0x4c429b80f9073e 0x47c2ff854301a6 0x279c073813b057a 0x279c5ca80230196)) (q (w 0x2a944e740878046 0xe7c35888750c3e 0xea429b808709c2 0x264c07c80d30262) (w 0x17fc15e8543023e 0x32c4f380e70276 0x878046 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,24846642993039092099235815724867576661325478240270),(16,16711614645),(17,16107184207),(20,8523413693231168536719),(21,14429577351),(24,127558852821160),(25,12618090910408166268950),(26,990858444381028384),(27,1695873),(28,13651113095330943262770),(29,134156257697949),(32,8966104026352293486731),(36,136905372737697),(37,16644055098),(38,128103306305670),(48,71636492556932600411832456),(49,13892804747),(52,1950160347168391206),(57,136905372827849),(58,136905574211810),(65,136355146375274),(66,1753174),(67,129757405519951),(78,127007485730951),(83,8634058074443668545626),(84,16712098018),(85,12987016787981905813536),(86,133605831221461),(87,1049465171377447046),(90,53199119357155448965939336),(92,136355683246194),(97,1094496220117393614),(100,73450914551752541345202310),(101,123160000208975),(104,15033442382),(114,15100780689),(115,123159463338063),(116,129207784546474),(117,13577884615420161097782),(118,1035951066040360999),(120,38690090848694061414940704),(121,8117382631936224346265),(124,8657723471),(126,827016490278240978391219650574),(127,1085496717645291693),(128,13577312604388730871855),(135,7932820613957418115208),(138,133605831098514),(141,117657945956491),(142,9039999101135031689382),(143,126458870636646),(144,13892149319),(145,13577312604388730871887),(147,4722848401019082522671),(148,1089970077414260850),(149,98967590600762),(150,11585037196439035723823),(151,48362678168397189192204428),(152,128657893892202),(153,1080927140004159539),(154,55616380669045303061651592),(157,9187564036078414340210),(171,136905372410025),(176,9187577553474702426318),(177,212523165492200682788326650029407069528578917757329434),(178,1094503917571063974),(182,9187577559522016379086),(183,1008919576698273825),(184,1080987066341130273),(190,1666466566462398514),(191,132506990387373),(192,1121528813870399654),(193,64078972100324597892792456),(195,576511335945879578),(196,1094503917638443174),(197,1040455773166624902),(201,2028404386284037923462673126735878),(206,995415378779332754),(212,41210631810148898178417082422769713199),(218,4722911480553876947000),(219,15100747921),(220,9187564036078683414704),(221,80273610948643),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,127008761258150),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(238,194621209362531),(242,52174511276858908223245567086349860904),(246,1117025214511497416),(247,10847144907794660253719),(248,411078048925814595148352666896638757109794),(249,11275657350),(252,411078048925822023393198867443441444667426),(253,1117025764669620397),(257,1080977169931051089),(258,11806425144171730042905),(259,1044962122311016615),(272,16175169585),(275,2170465435547780508135207559380998),(276,128107534688406),(277,614088987401961238089639256123),(278,16175161449),(279,10994736881380184383498),(280,11544125578),(281,15704883371),(282,136905439977703),(284,1121529909959033000),(286,13577348635934797389872),(289,86322065752118),(292,614091710363161846947245572155),(295,130304208887976),(297,616566985941915799036594979001),(298,136905372786861),(314,8486515705333017067720),(317,11806492734449621663761),(320,2271877479334687806636249575604240),(324,8855211862487154671756),(334,1044962121573015718),(335,2312442300355490579888528234397714),(336,13893181575),(337,12081062034),(338,8892109854235006476430),(339,1540279456911474758),(340,136905506914492),(341,4706073664176630049952420338483279),(342,15839207605),(346,12987084341976047943712),(347,21270102386405180730532719012201644064),(349,132506923630768),(350,127008626450511),(353,14765433011),(358,60149963191080102610976907),(359,120410818969754),(369,123617129618052973334986786),(373,11437526291494759424041),(375,11806492700365566509081),(380,12322906976431257542726),(382,136348099633179),(383,136905372704987),(385,100953939941839588544659470),(386,11806492698715896414225),(400,960671695881713977011655163933),(403,247606446115881701997610811420),(420,8634062630277010899082),(421,720662262109593742),(422,916177787583101432530488442964),(423,136905372795049),(431,136904701190297),(436,931043344366741608341088698420),(437,12027736546106405347334),(438,500915750973232424705161973518060919259202),(444,127008023109782),(445,2089335797133173826439968242941962),(449,1049465170840576134),(450,136905507045564),(459,12987084341976316444704),(467,1558296054712582170),(469,2028466291749516073564784185065478),(470,222108463186019),(472,12175256455500821782538),(473,11693295535792812055505823179131254668426733699104),(474,1008927827197239452),(480,33853944681719847509622818),(496,1558296054712647706),(506,64640729236572871077548868048787881999),(507,1441249196128043064),(508,13208954253485764526118),(509,1639371844329496620),(510,1504246261309063238),(511,1504246261309063182),(512,1504246261309030414),(513,1504245711217672206),(516,133605092409491),(519,1035891143395270710),(521,108505815185859775874834502),(526,124524082295749764014538784),(528,1099010266178748588),(533,1558296054712647754),(534,132506654941360),(540,1085497268072054941),(541,11807033183453174956064),(542,73450951463264434129682638),(546,8966171583096624423118),(558,1085496717980950733),(561,4722884455657577725994),(562,16644243513),(564,487304290122605574901487157182466651111458),(569,465519862336850895076083253388),(571,109411956121223638827786285),(572,8855121755855695503393),(573,1085494518957547689),(575,7416311777694326096017),(576,132506923532469),(578,109411771653779054783848495),(580,1896078671618916402),(581,12987084341976316379168),(582,1540279456911474710),(583,12987084341976316444752),(584,1540279456911376406),(585,1540278906820018198),(588,127008022642823),(595,1558295504352788506),(600,134156593750204),(603,123314123386405014953541657),(605,134702590918808),(611,11142189231282564972561),(612,136349911293980),(614,124523824041332732282142752),(615,576514084792107040),(616,576491542320398358),(617,4722911466257004249113),(619,120410415939723),(620,1094495670428688586),(628,123314123386407213708361757),(629,11806492730052850417711),(630,247616118703174372530829410332),(631,1932092624492609558),(632,32040297801453765893636102),(640,15101132957),(642,1639371844329545772),(647,12765583798204147130397),(649,981870487184031777),(650,12618090910408166268998),(652,12322888959833724805134),(654,132506654679185),(658,576527280542253112),(659,3539072),(660,3440768),(661,3408000),(663,133606502006965),(668,194620672491619),(669,194621209395299),(670,3506304),(672,15705358563),(673,16242229475),(674,16242262243),(680,508960090381549647),(691,1121529913717514440),(693,13355924648408021327914),(696,1035907082286850064),(700,9187527986388124172342),(704,13282160193960348811304),(705,13282196222757367775272),(706,891425031574052344718489354278),(709,188030850195478),(715,136902688047273),(716,8855486620552029077654),(717,1008926723457204320),(721,132506923630797),(728,85772108693537),(734,576493741612023834),(739,136129065463174158265326177157794008154129),(741,32947139713123221101887532),(742,1639371844329504812),(748,11806492698165737947153),(751,134155184021661),(753,1950089428668301334),(757,118211392708743),(768,7342524800849396482188),(777,4722803382066648186909),(784,48362825755862776908226697),(786,108202661326189092844003375),(787,1675403390463148084),(794,136905507045596),(797,134703866249397),(798,9150688575523980214422),(815,132505983754416),(820,134155184078957),(822,1049431081818857606),(823,3473536),(830,14351864145614343323654),(831,113809588076679),(832,14499438098204019736582),(833,14315123789751604543522),(834,1441214006924009504),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,1896072624640409638),(839,1085466478122246202),(840,2842939),(841,3547451),(842,827016490425324027076103684110),(843,13355929156955920621615),(844,3186959),(846,3318031),(848,9150666051479267770541),(849,14698496157),(850,3186967),(851,127008023109774),(852,549957784193497929607120731413282958934050),(853,255041945181199821217651351566),(857,3514653),(858,1116976279129350167),(861,3318049),(862,14499591230488700059682),(863,14647165183078376472610),(864,14794739135668052885538),(865,128452353101016640017219596),(866,8892398125847945208020),(867,1116975727226069046),(868,10884029392041627942946),(870,3187043),(871,2150183023526277184971203076702218),(872,74962367014719950362837190),(874,3187015),(875,8296332496021207130562548075782162),(876,1117025764669923533),(877,129207314800782),(878,111829918476942290041921591),(879,4722830383870988599310),(880,1094495119666118810),(881,3547439),(882,62126433886240),(883,116009685147786),(884,133605831139541),(885,14647165200672710262850),(886,98967590625448),(888,16644055094),(889,136354877939814),(891,3547447),(892,16711590041),(893,3416379),(894,129207784521866),(895,1099008064873668765),(896,1042418960044743255793500348454),(897,53330005327897),(899,80273610948709),(901,4722884455657577693222),(903,129206509478058),(904,1080990361922691111),(905,3547457),(906,3285347),(907,576493191252230170),(908,13208837113166275862566),(909,3318099),(910,14942313105852063088706),(911,1035908187906162790),(912,15052993570294320398402),(913,16241279009),(915,1080944184179867760),(917,1094503917571096746),(918,12212194965348715659298),(919,4722911480553876881456),(921,846849518089030855946956030024),(922,3514703),(923,297137347494716231541116469282),(924,5756041752418271895585),(925,4722830383871055749134),(926,1116972981198831736),(927,1117010365533331514),(928,1544785255830536266),(929,14315123789751940145186),(930,136905574195431),(931,3514711),(932,16107184206),(933,1121523315976560841),(934,4722884447410435317786),(937,3514715),(939,1855553418979311648),(940,129207382007947),(941,1053922586415644778),(943,136903493386397),(944,13892935819),(945,576514084523606048),(946,122408203798455938494070850),(947,576524531696156754),(948,14905419600110645796898),(949,1080925489058750487),(950,136129065544308750253478729796626371854365),(952,129206509478030),(953,1117015867252736089),(955,98967590600758),(959,11879637135),(962,576493191117930525),(963,3416427),(965,576514084792041504),(967,136349105987600),(972,1049465171444646094),(974,576493741612089370),(975,123155504037921),(976,120960977551507),(977,66524144861216),(978,96723215802819613026541600),(979,1117021357562339383),(984,71032730812578762820239498),(988,13892722759),(990,986399382491603098),(991,98968060395688),(992,15772278923),(993,121509928083598),(994,11806492700365767835677),(995,9003105606939157643476),(996,576527279736946744),(997,544988887132012576),(998,544988887400448032),(999,316949223900487379383126261798),(1000,1040453024656056519),(1001,8634058125027981770890),(1002,70372771102752),(1003,576487143736950822),(1005,1117025214175748296),(1006,1040448076048335047),(1011,13577312604388260962351),(1018,544988887400505424),(1022,684627416971264024),(1038,4722803382066446860314),(1039,8523382166934332694682),(1042,53330273763357),(1044,544997681010171936),(1045,4722884429816101527578),(1053,120410617741466),(1054,136905372827879),(1056,80273610948662),(1058,80273610948666),(1060,927821796849270862),(1061,123616354679154344234074141),(1062,14315123807345938333762),(1064,981864992377716826),(1066,1008886590141939808),(1067,576491541783379985),(1069,4722875442959758254112),(1071,1085497268139040913),(1073,8634058125027780444298),(1075,133605831188693),(1077,133605831123122),(1078,118210788909194),(1079,4685796227187843842207020359032854),(1082,123159664664662),(1083,6912663591),(1084,62265583361893805205831814),(1086,16711065657),(1087,1040449725651321031),(1089,470967413034733159802024464445375066095622),(1090,8670987641972084301962),(1094,31435871654537908059422734),(1105,1008923972396064826),(1116,1121529914053107933),(1124,4103511361042210280158765329497078970909524002),(1132,1693423836756484184),(1133,136905372786872),(1135,66496823744058005491163275),(1138,8117346603139205382289),(1139,1504311682318065678),(1168,133605361377478),(1169,1639370194860736556),(1170,7627077366491404415415201427030088),(1171,12322934001327489499206),(1174,66498483964537087903039633),(1175,55617266144289887205113992),(1176,136355146301483),(1177,9150621011627119288416),(1178,316941969755170280864213106705),(1179,106390194929469433955590176),(1180,3449209),(1181,96719821601910050200485904),(1182,1094503917638443206),(1183,1121529913650028701),(1184,1121514518809747640),(1185,16174784685),(1186,129207381893308),(1187,136905372786901),(1188,8265109701964690702432),(1189,98416425255046),(1190,3481959),(1191,1080977166776803382),(1192,918845935957803149),(1193,1058466873409683663),(1194,1094498968963571890),(1195,14430101639),(1196,828750302635163671),(1197,11142297321521979711530),(1198,269902968788123804504984715298),(1199,12987052816778052313120),(1200,8855419025868775497821),(1201,110016271317445334008168491),(1202,1080949679992578107),(1203,118210990121095),(1204,84122774093878),(1205,11142315338119512449038),(1206,911162559004888571988586995760),(1207,589390329183402363656569190938310137233422),(1208,1396182408629731366),(1209,7637672708777528352904),(1210,12416606354),(1211,16375980203),(1212,3383424),(1213,16175161576),(1214,136905506832562),(1215,136905574195401),(1216,15101296785),(1217,8117288054694178070667),(1218,3514721),(1219,2892097),(1220,3481935),(1221,1441205211099496473),(1222,3449143),(1223,11142099159290017587238),(1225,123159933100122),(1226,86322065752122),(1227,2028448957264014187371642338213922),(1228,127008023109834),(1229,48362825760364177378099336),(1230,15101305032),(1231,120410416455834),(1232,1008919575892967457),(1233,15503843463),(1234,3481903),(1235,5903665248452677296264),(1236,120410952876179),(1237,136904701657257),(1238,94902890714777104454901799),(1239,129207314391179),(1240,68610488280743178509344810),(1241,1094498968963571858),(1242,3367548648892260790728930442054176270729756678),(1243,4722848418613416312911),(1244,981902926401323098),(1245,15101288608),(1246,3449175),(1247,66799055198961112827674764),(1248,14698561693),(1249,85771571437601),(1250,14832853192),(1251,1117015867252219958),(1252,136354475016249),(1253,16712097976),(1254,4722848400468722704410),(1256,981863890114265121),(1257,136905506963634),(1258,1094504467595583658),(1260,1843400),(1261,136905372803297),(1263,113650834045416353091026969),(1264,136353804197974),(1265,16712098024),(1266,16174915760),(1267,16644833409),(1268,126454307012669),(1269,133051376877629),(1270,12765664862997775466522),(1271,8929309628392866955465),(1272,120960977641619),(1273,118211795402899),(1274,132506654941382),(1275,3481969),(1276,127008761233542),(1277,14161445043),(1278,129206173802669),(1279,1914089222441812010),(1280,8966158071747718054092),(1281,3449203),(1283,3039553),(1284,118211392684167),(1285,16644513965),(1286,101716705247376),(1287,981868288160776225),(1288,1035947767102824487),(1289,16711909557),(1290,133605428469948),(1291,130306021105806),(1293,1878064824006098994),(1294,120406858768467),(1295,1053965467771551777),(1296,56825306493165181198278796),(1297,995415378242396298),(1299,78620316352528),(1300,13208386729564038815782),(1301,3416435),(1302,11142315338119445266446),(1303,136905506594969),(1304,108202698242195238399959087),(1305,136349642858551),(1306,13872496536165609562167),(1308,13208332681419566997542),(1309,599232500292500697545736077446),(1310,9150666051479267508390),(1312,129207784661199),(1313,13208332681418425950255),(1314,11806492700365230940177),(1315,129207784136843),(1316,6789122481387425939603),(1317,118207768813703),(1318,129758144512172),(1319,11806492734450561318944),(1320,132506923581610),(1321,1117025764669882573),(1322,1094504467595583665),(1323,14764908605),(1324,134156593750236),(1325,8265069165717538734161),(1326,13651108582383788974135),(1327,120410617757896),(1328,9150639029324163661929),(1329,1116991675178483832),(1330,14765490293),(1331,1121528813870399656),(1333,3481963),(1335,15839494325),(1336,7600743167640612773912),(1337,11585073225236054728730),(1338,136353266909241),(1339,13651113095330339184727),(1340,124806650757288),(1341,98967590600871),(1342,1116991675178483769),(1343,14764843069),(1344,931005871798895127404382470200),(1345,35063092006408789468790858),(1346,133605361377415),(1347,132506990731465),(1348,1044962122311188519),(1349,18777373921608059924081185396179214370),(1350,11437499272096421175318),(1351,16175136817),(1352,118207634554904),(1353,810742502202212376),(1354,16376365229),(1355,1053941280395296874),(1356,136905372786914),(1357,1121530463137374361),(1358,5608490317826732245016),(1359,16107307057),(1360,927840490828922958),(1361,131951059410991),(1363,1040449725651320982),(1364,127007486189710),(1365,11437499272096421175334),(1366,136905507012792),(1367,1094495670428213395),(1368,2434166482744992868098160277864488),(1369,1094495120404332698),(1370,3449191),(1371,31435871654542306642878486),(1374,128646484713515),(1375,1117025214578606280),(1376,1040455773166624934),(1379,113643749955257344492765209),(1380,1843351),(1382,8929215044004330766538),(1383,103915124400186),(1384,1008905284121591904),(1386,16711614569),(1387,16710967353),(1388,1053965468308422689),(1390,1914089222441615402),(1391,13893157015),(1395,8707921672962785788108),(1396,1035926881885814886),(1397,1630433370859986986),(1398,1117019159478525991),(1399,968389380619190406),(1400,11806492730052850343968),(1401,11437247068317056942099),(1402,129757070459037),(1404,1080962878159519856),(1405,133605361377430),(1406,1843353),(1408,91282533492991351870316558),(1409,129207314800838),(1410,136905573867689),(1411,16712106153),(1416,2028466290842674116885172300431366),(1417,1099011915513651410),(1418,911198831170329092483483123760),(1419,1121529914053157045),(1420,16175169641),(1421,247607957310063223079140941863),(1422,1067448230181216398),(1423,7564079388915934544008),(1425,123705595469969),(1426,136905372786864),(1427,2028466291749516060052333485178886),(1428,16174678121),(1429,111829881506892948957519927),(1431,1058466873409659027),(1432,64987548258139110620332170),(1433,1040449725517127830),(1435,900821639964467334),(1436,1121530463137849543),(1437,129207314800775),(1438,129207784661197),(1439,129207784562893),(1440,13893157009),(1441,1035946125889749192),(1442,1094504467595583690),(1443,720662262310920328),(1445,8966135553199758000274),(1448,122407096840672632358789126),(1449,112443752355270242096021554),(1450,1085496718316142761),(1455,16617317566374386972368890591663177734),(1456,16174678189),(1458,963137300016976988774896648198),(1460,15101296793),(1462,14430126215),(1463,13356465085861937504303),(1464,98967926169768),(1465,13893189767),(1466,1843357),(1467,1612416773058781222),(1468,100949475365906288218857546),(1469,136904701452472),(1470,1121523315037012152),(1472,1843233),(1473,1843345),(1474,128105185681579),(1475,14430027929),(1476,108203104088588605979025455),(1477,136904768807138),(1478,8560329705974331457736),(1479,1089990971021230278),(1480,133606502310101),(1482,136905372827817),(1483,121510733349021),(1484,15101173963),(1485,123709286867144),(1488,1089990971021189321),(1489,1117021358501781547),(1490,1062978719843696715),(1491,12685041810),(1492,16175161520),(1494,599233709292125307270466224332),(1495,136905507037415),(1496,503637843795665278203456558679590902759458),(1497,132507057684680),(1498,1080992560945946667),(1499,1080947480969617441),(1500,4125801216374089959042716313193170709441216546),(1502,98967590600750),(1504,8855473044873370263623),(1506,136904768422005),(1507,1116976276981882938),(1508,1058470171944542346),(1509,15503908999),(1511,1950129011422593056),(1513,132506923581612),(1520,8670987639219748421766),(1521,8855401009271242760281),(1522,7342811698354348181614135569932316),(1523,9150593950445526794272),(1524,2028466291749552967052931537059858),(1525,136905372819625),(1526,109412029908191688335450154),(1528,8486484144393913065499),(1529,8892389113699881304268),(1530,9150666047630171045977),(1531,2271889873848535090615370251567138),(1532,1062978718233100426),(1533,1117015867252219962),(1536,14430027911),(1537,83569393745953),(1538,129206508986507),(1539,120410617389210),(1541,8929215044004330725581),(1542,129207784562827),(1543,1099010266179010764),(1544,9187559541275551695048),(1545,1121526064285843656),(1546,136905372819687),(1547,14429634643),(1548,7416311777693990502540),(1549,1117025764334338260),(1550,136904701452405),(1551,203417369329699),(1552,1117025214175805640),(1553,1062978719844114637),(1554,1117025764670005474),(1556,1089998118048161993),(1557,74962293200719308108980422),(1559,1058462474557808840),(1561,14430126233),(1564,14832697501),(1568,8855419053355559501905),(1569,14429659207),(1570,129207381868717),(1571,93700606493183583889801263),(1572,1666456664415027250),(1574,7859263322892843270280),(1575,16644841529),(1577,136905104359645),(1578,11437526324480443850790),(1580,1085494518957662409),(1581,1843419),(1582,15503909071),(1583,132506990485703),(1584,133605831139538),(1585,14430126227),(1586,129757137445021),(1587,129207381631133),(1590,1121528264047296712),(1591,932333094131908747),(1592,16309215379),(1593,136353267327054),(1594,1053967121267179658),(1595,74962256293718157952106630),(1597,136354072633434),(1599,136905641001160),(1601,132506990256273),(1605,127007486197961),(1611,120960977617043),(1612,127008761372879),(1614,120410215088275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398169 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155c1b0816d10e9 0x15b430f8789156a 0x14dc1558a830b52 0x17042e781310752) (w 0x4ec15e811f010e 0x279c065899301ce 0x21e07c8023006e 0x8c4ed8c530a59)) (q (w 0x276c01185f5010e 0xa1a065c023010e 0x17d42fc89430b2a 0x14dc2d485c10cc6) (w 0x29ac0438b830046 0x3e41d4842b0ea2 0xb6c1ac8a8881a7 0x1bc423286b50926))) (q (q (w 0x1bcc2c48c2913c2 0x1d3c37b89bd01a6 0x15141d4842b0eaa 0x13844ce89ef0106) (w 0x14cc0d680f9006e 0x31ec2ff80870046 0x6a400040d38196 0xea404380cb0a66)) (q (w 0x199404185c1062e 0x8c0698a590cc2 0x129a069c0cb18f6 0x18243d6875305fa) (w 0x2fcc04183a90a6e 0x3e401b854f0a86 0x8c04385ff0db2 0x34c30f80cb18f6)))) (q (q (q (w 0x196c543899c81cf 0x39c379811f8a5a 0x34c01180870196 0x1f1a069c08718b6) (w 0x13cc27f8c7b1362 0x3e4296811f09c2 0x12c0008225010e 0x32c01180d30172)) (q (w 0x173c52a8ba881cf 0x2bec124852c823f 0x12c08f808301ce 0x8c04380371592) (w 0x20e06580d30172 0x1384279822b18f5 0x21c0658b750a5a 0x124a025c0cb0096))) (q (q (w 0x155c3bc87470d6a 0x30c29a89e106c2 0x13cc281856d17e6 0x1bcc025852d12f6) (w 0xdc06980b90106 0x32c29981ad01f2 0x3192011c0870046 0x2fac2a2404b8bba)) (q (w 0x20e2c989e31356 0x344299804918e5 0x8e01b80230e92 0x18e404182551541) (w 0x1d2c1ab40378e8a 0x95441e8a790bb6 0x251c0418639006e 0x1a5c34740378e8a))))) (q (q (q (q (w 0x2ef4506852b0f0e 0x25e43ab40498046 0x2ba429b8048810f 0x55c31c8a970252) (w 0x195c32885c10bba 0x278c2fd897b0bea 0x155c09085a88093 0x14a42958ab50f0e)) (q (w 0x2ba44e981290a6e 0x173c53c87bf152e 0x15b401185c10bba 0x15e205cc0490b26) (w 0x14a455a855903d2 0x14dc2b68023177a 0x29e43df89d30252 0x1bb45748a510eb6))) (q (q (w 0x29e4007800d0012 0x32e02485930bc2 0x2c04455873b110d 0x18dc3e1835681a3) (w 0x34404486630cce 0x1644011866f134a 0x2944024800104d2 0x92c4a183850a86)) (q (w 0x2e605c85f90196 0x1c243cf83051275 0x634000806112f2 0x267423581b90936) (w 0x8c33282ff1872 0x18e432a82c505be 0x16442ed83570be6 0x12405c86f9009a)))) (q (q (q (w 0x32e4e2866480c3 0x94c4ab80610559 0x18e432a82c50196 0x12602485910172) (w 0x122030c4310925 0x1f144164049806e 0x215a05cc023114e 0x93433340d38336)) (q (w 0x39e2ee8a5101fe 0x3ec243849d118d 0xb7c2ab84d106b2 0x2ad432886550ada) (w 0x183c30f84270a52 0x280c46782970c16 0x12401b888b0a52 0x2a3c04340f98046))) (q (q (w 0x16440b7865905be 0x12401189c509e6 0x235407c88a081ff 0x2a446a85370092) (w 0x124467859f0a82 0x13f407f40f9806e 0x16d40368a591446 0x3e44688a510b9e)) (q (w 0x1cc1ab406d8092 0x2e5455040ff87ca 0x18dc07f8667049a 0x29442da806d0c72) (w 0x12407c88d10b9e 0x29e437f816e80db 0x164418b88b90676 0xe1431a82df055a)))))) (q (q (q (q (q (w 0x2fac4e589e30c56 0x23442e7806d0a86 0x1244bc870901f2 0x19ba01bc023006e) (w 0x9fc2f7404993ee 0x21c4fb896c80db 0x1d1c24940f98cde 0x47e50d852a81ff)) (q (w 0xe9a090cbcf0a4d 0xf0c26f41318742 0x5b656e866e8277 0x195a0d4c0ef02ed) (w 0x19ba0dcc6510976 0x27c36d422b94d6 0x10341db87dc8493 0x105c15a42538816))) (q (q (w 0x76c31c8420850f 0xaf60ff8bf68557 0x16120d9c1b30a65 0xcbc16b42fd85a2) (w 0x15943bf840c85ff 0x5b61d4816c8627 0xcde25184a90e41 0xd7638487bb13bd)) (q (w 0xc741cfc0230fa9 0xd84277853c876f 0xf1659382a6877f 0xf1e29d81eb0ab9) (w 0x1d02229c537121d 0x16ba23ac5150862 0xba4459422b8456 0x12ee14b8716893b)))) (q (q (q (w 0x1f5a277c27304c1 0x20a448d44f58046 0x13fe44d80010e46 0x1b043d98b2906d1) (w 0x1c4c49c833b0632 0x14a4134826b04de 0x219448487a30a4e 0x8c45880010e46)) (q (w 0x13fe27f889b05d2 0x24c0c982ff024d 0x1bdc135826f0122 0x89429387d70dbe) (w 0x22c448488c3122e 0x92c5d442ff83d2 0xbfc288ca5117a6 0x8c44d85431222))) (q (q (w 0x13fc48f80370002 0x8d627f891f046a 0xbfe333824d0b6d 0x251428bc75f16f9) (w 0x21c18b89eb05be 0x247c13980230dca 0x1c8c11a891b09fe 0x2dec61c45618002)) (q (w 0x1b9404389eb05be 0x13fc48f80230ac2 0x1c8c11a891b04e6 0x96c33345618002) (w 0x30e40a0817b0252 0x73418a81a50b1e 0xb4415588170ac6 0xc5c34982e703be))))) (q (q (q (q (w 0x149c04387d7106e 0x245c11287850dca 0x8c44d85610a8a 0x246c13984ff123e) (w 0x44588723046a 0x245c11287d684b7 0x165c09445619162 0x1d7c633863906ae)) (q (w 0x27ac16f8665128a 0x247c3728087062e 0x7a42b0872309fe 0x9cc44d825b1222) (w 0x401182351236 0x16fc09888f28253 0x1d4c10d830b09fa 0x1b9429e87d713d6))) (q (q (w 0x7a42b0812909c2 0x9cc12d85431222 0x22c401182351236 0x4a639180011136) (w 0x17c2098c1b108fd 0x9a45aa423584e6 0x11fe17382da84b7 0x26f42678a1d0919)) (q (w 0xd8403044ff8a52 0x15861f4895080c3 0x14f201cc0391065 0x67c53845658046) (w 0x195423684588aff 0x80c52d88fc8b0b 0x1e603c80ba8b2b 0x4aa2cbc3930e6d)))) (q (q (q (w 0x13e460545a1846e 0xd4c31b80ca8b93 0x174e25583968197 0x179e1a9843f1075) (w 0x2ed22f9c58d1389 0x18ac30b460384e6 0x185627c8a528c23 0x260a30bc67915e1)) (q (w 0x19dc1434629834e 0x107633b841c850f 0xaf213dc67504f5 0x19c439742bd8a92) (w 0x3c633d80f08c9f 0x258a32cc1b1137d 0x19d43804679847e 0xcf6011833c8ceb))) (q (q (w 0x216a0dac6710369 0xfac1c246718cee 0x9ac15e46778cca 0xdae2aa836a8d63) (w 0x22922aac1471059 0x300c45346b58752 0x17e45c285f48d97 0x14922e8c0e90ba2)) (q (w 0x9643df46d985da 0x1bb64e982a90c6a 0x247224ec49d110d 0x2fca377c89905d2) (w 0x19c448e45d18ba2 0xaa412c86348de3 0x1bce0d8810e84b3 0xa9a37fc6330bbd))))))) (q (q (q (q (q (q (w 0x93c2df470186c2 0xd6423a424f8b6a 0x11d6205840d0742 0x318a382cbc111a5) (w 0x11e42474717889a 0x65c3f54479872e 0x102391c9c3105a 0x105c45740418792)) (q (w 0x18be31780748e5f 0x1cc601e81ab026d 0x25f2317c62f049d 0x58a06fc0e101be) (w 0x176c33341638722 0x29ca3a0cc3906ae 0x293c48c46918d22 0x8c4db4749912e))) (q (q (w 0x1d46011852a8e9f 0xffa3a6c0230e99 0xb1c09b47558752 0x16344ce4757827a) (w 0x1dd63158b068ebf 0x1b723bdc2250b79 0x28ac37d8a7314ae 0x1e16173880a8dbb)) (q (w 0x1b23c4c7750471 0x9cc2f7406d8836 0x235c37889008f1b 0x1fdc0db89008de3) (w 0x6540cb81991032 0x51c18e85bc8f53 0x24040d087f68f57 0x20e40d387f68f5b)))) (q (q (q (w 0x1d0c4c786828f5f 0x1b7a3dfc2e105ca 0x2bca3e1c2230122 0xf7c2d447d5820a) (w 0x175c17f43d787ae 0x1dd4162823885ff 0x126a11cc2a91396 0x21b40e647758882)) (q (w 0x21aa3eec53f06ea 0x262a40bc44115de 0x285241bc8191466 0x664406483d8a12) (w 0x65441647f98ff2 0x22b429b88aa90b7 0x103e207889690cb 0x256a435c4ab0ec5))) (q (q (w 0x96411c486d844a 0x173c6118bf28473 0x1f2424182da90e7 0x156429d876f05c6) (w 0x149c37b866f129a 0x1e7458d85bc85c7 0x19b610c866c8907 0x21d604d8111031d)) (q (w 0x1dc07b82cb02f5 0x1242f840f78016 0x91c39683b08093 0x21a165c54b07b6) (w 0x29dc46e43b184d2 0x15342a388eb1212 0x21ee25582a68e5b 0x19da440ca9f010d))))) (q (q (q (q (w 0x1d1c24646778c56 0x9e013867e9137 0x1ba33fc9fd17f1 0x18c1dd807b0ec2) (w 0x9cc04340638132 0x9cc07c87ca80f7 0x158c10b8a3c8133 0xe7410c859c81f3)) (q (w 0x1a144c38286873b 0x54404b818e8777 0x1d8604f86a68b3b 0x22c64fc84950229) (w 0x60653d8a790301 0xd3a461cc5d0185 0x69c2ce434f8b26 0x231e28788328b27))) (q (q (w 0x1c8246acb39092d 0x133c3b184e3082a 0x14f44c28937096e 0x9bc1798086896f) (w 0xbdc25e893485e7 0x191455848dd833e 0x2572322c201072a 0x13041fe48f387be)) (q (w 0xd6270803491ff 0x265a309c1990c25 0x9041c884b50572 0x24e419d87c90c92) (w 0x24264bc87090a52 0x1bac149842f0c1d 0xf043c887930cfa 0x9140ff85e50b9a)))) (q (q (q (w 0x1f5c1c780550036 0x149c3718a2904ce 0x14ac515866f129a 0xa4e29b822b07b6) (w 0x10be11c875f13c5 0x1212295c46d181d 0x17045b745cd8b82 0x5960b281288dd7)) (q (w 0x12a429183ab07f9 0xd841df849307fb 0x1e4629e87470e6a 0x161c40a857f0469) (w 0x15a42b68a351032 0x1e6c3dd8811046b 0x8d22b4c9790f22 0x11f41f042358cf6))) (q (q (w 0xccc3eb43e18a3e 0xd8c200457f8b7a 0x147c2158b110126 0x244625485230946) (w 0x213248bc7bf1555 0xf8248dc4e309ca 0x1c044888493018a 0x24c3c843e186c2)) (q (w 0xf84291847d0a32 0x14f439a87470ea6 0x146647f848e87c3 0x100c1d483c70755) (w 0x148442686cd07ea 0x253428c84150822 0x15943378753130a 0x1cd41b084290862)))))) (q (q (q (q (q (w 0x20143fd87ff0aca 0xf1e406867b101e 0xb743df80cf0cf9 0x3ec0f487c305b6) (w 0x1fec24d86cb1002 0x1b8c213880f100a 0x203433d85270dee 0x11e2067c3c71012)) (q (w 0x130413488131752 0xd9420182650752 0x1b8c067809303d6 0x15942938735130a) (w 0x33e3ff880d0cf6 0x125c548818d0599 0x1ffc1f088090936 0x19ec40787fb019e))) (q (q (w 0x6443cf880d0ff2 0x3dc31440cf884e 0x25c0c8860081ef 0x125c3fc879f00ee) (w 0x132c3ce42cd884e 0x1cd44b784030666 0xd9614b85650a4e 0xea4409853f0df9)) (q (w 0x159439a84030742 0x2241b28129078f 0x1ff4060814f031e 0x2a44250835906fe) (w 0x1b2c3ff8801059a 0x19ec40788050ff6 0x109c0c8880d0ff2 0x164a166c0cf1022)))) (q (q (q (w 0x2d7c28c411b8236 0xf1c049809107fa 0x10c4094880f0ff6 0x14f439a89790eba) (w 0x1f5a1b2c7ff0cf6 0xb6c19a87bf16ca 0xd8c243823503be 0x1b2c3ff836506b2)) (q (w 0xfc440788050ff6 0x1b8c06788110866 0x1eec3cd85270dee 0x19ec404880112f2) (w 0x20343fc82cd0236 0xccc2de40cf8f3e 0x244111814b12de 0x1394208848e859b))) (q (q (w 0x10ac1f9848e86cb 0x7c1ad867d1236 0x1d4c488848d054e 0xb343ae87350e8e) (w 0x19ec29389790a7a 0x26dc2908754859b 0x9cc40a8ba91026 0x1fec293896f04d2)) (q (w 0xf1e33d880f100a 0xf1a1f0c6770251 0x63c044853d0e6a 0x1ff406082cd153a) (w 0x64440788050ff6 0x15a440443c78cf6 0x3ec548802f005a 0xf1c009809b031e))))) (q (q (q (q (w 0x200433d880f0ff6 0xbe0c887ff07e2 0x250414b8a3309a1 0x1424163812908b2) (w 0x11cc0ba80c31872 0x1dc08d80fb02f6 0x19ec017800b0b26 0xfc425f81911002)) (q (w 0x173c3f38814805f 0x204c33387ff0b82 0x1d4c27084a70752 0x25e429e81870f36) (w 0xbe01781410cf6 0x4a430f8297023d 0x170423286350cc2 0x1c4c13987e70672))) (q (q (w 0x19ec4bc879b0a4e 0x173c242881282eb 0x205414285f90b82 0x19bc535880102ea) (w 0x28cc1fb41758cf6 0x5cc0238b05017e 0x20040ba8c390cba 0xcac1948a93062e)) (q (w 0x1ffc33d85270e26 0x33c365802f0322 0xbe3cf880d0ff2 0x19ec1668149030d) (w 0x2fe0408600808f 0xdbc5a040cf881a 0xd2c3fe417386ae 0x17ac30080771522)))) (q (q (q (w 0x1f4a0bac09f1682 0x1ee42ae42c78a7e 0x4a4163881103d2 0x27c25f85351656) (w 0x280c337894d100e 0x4a2163c7ff0a52 0x206423a80a98152 0x1e3411e85210a46)) (q (w 0x86c40985b70b82 0x19ec13984ef10da 0xf1e40081e9013e 0x102c1188a5107a1) (w 0xa9606784bf054a 0x1e3407d85230921 0x29340a785c1031e 0x18041e887fd00fe))) (q (q (w 0x2d04205809d06b2 0x27c06787ff0cf6 0x20541e388110322 0x202408d82c7054a) (w 0x1b2c3ff80cf02ea 0x149c371809f1002 0x14f43a389790f36 0x1e7c3fc802f100e)) (q (w 0x12fc406867b0322 0x301c2958252805f 0x9cc436881109fa 0x1fe36d88130bc2) (w 0x1ff41ab8b9713e1 0x17d45a080270732 0x16b42e0807f102a 0x149c33786e314d6)))))))) (q (q (q (q (q (q (q (w 0x33c36582250742 0x1b6c0c788130816 0x54c3ff867b013e 0x200408d802f1016) (w 0x6443cf880d0ff2 0xd8411a8810804f 0x109c373849306b2 0x1d1c60380fb100e)) (q (w 0x25e429e879b0f76 0x20040a987ff0cf6 0xa5c4d68aaa80ff 0x4a427e8aae82eb) (w 0x25bc199833502ea 0x22404d87fd0182 0x1fc37b8693031e 0x203c40287fb0a4e))) (q (q (w 0x20040a987ff0cf6 0xbc40586cb0322 0x20343fc88090236 0x1ff2013c0270f3e) (w 0x126c0c7844d0136 0x179c07b407f9522 0x54c013807f09fa 0x1e7c3fc802f1016)) (q (w 0x255409440278322 0x46e3b5881480ff 0x21211ac6730569 0x13cc26d42538862) (w 0xad630e8128854b 0xc3a163c4310855 0x181c15a43c78326 0x158a1e8c4270a6a)))) (q (q (q (w 0x280c5d84207840e 0xfde21e812887eb 0x4a21fec4e10db9 0x30c31a442b92fa) (w 0x10262048128887b 0x113612a8b170301 0x2c9a239c103004d 0x4223ac4150296)) (q (w 0x8c27544798342 0x128603e817a891f 0x2452024c0230091 0x2fa41ff44a794c2) (w 0x148e4ea812889d7 0x4a2225c44b0251 0x1864094452b8c66 0x15a630d81288a7b))) (q (q (w 0x151229fc53f0251 0x8c19f45458bfe 0xce60118338867f 0xe5a22cc5ff08b1) (w 0x18ac09443978046 0x17ae31881288bcf 0x1932303c0230c95 0x8c32346198046)) (q (w 0x187601186488c37 0x4a2220c4410251 0x17fc22b44498892 0x1146228812888af) (w 0x17ba227c44f0251 0x8c2f645ef8046 0x122e011848a8bdb 0xcea315c62d0251))))) (q (q (q (q (w 0x8c2f8433b8046 0x18b655981288be3 0x133a2a1c5ff0a85 0x8c26844cf8046) (w 0x18c631a812889a3 0x4a2269c02309a5 0x17fc60d46339722 0x191e37481288c6b)) (q (w 0x25e2324c93d0251 0x8c292464b8046 0x193601189248a4b 0x14a2293c0230a4d) (w 0x8c33745298046 0x19ce43381288cdf 0x30a233bcb450251 0x2484094467b8bfe))) (q (q (w 0x1b762ff8bac8db7 0x4a2373c5ff1599 0x1b4409446e98f8e 0x1d562ff8ba08da3) (w 0xeca177c02305dd 0x26cc09443b38046 0x1d603a81288ed7 0x4a23b1c0230ec5)) (q (w 0x8c52246e18dc2 0x104e01184128f23 0x1d9a385c0230e15 0x2b409447678046) (w 0x1f1e4e98128815b 0x1e2a3e9ca850251 0x17fc0fd478b8046 0xe161c2812883f7)))) (q (q (q (w 0x4a23ebc023158d 0x45409447f9955a 0x159e2b38128822b 0x4a23cec0230f39) (w 0x8c09347fb95f6 0xaa61548128824f 0x4a23fec9cb0251 0x2d2c09447ff94aa)) (q (w 0x20265d78128900f 0x4a21b4c02306d1 0x8c231472b8e56 0x47608e812888c7) (w 0xc12405c02311b1 0x8c39d43058046 0x2036011881c8e77 0x17622dec0230b79))) (q (q (w 0x8c54045d98046 0x1f3e01187ce901f 0xada409c0231055 0x17fc31e42b78046) (w 0x206658981288c7b 0x215a3e4c0230f91 0x17fc612481d8046 0x18562ff86149057)) (q (w 0x4a242bc5ff1475 0x8c36f40c38186 0x10ee011843a8dbf 0x4a2433cc610251) (w 0x13640944445888a 0x236649f812889b3 0x4a247fca010251 0x8c43746758cea)))))) (q (q (q (q (q (w 0x61e011818690df 0x24da488cc710251 0x8c464491f8046 0x21e01180869193) (w 0x342490c02312dd 0x184409440d18046 0x24964f181288c23 0x34a45cc8b90251)) (q (w 0x8c25d40d38046 0x1f1601187c48977 0x4a23d2c0230f49 0x8c1df41898312) (w 0x8ae011822a877f 0x174a0b6c02302d9 0x8c27f45d38046 0x16162ff858489ff))) (q (q (w 0x47a2e4c5ff0b91 0x964094411f8046 0x37e06f812884b3 0x2e3a3c4c7890251) (w 0x1bfc09449298bfe 0x1bb637681288dff 0x4823d5c0230f55 0x8c03641218046)) (q (w 0x24ae01189cc80db 0x4a236cc0230db1 0x8c3a440418082 0x18be31781288e93) (w 0x4a23e1c0230f85 0x8c1d848c39186 0x20f641e81288763 0x4a2179c02305e5)))) (q (q (q (w 0x8c3bd47dd8fba 0x120e01184828ef7 0x1ea46ec02311b9 0x8c440407b8046) (w 0x26601180989103 0x12da2ffc5ff0e59 0x22c409444b78046 0x8e611c81288e5b)) (q (w 0x4a240bc8170251 0x8c3c647758eea 0xb8e01182e28f1b 0x2422309c0230c25) (w 0x8c43548b18046 0x326064812890d7 0x4a2149c0230525 0x8c2bf442f885e))) (q (q (w 0x146601185188aff 0x4a2011c02306c9 0x10f409443658a5e 0x11362268128887b) (w 0x256a094ca2f0251 0x1e040e78583047e 0x17c41f183950e3a 0x21a44fb89a50f1a)) (q (w 0x8fe139890b118a 0x15aa1f1c965115d 0xb9c090452f8a6e 0x19942ed863a8b07) (w 0x14dc4ff463b8cce 0x12ac47a49098cde 0x5b4445493591d2 0x1c2c4554937912e))))) (q (q (q (q (w 0xae408f493b915a 0x149c3498291025a 0x17bc2cb85ec927b 0x22ac5c488868b2f) (w 0x108c545493f915a 0x251e0cf802e9283 0x13424a8c7b316a5 0x255e1738955852e)) (q (w 0x24aa4b1c8151132 0x187c2924965852e 0x192c3ae496d8ad2 0xef427c86e692df) (w 0x6dc3ef46e786aa 0x25f60d6846492f3 0xcc4c1c9bd0a51 0x141c0ca88208067))) (q (q (w 0x262e400819f1122 0x6640cb89791121 0x22424c7c98b12f3 0x263c41085070342) (w 0x4c407788409323 0x25c4d349938b3a 0x30e4022899312d2 0x4440b581309327)) (q (w 0x5ae61c899310ea 0x63c05b807712d1 0x26440b587de9327 0x6444c5898f1042) (w 0x59c4b4873082d7 0x2dc4c980770486 0x2104077813682cf 0x59c04b809b12d2)))) (q (q (q (w 0x2394079877682cf 0x59c01e80430486 0x20824b4c16b0322 0x22424b4c96912f2) (w 0x20040b5819f1302 0x14c4448496992d2 0x1f7c0b581910342 0x192c384416b92d2)) (q (w 0xc3a4b4c3390a63 0x48434982e91262 0x176442549318a4e 0x20e43fb8337067a) (w 0x12ac462890b10d2 0x1c8c32584cf0e12 0x94432f484b8a36 0x22ca128c259070a))) (q (q (w 0x1c8c3d18839076e 0x13cc27e82690506 0x199a12cc5dd0bf2 0x177412c89799286) (w 0x1ca128c5dd04a2 0x23c39d42598bba 0x27124c5c2690002 0x17744bc498f84b2)) (q (w 0x250c0fd4979931e 0x9461288979131f 0x20e24bcc1270001 0xcac0fd47a98f52) (w 0x264e58c861c9323 0x1cea4cbc5291272 0x187c4cb49a78112 0x265e3d685dd0cc6))))))) (q (q (q (q (q (q (w 0x265c4d6c28316c1 0x17740bf81910a66 0x8a462f8ade82ff 0x30c4618abf0bea) (w 0x265e2ee81fb0cce 0x7ec40385bb0a81 0x30e40328067150e 0x1f4151817b031e)) (q (w 0x1962ee81db02a2 0x19403ec9ad0e45 0x644128899703a6 0x26b4524872280cb) (w 0x6440bf8a3305be 0x268420c87f482f7 0x12c2708c390542 0x2143c787230f5a))) (q (q (w 0x5fc4e48251132e 0xf405a815c8feb 0x1fd414188750136 0x9440bd8065000a) (w 0x1960bf81911466 0x5ee141809700f1 0x74c0bd81a10f1d 0x28cc0328111021a)) (q (w 0x14cc0c8817f1392 0x229a032c9430322 0x217a0bdc8230332 0x30e4025417f8b22) (w 0x17f20bfc5dd02fe 0x30cc04245fd8b22 0x187c08f84270862 0x9c3f082970cc6)))) (q (q (q (w 0x17741c281a1033e 0x1f44a1817f13a2 0x94a3fac06504a2 0x262c47c811f0cf6) (w 0xdc331861f0bfa 0x229c14b804b1872 0x5fc3fa87eb11d2 0x17744a1838500fa)) (q (w 0x1965c0825100ca 0x1f602582591871 0x5fe459886d1225 0x2d82129c07d1321) (w 0x96603282e90762 0x1764170886d064d 0x1e943fb830504e2 0x149c38986e31906))) (q (q (w 0x242c43489191226 0x19411b800104b2 0x9662ee807d02be 0x177441e8a870e81) (w 0x96612982590656 0x15642fec94d0cdd 0x2bb42fa856d0feb 0x148c29a87a31226)) (q (w 0x9a45b8800114a2 0x75c0ed82591752 0x1774129807d00ca 0x228418e812080fb) (w 0xbf45a94253904e 0x1b0434587b30f06 0x17e212cc2e105ca 0x22a442182590762))))) (q (q (q (q (w 0x1942ee82370bc2 0xbf62948a03156a 0xda1d8c26f08d1 0x39c5f9803787e2) (w 0x18fc43282fc88d3 0xbf6128854308d2 0x7ec24e83170241 0x148c17e88aa8a47)) (q (w 0xc7440942fd80ca 0x962291cbf11062 0x86c4758a51014e 0xc3c1748147037e) (w 0x178418e87c514e6 0xa5c2a18065046e 0x2ad429386930e26 0xbf429185291406))) (q (q (w 0x20ca053c25100fa 0x11a401c47838a6e 0x177433181fb0c3e 0xba43c182588073) (w 0xc5c126812114a2 0x29c40d882f0072 0x14a455a8a030a46 0x17842a182fd052e)) (q (w 0x94403e8065046e 0x29e2aa88e88073 0xe601c8255131d 0x2d841348065073d) (w 0x320c40e87f6849b 0x19429489391326 0xe1433180010c3e 0xe42ee824d062e)))) (q (q (q (w 0x11a657e8a3285fb 0xc5c01c838505fa 0x21217ec5dd049a 0x1f6c28645239096) (w 0xbf41da866308e2 0xe1403e866704a2 0xe42ee824d062e 0xed44618522876b)) (q (w 0xf5427082371392 0x14342fc828304d2 0x94417e866308e2 0xc5c1c2807d0cce) (w 0x21c01c85dd049a 0x177403285f904d2 0xb640f782d68073 0x1f625581b480cb))) (q (q (w 0x2a343c281250065 0x6d637b8526824b 0x5ac0428473024a 0x141c27e80270d96) (w 0x7be3008496824b 0x9362ce80fb09a1 0x126a128c1171291 0xbf6128828388b2)) (q (w 0x24840bac33302e9 0x22429386f70d26 0x3040a7818f0002 0xa5c126825105fa) (w 0x23dc429819105ce 0x1b2c0b5819f1176 0x13f409280270f3e 0x216a092c5070a12)))))) (q (q (q (q (q (w 0x16c2126c027033e 0x496092824d1706 0x20c217ec72315fa 0x1fea1dac8f90332) (w 0x1fe3b5807f01b6 0x1ac3e981591081 0x11c622584d909b6 0x2102239c1170395)) (q (w 0x1fec3e980d902b6 0x18b41e4847281b3 0x1fec3e9807f01b2 0x1fc3e8854081b3) (w 0x36606c84710db6 0x173c2b385e712fd 0x161c2a282068793 0x10c43994471964a))) (q (q (w 0x125e501852888e7 0x136600881a110a9 0x143a284c31b1761 0x20d444c83e30d22) (w 0x20c0dc450f915e 0x148e174833a8107 0x155629189870ba5 0x1e2a2b3c4e10cd5)) (q (w 0x9fc2f7459d9282 0x1ec45745dd884a 0x3fe07f85648c03 0xcf20d8c1b111bd) (w 0x14fc4fc462d953e 0x14a414b84888cd7 0x1d6c38f88450a6e 0x1b6e17380868d23)))) (q (q (q (w 0xd6424a84930109 0x3fa249c42701f6 0x2141ac842701f6 0x30340e3476b892a) (w 0x124a3c1c72b0a7e 0x1dac20644938e8e 0x1164061476b831a 0x1f4e37185268fa3)) (q (w 0x49c33e831f0641 0x259414b81450286 0x12420a1c1e103ce 0xe9c1d583f3020e) (w 0x1d1c2908415030e 0x10020a2c5650ea6 0x894115418789d6 0x227c1a383430002))) (q (q (w 0xcfc1348ba8863f 0xd1c52e432185d2 0xe452643a7868a 0x173c18f88bf0a7e) (w 0xe9a1d5c31f117e 0x227c1d583a7892e 0x13ae2fe855c8757 0xd1c1a0887103d2)) (q (w 0xd5a1d5c3ab117a 0xd04521455d8c56 0x8ec3674347868e 0x22ec0d789ba8d9f) (w 0x26043f147db8fc6 0x100c493808f1176 0xd04061866f1312 0x1f6a3f1c3f10686))))) (q (q (q (q (w 0x1cd42018927011e 0x14fc45e83470ef2 0xd0c1a087e300fe 0x22fc1d588c110e2) (w 0x1de644f83a7063e 0x22ea1d3c3a7113d 0x40c493880515fa 0xd0433780ff1312)) (q (w 0xeac46083450686 0x29021a1c779116e 0x14fc64c43ab8a7e 0x22f42fe83468ef3) (w 0x22d443887798ef2 0xc7c45f83a70686 0x40c57e88048fb7 0x260c3ed88b70b16))) (q (q (w 0xd1c40488bc8b17 0xe9c4388529156a 0x21ea1a3c31f117e 0x22da1a0c3450682) (w 0xd1c46283410ef2 0xc7c1d38983117e 0x22ec1a188b510e2 0xf9c1ab431f8b16)) (q (w 0xc7e18f88888683 0xd0e29f80070229 0x17e21a2c53f0159 0x1f7436886c50ffe) (w 0x19241a1834508aa 0x2e6a1a1c005000e 0x1d42c6862f0c56 0x1924106853f0686)))) (q (q (q (w 0x45203ac66b02ca 0xdd41e6800b08aa 0x3a4395835706e2 0x14fc05680750a7e) (w 0x83629f8114815b 0x19cc32d80c30dd1 0x11243c143438a5a 0xdc41ab85eb1032)) (q (w 0x16cc29f834306fa 0x2b603a85d5015a 0xd0e05683f70a59 0x19dc1a18371185d) (w 0x1d603a80ad0c66 0x6e2056c9ab03e5 0x21f426841f38b1a 0x17040b64343823e))) (q (q (w 0x181c31182bc868b 0x104424543478c32 0x2db44b38b3086fb 0xf9e25e84ce874f) (w 0xfde18f83330b39 0x9e413e832709ce 0x9cc13783c08893 0xabc3454245848a)) (q (w 0x134409082f304d6 0x67c1738703096e 0x6543e243c1863e 0x16760cd83048b17) (w 0x133c3b184e71881 0xd4407386a08b67 0x19dc1dc843d149a 0x191c3fd8aa70baa))))))))) (q (q (q (q (q (q (q (q (w 0x1bbc09040e78a7e 0xee632587090c2e 0x10f64698a7500f5 0x105c07581b701d9) (w 0x1e8c44a864f0ade 0x26944fb826515da 0x119421e82730cde 0x6dc44840eb80f6)) (q (w 0x227444a864f082e 0x119230cc46504e6 0x118411f462b836e 0x272437884170156) (w 0x186441482e50c56 0xacc075808f0f1e 0x15944c2866f00f6 0x19f2055c43d0772))) (q (q (w 0x3ae18f80930122 0x3ac1338307115d 0x1e8c06382af0e86 0x247437782db05ae) (w 0x241c43088990e22 0x14a44c6843d0156 0x2ae1dc866f134a 0x1a2a11fc1a70695)) (q (w 0xd2e18f84b705e6 0x14f2240c8730901 0x216225bc28b0c3e 0x18660de81c31472) (w 0x174211ac4ab0469 0x8a414e44818902 0x30c031850c853b 0xb41bf81648a1b)))) (q (q (q (w 0xf8c090402d8932 0xcec0fe81e482cb 0x7963898693067a 0x13fa0fec1170ff5) (w 0x238c0ac811b17c6 0x81c05e44ff83fa 0x14fc02281ab0112 0x80c1c084030b1a)) (q (w 0x1c46983870692 0x114426f83a10016 0x18b2101c35902b2 0x81e0d581a507c6) (w 0x137c1018405031e 0x1e2c27f810d03fa 0x11440ac84db09c2 0x192c384866f1312))) (q (q (w 0x8ac29a86108407 0x4ec48a8001176a 0x3ac33580fc870f 0xd24208884d0002) (w 0x128c101838711a6 0x1e2c26789890722 0x30400580070cde 0x137c1d0890710c2)) (q (w 0x7f447184db09c2 0xc7c228815911fa 0x80e2288159054a 0xa9622881590549) (w 0xe1c5cb81310149 0x252c0c78bb702e2 0x1c2f3856901aa 0x137c1d084db0016))))) (q (q (q (q (w 0x23f40c8815908a2 0xf8a06ac203054a 0x247444c8555180e 0x11440ac84db09c2) (w 0x3540fe88fd11c6 0x136c60384f302e2 0x2c0a06ac45102b2 0x20d2098c9c506e2)) (q (w 0x2694516814309fa 0x22409889150cde 0x241c43084d50816 0xc7c00080d5115e) (w 0x151400389f88287 0x137c20280d50276 0x2aa441d41fd82b2 0x16b20fec15903fa))) (q (q (w 0x137430f83a10cd2 0x7f42138143023e 0x49c337831714d6 0xa5c0ac8915176a) (w 0x50e00080d5115e 0x4c60a18131165d 0x1c445e48bb509e9 0x226455181310a86)) (q (w 0x50e06a80010016 0x24540fec7d312d5 0x114c30742038002 0x28ac44c82970262) (w 0x22bc21389150ea2 0x4c60a1824901aa 0x49c1f18159180e 0x3540008899052e)))) (q (q (q (w 0x564098813b122a 0xcd40ba4131915e 0x63c04480011242 0x5e209dc31f0322) (w 0xc5c07781a509fa 0x50e0ac812102ca 0x974343810705b9 0x1da4197830f0446)) (q (w 0x63c04480011242 0x26343a886fb0a4e 0x5d618f82e10a52 0x9dc3b1876d0915) (w 0x218447e8595104a 0x6b418f87f3120e 0x5d40d281ab106a 0xb84172890710c2))) (q (q (w 0x9de4d488e28493 0xa5c09d81430492 0x4c448388610182 0x22bc325875d0a4e) (w 0x14a44c687510df6 0x22640ac810d01aa 0x50e55186da8263 0x258c07d811b04ed)) (q (w 0x35606a88af0262 0x143a098c9551131 0x20d447e8159828e 0x20d2124c1a5035a) (w 0x14cc47e8a4902b2 0x43409882df0492 0x35447888e30862 0x1abc0b14131915e)))))) (q (q (q (q (q (w 0xe5c3258121104a 0x21844b081990916 0x20d40a383e3120e 0x56618f88f1115e) (w 0x3540ac8afd11f9 0x14fc44289f882b3 0x2a7c101873b121e 0x22640058007013e)) (q (w 0x9260008089115e 0x77c05686ef05b5 0x2b644c853f0192 0xb6c1d184a30c89) (w 0x1c4407e8a31077e 0x1cd44698907121e 0x2634337894d0aca 0x32618f88990a52))) (q (q (w 0x15ac1ac853513f1 0x2b448a8bb50d2a 0x1cd4535898d0192 0x234c2b2866f0a52) (w 0x429988fd0492 0x5640d2818f0112 0x43406a88f1000e 0x81a056c13111c6)) (q (w 0x25bc05640c98322 0x6ac04f818e815b 0xc1416f8a4881fb 0x20d429988fd0342) (w 0x22bc32587090f22 0x3f454f87f30002 0xc942e34131821a 0x17641cb848b05c2)))) (q (q (q (w 0x1c243ae83050c5a 0x1fcc000890710c2 0x23f44b0864b063e 0x6440d281ad106a) (w 0x43406a80fd0262 0x5d2098c8e31132 0x11d40a2417585a6 0x10a423e81870046)) (q (w 0x159439a8107059a 0xcdc2674023863e 0xc640bc868b09c2 0x8c19d891f062e) (w 0x3bc59188fd02ea 0x2484135826f02b2 0x22bc04480a50a4e 0x1c243ae80c9031e))) (q (q (w 0x409888d30c96 0x2184060800b000e 0x43406a88f1120e 0xc7c056889911c6) (w 0x16cc0b186128047 0xf8c0b28961028e 0x23c44838861106a 0x1bca056c31f115e)) (q (w 0x35405681318c42 0x2b409d8910815b 0x2634490853311fa 0x1d4429485270df6) (w 0x63c4578089014a 0x192c38486af0192 0x2184060800b000e 0x8c44c810d120e))))) (q (q (q (q (w 0x22ba056c31f0002 0x22c046867d122e 0x14a439d89a5131a 0xde448787110cde) (w 0x241c43080c11222 0xc7c44c8001021a 0x2b407e87f3153e 0x23f2011c10d0046)) (q (w 0x354270896116d2 0x238a045c023029e 0x43401180e10936 0x37c218850e811b) (w 0x23c41f18555123a 0x22640a7814101aa 0x8c0a78171011a 0x8e57e88fd0116))) (q (q (w 0x1672045c11701cd 0x109c624408d85ce 0x326599818b015b 0x32438882e71555) (w 0x8c40a80070002 0x28ac29386f7052e 0x20d2064c8990ea2 0x2342c587f3047e)) (q (w 0x1c2400082e70492 0x205406488990c96 0x1c4416d40c98046 0x162a06fc00105ce) (w 0x205441a814585ce 0x226432587090046 0x92411f87f282b3 0x46c40a8963011a)))) (q (q (q (w 0x226432587090046 0x56400080c911c6 0x33c2ae891c8193 0x14fc3f987d710c6) (w 0xad404688350c3e 0x417381450ad2 0x61406f818d12c6 0x149c38487bb0dee)) (q (w 0x45c44c88e30c96 0x32407d80dd01b6 0x35401188150016 0x23f407287f2811b) (w 0x238c08d83c101a6 0x354478890710c2 0xb9c000808d11a6 0x32601188151132))) (q (q (w 0x63c11f81910285 0x20540a780c9022e 0x32600088990046 0x2edc069c2ef0695) (w 0x248413580e511fa 0x29432585270e12 0x40ac80c90112 0x30400580071132)) (q (w 0x8c40a890710c2 0x23446980d511e2 0x89a011c8af063e 0xc7c3b2408d863e) (w 0xe18f8002814b 0x1a22064c31f0d0d 0xc7c1b640d5863e 0x37618f84ec81b7))))))) (q (q (q (q (q (q (w 0x213206fc31f0e39 0xc7c3904143863e 0x56618f867c828b 0x1b5a0bac31f0d01) (w 0xc7c1d94185863e 0x6b618f837a830f 0x64a103c31f1369 0xc7c2e54193863e)) (q (w 0x92618f84e8844f 0xada13bc31f16a1 0xc7c49042a5863e 0xade18f8336856b) (w 0x120a0b1c31f02c5 0xc7c02342d3863e 0xb3618f82cc808f 0xa4a192c31f1161))) (q (q (w 0xc7c1e34293863e 0xc7e18f891a866f 0x438885e30a4d 0x146c4a3433b9132) (w 0x6763e8819c8693 0x24aa1a5c005074d 0xc2c131429b8536 0x2cdc09c436d867a)) (q (w 0x135a1bcc46f189a 0x2cbc5f0437b8142 0x1e841bd81cb06f6 0xe9e22584da870f) (w 0x131a1d9c1590285 0x17f451443bf84e2 0x80418c88c8878f 0x124043839f0f36)))) (q (q (q (w 0x181444d42018c96 0x40c36c84d10aca 0x181416c410385da 0xc42176c2e90c0e) (w 0x1a0a1f1c30f00ae 0xf0c1c3440582b2 0xdc44fa43879676 0x10a6086823e86e3)) (q (w 0x1a4c5468331061d 0xa5c2948527131a 0xa4e149890888a7 0x1cda099c1331131) (w 0xcfc14382b3072a 0xa1e384875d067a 0xe561948c390c75 0x1e2a1f3c03507cd))) (q (q (w 0x1cd420883ff07b2 0x91c14343d98aca 0x100223ac5f10bde 0x1a0a23ec6951882) (w 0x88c30581590a9a 0x120e0df8297043a 0x16f410e82230325 0xc4629386930622)) (q (w 0x60e0c18c4d0935 0x229a245c0ed09e9 0x11620fec8fb03fa 0x2ca43e44459989a) (w 0x9422c8b6c8947 0x1c8c0a98007093e 0x64408c8a4b031e 0x25d449782a288b3))))) (q (q (q (q (w 0x129c17c8b14898f 0x25142e08aa30b2a 0x1eb430e86670e82 0xf841ab87231342) (w 0x159439a83570c3e 0xb7c32587bb0f36 0x4f409b81690cca 0x6441ac837f004a)) (q (w 0x259c3ba80c30e46 0x1fbc0d088f882d3 0x11640b4849e85f3 0x63c000872302a6) (w 0x64408c8a4b1412 0x2da45e5827482d3 0x266c0c1427592ce 0xf40c780070e62))) (q (q (w 0x292c504827502d2 0x2da003c1910232 0x242c18841698102 0x60e174833105ca) (w 0x14cc365896515b1 0x63c0a0816b000e 0x64408c802b0002 0x127c1bb850084eb)) (q (w 0x1c3cf85b10232 0x127c05f83cc86ff 0xdfc299824d02a6 0x63c50482750dfa) (w 0x140c885430056 0xae5e580070232 0xd5a05fc44116d9 0xddc05f816982d2)))) (q (q (q (w 0x14cc1268c01004a 0xac00381910136 0xac299879e8057 0x100a003c191000e) (w 0x734348402b9886 0xac1d087bd0dfa 0x109c0e285650e6a 0x63c24d88490112)) (q (w 0x440138a9101fa 0x6840cf807f02d6 0x1c5c00388550396 0x1a8a008cb810322) (w 0x644089818f00ce 0x164c07d89568057 0x150205fc0270f3e 0x10427b84fb11fe))) (q (q (w 0x5ac05f83a700fe 0x2e04008802b0d96 0x25c39c88548023 0x9343918113031e) (w 0x64438b80070022 0x1ce42cd40119702 0x2e04008815b02a6 0x932008c0070e2e)) (q (w 0x440ae80e11866 0xc7440984088057 0x1c42a882d014e 0x4ea020c24d0226) (w 0x1bdc0cc881b105e 0x30429389110d26 0xac0b580410e72 0x44c0bd8011000e)))))) (q (q (q (q (q (w 0x10dc307402b849a 0x7840f385350906 0xcc44198aab148e 0x1bdc50181990632) (w 0x204c25d85270a52 0x1060a08965052e 0xfbc58e85db0511 0x143405b804506ae)) (q (w 0x144c0208775008b 0x5ac000817b0022 0x25c0c7805f00d6 0x93408987230056) (w 0x204c02240418322 0x1ac0a0816b0022 0xac04b818f00be 0x64412681130e46))) (q (q (w 0x5ec020882d063a 0x1144098774808b 0x504020882d063a 0xac04b818f02d6) (w 0x9340bd87230226 0x8fc42a402b8322 0x14fc5a1404184a2 0xb9c4aa86470882)) (q (w 0x164c07d8113005e 0x23a4453835302d6 0x9444f98854808b 0x116003804500bf) (w 0x11404f8c050081 0x1160158011000e 0x25543238c5d0a81 0x3ec089802f05ce)))) (q (q (q (w 0x1c04f80410b26 0x4447488a702d6 0x1e2017c02b008a 0x1dc03782330496) (w 0xf2c02f8151012e 0x1c0c88045005e 0xbe1aa802b0022 0x4ea020c349141d)) (q (w 0x21143ad89650292 0x110442887070376 0x1bdc349849b0886 0x400880070a4e) (w 0x1d6c4b28646808b 0x5040a789950396 0x5ac0038001008a 0xd244dc40458056))) (q (q (w 0x1e6c080405f8226 0x299c325856d0e4e 0xc042e088570ca2 0x72c0e381d50b72) (w 0x30cc021844308da 0x3d409b81390002 0xf3400381910eea 0x114020805f06aa)) (q (w 0xbc015801100be 0x11608980408087 0xac00880430b26 0x440224043805e) (w 0xa5c0344045805e 0x191c29380f50272 0x72c00081e90692 0x8fc38f899510a2))))) (q (q (q (q (w 0x1142c98761031e 0x6440178043013e 0xac0b58011000e 0x8943b8875a805f) (w 0x40f4857f02e6 0x8fc38f8141132a 0x6442c98761031e 0x10e04f816b000e)) (q (w 0x10c02f806302e5 0x54407b40438022 0x11409280c2808b 0x17e0c8811300be) (w 0x6a2020c0110081 0x8941a24063829e 0x3a41e9875b07de 0x72c0e388451092))) (q (q (w 0x1c0c8806310a2 0x2042c980430022 0x1a4c09d40698002 0x2414035c5270dee) (w 0x1be14b812710ba 0x17c020850b00d1 0xac008802f0086 0x211403186ca8083)) (q (w 0x14d424440698322 0xc5c03786fd0a52 0x113c06b829702f2 0x53c24d8001084e) (w 0xf340b581910182 0xa0a037c5930022 0x1bb418040798022 0x7540e8839b027a)))) (q (q (q (w 0xd2403c8b8706ae 0x64403788510396 0x164c0218011000e 0x8fc058810e80df) (w 0x1bc42286cb00d2 0x17c2c980070322 0xac008802f0086 0x53c09840418082)) (q (w 0x104061812500f2 0x440c8804300be 0x2442020c02f0056 0x2154060814f00d6) (w 0x214c0b580070b26 0xac02088a711ee 0x17e4aa80c28087 0xb9c02f80cf02e5))) (q (q (w 0x9440c68027008a 0x229c02180fb0226 0x6440b5802f0082 0x31ba017c02b0022) (w 0x317417c404182a2 0x5ac021c0010e76 0x21540a7818f0112 0x400387eb04e2)) (q (w 0x6443cf81130082 0x17ec3368b4680bf 0x22402182691546 0x5ac23c814f031e) (w 0x644000804100be 0x10e3cf8113000e 0x1c0c8814f10f1 0x1e7c089800709b2)))))))) (q (q (q (q (q (q (w 0x127c1ba8c3880bf 0x30c02f800b10ae 0x1e7c08980070086 0x7f439a847c8087) (w 0x2a8c24f83590aca 0x268400085d50bb6 0x1e7c089818f0112 0xbc02f81510022)) (q (w 0x19c1f7802b0322 0x1e7c089818f00ba 0x17c0a880110086 0x19e0158191005e) (w 0x1cec13485fb1545 0x2e1c114837505f2 0x5dc07a806706ae 0x63c0b5808900ba))) (q (q (w 0x64402f81510002 0xbc021879f0226 0xd5a02ec0110056 0x2e1c24d836f06f2) (w 0x17e08980070322 0x19e13485f91545 0xbe403389a70815 0x18c1f483ed1332)) (q (w 0x40b5805f09b2 0x44c021805d0082 0x644015802f0f3e 0x1e5c08011000e) (w 0x2552008c19b0fc1 0x1002015c8130662 0x105c3388201071a 0x159439a882904e6)))) (q (q (q (w 0x26e44aa807e805f 0x3ec54883c105ce 0x192c38480d28083 0x299c1c1849e8087) (w 0x17616f8a7d0cae 0xc64122822502d9 0x1740908a510eb6 0x400382730e4e)) (q (w 0x21240dd81c70396 0x17e0e981d103aa 0xb7c3e385850935 0x17c3d180870e7a) (w 0x5040a98851101a 0x7240e58841000e 0xbc02e872680cf 0x400380870e76))) (q (q (w 0x21240dd81cb1082 0xbe0e981d103aa 0x17ec11483410f79 0x214424d843f0bf2) (w 0x9a4139805f0e4e 0x63c04483d9005e 0x1c424804100ce 0x21144208001034e)) (q (w 0xbe0dd87070396 0x10607d847f1521 0x195c02ecb77093d 0x5ca02fc2df14fa) (w 0x1c9c134881713ca 0x17c03d80871556 0x14a437b8ab50082 0x7440e981e90a4e))))) (q (q (q (q (w 0xbc0c5871f03aa 0x210442a88450396 0x127a017c001000e 0xcfc13480b5004a) (w 0x46404d81a7000e 0x2f2020c0090a62 0x10401f808704d2 0x1c55580c30dfe)) (q (w 0x69c08c818f02a6 0xfe0da81e90136 0x15641e6856d0b45 0x173c11885350b76) (w 0x40f4803917a6 0x17e16f86568083 0x166410c82130179 0x19e00380ab00be))) (q (q (w 0x14a455a81e900b9 0x2ad40f4871880bb 0x195c3a440698a52 0x1524188832f10da) (w 0x19c020805d00d2 0x153c0a08013000e 0x192c38482e505be 0x14a455a85270dc6)) (q (w 0x63c0a98a09007e 0xbc04d81a70232 0xd2c2dd403f8002 0x10c2e789e51002) (w 0x86c10e8abd04d2 0x1b942de839f1132 0x1c4458893107e 0x200401e81668083)))) (q (q (q (w 0x224c020831b0086 0x223c448888b107e 0x5045048007007e 0x69c08c818f02a6) (w 0xfe000802f0136 0x5b43bd80c314fd 0x23b44868965044a 0x54c0008bcb119e)) (q (w 0x28240d3818f0282 0x2aa020c1190136 0xc5c33382a90b9e 0x319c00481f50622) (w 0x4c00380c30dfe 0x86c3d886fc8013 0x240c00484bb0a86 0xfc02084990002))) (q (q (w 0x69c0c7814102a6 0xbc08c809b1412 0x245e588948013 0x5a2004c02f007e) (w 0x9404d81a70882 0x14d4275403f86ee 0x127c1ac803f022a 0x4645e588ab03d2)) (q (w 0xf3201fc001110e 0x9449d86fd163e 0xfc24f854306b2 0x221c5e588ab03d2) (w 0x28240c781530012 0x69c017809b0232 0x288c49640098002 0xfac0bb402f879a)))))) (q (q (q (q (q (w 0x17ec11483570102 0x9cc011403f8bf2 0x1bf40688269007e 0x35c29386e3005e) (w 0x102424d85430886 0x53c0d387170002 0x45c11f809f0112 0x5e414e8c38805f)) (q (w 0x1b94132831703be 0x8c29386e304e6 0x53c0d38001000e 0x35c08b823f0112) (w 0xa7461c81768083 0x10401f877f0166 0x53c0d3844301ae 0x240178117047e))) (q (q (w 0x2600481170936 0x13432b82150371 0x1b1c1f3402f816e 0x1c4488801113a) (w 0x242c9811308ca 0x13844aa8be6807f 0x44c23280fb000e 0xfe01f80090b26)) (q (w 0x69c314846f0089 0xfc225819c8083 0x2c3b5804108d6 0x7bc00485930226) (w 0x44c03b8097034e 0x69c01780090b26 0x44c03b8097000a 0x6b2004c0090b26)))) (q (q (q (w 0x1c2427a836d00a2 0x2e29386e30c96 0xbe171868d0a51 0x1c0c88c4d08a9) (w 0x24643d3896c807f 0x11a020c8970856 0x104254851f1106 0x217446885650ea6)) (q (w 0x22b40008897120a 0x1064778007010a 0x4c002880718ea 0x54c01f8141098e) (w 0x20cc0c8800710ea 0x44450f803d0332 0x2aaa002c51b15b2 0x149c40986f70662))) (q (q (w 0xb32021c90d03d2 0x274468802b020a 0x23bc00284310086 0x217443a814102a6) (w 0x22b40008897120a 0x2b6450f81991066 0x146c0c88007010a 0xac0a482cc800b)) (q (w 0x10e00380850862 0x1efc10e82d1061d 0xcc415a80eb0d06 0x1b8c19a82e505c2) (w 0xce41358192808b 0xb6c18481e103ce 0x1bec0a4804509a2 0x1bdc32587090ea2))))) (q (q (q (q (w 0x79c02040478a4e 0x109c26882db0516 0x1d4437d82cd008a 0x234402185270dee) (w 0x225c00088ad11de 0x21744828007010a 0xb4c19882d88083 0x11c02087d5052a)) (q (w 0x217446885270dee 0x22b40008897120a 0x20cc2c980fb009e 0x1c0428a1f0332) (w 0x2882020c8ef0a36 0x10e5d382a30582 0xa5c4aa83430f4d 0x288432e85690862))) (q (q (w 0x1043b5812f0362 0x25c456889711de 0x1dc021859301f6 0x214002875b02a2) (w 0x6644198191000e 0x10628d8ad9143e 0x6c2021cc19172d 0x1dc2c98097025e)) (q (w 0x20cc002875b02a2 0x64456c8a1f0332 0x25c02080430a36 0x20cc002875b00ee) (w 0x64456c8a1f0332 0x2c45a340058a36 0x1060a780ef1442 0x17ec1628217001d)))) (q (q (w 0x3e12b80b1026a 0x104007865f00c5 0xad41348273122a 0x43421480890a4e) (w 0x445680050182 0x287c0cc8833112e 0x146c482885d15b2 0xac426840058322)) (q (w 0x3e06f87b50c4e 0x10606f87810b01 0x14e2021c4e114c9 0xc9c1a68aab0aa6) (w 0x37c3b7824909ca 0x11e0e7868b0e36 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1787947744971800582),(2,128649974784033),(3,1761313),(4,123159732002961),(5,140212951718164885283699897911573632737298),(6,98967590600843),(7,2373324204182447391987775830417430),(8,79168729784345),(10,24846642993039092099235815724867576661325478240270),(16,16711614645),(17,16107331696),(19,123155503128600),(20,8523413693231168536719),(21,4243016879569996300310),(22,1058472920454586482),(23,164715609238867092016240209018022726516770),(24,127558852821160),(25,517963990832963606),(26,544986688108560416),(27,16712081615),(28,16174653495),(29,134156257697949),(31,65894242384129611611045921),(32,277330306866276262777314672680),(33,12617424989),(34,589421233734336549391709442841101262397458),(35,10215629338908794238463701782428186245173903463978072453193758277472944162),(36,62129386946608),(37,132505916514461),(47,16712007737),(48,103367400792108542871592982),(50,767611684168065468537604784168),(53,3123862495734449787848293985034258),(54,1657386792527716369),(57,136905372827849),(58,1058472921126355058),(61,62126165450784),(62,4464621029226963460152),(63,124259512541298),(65,1121528813937549464),(66,1753174),(67,3758489632),(69,1058472920454684786),(70,264949393471234821048244518918),(76,4464621025927287398432),(78,127007485730951),(82,14942407690241203429452),(84,16711958642),(85,9150666050928168525856),(86,1666456670857748530),(87,1049465171377447046),(92,11806925099258993901600),(97,995415378846400626),(100,1823976541990764550),(101,136903896244412),(104,11142887389280432676878),(106,1841990940500246534),(108,120410952581174),(109,61146942257474661218891842470466420808),(110,30226576990133590396829724),(111,1824012830304206920),(114,15100780689),(115,1058472920454709362),(117,14351922699557398528015),(118,1035951066040360999),(120,4464621025927824343072),(121,8117382631936224346265),(124,9150666051479267647654),(126,932329795529916561),(127,47834259308566),(128,13577312604388730871855),(129,4464630028179209642009),(141,1080947480969535511),(142,9039972078437486870642),(143,63779392602162),(144,4026990624),(145,13577312604388730871887),(146,121506236358689),(147,481918149437308975),(148,136901345615986),(149,98967590600762),(150,11585037196439035723823),(153,131949113770035),(157,4828538781645441308013817529345676446766735378),(161,1747451636638908488),(162,1837523629186318408),(171,136905372410025),(172,1751918947952836614),(176,9187577553474702426318),(177,3166841946426044148029137236295895989476368410),(178,1080949679992537120),(181,442401),(183,1008919576698273825),(184,1080987066341130273),(186,1769933346462318598),(189,123155771768865),(190,1666466566462398514),(191,747790745615228557737144483887),(192,9187564043223227007144),(193,614036093244564480353424850950),(194,1012735900393213761052850970642),(195,156547503123621811077211596800599508926496),(196,1058473471284396146),(201,247605841542286926641138581510),(214,255045873156951779398740230154),(217,15100780697),(219,15100747921),(220,136904768290968),(229,124804368777350),(230,127008761258150),(231,14905419600110310195234),(232,92918531571846),(238,194621209362531),(242,8782565638935489725668479102959648),(246,1117025214511497416),(248,411078048925814595148352666896638757109794),(249,1121523314298519704),(252,411078048925822023393198867443441444667426),(253,1117025211356913779),(254,8634085085592380891150),(257,8855491059270000443406),(258,11806425144171730042905),(259,411077715827796721407849408258558233034758),(262,1058472920119132274),(272,16175169585),(275,4021867640762111950892),(277,58830449360938),(278,16175161449),(279,10994736881380184383498),(282,12987052816778589241376),(284,16711909490),(286,13577348635934797389872),(289,86322065752118),(290,4021732510230953451554),(292,15052993577442286829597),(294,123155772538913),(295,1058470170803470504),(297,927827290380238880),(298,136905372786861),(300,4126125166018348756271647798104106132606124066),(301,1085496718316085297),(315,14942272559708702466054),(317,1441218403963764753),(320,2271877479334687806636249575604240),(323,560805281397815644977811022251331831480352),(329,2332742054721878693805620354924578),(333,4243233054552072863763),(335,2312442300355490579888528234397714),(336,13893181575),(337,12081062034),(338,299615948062349129859136684064),(339,1540279456911474758),(340,136903963148402),(341,1121528264315601077),(342,15839207605),(346,8782530964222715566986650928168974),(347,15052993577442018517068),(349,132506923630768),(350,277330306866150144393750085666),(353,14765433011),(355,12765664863547799822410),(357,2211005499581924213504224828604426),(359,120410818969754),(373,11437526291494759424041),(374,931024605758256128664122351638),(375,1441184319908610073),(377,25841274978329),(380,1035951069262037025),(382,995381289220464673),(383,129207784669357),(385,100953939941839588544659470),(386,1441182670238515217),(392,247606143921333798935885725702),(393,8560329705973861630129),(399,14315123814493904920648),(400,11807001703885046210592),(402,164713947582160565438961470180779509432352),(403,247606446115881701997610811420),(411,52174227224088951577941800193437548550),(412,175925887434800),(413,1080990361922764822),(414,175925887369248),(415,175925618933792),(417,9186996507748172447766),(419,511804786755282129721090455014657052999714),(423,16712081577),(430,15201202550773226143769),(431,136904701190297),(434,129754990026866),(436,113652751966364216383176756),(437,98531328466168114862940166),(440,132506654990537),(445,14698537099),(446,12986944727638216384544),(450,136905036890226),(451,129207382008015),(458,132504574402717),(459,1585320401323098144),(462,136355549880457),(463,4026925088),(467,990912328974418034),(469,1058472920723611762),(470,222108463186019),(472,3991996744684384869592982791661288652735299618),(473,247613398103517339262421909510),(474,1035951070067343393),(475,32438814507037),(476,1117024653010133024),(477,34155733468823775514845216),(479,1360130521329647633),(482,465522895143708307142464802077541291606022),(483,517972787999858726),(484,1121528814138777714),(488,97863179329587),(491,1630361895557537869),(492,436892599731879950),(497,1414163272303001611),(506,573055446647536724749984978595671617896482),(507,2292159902540341538861246558117922),(508,13208954253485764526118),(509,1639371844329496620),(510,1032476752812825342963425402906),(511,1504246261309063182),(513,1504245711217672206),(514,247603725516224686323537100806),(519,1053968764360220726),(521,13245271208861257801798),(526,15200626076826045120544),(528,1099010266178748588),(532,707149264002883726),(534,132506654941360),(535,136904701649010),(540,1085497268072054941),(541,1441288230401343520),(542,9150666037725439057952),(546,8634067138824910782578),(548,18777373921610175654896431445544673314),(549,120410953375858),(550,1121528813869924466),(552,120410684416114),(553,4243016879570600337430),(555,963886882650996851),(558,1085496717980950733),(561,517972787932512298),(562,16644243513),(564,136354541805623),(568,1121528814071767155),(569,6937391256114866212516770131591240),(570,4594454426482128090202614201080814515964362784),(571,109411956121223638827786285),(573,1085494518957547689),(576,1085496717980942542),(578,109411771653779054783848495),(581,8486511133002704478250),(582,1540279456911474710),(583,1441214007192518703),(584,1540279456911376406),(585,235859405758615),(587,371),(590,16643473465),(592,66497856833787026402918539),(593,1085464275340427320),(595,9150666053128802877545),(600,134156593750204),(603,124252666609715),(605,517946396431958042),(611,54105334093007506828837000),(612,136349911293980),(614,124523824041332732282142752),(615,53332488683552),(616,30790016974870),(617,544983387359035417),(631,1360149213027319846),(632,32040297801453765893636102),(634,26391433527334),(642,1639371844329545772),(644,4125801216374089959042716460785138797541392418),(648,16175161570),(649,981870487184031777),(650,12618090910408166268998),(651,9187518992384083296413),(652,7140235153751439452691640003190854),(654,132506654679185),(657,1441218405239021600),(658,66528238829624),(659,432),(660,420),(661,16443154546),(663,109412029908202684592807978),(664,321),(668,194620672491619),(669,194621209395299),(670,134155586650226),(671,129208120270962),(672,15705358563),(673,15436898419),(674,15705333875),(680,508960090381549647),(688,111611974221965),(690,428),(691,134156257820765),(692,134154512908402),(693,13355924648408021327914),(696,1035907082286850064),(700,9187527986388124172342),(705,32989040082969),(709,1441184320109912089),(713,86321730297995),(715,61146921975065661993044060364001869858),(720,98967321264173),(740,986405980031524979),(742,109416530913750071848165423),(745,12987052816778924843040),(750,1657386792527863825),(751,134155184021661),(755,16712114290),(757,16443416690),(758,1657386792527921200),(760,1657386792259289136),(761,1121524415823847643),(766,359),(767,1666451723256750181),(768,1080895800164605984),(769,1080992556718088235),(771,1693419988130136120),(776,136904365981810),(777,53332421509149),(778,1117025213437550707),(779,1441214007192444960),(780,1612415116274950179),(781,1693419988130267224),(782,1693419988130267192),(786,108202661326189092844003375),(787,1675403390463148084),(792,136905037152370),(794,1117022464725647475),(798,9150688560678224183411),(803,124259244089458),(805,413),(806,931039717331005828323848421448),(812,8154168029843490455692),(820,134155184078957),(823,424),(824,508960090113040416),(826,127243907139973097386860582),(828,13429720619805338624043),(829,1040451375120064627),(831,1062978718233239690),(833,14315123789751604543522),(834,1441214006924009504),(837,15089887040847405711394),(839,1085466478122246202),(841,3547451),(843,13355929156955920621615),(844,3186959),(846,3318031),(849,14698496157),(850,3186967),(851,127008023109774),(852,549957784193497929607120731413282958934050),(853,255041945181199821217651351566),(856,277330306866150144393750110242),(857,3514653),(858,981843547941068858),(861,3318049),(862,14499591230488700059682),(863,14647165183078376472610),(864,14794739135668052885538),(865,128452353101016640017219596),(867,1116975727226069046),(868,10884029392041627942946),(869,123155503333409),(870,3187043),(871,2150183024433192946639856491315210),(874,3187015),(878,579422437386274564424498511987),(879,463901001343385614),(880,986400482003206258),(881,3547439),(882,62126433886240),(883,1058466323318284403),(885,13356510187279153061935),(887,136355548889145),(891,3547447),(892,16711590041),(894,129207784521866),(895,120958427046002),(896,12618036865563303231567),(897,53330005327897),(898,8855473096552094556231),(901,517972787932479526),(903,129206509478058),(904,1080990361922691111),(906,3285347),(911,1035908187906162790),(913,123155772473377),(915,1080944184179867760),(918,69823804979423094368157810),(919,1080917242319331386),(921,846849518089030855946956030024),(922,3514703),(925,463901001410535438),(926,1116972981198831736),(927,1117010365533331514),(928,1085484071852146845),(929,14315123789751940145186),(930,136905574195431),(931,3514711),(932,11807033228531675299872),(933,1121523315976560841),(934,517964540790104090),(935,481935743771099215),(936,416),(937,3514715),(938,981902930159935603),(939,815239503753166984),(940,129207382007947),(943,1121524415823880413),(945,53332220182560),(947,63779392733266),(948,14905419600110645796898),(953,1117015867252736089),(955,98967590600758),(957,481918149437284378),(962,981868287690743863),(963,3416427),(964,136901278662770),(965,53332488618016),(966,1657386792527724591),(968,1441184319573041169),(972,1049465171444646094),(974,32989308665882),(975,123155504037921),(976,120960977551507),(977,66524144861216),(978,11807033179050565034016),(979,1117021357562339383),(980,136349911810081),(981,50031738830877),(982,1117015862554853409),(983,1116981226327212048),(988,13892722759),(991,7870322672225898957079418149060642),(992,15772278923),(993,3800385095994014294027),(994,1441184320109936669),(995,136904365719666),(996,66527433523256),(997,544988887132012576),(998,544988887400448032),(999,36573843430029008950460454),(1002,11437373171306787553299),(1011,13577312604388260962351),(1018,57181517660198),(1020,136904768422002),(1022,16711614578),(1027,8338910223695174844530),(1028,136904970133618),(1029,206716307021912),(1031,113648177709826064551198776),(1033,517946946456313882),(1036,1099007517198532722),(1038,30789479956497),(1039,8523382166934332694682),(1042,53330273763357),(1044,544997681010171936),(1045,1117025214511464563),(1051,96723215838844014482128951),(1053,120410617741466),(1054,117110606110834),(1056,80273610948662),(1074,1053968764360220730),(1075,124259244064882),(1077,544988887064903712),(1078,91277847448039477437923375),(1079,571996609764109550677863374870),(1082,720660613043462279),(1083,6912663591),(1087,1040449725651321031),(1088,131951059468320),(1094,31435871654537908059422734),(1105,1008923972396064826),(1116,1121528813467705458),(1123,856725235101792191927217176635),(1130,9187577554025263587538),(1132,1121525511442636914),(1133,136905372786872),(1134,4464548958985185861649),(1138,8117346603139205382289),(1139,1504311682318065678),(1145,269902968788146322503121567778),(1156,517973337956999210),(1169,1639370194860736556),(1170,16712007794),(1172,981902930495455347),(1173,481917599077490714),(1176,74962034162581921828585504),(1177,9150621011627119288416),(1178,9150593986729276547159),(1179,8634004027399043727402),(1180,3449209),(1181,8634112117636982063142),(1182,4243233067197262110767),(1183,108207494967626950399967279),(1186,129207381893308),(1191,1080977166776803382),(1192,120906233092572646318964786),(1193,1058466873409683663),(1196,828750302635163671),(1197,11142297321521979711530),(1198,269902968788123804504984715298),(1199,12987052816778052313120),(1202,4243233054552609906714),(1204,4026990640),(1205,11142315338119512449038),(1206,7748434218219788238904),(1208,1396182408629731366),(1209,7637672708777528352904),(1211,16375980203),(1212,58827899101234),(1213,16175161576),(1214,136354542657593),(1216,15101296785),(1217,343),(1218,3514721),(1220,3481935),(1222,3449143),(1226,86322065752122),(1230,15101305032),(1231,120410416455834),(1233,15503843463),(1237,136904701657257),(1239,129207314391179),(1245,15101288608),(1246,3449175),(1248,14698561693),(1250,14832853192),(1251,1117015867252219958),(1252,136354475016249),(1260,1843400),(1266,16174915760),(1268,126454307012669),(1270,12765664862997775466522),(1272,120960977641619),(1276,127008761233542),(1277,14161445043),(1281,3449203),(1283,3039553),(1285,16644513965),(1288,1035947767102824487),(1289,16711909557),(1291,130306021105806),(1299,78620316352528),(1301,3416435),(1302,11142315338119445266446),(1304,108202698242195238399959087),(1305,136349642858551),(1306,13872496536165609562167),(1310,9150666051479267508390),(1312,129207784661199),(1313,13208332681418425950255),(1318,129758144512172),(1324,134156593750236),(1327,120410617757896),(1329,1116991675178483832),(1333,3481963),(1335,15839494325),(1337,11585073225236054728730),(1338,136353266909241),(1340,124806650757288),(1341,98967590600871),(1342,1116991675178483769),(1347,132506990731465),(1350,11437499272096421175318),(1354,16376365229),(1356,136905372786914),(1357,1121530463137374361),(1361,131951059410991),(1364,127007486189710),(1365,11437499272096421175334),(1370,3449191),(1371,31435871654542306642878486),(1374,128646484713515),(1375,1117025214578606280),(1376,1040455773166624934),(1383,103915124400186),(1384,1008905284121591904),(1386,16711614569),(1387,16710967353),(1395,8707921672962785788108),(1397,1630433370859986986),(1398,1117019159478525991),(1402,129757070459037),(1404,1080962878159519856),(1406,1843353),(1411,16712106153),(1418,911198831170329092483483123760),(1426,136905372786864),(1429,111829881506892948957519927),(1438,129207784661197),(1439,129207784562893),(1440,13893157009),(1449,112443752355270242096021554),(1460,15101296793),(1465,13893189767),(1466,1843357),(1468,100949475365906288218857546),(1472,1843233),(1473,1843345),(1477,136904768807138),(1478,8560329705974331457736),(1483,121510733349021),(1484,15101173963),(1489,1117021358501781547),(1490,1062978719843696715),(1496,503637843795665278203456558679590902759458),(1497,132507057684680),(1498,1080992560945946667),(1499,1080947480969617441),(1500,4125801216374089959042716313193170709441216546),(1506,136904768422005),(1507,1116976276981882938),(1509,15503908999),(1522,7342811698354348181614135569932316),(1526,109412029908191688335450154),(1530,9150666047630171045977),(1533,1117015867252219962),(1539,120410617389210),(1543,1099010266179010764),(1544,9187559541275551695048),(1545,1121526064285843656),(1546,136905372819687),(1547,14429634643),(1550,136904701452405),(1551,203417369329699),(1552,1117025214175805640),(1557,74962293200719308108980422),(1564,14832697501),(1570,129207381868717),(1571,93700606493183583889801263),(1575,16644841529),(1578,11437526324480443850790),(1580,1085494518957662409),(1581,1843419),(1582,15503909071),(1583,132506990485703),(1590,1121528264047296712),(1595,74962256293718157952106630),(1599,136905641001160),(1605,127007486197961),(1611,120960977617043),(1612,127008761372879),(1614,120410215088275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2398169 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6430680fb182d 0x18740ff8047051e 0x1eec482885d0086 0x1bdc3a88a2b0c96) (w 0x238425a84b90a4e 0x10e12083170956 0x15b42f485fb1229 0x22b2023c2690c3a)) (q (w 0x13629386f71556 0x23440f48c5d1219 0xc9420f84110502 0x188c1fb804d03ee) (w 0x10c3c580470c82 0x1d2447081210482 0x241442e84ab096a 0x18fc32587bb0e12))) (q (q (w 0x6400d870a8087 0x15c02c822a808f 0xb7414583d0809b 0x133a02bc1e90c4a) (w 0xc6c0fc4035806a 0x17618d833c80b3 0x1232031c53f0901 0x24e44c689bd05da)) (q (w 0x1a6358861a80cf 0xe2c23986d5063d 0x133c3b187470a2a 0x9a4592406f8aca) (w 0xa5c21888a480ef 0x206211876280f3 0x225444982a51139 0x14ac19484b0812f)))) (q (q (q (w 0x1c041b085188137 0x23d448e8913082e 0x1e9c44b40a791ae 0x192058c22b010e) (w 0x9ac0f240658d92 0x14ec06a876e8167 0x99c3018264816b 0x2fe405890a816f)) (q (w 0x10e2067c2f70b15 0x96c53140d38b9e 0xc5c194832b067a 0x29bc53c40d581a6) (w 0x20f43a040d78096 0x1f840db880281c3 0x3de62e808481d3 0x30e433283950c79))) (q (q (w 0x12c37f812a821f 0x45e1b88c38822b 0x28d411a8393068d 0xba442788e9126a) (w 0x35c415411991ea 0x109426640d78b9e 0x12ac07b412f84fe 0x127407888a68263)) (q (w 0x22435340f19166 0x105c14385f0826b 0x73c27180de826f 0x53e06486d28273) (w 0x1920a8c79b026d 0x19618d831904fa 0x176384805d02a1 0x48a0a8c9c5070d))))) (q (q (q (q (w 0x148a091c5490a96 0xe4c020406580ca 0x1932020c61b05ea 0x187c3be83950712) (w 0x199435e882114fa 0xc5c18d831d03f6 0xbd441f80bf0bc2 0xc4c2fd415b85e2)) (q (w 0x111c1ab881f0b12 0x24aa0aac155180e 0x297c0a083a117da 0x57621382251076) (w 0x1f220aac61502a9 0x14d429e4167857a 0x6f4277886082d3 0x23bc46388fa82db))) (q (q (w 0x37c124837c82e7 0x5de19181cf0d16 0x203c25a86230891 0x127407887a30a46) (w 0x12e406d40f1910e 0x229206dc79b096a 0x210c45988af01e2 0x192c3dd87091152)) (q (w 0xba4414806481e3 0x216444a82970f46 0x192c384890f1206 0x8aa032c529131a) (w 0x2d4c18385ab07f6 0xc6c34587970f6e 0x62e2948a030632 0x62c0ff81f7078d)))) (q (q (q (w 0x63629b8121010e 0x66e41881b31021 0x8f42f8824711e5 0x15bc17882f5065e) (w 0x12d406f8794833b 0x133c1eb83910a0a 0xc842a041a98f16 0xda20d8c0d900fe)) (q (w 0x30820dac68b0f6e 0x15043238c2b06de 0x25ec1cc8abe8377 0x317c20341c58b9e) (w 0x5461e185cf02a2 0x1f320e3c6cd063d 0x36e325867101b6 0x109c04284ab0e01))) (q (q (w 0x72627e8c07074e 0x186489806111e9 0xcfa0e9c34f0899 0x1cbc45041d584fa) (w 0x7be16f865283cb 0x18c20eac2e503a9 0x32c3a041f58b9e 0x5820fbc31713d2)) (q (w 0x1ff20b0c44b0bce 0x155a0fcc07b05be 0x103c1b0818d15ae 0x18fc44a8893112e) (w 0x6362948ab50c32 0x192c3cd8475073d 0x2aac56b855883f7 0x26340de81c310b2)))))) (q (q (q (q (q (w 0x21fa0ffc529156a 0x80624d849f087e 0x7f64b5800503f9 0x200a109c61f023d) (w 0x1447d41038206 0x2d60e180b4800b 0x232040c4b90101 0xa64147829306ce)) (q (w 0x24fc16e893b0ae6 0x22ac42188a903d2 0x2ad44c688ad110e 0x5d434d41c38a52) (w 0x85600b8175812a 0x85e08384f11655 0x86602880c50429 0x15944c285d301ed))) (q (q (w 0x16b430f86688453 0x138426184c5023e 0xeb2118c7510f0e 0xc52119cb2b04ee) (w 0x1a4c148893d0996 0x9dc14d42358a4e 0xebc11a81cf035a 0x103c48485af0b8a)) (q (w 0x1d443c3883f1126 0x8d644a81eb03c6 0x224426781d3138d 0x41c02b80fe83a7) (w 0x18943e187d5016a 0x1bdc2cf81e906c2 0x15e2948ab50a4e 0x17041d08a8714bd)))) (q (q (q (w 0x14d42a086970456 0x1e1c112807f0896 0x27ec30840ff8ea2 0xa8c29e423d8f8e) (w 0x92e3828a42847f 0x2d2128c3fd0e99 0x17045d24257820e 0x1cfc08188b284b7)) (q (w 0x72c63b4103810a 0x9d6003808484cf 0x9605e8025015d 0x2be31287c304ad) (w 0x254a05ec4310685 0x1952056ca41015a 0x2e5a12bc58d18fe 0x2b605683c31916))) (q (q (w 0x14fa13fc0550429 0x3da140c5351656 0x9d406d40f7895a 0x150c52040db80fa) (w 0x3c607888a68507 0x19437b887712e1 0x3c607882970a4e 0x229c455807d115d)) (q (w 0xe844f68b14850f 0xccc2db85bf0b82 0x50425d8a730436 0x25c42ff81bd0276) (w 0x1a4c50180fb020a 0x13443cd87530dee 0x192c2b285270a52 0x9d400382e90a86))))) (q (q (q (q (w 0x9d41438289852e 0x3c614182e901e2 0x16dc04a85c10bb9 0x5c029821b0d32) (w 0x1cec4ad82dd0f7e 0x4139868503d2 0x1e6c384829707e2 0x149c37b86e30c96)) (q (w 0x1f5402982148507 0x7a439d895b05ba 0x9d40d0800104e6 0x149c37186f70506) (w 0x242c48e8913052e 0x3c4459890110d2 0x2282078c54307e2 0x22ac45781e501b6))) (q (q (w 0x36e17488a9114e 0x1aa10ac0ab0001 0x7a448183b502a6 0x85413a81050002) (w 0x6f417484d101f6 0xa5c29386f712e2 0x1ac144821480d7 0x1ae078859f01b6)) (q (w 0xe8c15b81050309 0x1a8c47a80a700c2 0x1ea45bc83610742 0x1cd43a3821504ea) (w 0x192c20b85650eba 0x242c46b891d1226 0x3c4035890110d2 0x2030c5431056)))) (q (q (q (w 0x22bc14382751052 0x1c32035c49d1166 0x15bc24e86850cea 0x1032053c1e91166) (w 0x289c3e780db86b2 0x29c00381a11146 0x12742b7800103d2 0x229c45588af1166)) (q (w 0x982053c3f100c2 0xbc371821d04da 0xbe0f4856f0a4e 0x9f413c83190369) (w 0x192c3d181210f76 0x2fd401a40f185d2 0x20a444081650012 0x6d6000818585d2))) (q (q (w 0x40da882911f9 0x189c22f8732836b 0x1b0435e87b30e4a 0x216418d8319042b) (w 0x1f42bd857d091e 0xfa03ec5490956 0xf443a856902a6 0x311c39380fb0516)) (q (w 0x8c0b8833b0fe6 0x1c2437b861f00fa 0x149c3e485250e8e 0x6441f885650c96) (w 0x9c13a84ab0342 0xfe3e082e9033e 0x23dc47c802f11f9 0x6d413a803f10a6))))))) (q (q (q (q (q (q (w 0x29c030859f0002 0x19e42ee8094805f 0xb7434c8793002e 0xc1c11187bf0d7e) (w 0x107437186f70636 0x13d417282e10f36 0x192c29383b90e76 0x21a41f8827300f6)) (q (w 0xb5a01fc91d1216 0x88c10e85730326 0x13d43fa81830dee 0x54c40385350a4e) (w 0x21d408884c70282 0x10a439e8013007a 0x67c3e0809f004e 0x64400387ad0f52))) (q (q (w 0x45768273007e 0x2404485891d1226 0xbe03080a7005e 0x89a01ec0010156) (w 0xc6c3f3855108ce 0x12ac2bd848f00fa 0xcec3ea80ae807f 0xfc487871111a6)) (q (w 0x1c243cd86f7156a 0x14a43e485250e8e 0x1ac2b2864b0a4e 0xf413a84ab05d2) (w 0x167c030802f0002 0x129425783b2807f 0x41408380910826 0x2adc4468a310f9e)))) (q (q (q (w 0x232c499827306c2 0x23dc47c88fd01da 0x9d4174803f10a6 0xf6000802f007a) (w 0x2ad43ea80b50c49 0x24429385290dee 0x2ac13a86ab0126 0x244c576841704e6)) (q (w 0x22cc48088d7123a 0x167c0178001007a 0x2ad41fc402f80c2 0x14c4190403d8a52) (w 0x232a053c02f007f 0x244a055c8f90c4a 0x14d40538aed007a 0xf601780010a22))) (q (q (w 0x1f22053c5fd0c49 0x1032057c4ab045a 0x60e04f80b5838a 0x83c108895905b5) (w 0x149c2b686f70576 0x7a404d8a790fea 0x60c17c879f0e46 0x144429a803900c2)) (q (w 0xbc01e81910002 0x2bc55a80aa80c3 0x14d417480610a52 0x9d401780010a22) (w 0x29c46b4061807a 0x18448987ad0306 0x144429a803d04ea 0x112017c02f0002))))) (q (q (q (q (w 0x14ec521403d8faa 0x1860048bfa808b 0xc340c780890dbd 0x41c04dc3110282) (w 0x7a44b882db01f6 0x25a413785270dee 0x9bc04d40a785d2 0x25a416b80fb020e)) (q (w 0x26e29386f705b6 0x592055c4b705ad 0x60e5ba82e91052 0xbc32587090642) (w 0x7160178b810002 0x1ea2107cafd0875 0x4139820f16ea 0x192c384891d005e))) (q (q (w 0x14d41fc402f838a 0x14a455a89130a22 0xbc0e2800115da 0x19540be8798805f) (w 0x4a43c4417d8cae 0x584061412991b2 0x41c10341618472 0x256c16e87d5037e)) (q (w 0x83e18381c583d2 0x1b3a108c75518d9 0x22ac39d895b00a6 0x21645d842279086) (w 0x89c14b831b038a 0x1b940ea807b0566 0x1b8c325870904e6 0x14a450185270dee)))) (q (q (q (w 0x4c0a58158838b 0x2aac3ea87bf04a2 0x22bc38888f10e4e 0x17fc0e288610046) (w 0x2cfc10880850f82 0x18fc2cf85431482 0x149c37b86e30ea2 0x4e01785291406)) (q (w 0x1c9c52180a301b5 0x1f040fc8023121e 0x2ad400980a90a6a 0x28e01780010a52) (w 0x36e2a685470c15 0x89c3c981ff0d7d 0x152c12383df1246 0x17c2b680490bda))) (q (q (w 0x149c371864b0f36 0x75403d82b304e6 0x17e32587090dca 0x1f540a5c10702b1) (w 0x1f0c16f817d010a 0x4cc55582dd0f7e 0x243c457871111a6 0x1b8c02f8861120e)) (q (w 0x14a450185270dee 0x7fe125890e80bf 0x14d40b0808503f2 0x167c051805f0152) (w 0xbc0008529156a 0x8bc063814e80bf 0x14c00b81bf0476 0x256c55582d705b6)))))) (q (q (q (q (q (w 0x2ec2051c1e90e76 0xc6c555831903c2 0x28c4558859052e 0x17b20a7c273091e) (w 0x86c2db85c115aa 0x2ec20b0c27312b6 0xa5c116c30f043a 0xb840b088ab10b2)) (q (w 0x53c16f833105ca 0x192c3cd87090b3e 0x149c34986f70dc6 0x1c2948a030bfe) (w 0x42a18a4100be 0xad20b0c02f0c7e 0xb7412883350432 0x23c40d08aab0faa))) (q (q (w 0x218445787110266 0x29042ff816111fa 0x149c37b87510a86 0x1c00085291406) (w 0x5861f8805f04ea 0x9a117c1e90fe9 0x23e41da819f0252 0x24942b6822f0253)) (q (w 0xbc0b080a90a6a 0x123a0b0c05f0002 0x2de2051c2730146 0x229c45087e704b6) (w 0xb740a58682845f 0xa5c3ea821d01b6 0x28c17282e1045e 0x256c02981bf0436)))) (q (q (q (w 0x150c2cf81e90e76 0xb84116414b84e6 0xa5c0a7833105ca 0x52c45588591206) (w 0x9d4017863f0b3e 0x234c01e8aaa8297 0x218448388af0e22 0x192c3cd87090296)) (q (w 0x149c34986f70dc6 0x14a450185650e6a 0x58402f82750002 0x1f540d08174807b) (w 0x232c423836700a6 0x290c39d895b1142 0x1bdc37181e90c4a 0x9d42948ab50a4e))) (q (q (w 0x14d4139812900a7 0x14d40ff802f0152 0x9d40b0803d0152 0x42948ab500be) (w 0xb84113403d805e 0x180413986e503aa 0x192c38488a9115e 0x21202fc5270dc6)) (q (w 0x1ec0e282df02fa 0x14a450180db0c7e 0xb9c57e88148253 0xa5c09487111556) (w 0xf42cf801300be 0xbc00085270dee 0x4c5c0803c8027 0xb7400b81588027))))) (q (q (q (q (w 0x1a0c0f4873b0faa 0xc3c0df821d1762 0xcc417282e107c6 0x36c13a8273029e) (w 0x1ec0b24017852e 0xb7c28385330322 0x400987fd0472 0x2f12009c02f007a)) (q (w 0x109c2ad811f0ada 0x3ec24f849b06b2 0x2ad429386f705ba 0x17e042803d8a52) (w 0x4ea08fc14101f9 0x1bdc13a80fb020a 0x52e0a081298d26 0x5d4366801b0089))) (q (q (w 0x1cec0df82230f7e 0x1f5404d833512b6 0x1b8c13a819103d2 0x14a455a85270dee) (w 0xbc01b80128037 0xacc172820e808b 0x1b8c1cf808712b6 0x304a04dc5270dee)) (q (w 0x1ce22e85cf00e6 0x58600985430a21 0xe1418b8221073d 0x58401780130b9e) (w 0x22ac31288a082eb 0x25ec2c88c3882fb 0x9c400d41ff876a 0x7fc02b8053119a)))) (q (q (q (w 0xe1429a831702fa 0x167c2e785110c62 0xbc0098529156a 0x40b0817504ea) (w 0x1cc240401b808a 0x58445c81f4808b 0x4e00d8013005e 0x6e0db82fd16d1)) (q (w 0x44598829115d 0xb8418d83f4805f 0x1ec372852905ca 0x21a4485891d00a7) (w 0x153c2cf81b500af 0xbc14b80010026 0x1cc0c1800080e7 0x167c017829700ae))) (q (q (w 0x15e00080130a9e 0x229200dcb750035 0x148410c80ad0e9a 0x1f9c3c682631142) (w 0x81c123823b05aa 0x15f40838105064e 0x1b8c50180670572 0x25a429287c90f36)) (q (w 0x66432585270a52 0x229c0bd82730342 0x210c45488af17f6 0x9d400380010026) (w 0xad2039c2e900ae 0x1e7425d833304be 0x36c0de813b0282 0x280c07d81051556)))))))) (q (q (q (q (q (q (q (w 0x14a426886f70d26 0x2b614b82750a4e 0xba402b800100e6 0x1c00d810280e7) (w 0x2b403980570037 0x1ce02b800105d2 0x14e406484350c1d 0x1a0c16e86cd03ce)) (q (w 0x50410e8129039e 0x280c3ce830f07c6 0xb9417086f70d26 0x2b429385290662) (w 0x22cc434890b052e 0x167c02b827500e6 0x15e00080130a9e 0x2ec2039c03f1165))) (q (q (w 0x209417282e104d6 0x167c06a88390f8a 0x36c32587090a9e 0x21a414b85291406) (w 0x4c039803f1202 0x15a039c0570002 0x1e9201fc8b3007e 0x35441c831d1706)) (q (w 0xfc32587090642 0x15c000801300e6 0x127405788a6807f 0xb72039c2751166) (w 0x1aa2057c10703ce 0x5340af87a905d6 0x2bc00180c90d5a 0xc3c1f181bf043a)))) (q (q (q (w 0x187c25883170f3a 0x183c140860b086a 0x1bdc3498a0301b6 0x153c2cf85270a52) (w 0x144429a829704ea 0x15c01f80730002 0x6c01f40038026 0x11a4056401b8006)) (q (w 0x6c001803f0002 0x200c24a886e8007 0x3ec089820d178e 0xc29f80e70116) (w 0x74200dc8b30026 0x14f44d187c101c6 0x15b430f80311032 0xeec51a86071142))) (q (q (w 0x1c340428bfb1272 0x22bc45386850036 0x14fc0008511093a 0x1cb200dc0130006) (w 0x14fc01680e70116 0x12441ac89f8805b 0x59a01fc0fb0222 0x21845fa826b0632)) (q (w 0xba403d87a30242 0x21ac1c987c880af 0x1ec02b88fd17ea 0x153c02bc2e9010a) (w 0x4016853f0a22 0x6e00d80130006 0x14fc288807b1239 0xb600080130006))))) (q (q (q (q (w 0x107418d895d0b2d 0x21a432583b90f36 0xb8448e82731216 0x22cc480802d05ca) (w 0x14442a7859f0036 0x4c00180010a7e 0x6c62d80748037 0x2aa00dc0030026)) (q (w 0xb629385250dee 0x1f240ef856d0311 0xc2016c53f005a 0x14fc1ce81890416) (w 0x282c1048a7a80e7 0x1bd2045c13d0eae 0xb6c10689f90926 0x22c07d810d0222))) (q (q (w 0x1cc00d819103be 0x4c001853f0a22 0x43408e823e8117 0x7640eb813d149a) (w 0x6440458a3d01f2 0x14fc28880730036 0xb2045c0130006 0x1c174808b0ee6)) (q (w 0xb600180130036 0x83413389af08a9 0x4fc086811101ea 0x9c04582df027a) (w 0xb448087a9033e 0x1cc00d80070322 0x4c001853f0a22 0xb44dd8074805b)))) (q (q (q (w 0x6c0c880030026 0x18dc2af89288007 0x6e200dc6550cae 0x2352016ca130be6) (w 0xd5c31b8a9508d6 0x18dc58340738cf6 0x95c32b407586ae 0x199c3ac867e8117)) (q (w 0x2ae2ea84f9077a 0x1be418b85831029 0x4041ab8af90196 0x1e6c018856d0b1a) (w 0x304c17f85c10c96 0x26ac018858d138a 0xb2064c0130006 0x2ac0648a790df2))) (q (q (w 0xb600180130002 0x1ec06ac2df0115 0x38e0098003115e 0xa5c305861f160d) (w 0x42948a0301c6 0x307430540e78006 0x38c2eb82971826 0x14a40738a03005a)) (q (w 0x405580c90a6a 0x1fca016c0030026 0x2074055c1650012 0x15b432a810105be) (w 0x17541ab8b8b0c6e 0x4325879b0b82 0x2b9c1f282fe8193 0x31740648a4d0b6a)))))) (q (q (q (q (q (w 0x9cc2f640c98cf6 0x1be408d80bc81eb 0x15b407a8af911e2 0x2f6325879b0062) (w 0x170405e829701c5 0xc52685d51356 0x25da07cc0850026 0x16dc1f2858d18fe)) (q (w 0x175c17f824f0062 0x3e4081c1db03ae 0xc00980010192 0xab401040c9805a) (w 0x1d633d80748043 0x22bc03d82df0035 0x235200dc0030026 0x183c30584270c3e))) (q (q (w 0x14a4501801b052e 0x14d400180130002 0x1be43c2807a8037 0x39c1408a7911e2) (w 0x6c042853501c6 0xb406480130002 0x39e00185291406 0x10c416f8bc50ecd)) (q (w 0x3e645788a500f6 0x23c430f81ef00f5 0x3e414b82810c16 0x17540108a790b1e) (w 0x14d42948a0301ce 0x4c000801b010a 0x39e01680c90006 0x213c03d81d51771)))) (q (q (q (w 0x167c14b828111e2 0xadc03740f98a9e 0xf5409b82e10d16 0x38c139807b03aa) (w 0x3e442188af114a 0x1c243cd8a030bfe 0x4c2a7864b0a52 0x8dc04280030c7e)) (q (w 0xb4064801b01ce 0xa5c029401b8002 0x229c42988f711fa 0x18fc2a7859f0036) (w 0x305400180130002 0x2be200dc0130006 0x17040808bb70df2 0x2714609879b05fe))) (q (q (w 0xc42b6858d0c96 0xb659e89ab0002 0x15b407a81330179 0x29342e089ab0062) (w 0x4c325879b04ea 0xb400081030006 0xb600d80130006 0x1be412681250bbd)) (q (w 0xd7c01340538c72 0x6c0098003033e 0x109c4e0817a817b 0x187c3058767052e) (w 0x175c609858d0ca2 0x1b9c02980bd14f2 0x14a45018535000e 0xc009801b005a))))) (q (q (q (q (w 0x5ec1408512817b 0x1d9a064c2750026 0x14a4501860b00f2 0x29e42eb803a80f3) (w 0x9c03c861f1536 0x2f40648053033e 0xb429a85291406 0x6c13a80130006)) (q (w 0xee06a80ac805b 0x2b4400082ff07ca 0xc02989ab049e 0xb4453801b0026) (w 0x1b9c01d800080a7 0x6c00380130006 0xa0201dc02d114e 0x14c01d88e9092e))) (q (q (w 0x9d4009802d114e 0x4c0018c150036 0x29ec0e689d88037 0x284c3af8650805b) (w 0xb64d5802d0c72 0x75c17f875f0061 0x316c00d402d805a 0x267437c81f28077)) (q (w 0x1e2029ca791426 0x2c1c04280798c3e 0x6c016853500ea 0x1d600980030076) (w 0x140c4a28b750659 0xb4029807503b2 0x14e00980030036 0x194203ac52d0035)))) (q (q (q (w 0x1d44ce858d00f2 0xb429a8073010a 0xec00980030036 0x2e64622402d80a6) (w 0x6c029802d0a06 0x79413981fa8037 0xb642188af1142 0x1b940ea82e10a11)) (q (w 0xbec0c0403b80f6 0xa029c8db06be 0xe00d80131012 0x2542009c2971262) (w 0x11c04686c10532 0xb8405b84ef0476 0x7a42b785730c2e 0x24fc45688af0c02))) (q (q (w 0x210c45488ab10ca 0x149c371864b0e12 0xc2948a03156a 0xb7c02f401b8002) (w 0x24340a781c503d2 0x1bdc3258709122a 0x6c501829701b6 0x149c37185290002)) (q (w 0x20a448c863f0006 0x11e0018001122a 0x7a4436832f1555 0x284202fc297024e) (w 0x79c2e0827715ea 0x7542778597039e 0x1944f4827300f6 0xc6418d805f121e))))))) (q (q (q (q (q (q (w 0x2594093816d062e 0xa5c06d8047044a 0x192c3cd87090036 0x280c29386f70dc6) (w 0x1d9a00dc0010a52 0x121c046860f0562 0x15cc083810509de 0x22bc0e181e91486)) (q (w 0x22ac432893f115a 0x2ad429386e31152 0x400185291406 0x5c17480a2808f) (w 0x192c3848915121a 0x149c34986f70dc6 0x400185291406 0x5e00d8275008e))) (q (q (w 0x2594229816d0295 0xa5c06d8017044a 0x1b8c00d8275008e 0x42948a030a4e) (w 0x4142d38216802f 0x12ec01589ed00b6 0x307c59585650ea6 0x14a450182750862)) (q (w 0xae0df816c8037 0x1be41af85a10d15 0x1724452806f056e 0xb41f88c99010a) (w 0xf5445488430a9e 0x1a1424e82df0116 0xb63258709115e 0x200c0168afd114d)))) (q (q (q (w 0x1a14414820505c2 0x5c2a288af03aa 0xc000864b0e12 0x27144cf8c10805b) (w 0x24541398748808f 0x21415b803e80b7 0x107421e8ac1031e 0x4dc0ef8089034a)) (q (w 0x10ec34589c90992 0x1a1441484ef12d6 0x1c242a7827303aa 0x15943a3864b0f36) (w 0xc7429386e30056 0x8941dc831b0632 0x15c0048aa2807f 0xfc41a891d0f46))) (q (q (w 0xc7402d89650282 0x1c242a785450772 0x280c14b80db0c96 0xec48a403f8a52) (w 0xa5c06d864b0e12 0x1b8c01585291406 0x84c331403b8a4e 0x1442e08159019a)) (q (w 0x25ac341859703ce 0x9cc0ea868509de 0x36c325879b0e12 0x1b8c01585291406) (w 0xc5c4b282250a4e 0xa5c093831b0632 0x3cc250800c80cb 0x26ac40a8727034a))))) (q (q (q (q (w 0x8c426780f71346 0x1d2c0238c3911e2 0x3601181410a8a 0x32c023c457180d) (w 0xea411882c680e7 0x24042807311e2 0x3446983bf0fe6 0x19447e88350046)) (q (w 0x49c0a08317063a 0x18fc01d822512ca 0x149c371854f007e 0x3614b85650ea6) (w 0x1e8a011c82900c9 0x20d448e80e51546 0xee402d831d0046 0x20d201fc64b0e12))) (q (q (w 0x49c011831d16ea 0x3401f863f0076 0xc00080170a9e 0x115a006c02d052e) (w 0x301c0bc846f01de 0x1f9c13f402389fa 0x2342e282630b5a 0x188c0838105064e)) (q (w 0x123c30380670afa 0x22cc24e8bfb146a 0x1eec3cd87090a52 0x1e1c29386e30c96) (w 0xc45688a90ea2 0x2282016c8a704e6 0x22944f6809d0752 0x22b40a0899502a6)))) (q (q (q (w 0x1d3c3a588a08077 0x22942708c390862 0x2b3c095802311ca 0xb401d86f906be) (w 0x5ec0cc81a10fc2 0x1d4c2a288a70d96 0x9d400381910aca 0x22bc5c08003115a)) (q (w 0x1b8c015800d002e 0x1012016c0010a4e 0xc6418d810503c2 0xfe028845309de) (w 0x7f41128965024e 0x280c06d86e3000a 0x1bdc14b80af0a52 0x9cc13a80030a4e))) (q (q (w 0x23bc119801a80a3 0x6e13a85291406 0x2594093803f12d5 0x1444dd801b044a) (w 0x36c0c886e304e6 0xa5c05785291406 0x9d400185270dee 0x25940a584528037)) (q (w 0x36c00d8915176a 0x153c015802d052e 0x280c29386e3002e 0x3400180010a52) (w 0x8f415f82aa801b 0x5e00680030f8e 0x6e00b842f0a81 0x22bc00681f9005d)))))) (q (q (q (q (q (w 0x5c035402d8002 0x1082017c0030a82 0xae418b8327046e 0x25a4292857d0c3e) (w 0x22cc24e8bfb146a 0x9cc00388a91086 0x1eec0cc88af0002 0x9d400188a70c96)) (q (w 0x1634492403f805a 0x2a6c56782a91872 0x5ec017803f0bce 0xbe016800d0d96) (w 0xb60178b810059 0x23c20d85a507fd 0x2462017c3bf00da 0x241442e84a701e2))) (q (q (w 0xfc139817e807f 0x1b8c016800d1052 0xfe00080030a4e 0xfc47e81851239) (w 0x17042b3403f8002 0x1f418b87e70aa2 0xba4292848f0c3e 0x122c0bf8a350956)) (q (w 0x1e6c384800d04e6 0x149c371864b0f76 0x89413a85650e8e 0xfc002802d0002) (w 0xccc43640518006 0x241c487891d014e 0x9d4002800100a2 0x149c371803f0322)))) (q (q (q (w 0xb2a01fc003005a 0x24ac058804d04ee 0x1dbc0f382d103ba 0x1742778597039e) (w 0x2e8c170831b0d16 0x16c0ea890b1202 0x9cc414807b0dca 0x1c243cd86e30056)) (q (w 0xc000864b0a4e 0xfc2a7802d001a 0x20740558056809b 0x13448e86ef0002) (w 0x13601f854f005a 0x30e46078a170cc1 0x11da028c09f1552 0x1ae436686bf03ba))) (q (q (w 0xe9406e40578d6e 0x16e11284850b5a 0x25ac02ec10501d5 0x170c2f2800f0286) (w 0x14942bd846700b6 0x1e1c29386e30f92 0x15ec10a400f8ea2 0x12ac51a80bf0a4a)) (q (w 0x15943a3864b0f76 0xf14165405b85d2 0xdac2e18055014a 0xda434b85af0af6) (w 0x1dbc39487b703ba 0x16c47b868b039e 0x1e1c2b287470f76 0x784139896b0ea2))))) (q (q (q (q (w 0x1b8c11284ef03ce 0x123c18d83190a4e 0x16e325870905d2 0x12ac091800f0aa1) (w 0x68a007c64b0f36 0x23dc02b819309a6 0x16c0178091001e 0x79c18e83190636)) (q (w 0x13bc247896b03c2 0x153c01582e904e6 0x192c3cd870904ea 0x159439a85270dc6) (w 0x1411287510f0e 0x2542b588f4801f 0x16bc1d080550d46 0x1a0c3b7869903ba))) (q (q (w 0x242c18c831b0d16 0xb44096402f90d2 0x7840f3802f091e 0x9cc27781a112d6) (w 0x89400787a91202 0x1b8c34987870002 0x192c29387510e12 0x3401f854f005a)) (q (w 0x3e001804d000a 0xaf4213835b054d 0x4b4145828d12da 0x1f2413a833304d6) (w 0x134202bc5270d26 0x16e0c9868300ba 0x2440f083190636 0x80c27a89690126)))) (q (q (q (w 0x187c02888d300ae 0x15945da85250e8e 0x2fd40d087f30002 0x23f40b8891d0dde) (w 0x140078861120e 0xc026800704ea 0x3401f854f005a 0xe7c1708244801f)) (q (w 0xf6c1c283170242 0x2ed434b85af0b82 0x1e1c01581f9122a 0xb429387510dc6) (w 0x3c00b8535001a 0x13d2015c0030002 0xa34122833905a2 0xe1418b812d0382))) (q (q (w 0x1e1c34b85c107b6 0x1d4411587090d26 0x14112864b0a4e 0x5c29a80010056) (w 0xb40068003001e 0x2a8c0728834801f 0x2bf4232843b00f6 0x192c38483b9063a)) (q (w 0x5e000800f005a 0x5c007800d0035 0x2e04007400d8006 0x3164087400d801a) (w 0x5e3758562801f 0x6e2fd80251681 0x128c35284ab0215 0x1e8c18d82690d06))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc4b8801d0026 0x3414b84d10a4e 0xc9c0f48c54803b 0x9642188a91156) (w 0x214015c4ab0069 0x2aac07685710012 0xba4090881d004a 0x9bc13585270dee)) (q (w 0x960af80010f46 0xb63f080610945 0x4640aa82cf008d 0x153c2f08c5d010a) (w 0x18541e786a2807f 0xfc00780850232 0x31413b8159009e 0x1d0c0e784bb0282))) (q (q (w 0x3ec0de81e704ba 0xa5c5468aab01b6 0x942a7802d0632 0x15944c2881d0bc2) (w 0x149c37b864b0f76 0x9ac13485291406 0xc5c00087a304de 0x1514174800d0242)) (q (w 0x6a4484400f8006 0x15d400f8249011a 0x24ec063828f0d16 0x22b44328823127e) (w 0xb6c4b888431152 0xc4f481e91556 0xba4090800d0bc2 0x14a455a85270dee)))) (q (q (q (w 0x9bc13587510f0e 0x5dc411401f8f46 0x72012c8431152 0x2594417881b018a) (w 0x9418e8319151a 0x12d425c813104a6 0x7c2518043097a 0x484001800f0172)) (q (w 0x1c242b2898505d2 0x3429386f70c96 0x1e8c137826b04d2 0x18401a400f8002) (w 0x6ea00ec8a70fc2 0xd4255808500fe 0xc2a082e9001a 0x6e04f801a803f))) (q (q (w 0x7c3f58009034e 0x3400082e9103a 0xb600787a304d2 0x1f943f485cd0ccd) (w 0x2403f80c30fe2 0x3aa01fc0010006 0x232c3a18a2d0faa 0x214c47b88fb01da)) (q (w 0xb401f80850056 0x1b8c3d180030a82 0x1d443c385270dee 0x3c00e8319062e) (w 0xba40908001103a 0x742168740803b 0xc5c3d18269107a 0x3c174800d0242))))) (q (q (q (q (w 0xb60758a2c803b 0x31c0e082af0e86 0x25c42a4802502e6 0x19d4129842705b6) (w 0x7c0d8886703d2 0x14a4001854113d2 0x15944c287530242 0x9ac29386f70dc6)) (q (w 0x12d400087a304de 0xac04280350972 0x192c384801d0172 0x7e007800d05d2) (w 0xc7441980ff17c9 0x17e412985c1004a 0x12e4042801f0262 0x2e401a802b096a))) (q (q (w 0x9ac137800f003a 0x2614384878704d2 0x192c3a887a30242 0x400680030aca) (w 0xc6419b400f85d2 0x3ac3e180930e86 0x21400d87d511ae 0x21a44858009034e)) (q (w 0x9ac134891315da 0x7613887f704de 0x3fc075801b14e9 0x1efc47a81ab052a) (w 0x1f143d58837024e 0x1fdc00e8839063a 0x9a41388a2d00be 0x22cc0bf8aed1226)))) (q (q (q (w 0x240443489191216 0x192c38480011746 0x149c34986f70dc6 0x7e0068003001e) (w 0xefc4b5813514e9 0x243fb8271103a 0xa2012c5270dc6 0x77c07d818f013e)) (q (w 0x2aac54687f70f5e 0xa629386f7103a 0x8c0e7827711e9 0xa451982e5034a) (w 0x5040128085015e 0x259418b831b0632 0x22cc2a28013052e 0x2e8c43489191216))) (q (q (w 0x3c29386f70002 0x8e0af801f0006 0xc5c134842d01c1 0x1d02012c121010e) (w 0x1e9418b883d06e2 0x45c37f8a630a3a 0xb2014c64b0e12 0x49c3a1829505a2)) (q (w 0xb8429386e3073e 0x13d400c802e805b 0xefc016832f12d6 0x94172802911ae) (w 0x242c45980390046 0x45d188691232 0x1d443c385270dc6 0x153c0068003001e)))))) (q (q (q (q (q (w 0x27943704023803e 0x1dec47a842d0282 0xc743d582690026 0x7c0118839104a) (w 0x22cc48c89011746 0x40068003001e 0x5f43dc87e0801f 0x22ac43281a11486)) (q (w 0xc13a80ad114e 0x23413584f4803f 0xac40638107053e 0x14942bb897105b6) (w 0x22ac5fd8a3503d2 0xba442188a9114e 0x149c37b864b0f76 0xbe43f680a68047))) (q (q (w 0x25a413482710036 0xba413a80070322 0xdcc4b9871e8053 0x2d043a084290736) (w 0x1c0c17c88110112 0x20f4245886d12d6 0x64401483170666 0x8c11285270dc6)) (q (w 0xba42948ab5003e 0x140038275001a 0xb60008003001e 0x2fc0538057119d) (w 0x192c3dd82750322 0x49c0e082e912d2 0x23dc05388f8807f 0x9d40c8803f0956)))) (q (q (q (w 0x78402d403f800a 0x233c021c0190122 0x25ac27a88591206 0xccc18d831910da) (w 0x1b8c1748275007e 0xfe00282250a4e 0xb4199886d13d1 0x7c011803f0052)) (q (w 0x14a43a386e3156a 0x342f085650a4e 0x3c0028275000e 0x8e17480010006) (w 0x27e41c0847b0061 0xec07d887501fa 0x34001854500ce 0x147408b81148053))) (q (q (w 0x1ad42d4402d801a 0x170429a84450077 0x279461c8b8d06ae 0x34001842d0bee) (w 0xea01fc02d1142 0xc427e85c10a6a 0xa1437f832906ca 0xb4450803f0d1e)) (q (w 0x28d43f0856d0052 0x1b2c0bd8bfb0342 0x9d40038191114e 0x15943a98529000a) (w 0x1d443c3864b0f76 0x3c0118003001a 0x1a5c14581688053 0x198418b85c1024e))))) (q (q (q (q (w 0xdc45d9402d8cca 0x17ac30e856d0bea 0xc608b802d0c3e 0xaf4213838f054d) (w 0x1eec2558a3512da 0x68a01dc2e90c96 0x73c02b86bb0966 0xa3401d88f71196)) (q (w 0x9ac13781c10516 0x9d44b4812704e2 0x2a1a01dc2e9000a 0x1d040ef8589002e) (w 0xc5c199883d09ea 0x17840af80310076 0x1d443c3864b0f76 0x14112854f05d2))) (q (q (w 0x1ecc18c8368802f 0x17d438a89690ada 0x2ec2e081dd04d2 0xe842b085ad0456) (w 0x192c3dd809f0816 0x24d2018c7510f0e 0x10b44f280570dc2 0x9a40e08141028e)) (q (w 0x25a4093877b0076 0xba400282750bc2 0x206c021403b8a9e 0xc644b584f5105e) (w 0xec199831b063a 0x5c391803102de 0x153c0148225015a 0x64401c82e90046)))) (q (q (q (w 0x15943a3800504ea 0x3c00685270dc6 0x28b200bc0010006 0x1b8c0bf8aed003a) (w 0x3429386930dee 0x760018ba31166 0x2b414b8331024d 0x147437f8a628047)) (q (w 0x17ac0164029822e 0x10b44f28c3906ae 0x170403886c28063 0xca41b283370cb2) (w 0x2440f086ff005e 0x13d453180890032 0xc4134828512d6 0x153c011802911ae))) (q (q (w 0x67c0d08027003a 0x24045d187ad0f52 0x1e1c00b88b31216 0x1d4433786e30d26) (w 0xc00780050a4e 0x3e000800d0072 0x5e0078b830fc1 0x1f145ba8b830fb1)) (q (w 0x1c24174881d002e 0x5e000800f0c96 0x5fc1388b830fed 0x448c85270dc6) (w 0x20e200ec003001e 0x3c009831d16ea 0x28ca009c0171166 0x28ca011c0250366))))))) (q (q (q (q (q (q (w 0xc743e287a5036e 0x7400980231072 0x5c459864b0e12 0x2e04006800f0002) (w 0x44401400f801e 0x4628381b31302 0x208c0ca819701d1 0xa3c19340118022)) (q (w 0x21c16b824104de 0x4e29386f70242 0x5e10f826b12b5 0x21c00983230761) (w 0x178443282590242 0x22a4421863f001a 0x14a45018ab503d2 0x3c29386e3002e))) (q (q (w 0x4e00188ad1156 0x3c00185410152 0xb7c03b8086803b 0x161c54c85450ff2) (w 0xc000801d0047 0xf3a00ec00f001a 0x7dc351801b06a2 0x23b400481a70b26)) (q (w 0x9743b484bb04ee 0x1fbc418831904d2 0x6f40f481e701f6 0x20743e28121010e) (w 0x192c3848aab151a 0xa5c06d85270dee 0x3400085291406 0x6e001800f003a)))) (q (q (q (w 0x26c0ac832f07c5 0xf404281070faa 0x17c16e885d0f7e 0x1a4c37b86e303d2) (w 0x280c14b80db0a4e 0x23b2012c2df0a52 0x9dc089810d00e6 0x6940448019031e)) (q (w 0x27a40e7896b09ea 0x50418b831b065e 0x2044112892b024e 0xb94012890d10b2) (w 0x36c00d82e105ce 0x149c3718003052e 0x3c00e85291406 0xc2a080a90002))) (q (q (w 0x340018023001e 0xc2384019801e 0x200dc00d001e 0x3944f440138026) (w 0xc140f481210fde 0x1c2400c8aab0002 0x4c29386f70c96 0x66c18e8126803b)) (q (w 0xb9c0008025121a 0xc0098297003a 0x8f2009c019001e 0x4c45c87c70586) (w 0x3c00680030a82 0x14c04140138032 0x3401c80130b0e 0x5c12c4013801e))))) (q (q (q (q (w 0x443288ab003e 0x342f088431152 0x1b8c00180050c7e 0x14a45018ab50a4e) (w 0x200bc013001e 0x4c2948ab5003e 0x6419889788033 0xc0028017052e)) (q (w 0x2b400040058026 0x5e00980050022 0xb74000825f01a1 0xc3c0a081bf0252) (w 0x5c19a83311026 0x280c2ff8011052e 0x14a437186f70d26 0x26ec00380030a4e))) (q (q (w 0x2a40098191000a 0xe00780030a82 0xc2c389250036 0x2082001c00d001e) (w 0x672002c97d0f8a 0x192c1dc807b0f36 0x5ac44c889d112a 0x4001883f1126)) (q (w 0x118c04b40078b3e 0x51404a84b500aa 0x1a744488081025e 0x73c57e896b0b86) (w 0x1e6c37180f50d16 0x78c18c831b08ca 0x192c293856f03d6 0xee4139807b09ea)))) (q (q (q (w 0x2af444e8895112e 0x20fc449816b1132 0x41f88003110e 0x119440e4007800e) (w 0x63c0d381a50fbe 0xe5a006c0030486 0x139c0a3861302c6 0x1acc18e88250f8a)) (q (w 0x192c3848565130a 0x4605a8006801f 0x1dec3d2811f1001 0x34410831d019e) (w 0x1c24001889d110e 0x212006c0010c96 0xd6440084910226 0x2274363840d06ba))) (q (q (w 0x3ec2b287470c96 0x2dd400285328027 0x225c00680131122 0x1c2444380070022) (w 0x6b2002c0030c96 0x30413182650446 0x210413883190636 0x27c05087df0f4a)) (q (w 0x1c2437180050112 0x224c443864b0a4e 0x160008003112a 0x2afa006c2a103d9) (w 0x2af444b8b7315d6 0x143c382a1001a 0x1c00080030ea2 0x19e2002c00302d6)))))) (q (q (q (q (q (w 0x190c07a804907be 0x1dbc3cb85390c16 0x280c0f8868b060e 0xc6c17a879b0dc6) (w 0x192c29385290632 0x1e13986e500f6 0x1ec371831900b1 0x3613985270dca)) (q (w 0x224c41f8007110d 0xf7409c40078006 0x8a410e831905ea 0x1b9403d80810132) (w 0x1c1d5888f001a 0x20fc443859f0a9e 0x224400080031126 0x140018899113a))) (q (q (w 0x182450387a4800f 0x14d430f851d062e 0x144452c80d701a6 0x10c427384e11042) (w 0x2140a8888f030e 0x153c00083f118ba 0x14098883f0b3e 0x1442008c003113a)) (q (w 0x224400280110a7e 0x18d2003c0070006 0x21044f887a115d6 0x1bc4d1888f06f6) (w 0x1d4404284e10f0e 0x153c1f88c5d0452 0x227400281311126 0x114464b40118006)))) (q (q (q (w 0x102009c37b1082 0x138c01680350c3e 0xf744d18013111e 0x1d8c27087bb0f0e) (w 0x34114864b0ea2 0x224c41f88870a9e 0x4001889d0262 0x2af444b80050022)) (q (w 0x1c00080031122 0xc746278120800b 0x221c003cb751042 0x5ac00280118006) (w 0x7e400040058006 0xc743724013800a 0x660018886802f 0x27b418581490015))) (q (q (w 0x2143e086fd0742 0x1d4c18c831b0422 0x9cc2b2839f167e 0x224c44c8895111e) (w 0x290400c80050006 0x223a005c5430002 0x208411a83a10d46 0x9cc1db84f50456)) (q (w 0x22642078abd112e 0x6400580010006 0xc00988988017 0x1c3c28b400b8016) (w 0x86c16f83171042 0x3403d86e5104a 0x20fc44380050a9e 0xc44c82731126))))) (q (q (q (q (w 0x2c00188910002 0x226455e800c8027 0xc443883f1126 0x4009800b0a9e) (w 0x2c01b80048017 0x2dd400b8820800b 0x400188871132 0x14cc0d787de8017)) (q (w 0x208418e839f04e2 0x2dd40008003110e 0x16001816b000a 0x122006c46101b9) (w 0x2274139807b15ae 0x14000894f0132 0xc44880031132 0xc0b5400b8016))) (q (q (w 0xc0b5800a8027 0x5e34582488017 0x1f1441282f10489 0xe8444786a31042) (w 0x1a5c2d7852f07b6 0x20ac2078897157a 0x192c337870914d6 0x22444458895113a)) (q (w 0x2c0018887107e 0x6600080050a86 0xcf44e3829100d1 0x187c18b8bcb0c16) (w 0x1d6433086670396 0x14d454389c5193a 0x153c2f085110b9e 0x14a450187bb0032)))) (q (q (q (w 0x15944c2895f0c2a 0x14445864b0e12 0x221c41f88910002 0x6e0058003113a) (w 0x1da200ec1130401 0x56c22d833d01be 0x1384178851d0dba 0x21ac2e9802b07ba)) (q (w 0x642a78085138e 0x26144af86150f76 0x222c32587090aca 0x224c4488001000a) (w 0xc44e8887107e 0x200200dc01b0016 0x7441084650b16 0x1c2430a801b0012))) (q (q (w 0x2c00188870c96 0x257c006401b8032 0xf643c887cb0f9a 0x9c420c87090eba) (w 0x22743ef864b011e 0x221c44988911116 0x12fc00d80050006 0x314084400d8002)) (q (w 0xfcc1ae86a513da 0x1454019831f06c6 0x2144e3886b0ba6 0x1d4c3a388930016) (w 0x192c3ae895f0aca 0x2274002888b1122 0x34c181401b8006 0x1e940478419062e)))))))) (q (w 0x208400d80090fbe 0x19bc00787091312 0x2244445888f0c96 0xc443883f1126) (w 0x40058019000a 0xc0b58011001a 0x1b 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,46),(1,55),(2,207),(3,1117016406605873184),(4,123159732002961),(5,240),(6,2031731),(7,30226724568576032986365981),(8,16644841504),(9,33),(10,24846642993039092099235815724867576661325478240270),(11,2028481148842970277566170609762333),(16,16712040629),(22,109416789677086507937521711),(34,1121528814138835150),(37,132505916514461),(49,8892389116448660373618),(66,1753174),(89,71946777714159531832676183560560132128),(108,120410952581174),(117,14351922699557398528015),(144,4026990624),(171,136905372410025),(174,896334784510454822244691959855),(181,442401),(192,9187564043223227007144),(197,492748808054210104164257477494990757494818),(198,492770244269541035034822493135763956744224),(220,136904768290968),(227,13097638705629074513992),(228,6937126349642098843597497392963663),(233,596756922666741215356690808864),(238,194621209362531),(277,58830449360938),(286,136904365736050),(290,4021732510230953451554),(298,136905372786861),(317,1441218403963764753),(339,1540279456911474758),(375,1441184319908610073),(377,25841274978329),(399,14315123814493904920648),(431,136904701190297),(450,136905036890226),(463,4026925088),(479,1360130521329647633),(484,1121528814138777714),(513,1504245711217672206),(519,1053968764360220726),(615,53332488683552),(648,16175161570),(654,132506654679185),(659,432),(660,420),(673,15436898419),(690,428),(700,9187527986388124172342),(745,12987052816778924843040),(755,16712114290),(805,413),(823,424),(843,13355929156955920621615),(881,3547439),(895,120958427046002),(930,136905574195431),(931,3514711),(945,53332220182560),(955,98967590600758),(978,11807033179050565034016),(995,136904365719666),(997,544988887132012576),(1042,53330273763357),(1077,544988887064903712),(1132,1121525511442636914),(1133,136905372786872),(1134,4464548958985185861649),(1139,1504311682318065678),(1179,8634004027399043727402),(1199,12987052816778052313120),(1213,16175161576),(1217,343),(1218,3514721),(1220,3481935),(1251,1117015867252219958),(1281,3449203),(1333,3481963),(1374,128646484713515),(1466,1843357),(1473,1843345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2398169 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x127c047841911cd 0x21400481130fbe 0xc002888b1122 0x64022818c8033) (w 0x2dd444380130bc2 0x29ac4c485430016 0x14445800d0cde 0xe7a00cc0010006)) (q (w 0x62c2d783db048a 0x103c44b8abd0d2e 0x200417982ef0a22 0x19bc3848a6b0032) (w 0x18fc2f085430c96 0x224c41f88870026 0x4001800b001a 0xd7c12a81808027))) (q (q (w 0x2c46d87450592 0x640ab81b88033 0x34009858711b6 0x57430440138016) (w 0x1644288840f112e 0x223c32a86570c3e 0x20fc2a1800b001e 0x280c3378a6b1126)) (q (w 0xc7409082df0a52 0x3444380131042 0x66001800102d6 0x1f7c00c8b831121) (w 0x208418e839f04e2 0x4c001888702d6 0xb7c09040198002 0x221c410831d11b6)))) (q (q (q (w 0x4c006800b0006 0x36001816b0032 0x222c0a989830391 0x4e0068003000a) (w 0x99446e80150f95 0x9ec20c83bf0632 0x1f7c3d2808f04e2 0x1a7c384889d1126)) (q (w 0x5629386e30c96 0x10cc26080eb0805 0xd842e982a7063e 0x540048085138e) (w 0x1d744c4874712be 0x223c325866f0aca 0x222c449883f110e 0xc448889d000a))) (q (q (w 0x227444880010026 0xbc400b40138006 0x484267826f04d6 0x5e20a831d104a) (w 0x20fc06c89c70ec6 0x4002888b1126 0x4c410889d1122 0x660068003110e)) (q (w 0x20fc443800f111d 0x64007c0031126 0xc44880131042 0xc4438895000e) (w 0x1ddc28e8014800f 0x2c27e86ff0096 0x4002888b110e 0x4e0038003001a))))) (q (q (q (q (w 0x4c410801710d5 0x36404289c70002 0x224c41f8887001a 0x224444e80051116) (w 0x71c0ee40138006 0x24115895f03a6 0x159400a83a9130a 0x18c0008897157a)) (q (w 0x2c003854f001a 0x144458893110e 0x4c4478891113a 0x4c00788210006) (w 0x5ac00880031122 0x341e480078006 0x13f401640098016 0x225c3378a6b0bce))) (q (q (w 0x3400380010012 0x25ea008c003110e 0x173c01088d90af2 0x3400580030bc2) (w 0xafc11e400b800e 0x170429a87c7070a 0x3400389370456 0x1444588970752)) (q (w 0x40058abd0006 0x160018011111e 0xc7429380b31049 0x340048001157a) (w 0x22440b58893110e 0x1e00180051042 0x1c448816b001d 0x1600180051042)))) (q (w 0x43ef8271073d 0x208418e816b1706 0xc443800516ea 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h55 h59 h61 h79 h95 h97 h104 h108 h114 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2398169 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3923 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z985 18),(R Z1983 u55 55),Z2920⟩,⟨⟨Z288,(R Z4030 u87 87),Z288,Z288⟩,Z1205,Z2177,Z3319⟩,⟨⟨Z521,Z4139,Z521,Z521⟩,(R (R Z1442 u91 91) u96 96),Z2368,Z3595⟩,⟨(R u95 (R u79 Z753 79) 95),(R Z1794 u97 97),Z2670,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3944 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,Z2027,Z2968⟩,⟨⟨(R u79 Z341 79),(R Z4053 u93 93),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1271,(R (R Z2222 u111 111) u123 123),Z3395⟩,⟨Z571,Z1508,Z2450,Z3641⟩,⟨(R u32 Z797 32),Z1852,Z2706,Z3830⟩⟩,⟨⟨⟨Z174,(R Z3984 u91 91),Z174,Z174⟩,(R u18 Z1087 18),Z2093,Z3085⟩,⟨⟨Z406,Z4095,Z406,Z406⟩,(R u82 Z1322 82),Z2281,Z3491⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),(R (R Z2537 u97 97) u114 114),Z3718⟩,⟨(R u18 (R u1 Z838 1) 18),Z1888,Z2753,Z3862⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4009,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1395 32),Z2329,Z3542⟩,⟨Z694,Z1763,(R (R Z2641 u119 119) u123 123),Z3761⟩,⟨Z922,(R u34 Z1918 34),Z2859,(R Z3902 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z998 82),(R (R Z2006 u104 104) u111 111),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z300,(R Z4036 u91 91),Z300,Z300⟩,(R (R Z1230 u87 87) u96 96),Z2188,Z3327⟩,⟨⟨(R Z533 u15 15),Z4147,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1453,(R u126 Z2374 126),Z3614⟩,⟨(R u95 (R u79 Z762 79) 95),Z1799,Z2679,Z3805⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3950,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1043,Z2065,(R Z2991 u62 62)⟩,⟨⟨Z366,(R Z4057 u93 93),Z366,Z366⟩,(R (R Z1287 u91 91) u93 93),Z2228,Z3428⟩,⟨Z588,(R u126 Z1545 126),Z2459,Z3651⟩,⟨(R u79 Z807 79),Z1866,(R (R Z2721 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3994,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1100,Z2100,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4104,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1329 82),Z2291,Z3498⟩,⟨Z637,(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3724⟩,⟨(R u82 (R u65 Z864 65) 82),Z1898,Z2769,Z3880⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4013,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,Z2140,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z460,Z4124,Z460,Z460⟩,(R u32 Z1401 32),Z2342,Z3559⟩,⟨Z703,Z1768,(R (R Z2645 u119 119) u123 123),Z3765⟩,⟨Z935,(R u98 Z1938 98),Z2878,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3934,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1008 82),Z2013,Z2946⟩,⟨⟨Z316,(R Z4041 u91 91),Z316,Z316⟩,Z1242,(R Z2195 u59 59),Z3337⟩,⟨⟨(R u79 Z543 79),Z4155,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2388 63),Z3618⟩,⟨Z777,(R u34 Z1810 34),Z2690,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1070 u87 87) u93 93),Z2076,(R u126 Z2997 126)⟩,⟨⟨Z380,(R Z4062 u93 93),Z380,Z380⟩,(R u18 Z1297 18),Z2232,Z3452⟩,⟨Z597,(R u32 Z1618 32),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3680⟩,⟨Z814,Z1874,Z2732,Z3842⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3998,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),Z2109,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4109,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1343,(R Z2300 u61 61),Z3519⟩,⟨(R u79 Z646 79),(R u98 Z1735 98),Z2597,Z3738⟩,⟨(R u82 Z901 82),(R Z1903 u97 97),Z2782,Z3884⟩⟩,⟨⟨⟨Z247,(R Z4020 u87 87),Z247,Z247⟩,(R u32 Z1190 32),(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨⟨Z492,Z4129,Z492,Z492⟩,(R u32 Z1407 32),Z2357,Z3575⟩,⟨Z716,Z1778,Z2653,Z3784⟩,⟨Z941,Z1958,(R Z2884 u55 55),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3938,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),Z2020,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z330,(R Z4046 u91 91),Z330,Z330⟩,Z1251,(R (R Z2218 u108 108) u111 111),Z3382⟩,⟨⟨(R u79 Z556 79),Z4160,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1501 32),(R u63 Z2399 63),Z3633⟩,⟨(R u32 Z793 32),(R u98 Z1828 98),(R Z2696 u114 114),Z3823⟩⟩,⟨⟨⟨Z159,Z3959,Z159,Z159⟩,(R u18 Z1077 18),Z2086,(R u126 Z3004 126)⟩,⟨⟨(R Z402 u104 104),Z4083,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u18 Z1306 18),Z2240,Z3471⟩,⟨(R Z614 u108 108),(R u32 (R Z1628 u31 31) 32),Z2511,Z3704⟩,⟨(R Z829 u96 96),Z1881,(R Z2749 u119 119),Z3854⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4005,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),(R Z2115 u97 97),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3536⟩,⟨(R u79 Z657 79),Z1746,(R (R Z2616 u55 55) u59 59),Z3749⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z2789,Z3896⟩⟩,⟨⟨⟨Z276,(R Z4025 u87 87),Z276,Z276⟩,(R u32 Z1197 32),Z2170,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R Z510 u66 66),Z4135,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1414,(R u126 Z2363 126),Z3589⟩,⟨Z720,Z1789,Z2657,Z3791⟩,⟨(R u18 Z972 18),Z1973,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3924 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z986 18),(R Z1984 u55 55),Z2921⟩,⟨⟨Z293,(R Z4031 u87 87),Z293,Z293⟩,Z1224,Z2179,Z3321⟩,⟨⟨Z522,Z4141,Z522,Z522⟩,(R (R Z1443 u91 91) u96 96),(R u126 Z2369 126),Z3596⟩,⟨(R u79 Z755 79),(R Z1795 u97 97),Z2671,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3945 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,Z2028,Z2969⟩,⟨⟨(R u79 Z344 79),(R Z4054 u93 93),(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1282 u91 91) u93 93),Z2224,Z3397⟩,⟨Z580,(R u32 Z1512 32),Z2453,Z3642⟩,⟨(R Z799 u15 15),Z1854,Z2707,Z3831⟩⟩,⟨⟨⟨Z184,(R Z3985 u93 93),Z184,Z184⟩,(R u18 Z1088 18),Z2094,Z3086⟩,⟨⟨(R u1 Z415 1),Z4097,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1323 82),Z2283,Z3493⟩,⟨Z624,(R u34 (R u1 Z1666 1) 34),(R (R Z2538 u97 97) u114 114),Z3719⟩,⟨(R u18 (R u1 Z840 1) 18),Z1892,Z2756,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4010,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4120,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1398,Z2330,Z3543⟩,⟨Z695,Z1764,(R (R Z2642 u119 119) u123 123),Z3762⟩,⟨Z924,(R u34 Z1922 34),Z2871,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z999 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z303,(R Z4038 u91 91),Z303,Z303⟩,Z1235,(R Z2191 u59 59),Z3328⟩,⟨⟨(R Z534 u15 15),Z4149,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1455,(R u126 Z2375 126),Z3615⟩,⟨(R u95 (R u79 Z764 79) 95),(R u34 Z1800 34),Z2680,Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1044,Z2067,(R u126 Z2992 126)⟩,⟨⟨Z377,(R Z4059 u93 93),Z377,Z377⟩,Z1288,Z2229,Z3434⟩,⟨Z590,(R u126 Z1546 126),Z2460,Z3661⟩,⟨(R u79 Z808 79),Z1867,(R (R Z2722 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3995,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),Z2102,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4105,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1331 82),Z2294,Z3505⟩,⟨Z638,(R u34 Z1720 34),(R u34 (R u18 Z2560 18) 34),Z3733⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1899 u97 97),(R Z2778 u62 62),Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4014,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1184 32),(R u98 Z2148 98),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z471,Z4125,Z471,Z471⟩,Z1403,Z2344,Z3564⟩,⟨Z704,Z1769,(R (R Z2646 u119 119) u123 123),Z3771⟩,⟨Z936,(R u98 Z1948 98),(R Z2880 u55 55),Z3909⟩⟩⟩,⟨⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u82 Z1009 82),Z2014,Z2947⟩,⟨⟨Z319,(R Z4042 u91 91),Z319,Z319⟩,Z1245,(R Z2196 u59 59),Z3339⟩,⟨⟨(R u79 Z545 79),Z4156,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2390 63),Z3619⟩,⟨Z788,(R u34 Z1811 34),Z2691,Z3813⟩⟩,⟨⟨⟨Z139,Z3956,Z139,Z139⟩,(R (R Z1071 u87 87) u93 93),Z2077,(R u126 Z2998 126)⟩,⟨⟨Z382,(R Z4063 u93 93),Z382,Z382⟩,(R u18 Z1299 18),Z2233,Z3456⟩,⟨Z608,(R u32 Z1620 32),(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3684⟩,⟨Z816,Z1875,Z2736,Z3847⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3999,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1114 82),(R Z2111 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4110,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1344,(R Z2302 u61 61),Z3524⟩,⟨(R u79 Z648 79),(R u98 Z1736 98),Z2598,Z3739⟩,⟨(R u82 Z902 82),(R Z1904 u97 97),Z2783,Z3885⟩⟩,⟨⟨⟨Z261,(R Z4022 u87 87),Z261,Z261⟩,(R u32 Z1191 32),(R u98 Z2161 98),(R u63 Z3270 63)⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,(R u32 Z1411 32),(R u126 Z2358 126),Z3577⟩,⟨Z717,Z1779,Z2654,Z3786⟩,⟨(R (R Z964 u87 87) u91 91),Z1959,Z2898,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3941,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,Z2021,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u79 Z331 79),(R Z4047 u91 91),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1254,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3384⟩,⟨⟨(R Z562 u91 91),Z4162,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u32 Z1502 32),Z2435,Z3635⟩,⟨(R u32 Z794 32),(R u98 Z1829 98),(R Z2697 u114 114),Z3826⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3981 u87 87),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1081 18),Z2088,(R u126 Z3010 126)⟩,⟨⟨(R Z403 u104 104),Z4085,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1311,Z2241,Z3473⟩,⟨(R Z615 u108 108),(R u32 (R Z1629 u31 31) 32),Z2512,Z3706⟩,⟨Z830,Z1882,(R (R Z2750 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4006,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),Z2117,(R u126 Z3220 126)⟩,⟨⟨(R u65 Z446 65),Z4115,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3538⟩,⟨(R u79 Z659 79),Z1751,(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R u126 Z2793 126),Z3899⟩⟩,⟨⟨⟨Z277,(R Z4026 u87 87),Z277,Z277⟩,(R u32 Z1199 32),Z2171,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,Z1436,Z2364,Z3591⟩,⟨Z721,Z1790,Z2664,Z3792⟩,⟨(R u18 Z974 18),Z1976,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3926,(R u65 Z24 65),(R u65 Z24 65)⟩,Z995,Z1997,Z2922⟩,⟨⟨(R Z296 u66 66),(R Z4032 u87 87),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1227,Z2183,Z3324⟩,⟨⟨Z528,Z4143,Z528,Z528⟩,(R (R Z1445 u91 91) u96 96),Z2370,Z3602⟩,⟨(R u95 (R u79 Z756 79) 95),(R Z1796 u97 97),Z2673,Z3801⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3947,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,Z2031,Z2975⟩,⟨⟨(R Z349 u87 87),(R Z4055 u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,(R (R Z1283 u91 91) u93 93),Z2226,Z3422⟩,⟨Z584,(R u32 Z1514 32),Z2456,Z3644⟩,⟨(R u79 Z804 79),Z1855,Z2710,Z3833⟩⟩,⟨⟨⟨Z185,(R Z3986 u93 93),Z185,Z185⟩,(R u18 Z1089 18),Z2096,Z3091⟩,⟨⟨(R u1 Z417 1),Z4099,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),Z2285,Z3495⟩,⟨Z626,(R u34 (R u1 Z1668 1) 34),(R (R Z2539 u97 97) u114 114),Z3721⟩,⟨(R u82 (R u65 Z859 65) 82),Z1893,Z2757,Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4011,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2132 34),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,(R u32 Z1399 32),Z2331,Z3546⟩,⟨Z697,Z1765,(R Z2643 u119 119),Z3763⟩,⟨Z926,(R u98 Z1936 98),Z2872,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3931,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z306,(R Z4039 u91 91),Z306,Z306⟩,Z1236,(R Z2193 u59 59),Z3333⟩,⟨⟨(R u79 Z539 79),Z4153,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1464,Z2377,Z3616⟩,⟨(R u95 (R u79 Z767 79) 95),(R u34 Z1801 34),Z2681,Z3808⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1046,Z2070,Z2994⟩,⟨⟨Z378,(R Z4060 u93 93),Z378,Z378⟩,(R u18 Z1290 18),Z2230,Z3445⟩,⟨Z591,(R (R Z1547 u93 93) u96 96),(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3665⟩,⟨(R u79 Z810 79),Z1868,(R (R Z2724 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3996,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),Z2103,(R Z3096 u59 59)⟩,⟨⟨(R u1 Z424 1),Z4106,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3512⟩,⟨(R Z640 u15 15),(R u34 Z1723 34),(R u34 (R u18 Z2561 18) 34),Z3735⟩,⟨(R u18 Z891 18),(R Z1900 u97 97),(R Z2779 u62 62),Z3882⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4017 u87 87) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1186,(R u98 Z2151 98),(R u63 Z3235 63)⟩,⟨⟨Z472,Z4127,Z472,Z472⟩,Z1404,(R Z2354 u62 62),Z3572⟩,⟨Z707,Z1770,Z2647,Z3773⟩,⟨Z937,(R u98 Z1950 98),(R Z2881 u55 55),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3936,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1010 82),Z2016,Z2948⟩,⟨⟨(R Z322 u15 15),(R Z4044 u91 91),(R Z322 u15 15),(R Z322 u15 15)⟩,Z1247,Z2211,Z3341⟩,⟨⟨Z547,Z4158,Z547,Z547⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3620⟩,⟨(R u32 Z789 32),(R u34 Z1813 34),Z2692,Z3816⟩⟩,⟨⟨⟨Z146,Z3957,Z146,Z146⟩,(R Z1074 u93 93),Z2080,Z3001⟩,⟨⟨Z400,Z4079,Z400,Z400⟩,(R u18 Z1302 18),Z2235,Z3458⟩,⟨Z612,(R u32 Z1623 32),Z2488,Z3686⟩,⟨Z818,Z1877,(R (R Z2747 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4000,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),(R Z2112 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4111,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1355,Z2307,Z3528⟩,⟨Z651,(R u98 Z1739 98),Z2604,Z3741⟩,⟨(R u82 Z903 82),Z1905,(R u126 Z2787 126),Z3886⟩⟩,⟨⟨⟨Z262,(R Z4023 u87 87),Z262,Z262⟩,Z1192,(R u98 Z2163 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z498,Z4131,Z498,Z498⟩,(R u32 Z1412 32),(R u126 Z2361 126),Z3578⟩,⟨Z718,Z1780,Z2655,Z3787⟩,⟨Z970,Z1962,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3942,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,Z2025,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z333,(R Z4048 u91 91),Z333,Z333⟩,Z1259,(R (R Z2220 u108 108) u123 123),Z3388⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,(R u32 Z1503 32),Z2446,Z3637⟩,⟨Z795,(R u98 Z1841 98),(R Z2699 u114 114),Z3828⟩⟩,⟨⟨⟨Z172,(R Z3982 u87 87),Z172,Z172⟩,(R u18 Z1082 18),Z2089,(R Z3015 u114 114)⟩,⟨⟨(R Z404 u104 104),Z4091,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1316 82),Z2242,Z3488⟩,⟨(R Z616 u108 108),(R u32 (R Z1630 u31 31) 32),Z2513,Z3708⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,(R Z2751 u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4007,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1130,(R u34 Z2122 34),(R u126 Z3222 126)⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3539⟩,⟨(R Z669 u93 93),Z1752,(R (R Z2620 u55 55) u59 59),Z3758⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1916 34),(R u126 Z2794 126),(R Z3900 u87 87)⟩⟩,⟨⟨⟨Z281,(R Z4028 u87 87),Z281,Z281⟩,(R u32 Z1200 32),Z2174,Z3317⟩,⟨⟨Z515,Z4137,Z515,Z515⟩,Z1440,(R u126 Z2365 126),Z3593⟩,⟨Z722,Z1791,Z2665,Z3794⟩,⟨(R u18 Z981 18),(R Z1979 u55 55),(R (R Z2911 u104 104) u128 128),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2932⟩,⟨⟨(R Z298 u66 66),(R (R Z4034 u91 91) u93 93),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1229 u87 87) u96 96),Z2185,Z3325⟩,⟨⟨Z532,Z4145,Z532,Z532⟩,Z1452,(R u126 Z2371 126),Z3613⟩,⟨(R u95 (R u79 Z758 79) 95),(R Z1798 u97 97),Z2678,Z3803⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3949,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1039,Z2064,(R Z2990 u62 62)⟩,⟨⟨Z357,(R Z4056 u93 93),Z357,Z357⟩,(R Z1286 u93 93),Z2227,Z3424⟩,⟨Z586,(R Z1525 u62 62),Z2458,Z3649⟩,⟨(R u79 Z805 79),Z1860,Z2719,Z3835⟩⟩,⟨⟨⟨Z186,Z3993,Z186,Z186⟩,(R u18 Z1094 18),Z2097,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4103,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1328 82),Z2289,Z3496⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3722⟩,⟨(R u82 (R u65 Z862 65) 82),Z1894,Z2763,Z3875⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,(R u32 Z1400 32),Z2333,Z3553⟩,⟨Z702,Z1766,(R Z2644 u123 123),Z3764⟩,⟨Z934,(R u98 Z1937 98),Z2875,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z310,(R Z4040 u91 91),Z310,Z310⟩,Z1239,(R Z2194 u59 59),Z3335⟩,⟨⟨Z542,Z4154,Z542,Z542⟩,(R (R Z1469 u31 31) u61 61),(R u63 Z2385 63),Z3617⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 Z1802 34),Z2682,Z3809⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,Z2074,Z2995⟩,⟨⟨Z379,(R Z4061 u93 93),Z379,Z379⟩,(R u18 Z1293 18),Z2231,Z3451⟩,⟨Z593,(R u32 Z1617 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3670⟩,⟨(R u79 Z812 79),Z1872,(R (R Z2726 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨Z194,Z3997,Z194,Z194⟩,(R u82 Z1109 82),Z2106,Z3112⟩,⟨⟨(R u1 Z426 1),Z4108,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1334 82),(R Z2299 u61 61),Z3517⟩,⟨(R u79 Z645 79),(R u34 (R Z1729 u2 2) 34),Z2594,Z3737⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1901 u97 97),(R u126 Z2781 126),Z3883⟩⟩,⟨⟨⟨Z244,(R (R Z4018 u87 87) u93 93),Z244,Z244⟩,(R u32 Z1187 32),(R u98 Z2152 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z486,Z4128,Z486,Z486⟩,(R u32 Z1406 32),Z2356,Z3574⟩,⟨Z715,Z1777,Z2652,Z3774⟩,⟨Z940,(R Z1955 u104 104),(R Z2883 u55 55),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3937,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),Z2019,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u79 Z328 79),(R Z4045 u91 91),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1248,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3357⟩,⟨⟨(R u79 Z551 79),Z4159,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1500,(R u63 Z2396 63),Z3632⟩,⟨(R u32 Z791 32),(R u34 Z1814 34),Z2693,Z3817⟩⟩,⟨⟨⟨Z158,Z3958,Z158,Z158⟩,Z1076,Z2083,(R u126 Z3003 126)⟩,⟨⟨(R Z401 u104 104),Z4081,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1303 18),Z2236,Z3469⟩,⟨(R Z613 u108 108),(R u32 (R Z1627 u31 31) 32),Z2499,Z3697⟩,⟨Z821,Z1880,(R (R Z2748 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4003,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R Z2114 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1363 u31 31) u59 59),Z2320,Z3531⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3745⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R u126 Z2788 126),Z3895⟩⟩,⟨⟨⟨Z275,(R Z4024 u87 87),Z275,Z275⟩,(R u32 Z1196 32),(R Z2166 u108 108),(R u63 Z3272 63)⟩,⟨⟨(R Z509 u66 66),Z4133,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1413 32),Z2362,Z3579⟩,⟨Z719,Z1781,Z2656,Z3789⟩,⟨(R u18 Z971 18),Z1965,(R (R Z2907 u119 119) u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3943 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z2026,Z2965⟩,⟨⟨(R u79 Z335 79),(R Z4051 u93 93),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1260,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3392⟩,⟨⟨Z568,Z4165,Z568,Z568⟩,Z1506,Z2448,Z3639⟩,⟨(R u32 Z796 32),(R (R Z1850 u104 104) u108 108),Z2700,Z3829⟩⟩,⟨⟨⟨Z173,(R Z3983 u91 91),Z173,Z173⟩,(R u18 Z1083 18),Z2091,Z3071⟩,⟨⟨(R Z405 u104 104),Z4093,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u82 Z1319 82),Z2276,Z3489⟩,⟨(R Z617 u108 108),(R u32 (R Z1631 u31 31) 32),Z2525,Z3716⟩,⟨(R u18 (R u1 Z836 1) 18),Z1887,(R (R Z2752 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4008,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,(R u34 Z2125 34),(R u126 Z3223 126)⟩,⟨⟨(R u65 Z449 65),Z4118,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨Z671,Z1754,Z2623,Z3760⟩,⟨Z917,(R u34 Z1917 34),(R Z2802 u114 114),(R Z3901 u91 91)⟩⟩,⟨⟨⟨Z287,(R Z4029 u87 87),Z287,Z287⟩,(R u32 Z1202 32),Z2175,Z3318⟩,⟨⟨Z520,Z4138,Z520,Z520⟩,(R (R Z1441 u91 91) u96 96),(R u126 Z2367 126),Z3594⟩,⟨Z723,Z1792,Z2666,Z3795⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),Z2912,(R Z3922 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
