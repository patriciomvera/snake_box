import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2208230 : Store4 := (node (node (node (node (node (lf 155655) (lf 15772377291) (lf 3440927) (lf 155655)) (node (lf 1220629) (lf 118211594469526) (lf 3457387) (lf 1220629)) (node (lf 15100813469) (lf 16242262243) (lf 123159127523406) (lf 15100813469)) (node (lf 12416622771) (lf 64329148424243) (lf 12416622771) (lf 12416622771))) (node (node (lf 92369178460297) (lf 1695823) (lf 3178809) (lf 92369178460297)) (node (lf 6789122479188201341064) (lf 120960977617050) (lf 3187075) (lf 6789122479188201341064)) (node (lf 15436415143) (lf 66528037642281) (lf 136354475212896) (lf 15436415143)) (node (lf 172627352502298) (lf 139104933028021) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 5301739535) (lf 62128917192777) (lf 3162443) (lf 5301739535)) (node (lf 1286173) (lf 14832853149) (lf 119856431841296) (lf 1286173)) (node (lf 7315267629) (lf 1630362445917274154) (lf 7315267629) (lf 7315267629)) (node (lf 16980091037) (lf 14020102025498287898684) (lf 16980091037) (lf 16980091037))) (node (node (lf 97316510998665) (lf 12470404365078758055954) (lf 3539291) (lf 97316510998665)) (node (lf 1288081172622131214) (lf 12987084341976450695248) (lf 123155772080156) (lf 1288081172622131214)) (node (lf 11879653521) (lf 139104127639725) (lf 11879653521) (lf 11879653521)) (node (lf 56630151012359) (lf 3187075) (lf 56630151012359) (lf 56630151012359)))) (node (node (node (lf 1204363) (lf 129206509461643) (lf 3178789) (lf 1204363)) (node (lf 86321931657363) (lf 16711950489) (lf 3285391) (lf 86321931657363)) (node (lf 15100813457) (lf 1612345848116297766) (lf 136353267253326) (lf 15100813457)) (node (lf 16443154581) (lf 1666395090623021106) (lf 16443154581) (lf 16443154581))) (node (node (lf 10403045515) (lf 12322848423588720623630) (lf 3391803) (lf 10403045515)) (node (lf 1946378259) (lf 53332555817045) (lf 3416479) (lf 1946378259)) (node (lf 7046897705) (lf 136905372803303) (lf 138554169589866) (lf 7046897705)) (node (lf 4094074909) (lf 2039929) (lf 4094074909) (lf 4094074909))) (node (node (lf 122887) (lf 16174948559) (lf 3457359) (lf 122887)) (node (lf 103914386137229) (lf 139103322218653) (lf 133050571571216) (lf 103914386137229)) (node (lf 15906218155) (lf 129758144315562) (lf 15906218155) (lf 15906218155)) (node (lf 1548449) (lf 139104597410012) (lf 1548449) (lf 1548449))) (node (node (lf 7674566190327676371080) (lf 133605361344659) (lf 3408225) (lf 7674566190327676371080)) (node (lf 2214830097) (lf 12987084341976450596896) (lf 136349911810076) (lf 2214830097)) (node (lf 1080961228892078224) (lf 1974385) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 126458200178887) (lf 3482023) (lf 126458200178887) (lf 126458200178887)))) (node (node (node (lf 10134610055) (lf 1941707) (lf 3326245) (lf 10134610055)) (node (lf 5838659591) (lf 1794139) (lf 3506545) (lf 5838659591)) (node (lf 1482921) (lf 127558852821158) (lf 126458467762266) (lf 1482921)) (node (lf 1405154423310975000) (lf 133605831098546) (lf 1405154423310975000) (lf 1405154423310975000))) (node (node (lf 13624369291) (lf 114363102478478) (lf 3350935) (lf 13624369291)) (node (lf 221203) (lf 68725987057749) (lf 3441023) (lf 221203)) (node (lf 8560118009301034123400) (lf 136355549880550) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8389107741) (lf 16712114409) (lf 8389107741) (lf 8389107741))) (node (node (lf 79174434898054) (lf 132505178595473) (lf 3424599) (lf 79174434898054)) (node (lf 8117288054694580748428) (lf 794719) (lf 119856968712216) (lf 8117288054694580748428)) (node (lf 166029477330958) (lf 68726792478765) (lf 166029477330958) (lf 166029477330958)) (node (lf 12685090993) (lf 25636634718) (lf 12685090993) (lf 12685090993))) (node (node (lf 5570453523) (lf 7852433491) (lf 3539297) (lf 5570453523)) (node (lf 6509830161) (lf 123709823778976) (lf 1835104) (lf 6509830161)) (node (lf 1378164161628233746) (lf 13577380161131920359472) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 7047028807) (lf 3457297) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 7305658333200028598407) (lf 1712269) (lf 3522863) (lf 7305658333200028598407)) (node (lf 1253401) (lf 12765570287955624935450) (lf 3252619) (lf 1253401)) (node (lf 6912548903) (lf 66528037642343) (lf 136354072559706) (lf 6912548903)) (node (lf 16711622825) (lf 13724936101522781667380) (lf 16711622825) (lf 16711622825))) (node (node (lf 95118293082253) (lf 53331750412361) (lf 3260741) (lf 95118293082253)) (node (lf 120407060603027) (lf 15101305051) (lf 83572547584016) (lf 120407060603027)) (node (lf 7181000715) (lf 1925227) (lf 7181000715) (lf 7181000715)) (node (lf 12685058205) (lf 2072701) (lf 12685058205) (lf 12685058205))) (node (node (lf 82209907429036952849072140) (lf 1728595) (lf 3359067) (lf 82209907429036952849072140)) (node (lf 1812127759) (lf 6376054863) (lf 133051108442136) (lf 1812127759)) (node (lf 7583703057) (lf 139104396091627) (lf 7583703057) (lf 7583703057)) (node (lf 47834058006599) (lf 8658034801) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 14161207443) (lf 1540282755446358086) (lf 3424615) (lf 14161207443)) (node (lf 10805813401) (lf 194621209362531) (lf 1982578) (lf 10805813401)) (node (lf 7852171315) (lf 132506990739632) (lf 7852171315) (lf 7852171315)) (node (lf 1486237360290619402) (lf 3391773) (lf 1486237360290619402) (lf 1486237360290619402))))) (node (node (node (node (lf 141838208024582) (lf 15772246155) (lf 3473695) (lf 141838208024582)) (node (lf 15944596496403) (lf 16711950551) (lf 3178861) (lf 15944596496403)) (node (lf 10805780625) (lf 1892455) (lf 128656685744206) (lf 10805780625)) (node (lf 12685058227) (lf 1666395641519816786) (lf 12685058227) (lf 12685058227))) (node (node (lf 5033287691) (lf 44535523139655) (lf 3211577) (lf 5033287691)) (node (lf 1269787) (lf 120960977551514) (lf 3219847) (lf 1269787)) (node (lf 1384489) (lf 13282160193960348811304) (lf 133056342933606) (lf 1384489)) (node (lf 172627352436762) (lf 136355885498548) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 5301739535) (lf 53331750363153) (lf 3342667) (lf 5301739535)) (node (lf 85837127663781805736280084) (lf 139103053766813) (lf 123154966773776) (lf 85837127663781805736280084)) (node (lf 7315365933) (lf 1630361895557480490) (lf 7315365933) (lf 7315365933)) (node (lf 139100905971869) (lf 139104664527069) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 114910844559501) (lf 12470512451469814947858) (lf 3244381) (lf 114910844559501)) (node (lf 1288081172219478030) (lf 12986944728738600452128) (lf 128653330300956) (lf 1288081172219478030)) (node (lf 16174686377) (lf 16980517101) (lf 16174686377) (lf 16174686377)) (node (lf 12027736546106405347334) (lf 3293443) (lf 12027736546106405347334) (lf 12027736546106405347334)))) (node (node (node (lf 9799024774) (lf 129207314768011) (lf 3195173) (lf 9799024774)) (node (lf 99516339658901) (lf 16644833494) (lf 3375473) (lf 99516339658901)) (node (lf 434221) (lf 1612345298024710182) (lf 138552290541646) (lf 434221)) (node (lf 9002857885867424759956) (lf 134156727894226) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 11476787339) (lf 12322848423588720590862) (lf 3506491) (lf 11476787339)) (node (lf 50029725442067) (lf 68725987057755) (lf 3359103) (lf 50029725442067)) (node (lf 11879653543) (lf 132506789404841) (lf 136355548954736) (lf 11879653543)) (node (lf 8389107765) (lf 1693423836756607080) (lf 8389107765) (lf 8389107765))) (node (node (lf 647183) (lf 14027448465) (lf 3490127) (lf 647183)) (node (lf 121508719730837) (lf 16980353181) (lf 85772107743256) (lf 121508719730837)) (node (lf 15906250925) (lf 129207784521898) (lf 15906250925) (lf 15906250925)) (node (lf 1515697) (lf 139104597409980) (lf 1515697) (lf 1515697))) (node (node (lf 7674638256168252850312) (lf 119861130453138) (lf 3473761) (lf 7674638256168252850312)) (node (lf 6509830173) (lf 15101305041) (lf 1687630) (lf 6509830173)) (node (lf 1466419) (lf 13577380161132188991568) (lf 1466419) (lf 1466419)) (node (lf 117661570228358) (lf 3514795) (lf 117661570228358) (lf 117661570228358)))) (node (node (node (lf 11208351879) (lf 1663117) (lf 3211559) (lf 11208351879)) (node (lf 117657945956498) (lf 51133398278219) (lf 3424627) (lf 117657945956498)) (node (lf 1482925) (lf 127558852591782) (lf 128657491050586) (lf 1482925)) (node (lf 12416622745) (lf 2007157) (lf 12416622745) (lf 12416622745))) (node (node (lf 13624500363) (lf 114363102445710) (lf 3547567) (lf 13624500363)) (node (lf 221195) (lf 53332555767837) (lf 3473791) (lf 221195)) (node (lf 1400875) (lf 131957033582760) (lf 1400875) (lf 1400875)) (node (lf 68723570810909) (lf 136905641238713) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 113259362508938) (lf 16175079633) (lf 3473751) (lf 113259362508938)) (node (lf 8117414157133615939732) (lf 6376087639) (lf 123155503644696) (lf 8117414157133615939732)) (node (lf 166029074677774) (lf 68727060930605) (lf 166029074677774) (lf 166029074677774)) (node (lf 103366442483872) (lf 8658067577) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 10403094675) (lf 7852499029) (lf 3162467) (lf 10403094675)) (node (lf 18143888220177) (lf 1859683) (lf 1884262) (lf 18143888220177)) (node (lf 133602810945683) (lf 132507057856689) (lf 133602810945683) (lf 133602810945683)) (node (lf 7047094345) (lf 3490065) (lf 7047094345) (lf 7047094345)))) (node (node (node (lf 84122371432583) (lf 1941725) (lf 3178801) (lf 84122371432583)) (node (lf 101715094446217) (lf 12765570287405265141786) (lf 3375481) (lf 101715094446217)) (node (lf 6912532487) (lf 66527500755017) (lf 126458870415456) (lf 6912532487)) (node (lf 16711622809) (lf 13724936103172250435636) (lf 16711622809) (lf 16711622809))) (node (node (lf 10537279629) (lf 62128917192783) (lf 3293509) (lf 10537279629)) (node (lf 120407060603019) (lf 139103322218715) (lf 85771570872336) (lf 120407060603019)) (node (lf 11544125578) (lf 59930564976683) (lf 11544125578) (lf 11544125578)) (node (lf 16980091061) (lf 68727329366109) (lf 16980091061) (lf 16980091061))) (node (node (lf 97316511015053) (lf 63227757764691) (lf 3391835) (lf 97316511015053)) (node (lf 10551960966120767406094) (lf 778327) (lf 1277980) (lf 10551960966120767406094)) (node (lf 11216124826914660876304) (lf 16175177963) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 56630151028807) (lf 8658034785) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 12013756563) (lf 1540282755446358038) (lf 3309929) (lf 12013756563)) (node (lf 123705863938201) (lf 133606435250403) (lf 2031736) (lf 123705863938201)) (node (lf 4094107701) (lf 132506990543024) (lf 4094107701) (lf 4094107701)) (node (lf 1486246157188947978) (lf 3522845) (lf 1486246157188947978) (lf 1486246157188947978))))) (node (node (node (node (lf 1138823) (lf 129207314800843) (lf 3490079) (lf 1138823)) (node (lf 29139004497941) (lf 15101255833) (lf 3244397) (lf 29139004497941)) (node (lf 123705863905425) (lf 57731273482279) (lf 131955220676686) (lf 123705863905425)) (node (lf 16443154611) (lf 1666395641519816754) (lf 16443154611) (lf 16443154611))) (node (node (lf 5033517067) (lf 44535523106831) (lf 3309881) (lf 5033517067)) (node (lf 237595) (lf 120410617757850) (lf 3375485) (lf 237595)) (node (lf 3288670247) (lf 13282196222757367775272) (lf 131957099724906) (lf 3288670247)) (node (lf 172626681348122) (lf 138554908754100) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 122891) (lf 62128917192721) (lf 3359055) (lf 122891)) (node (lf 103914386186389) (lf 16980386013) (lf 126453501706256) (lf 103914386186389)) (node (lf 11879686315) (lf 129758144512202) (lf 11879686315) (lf 11879686315)) (node (lf 139100905906333) (lf 139104664527037) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 114910844690577) (lf 133605361377491) (lf 3318163) (lf 114910844690577)) (node (lf 1318945) (lf 12987084341976450695200) (lf 131951865233436) (lf 1318945)) (node (lf 132503030800529) (lf 139104396091565) (lf 132503030800529) (lf 132503030800529)) (node (lf 127008023109831) (lf 3326211) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 4764917767) (lf 1712331) (lf 3227941) (lf 4764917767)) (node (lf 1237015) (lf 15034138776) (lf 3457393) (lf 1237015)) (node (lf 160532187676712) (lf 128108608643271) (lf 133055269191766) (lf 160532187676712)) (node (lf 1515577) (lf 134156727894194) (lf 1515577) (lf 1515577))) (node (node (lf 13624270987) (lf 12322848423038629232654) (lf 3522875) (lf 13624270987)) (node (lf 1946378251) (lf 53332555816989) (lf 3383707) (lf 1946378251)) (node (lf 15637749927) (lf 136904835915945) (lf 138554706460786) (lf 15637749927)) (node (lf 4094009373) (lf 1693423836756607032) (lf 4094009373) (lf 4094009373))) (node (node (lf 113809185431691) (lf 132506252353743) (lf 3162451) (lf 113809185431691)) (node (lf 121508719730829) (lf 6510338139) (lf 1245208) (lf 121508719730829)) (node (lf 166029477363750) (lf 1941613) (lf 166029477363750) (lf 166029477363750)) (node (lf 1515681) (lf 139104597278908) (lf 1515681) (lf 1515681))) (node (node (lf 7674638256168252833928) (lf 133055269986450) (lf 3490145) (lf 7674638256168252833928)) (node (lf 2214797329) (lf 15101304993) (lf 1753174) (lf 2214797329)) (node (lf 7717953587) (lf 13577380161132188991536) (lf 7717953587) (lf 7717953587)) (node (lf 126458200121478) (lf 3547567) (lf 126458200121478) (lf 126458200121478)))) (node (node (node (lf 13355835527) (lf 1810641) (lf 3359023) (lf 13355835527)) (node (lf 117657945956486) (lf 12765570287955625001034) (lf 3277173) (lf 117657945956486)) (node (lf 12081004712) (lf 127008761233574) (lf 131956025983066) (lf 12081004712)) (node (lf 16711622837) (lf 68727597867123) (lf 16711622837) (lf 16711622837))) (node (node (lf 1155085) (lf 113813011087502) (lf 3178821) (lf 1155085)) (node (lf 745499) (lf 68725987057693) (lf 3506559) (lf 745499)) (node (lf 7181017131) (lf 136355080093864) (lf 7181017131) (lf 7181017131)) (node (lf 68723570745373) (lf 16712016057) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 113259362508934) (lf 15101206673) (lf 3490135) (lf 113259362508934)) (node (lf 8117414157133615939724) (lf 6376087631) (lf 126454038577176) (lf 8117414157133615939724)) (node (lf 1450033) (lf 1639378441399517228) (lf 1450033) (lf 1450033)) (node (lf 21743960136) (lf 8658067569) (lf 21743960136) (lf 21743960136))) (node (node (lf 10403111059) (lf 1761367) (lf 3309923) (lf 10403111059)) (node (lf 53328528777241) (lf 63229100089443) (lf 1917034) (lf 53328528777241)) (node (lf 12081062034) (lf 132507057660081) (lf 12081062034) (lf 12081062034)) (node (lf 1663051) (lf 3522833) (lf 1663051) (lf 1663051)))) (node (node (node (lf 92919001391241) (lf 1941645) (lf 3162419) (lf 92919001391241)) (node (lf 12416393365) (lf 120960977617098) (lf 3424633) (lf 12416393365)) (node (lf 1324114368224616454) (lf 66527500754985) (lf 128657893703776) (lf 1324114368224616454)) (node (lf 4093992987) (lf 139104933028083) (lf 4093992987) (lf 4093992987))) (node (node (lf 1171471) (lf 53331750412305) (lf 3342661) (lf 1171471)) (node (lf 85772310036618) (lf 123709890977949) (lf 1179664) (lf 85772310036618)) (node (lf 7315234859) (lf 1630362445917470794) (lf 7315234859) (lf 7315234859)) (node (lf 12684992669) (lf 14020102025498824900668) (lf 12684992669) (lf 12684992669))) (node (node (lf 97316511015049) (lf 63228026216531) (lf 3473755) (lf 97316511015049)) (node (lf 1288081172622163990) (lf 778319) (lf 113260167282716) (lf 1288081172622163990)) (node (lf 11879686289) (lf 132507057873069) (lf 11879686289) (lf 11879686289)) (node (lf 56630687948871) (lf 8657969249) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 14161240211) (lf 1540282755446259734) (lf 3359083) (lf 14161240211)) (node (lf 10805813393) (lf 15705358563) (lf 2064508) (lf 10805813393)) (node (lf 7852204085) (lf 132506722107568) (lf 7852204085) (lf 7852204085)) (node (lf 14698537163) (lf 3359007) (lf 14698537163) (lf 14698537163))))) (node (node (node (node (lf 1204359) (lf 120410416439435) (lf 3522847) (lf 1204359)) (node (lf 46731190542357) (lf 16711868569) (lf 3342701) (lf 46731190542357)) (node (lf 15100813465) (lf 1612345848116297798) (lf 133054732320846) (lf 15100813465)) (node (lf 16443220149) (lf 1666395641519685682) (lf 16443220149) (lf 16443220149))) (node (node (lf 11476770955) (lf 12322848423588720623686) (lf 3359035) (lf 11476770955)) (node (lf 6107144219) (lf 1810525) (lf 3391869) (lf 6107144219)) (node (lf 7046766631) (lf 13282196226605859799080) (lf 136355146301546) (lf 7046766631)) (node (lf 1548349) (lf 138555110105268) (lf 1548349) (lf 1548349))) (node (node (lf 5301723147) (lf 15101206735) (lf 3408207) (lf 5301723147)) (node (lf 103914386186381) (lf 15101304989) (lf 128652524994576) (lf 103914386186381)) (node (lf 12684992683) (lf 129758144512170) (lf 12684992683) (lf 12684992683)) (node (lf 1548465) (lf 139104664395965) (lf 1548465) (lf 1548465))) (node (node (lf 6493974569610265067656) (lf 133605092909203) (lf 3375457) (lf 6493974569610265067656)) (node (lf 2214830105) (lf 106390194929471084095471648) (lf 133051376877596) (lf 2214830105)) (node (lf 16174686353) (lf 16175177901) (lf 16174686353) (lf 16174686353)) (node (lf 127008023044231) (lf 3350935) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 13355786375) (lf 1810635) (lf 3309861) (lf 13355786375)) (node (lf 5838675991) (lf 16644833432) (lf 3482023) (lf 5838675991)) (node (lf 1417385) (lf 127558852821190) (lf 123159932829786) (lf 1417385)) (node (lf 66524279119897) (lf 134156727763122) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 11476885643) (lf 114363102478534) (lf 3309885) (lf 11476885643)) (node (lf 6107144219) (lf 68725718605853) (lf 3408255) (lf 6107144219)) (node (lf 15637815465) (lf 136905372803241) (lf 15637815465) (lf 15637815465)) (node (lf 8389107757) (lf 1693423836756508728) (lf 8389107757) (lf 8389107757))) (node (node (lf 113809185431687) (lf 123709085573265) (lf 3277139) (lf 113809185431687)) (node (lf 6936696433977169445004) (lf 6510338127) (lf 113259898847256) (lf 6936696433977169445004)) (node (lf 166029477363726) (lf 68727060930667) (lf 166029477363726) (lf 166029477363726)) (node (lf 1450145) (lf 139104060407996) (lf 1450145) (lf 1450145))) (node (node (lf 3422740499) (lf 6241820755) (lf 3514795) (lf 3422740499)) (node (lf 6509830169) (lf 15101206689) (lf 1785946) (lf 6509830169)) (node (lf 7717937171) (lf 13577380161132188794928) (lf 7717937171) (lf 7717937171)) (node (lf 5436416071) (lf 3383707) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 13356032135) (lf 1941713) (lf 3457327) (lf 13356032135)) (node (lf 117657878806662) (lf 12765570287955625000986) (lf 3309941) (lf 117657878806662)) (node (lf 1368103) (lf 1908841) (lf 133055537627226) (lf 1368103)) (node (lf 12416524441) (lf 66528306159669) (lf 12416524441) (lf 12416524441))) (node (node (lf 86321394720907) (lf 1712209) (lf 3227973) (lf 86321394720907)) (node (lf 6107127827) (lf 12839492372788973043740) (lf 3539327) (lf 6107127827)) (node (lf 876587) (lf 136355549880488) (lf 876587) (lf 876587)) (node (lf 11658900734476825231388) (lf 136905574121656) (lf 11658900734476825231388) (lf 11658900734476825231388))) (node (node (lf 1187857) (lf 16174948497) (lf 3539287) (lf 1187857)) (node (lf 8117414157133615890572) (lf 778331) (lf 131951596797976) (lf 8117414157133615890572)) (node (lf 3288702993) (lf 1639378441600868396) (lf 3288702993) (lf 3288702993)) (node (lf 1630279) (lf 8658067553) (lf 1630279) (lf 1630279))) (node (node (lf 12013723795) (lf 47834326425623) (lf 3342691) (lf 12013723795)) (node (lf 88521223381137) (lf 194620672491619) (lf 1966192) (lf 88521223381137)) (node (lf 4094074931) (lf 132506990739664) (lf 4094074931) (lf 4094074931)) (node (lf 58829979639883) (lf 3375389) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 92369178402950) (lf 1062970472298791052) (lf 3309875) (lf 92369178402950)) (node (lf 12416393353) (lf 990912328639266970) (lf 3449251) (lf 12416393353)) (node (lf 11275657350) (lf 66528037642313) (lf 131956428636256) (lf 11275657350)) (node (lf 172627352502314) (lf 139104664576181) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 139279) (lf 62127843434513) (lf 3162439) (lf 139279)) (node (lf 119857170497674) (lf 16980353243) (lf 113259361976336) (lf 119857170497674)) (node (lf 4094042157) (lf 1630362445917470762) (lf 4094042157) (lf 4094042157)) (node (lf 16980091053) (lf 14020102025498824769596) (lf 16980091053) (lf 16980091053))) (node (node (lf 114910844559503) (lf 63227757748243) (lf 3490139) (lf 114910844559503)) (node (lf 1288081172622163982) (lf 1843297) (lf 119857237147676) (lf 1288081172622163982)) (node (lf 16174686381) (lf 16980484331) (lf 16174686381) (lf 16174686381)) (node (lf 47834057990151) (lf 3162371) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 14161436819) (lf 14430134471) (lf 3391851) (lf 14161436819)) (node (lf 123705863938193) (lf 16242229475) (lf 119860592590926) (lf 123705863938193)) (node (lf 7852236853) (lf 1990771) (lf 7852236853) (lf 7852236853)) (node (lf 15772278987) (lf 3408159) (lf 15772278987) (lf 15772278987))))))
set_option maxRecDepth 65536 in
private def p2208230 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff2297c03f029d 0xc6429043fd895a 0x92c11845318a36 0x127624f849c8a67) (w 0x105229ac2fb061d 0xc641d54415895a 0x14e61fe84668a6f 0xfbe1f784ab07a1)) (q (w 0x119c255c4ad0955 0x14f6174853b87a2 0x126a213c4ad084d 0x14fe1e884ab8956) (w 0x8ca2a0c12d066d 0x12b42454543841a 0x151e1f684068a8b 0x122a1f9c46f07e5))) (q (q (w 0x12d41e84415882a 0xf441f684b6896b 0x123c2014407880e 0x2d406f4549882e) (w 0x8d62a182348a97 0x10722a1c137029d 0x4340b884090942 0x15262a480de883b)) (q (w 0xbc20c0c18102e9 0x11b22a6c2a3041a 0x123c224454f88de 0x112a2a8c4b30893) (w 0x12b422c444b88de 0x10ae1f5842a88b3 0xffc214c4a90851 0x10ae215845e8aa7)))) (q (q (q (w 0x10440ea83e70879 0x155e0f2822e8aab 0xbc2258c4b107a1 0x156e1628559848e) (w 0x105a2aec1fd0545 0x5ac0d0441787d2 0x114624f84508abf 0x10622b0c27d0802)) (q (w 0x12a4253441987da 0xfae1f584048ac7 0x1016275855b09f9 0x75206dc56101b5) (w 0xf9c2084565886a 0xe741c643e7821a 0x159e25684448823 0x12a422d456988ce))) (q (q (w 0x15b622484028ad7 0xf4c290456f8456 0xf74290457187ae 0xd8c1bd457387b2) (w 0x13c41ed84fa8aeb 0x15862b080e08aef 0x14aa2bcc40701c1 0x15ce2b9851f07b6)) (q (w 0x11f21f4c3e90919 0x4dc0d1447d895a 0x127c24944ad8362 0x15ee25083de8927) (w 0x102608680030812 0x2822bec13702a5 0xf7c001457f80ba 0xe541c343df87c2))))) (q (q (q (q (w 0xfb61f6842c87c3 0x10b6015802d0695 0x11122c0c359068d 0xd641e444458a8a) (w 0xb4616884f08a8b 0x12022c1c3930799 0x4dc1a04585891e 0x11fe254847e8b0f)) (q (w 0x67a2c4c34d079d 0x10540a7458b87da 0x10d4250844c882b 0x11062508440889b) (w 0xa922c6c34f0781 0xd3c1b7458f84ca 0x11e624f84788b23 0xddc1bd812f0669))) (q (q (w 0xc2bd8434866b 0x61c1d3443583aa 0x155408643c7878e 0x155612282e8893f) (w 0x12f2248c46f0921 0x14e4172457b807e 0xa9410782a08b27 0xb6c04780dc8b2b)) (q (w 0x166625483fe8b2f 0x4242cdc25505e1 0xf4425583ac8b3b 0xb922cfc3950957) (w 0x154c0d145a18a76 0xde22a9c0a50b2e 0x3c00f45a382c6 0x7e05a80dc801f)))) (q (q (q (w 0x116a2d2c57b01c1 0x29c14c445b8b32 0x86c1bb459983ee 0x1204247845c8b4f) (w 0x37c29c82e88903 0x16ae020823d0b53 0x132a2d6c0a501b9 0xa622d7c4b901d2)) (q (w 0xa411845b18556 0xd7c1a245b38062 0x11b6248846c8b6b 0x1682248c23b06d5) (w 0x101c00f45b7855a 0x16ee25783d08b73 0x16822dec2b50b41 0x12a425745bf8556))) (q (q (w 0x752253c3d1094e 0x12941de443d887a 0x156e083855a895f 0x123c259c4b307a1) (w 0x115623784548b83 0x6942e1c3ed096d 0x14fc29b45c587a2 0x8c400a822e8a6f)) (q (w 0x171e29d82e08a7f 0x7b22e4c1b10341 0x12320f6c22f0a7e 0x9fc117448d8b82) (w 0x10ec23284968b83 0xebc0be81d50732 0x1fc135417d8756 0x10dc0ea4399871a)))))) (q (q (q (q (q (w 0x10de11d85c6875f 0x171e188801703d5 0x150618785410629 0xf220d2c0b50349) (w 0x7fc0f645cb873a 0xae414e45cd848e 0x2d414c45cf8402 0x10ee21d81d48ba3)) (q (w 0xe2c1c88185074d 0x175607785a08ba7 0xc1c1858127064d 0xc2e22681d4824f) (w 0xf42193c46f08bd 0xdda226c1a10b86 0x15441e8445f8652 0x154602080de88df))) (q (q (w 0x15be020856f01bd 0x16c200fc2d7003d 0xf742aa45b1859a 0x16ae16e85aa8aab) (w 0x15ba2dfc2cd0b7d 0xf8c001456f85ba 0xe1f2800287c7 0x4321f2c40b0219)) (q (w 0x103c086440b881a 0x75621c81d4821b 0xfe21e8c4b707a1 0x123c1f843f98952) (w 0xfd621983f487e3 0x11ca1fdc43307f5 0x128421f440d8942 0xf9625183e4881f)))) (q (q (q (w 0xeba205c4990815 0x12240ea43af8932 0xf8e23283e283ab 0xa219c4650875) (w 0x39c2a940038862 0x10e607885aa8863 0x16ea21dc3d70b7d 0x73c1bd443f8ad6)) (q (w 0x111e2b5844688cb 0xbc2239c0af0b91 0x86c1bd4489842e 0x12661b18334891f) (w 0xc6e18d831d093d 0x7b218ec48d06dd 0x15b406f448d83fa 0x72417844a1845a))) (q (q (w 0x60e0c181748947 0xe42254c40701bd 0x3fc17844b785e6 0xbc22a9c2c704aa) (w 0x28c06a456d8202 0x16fe20380dc8b57 0x5ac2e1c259071d 0xd8c0e483ce8b93)) (q (w 0x5ac12c84b68baf 0x17660538596896f 0x8c218ec34f0639 0xe0414b45db83fa) (w 0x10a42b583bf08e6 0x6c41f785bb094a 0x10cc23d4381815e 0x77402080da88e7))))) (q (q (q (q (w 0x165e076859681b7 0xf3a24fc353093d 0x61c1d145dd830e 0x12220c3c3c9079e) (w 0x61a1d1c187058a 0x7041e74489842e 0x98e18582628bbf 0xdea185c1290645)) (q (w 0xf9c243432382ce 0x121e17d85d287cf 0xeb22e9c2fb0689 0xada185c3ab0616) (w 0x98215bc3af08c6 0x1c61c2838300e2 0x9861ad82010689 0x7ea1d6c1b90229))) (q (q (w 0x8e11582270046 0xafc113c363030d 0x89e1bf8226875f 0x5d2231c1470275) (w 0x83c2e945e1830a 0xa8c03e826c8bc7 0xae410085cf04db 0x179612982f08b9f)) (q (w 0xcf2192c4730649 0x5c08f43bb8776 0x168200bc311061e 0xac41704473854e) (w 0x17a61ad83768bcf 0xf3a136c26d0539 0x17b60e085eb86be 0x14f2239c0eb08e5)))) (q (q (q (w 0xeec03845ef8476 0x49e09381dd0446 0xe0a1ddc2010b69 0xf3a2dac4b10926) (w 0x94c2f441c5838a 0x17c601c80668bd3 0x9b21ccc3990715 0x17d615f85f383fa)) (q (w 0xe6a0a4c1490275 0xe261c1838902f2 0xa8a2fbc3610795 0x340f145f98582) (w 0x61a0f1c27b04f2 0xac11845fb86be 0x17f6104834b0057 0x15022ffc395077d))) (q (q (w 0xc9c14c454185f6 0x180e05a8601896a 0x152a302c1ff0a65 0xcac2d145938b26) (w 0x182621984968c0f 0x1572305c03d0bb5 0xca400b455d8146 0x8d60f282348c1b)) (q (w 0x8c2307c211079d 0x18241c4461183fe 0x11b623683708c13 0x9e2309c25d04f5) (w 0x91c2b6461584ba 0x10ae21581a28c2f 0xf2a2fdc2c50bf5 0xe841e546198436))))))) (q (q (q (q (q (q (w 0x187616282f08c37 0x7b230fc3ed0345 0x83c10d862188be 0x1896106826c8c47) (w 0xd8c1e483b106ed 0xe961d283b68c4f 0xa5a097c12f066d 0xc8424f4629815e)) (q (w 0x2cc0014321863e 0x14e42a540038162 0xa8c03e829c893f 0x158604785608a73) (w 0x35a1d6c1bd0759 0x2a039c0d500e6 0x12b2315c04f009a 0x65c08a44ad815e))) (q (q (w 0xb5c06f462d8326 0x86c1a4462f814e 0x14602882308c63 0x45e20c811702a1) (w 0x5462c881370829 0xe2a20ac2150545 0xef22f0c3910bc2 0x6141c8435186a2)) (q (w 0xe420c2c2650716 0x616132818502ea 0xc3c18a812d023d 0xd2c0a48344825b) (w 0x105620a82308293 0x1022319c1e50259 0xf32204c11b0232 0x10640a646198c32)))) (q (q (q (w 0x4c00a8314829b 0x2ac04180c2862b 0xd1c108834a8107 0x15be11f856e8157) (w 0x17f4096827f03d5 0xd6c199813b000a 0x5d40898111042e 0x4ea199c07f0156)) (q (w 0xccc31ac3450406 0x5d40c08113076e 0xe341c5807f0156 0x12c01f84be80ff) (w 0xcce02585788303 0xdaa31bc0a509b9 0xf74248436b87aa 0x162e2c583d08923))) (q (q (w 0xdf2223c4470451 0xc4231cc379042e 0x11dc17c463b85f6 0x11de0fb822885f3) (w 0xb1c178821901ad 0x18fe17a84f28c7b 0xb9a2e1c3930b85 0x17742a246418476)) (q (w 0x8541e7454586b2 0x190e0af837a8bbb 0xa62322c199076d 0x4dc19f464783ee) (w 0x43c19b80168c93 0x7ac003826a8c97 0x1936004817483d7 0x1802327c031017d))))) (q (q (q (q (w 0xcbc31c4601815e 0x11be1ee846e8ca3 0x7ec20b8025029d 0x159415584410966) (w 0xf7429d85e705c2 0x11bc114822b03b2 0xc92012c23b059e 0xc7401241d983b2)) (q (w 0x16241b740258476 0xfbc21b848b054e 0x12c01284fd0476 0x8c403a857e804b) (w 0x16cc160820f017e 0xec06780d7042a 0x9427540bf83a6 0x4541ee808b017e))) (q (q (w 0x59c0ae816109ee 0x71c0e581cf02aa 0xb8c24f84ee804b 0x100a0fdc2a70582) (w 0xd406f805907e2 0x7ec06980d70146 0x874310431d81e2 0x188c06b421d8426)) (q (w 0x8f427b84eb043a 0xb44143831d048a 0x13aa10ec28909e2 0x91411e84f70c42) (w 0xa1c107821b03f6 0xa2427880f105a2 0xc760af811483f7 0xd406a432582c6)))) (q (q (q (w 0xfd406f80590146 0x9142aa84710a8e 0x22c0fd832509ee 0x15ec25e80f1043a) (w 0x71c0e78155004a 0x13c4168828709da 0x3ac2db41fb8512 0x13ac1098230843b)) (q (w 0xf4025857b00d2 0x13d42f584fc80d3 0xb9409b82a7056a 0xff420b8467029e) (w 0x3ac05280df0806 0x12c2ed84ea87e3 0x87427783f1007a 0xd8c30d8324843b))) (q (q (w 0xf5c1ee84fd09ee 0x13c40fd84db043a 0x71c0aa828905a2 0x13c42d884fc83f7) (w 0x804178862709de 0xd6c1a481f5041e 0x53c099813709ea 0xffc201856b082e)) (q (w 0x5540b3857b01be 0x133407380a5039e 0x3c119421d83f6 0x15ec03484eb02c2) (w 0x3e0e7803d0096 0x18c2034c3dd07e1 0x1a427882f1041e 0x53c099813709ea)))))) (q (q (q (q (q (w 0x13dc06f8403082e 0x55405280e7043a 0x3c26681c7039e 0xb1c178406983f6) (w 0x13bc1eb8592843b 0xa9c16582c109fa 0x13dc11d84ea87eb 0x2ec005835b0a7e)) (q (w 0x80415185390692 0x11bc15584ee88df 0x13f41eb82e905ca 0x4cc09b84f50bd6) (w 0xff420b8467029e 0x84c06a43fd8806 0x152c05184ef0546 0x3bc1fa83fd01be))) (q (q (w 0x1a426d821d09e2 0x71c0e78155001e 0x13b2034c1fb099a 0xb4416d81fb8506) (w 0x13d4099834887eb 0x1644237c14f07fb 0x100c1ea83e9082e 0xf3c07685a509fa)) (q (w 0x85c25e808f09ee 0x13340c08253041a 0xfd414482470b3a 0x16a224fc215046e) (w 0x9405184bd01e2 0xf5c1f884db01aa 0x85c14683cf09fa 0x71c0e781550432)))) (q (q (q (w 0x13c42768215046e 0xfd403484ed093e 0x136a012c155038e 0x92c275428d814a) (w 0x9424fc04b0af6 0x136a012c3f500d2 0x127c1f880df0b56 0xf5c17484710a8e)) (q (w 0x13c407783cf09fa 0xa0c2668219042e 0x8dc10a8025050e 0x73c0aa83f500d2) (w 0x35426d4025838e 0x35605180a500d3 0x13bc26d82c101a5 0x37c2a580a3014a))) (q (q (w 0x294153806887e3 0x37c17380350146 0xfcc1f5854f00b2 0x12f41228035896a) (w 0x45202cc3d90af6 0x162034c15d02c2 0x1a419284f702aa 0x57615e854c80b3)) (q (w 0x28c05284ef09b6 0x13c420380df0a96 0xf640e381cf00b2 0x9427d832509ee) (w 0xc4a02cc0690af6 0x77427983d1022e 0x13b4275822b03ae 0x4bc1428237048e))))) (q (q (q (q (w 0x12d422582c705e2 0x3a427884cd09b6 0x55402c80f101da 0xc9427b83d9039e) (w 0x12f42bd802509f6 0xae42ac405980d2 0xb7416b84eb09de 0x101c317411785a2)) (q (w 0x13bc26d83d301ce 0x1334007821d09fa 0x13ec14282c50572 0x3e0e78117004a) (w 0xfb42e984ad09e9 0xf4c1c083d109f2 0x7b420284db09de 0x83c10e82b90436))) (q (q (w 0x3c11082a709f6 0x3e0e78117004a 0xf440fb841908dd 0x136c27e83d30c02) (w 0x83c10e82c50436 0x13ac02582b909de 0x9427d8155001e 0x3e15381cf022e)) (q (w 0x4be129825502d1 0x13aa007c215001d 0x8c427541618096 0x62a12ac03d0096) (w 0xefc040816b0726 0x10a42b180c30342 0xb92040c1b107f2 0x13c415381cf022e)))) (q (q (q (w 0x14ec012800f0aee 0x3c2bb81cf022e 0xa9c21b418b804a 0x22c27b80bf09d6) (w 0x12f426684db02ce 0x62c07880ef01d6 0x72c00784f10aee 0x45c02c8025038e)) (q (w 0x14fc028400f839e 0x1cc0fe864e80a3 0x13ac2d980510426 0xbc427884bd0872) (w 0x22c14740518146 0x35c01d805080e7 0x1640e3807301a6 0x3c1788577022e))) (q (q (w 0xb92028c025039e 0x1ce15a808108d2 0x72c0c483cd09fa 0x15dc08b8059038e) (w 0x13c407580a5004a 0x2060e7800f05e2 0x1ce07580a500e5 0x95425a83eb07e1)) (q (w 0x1cc27e83cf0422 0x14426d80eb0102 0x45c02c81c70396 0x3c178857709e2) (w 0xff2028c025039e 0x8a41a6813703ea 0x105c224836f029e 0x13dc1ec84b307d2)))))))) (q (q (q (q (q (q (q (w 0x9427d815502ce 0x14411b81cf022e 0x4bc27840738096 0x164089811101e2) (w 0x20602881cf022e 0x45c254821901a9 0xf3c27e83d30102 0x1cc25e816906ea)) (q (w 0x9427d81c70096 0x45c02c81130222 0x3e028800f039e 0x93427885770069) (w 0x55425e81690102 0x44c0888025038e 0x8dc0e7811700b2 0x92c00784eb00a2))) (q (q (w 0x127c00784eb00a2 0x85c2ee400f80a2 0xd616b85d0804b 0x1632028c3d30bfd) (w 0xb4c309405987aa 0x20616a859880e7 0x152a05fc2dd0aa1 0x39c2ec40d385ae)) (q (w 0x45e1ee864081ab 0x14da097c1dd03b1 0xf4c2cf418987b2 0x71e1ee84368317) (w 0x36a0ecc2db0ac1 0x1402a40db85b2 0x1c04a400580a6 0xb4c30a40538126)))) (q (q (q (w 0x24e167811680ab 0x54204ac2cf038d 0xe9c1c6411787aa 0x71e15382a082a3) (w 0x84e29a82fb0b8d 0xc2212ac31909ed 0xcdc18842cf85ea 0xf94211819085a7)) (q (w 0xc4e31a83468613 0x432192c4810685 0xe5427d4347836a 0x71e12c81c686df) (w 0xdd61e984a700a1 0xe0614b85c3077d 0x12d41f78327094a 0x66419683a4874f))) (q (q (w 0x19140ca8114865b 0xae416843a5876e 0xedc1e28378879b 0xcbc012837c878b) (w 0x17741bd43f182c6 0xdcc1db43f386c6 0x29426f43738796 0xfe606f80d307eb)) (q (w 0x4521b9c37307e5 0x57c1f883730742 0x6fc08a437387e6 0xfc61b983a18376) (w 0x143a1dbc39d076d 0xfd21fec50103ee 0xcbc1e243f5816a 0x58e1b983f102c6))))) (q (q (q (q (w 0x58c0e883b506f1 0xdce1d983ca83a3 0x7441b981cb06f1 0xd9408a41cb82c6) (w 0x72c0b18199032a 0x656021850682c7 0x14f20e5c13709e9 0x23c27641d187b6)) (q (w 0x11dc2754373899a 0x3bc261437989ea 0x7d41a043b381da 0x5341e843b5869a) (w 0xf16128837c829b 0x12821e5c2650b29 0xf5425943f185ba 0x10de2a184f48847))) (q (q (w 0x8aa21cc34f0c91 0x10ac14c446983ba 0x11be15884328857 0xcfa21ec2b10879) (w 0x2cc1ef44778b0a 0xd3c23b84228903 0x129e30f83d08943 0x12a61ad81ff0691)) (q (w 0xa62111c223060d 0xe0219dc3c10676 0x15321c0c5630ad6 0x123215ec2bd0202) (w 0x9417843c1848e 0x14de20380be895b 0xf160b383170789 0xbc2240c0b10901)))) (q (q (q (w 0xa241b9453b8572 0x153609b858a8a97 0xe12206c40d05ed 0x11d408682f7072e) (w 0x12402283e2821b 0x15461ac837a870b 0xe021d1c2bb0745 0x10521c0c2ab016a)) (q (w 0xd2e1a5842d005e 0xe0605a855f0701 0xd22216c1f70069 0xdea0a2c1450296) (w 0x4dc0cf414b86ce 0xd5e1f38356833f 0xbd42dd847f0685 0x76e0ed830687cf))) (q (q (w 0x161a2aac04b01a5 0x4142cd455f83ee 0x158601c80d6820b 0x944197816506f9) (w 0x23c02580e086fb 0x8ec23680928ac7 0x15fe0b5844c88db 0x161e27f80af09b9)) (q (w 0x149a2c4c03b01a1 0x96c21a458b826e 0x69609b81a4886b 0xc9609b83250069) (w 0x14a429281630a4d 0x12c07583f88a53 0x12ea1fcc4ff09be 0x18622c6c0eb01e2)))))) (q (q (q (q (q (w 0x47c16945918376 0x164e09b852485a7 0x44e088811302d1 0x132a0b4c0e909c1) (w 0x1452265c0ef01d6 0x3bc25c45958aaa 0x3d426e44b981e2 0x3d42724599899e)) (q (w 0x8140a4459b89ae 0xccc31b85be8b3f 0x16a6139817c8b4b 0x17da2d5c3590625) (w 0x9042d445b3837e 0x7442d081890936 0x53a0e8c31907de 0x65426445498a92))) (q (q (w 0x11a616c8468832b 0x158a196c1110659 0xb7419942d985b2 0x14de16e85368667) (w 0x191a166c2cd0701 0xf7423642d585aa 0xb361eb82cc8703 0x12ea236c08f0b59)) (q (w 0x189417844bb81da 0x16bc07384ba8ac7 0x45e11f81168977 0x5a62c681690985) (w 0x11640d085c90c51 0x56408b44c3884e 0x1636132829c822f 0x16a626c80e709cd)))) (q (q (q (w 0x4722b7c0a50add 0xf9420e84130002 0x54c09f8177024a 0x4dc2a181a50346) (w 0xffc2018429082e 0xb141e74001816a 0x4960b581a4823b 0x13fa09fc0bb0bf1)) (q (w 0x3dc06741538b72 0xae019802a819f 0x1ee03d807d0721 0x10d203ec1fd053d) (w 0x844136416b84be 0xa7e10d833484bf 0x13aa1f2c2830911 0x170414e42dd85ba))) (q (q (w 0x13b2201c2dd03fa 0xb44123840305b6 0xb5c27742d185ba 0x1792168c2d105af) (w 0x84423242db88ca 0xb5c1e682d085bb 0x45e021811685a3 0x2a605480ad07bd)) (q (w 0xca4188812b0ca1 0xf5429540ad8c1a 0x104260412b87a6 0x54c16885b90af2) (w 0x2d414b415385a2 0xecc269429785a2 0x6c425342d78972 0x13742c3813707a6))))) (q (q (q (q (w 0xb44281850b0a12 0x2bc0d8842a8623 0x13bc0fb83b385a2 0x67402c43cd89b6) (w 0xc9c252834105aa 0x108c25a83ef0b0a 0x166168834f07aa 0xe9a0cec42d0a29)) (q (w 0x178a201c2d10afe 0xf4c2dd44138436 0x4dc2b583b309d2 0xb4405a81f705aa) (w 0x6c41e984028767 0x2d41d984e30a4e 0xd0c25b82948767 0x109c0fb8137033e))) (q (q (w 0x67e168847d08b2 0x123a20bc1f70855 0x10fc16a441d842a 0x2d4211c5010a3a) (w 0xb442d0442785a2 0x109e1538427085b 0x1072211c2d10845 0x116625f843582ce)) (q (w 0x15ac16a8435098d 0xb4405a82a70b76 0x109c21180f108b2 0xa7a211c0b5054e) (w 0x151c2aa429f842a 0x140428e82d508c2 0x1072213c0b5054e 0x16222cc20f028a)))) (q (q (q (w 0x2bc201405983ee 0x1640ce44038362 0x14942c9841680b3 0x10a4166419d85a2) (w 0xfb4092838c859b 0xb54192846105e6 0x872092c0b503ee 0x4dc1e6421d8202)) (q (w 0x104c18883b30a26 0x136a188c283054e 0xcd409543258806 0xc4410d84ef064a) (w 0xa9c1758283058e 0x7dc15386028257 0xc4616885010a3a 0xa1c21a82d7084d))) (q (q (w 0xc441ea85710a3e 0xf5c21143118a1e 0x1492192c12b0622 0x16ec04a856b00b2) (w 0x13ac19282d107ae 0x166153812b0622 0x145407883230981 0x16427f80950b42)) (q (w 0xf5c10d8215054e 0x166168812b0622 0xa9c21a82d70b41 0x25427b42d785a2) (w 0x25428a431189d6 0x13c419a8310864b 0xe3609584f08623 0xece16885d5099d))))))) (q (q (q (q (q (q (w 0x168404a80ef09ad 0xf5c1d982d705a2 0xc441c682a7050e 0x4ac10a821b0826) (w 0x143a02cc059054e 0x16427e412b8aaa 0xb5e16883ee80b3 0xd2040c08109c1)) (q (w 0xb9401ac51d07fa 0x16ec25a856b0a9e 0x10fc01a431185a2 0x10fc314403585a2) (w 0x14021c6c2d109c2 0xece28e850f024a 0x14641fc83db080d 0xecc18883cd85a2))) (q (q (w 0x142409285288623 0x10d40b4412587b6 0xecc1e681250622 0x4961b483b9054e) (w 0xc46303831d0839 0x4dc2c583db0a39 0xf0c1cf8310863b 0xc442ee83348623)) (q (w 0x682188c3c3078e 0x104c14f41a1816a 0x14740408500853f 0xa9c2dd82c50ad6) (w 0xa9c01a408185a2 0x48c3218114806b 0x16141cf855f06ae 0x6b40d4845d0c32)))) (q (q (q (w 0x2bc21582d5034e 0x138418e83fd0436 0x85416285010a3a 0x1641dc82a70102) (w 0x16416582d106d2 0xb142b980348103 0x76a01ac0590102 0x11e41c5817d05e6)) (q (w 0x12c41c982710936 0x14c412c818907de 0xa9c209838d0a36 0x15cc29083b906fe) (w 0xb14280829f0a3e 0xb2c1688059006a 0xc44092403580b2 0x20601a82df00b2))) (q (q (w 0x1374092c09509c9 0x15cc16885a101d6 0xa9c040817d85be 0x20602c82cb006a) (w 0xd4153829f02f9 0xd602c82cb0102 0x146428783db08e5 0x16401a82c509be)) (q (w 0xd602c82cb05a2 0xff405781370855 0xb44141851d09c2 0x67c2c381a28103) (w 0x4dc238846707da 0x140c2cc82e502fb 0x2bc261419f85a2 0x119c0be84e30353))))) (q (q (q (q (w 0x8ec2cd417d85a2 0xb440cf82e505c2 0x1394057819c833f 0x5f40cf83dd0a0a) (w 0xa1c153808102c6 0x1641ce8619034e 0x58c1924081806a 0xa9c04084ff0a1e)) (q (w 0xb2c02c80350506 0x130c26e408180b2 0x6a20bec2d10b0e 0x172414b419d85a2) (w 0xffc214856b0342 0x138428080e70256 0x492095c39d09a6 0xa5a092c17d033a))) (q (q (w 0xffc043856b04c6 0x165411c80c30106 0xf7428284e509ae 0x132c05a82e505c6) (w 0xdfc09283f708ce 0x9d40b1812b05a2 0x69c143839d0506 0x78405480c28107)) (q (w 0x11042058023010a 0x5041aa8483090a 0xfa418b84910702 0x11ac1db83fb0ace) (w 0x48c0cc847108ce 0x145408a823b0126 0x3d40b185b30376 0x143c26884df0a22)))) (q (q (q (w 0x18640d3808309fe 0xa0c1dc82a70826 0xd41438059073a 0xb2c16880810672) (w 0x111c14a402380b2 0x37201ac2d103ee 0xb44070405985a2 0x20e16882788103)) (q (w 0xb92042c2d105d1 0xb4406f408785a2 0x2a616880e28127 0xb9a061c2d10531) (w 0xb4413e40dd85a2 0x386168827a81bf 0x8a2071c2d10535 0xb44115412585a2))) (q (q (w 0x506168822c8257 0x62a0bec2d10af1 0xb44255418b85a2 0x67616883d08333) (w 0x16ea0cfc2d10961 0xb4425a41a185a2 0x6b616884b28353 0x16fa0edc2d10b89)) (q (w 0xb440f141e185a2 0x8a6168853c83c7 0x622115c2d10b69 0xb441bc418985a2) (w 0x98e1688374845b 0xe9a138c2d10899 0xb44250427985a2 0x9f6168833a84f7)))))) (q (q (q (q (q (w 0xf9a14ac2d10a99 0xb440a6429785a2 0xa6616884a6829b 0x15220e8c2d103a1) (w 0xb44236429b85a2 0xb5616885a4853f 0x17ba170c2d10b79 0xb442dc42e385a2)) (q (w 0x7d422d80c285a3 0x29c28681ed01aa 0x9341418622814f 0x75c01e81d88187) (w 0x934108822f0462 0xabc05340d581ca 0x58c080852d09ce 0x35422f848d0a2e))) (q (q (w 0xbc4286828909b2 0x29e12680c30506 0xca418785e90601 0x76406d81d70a46) (w 0x141c08484c90082 0x41c26c808f014e 0xa0c28640c3814a 0x35407280c281ab)) (q (w 0x6540ee81d88187 0x13640b3845f0a46 0xbc4144848f0436 0x30c05380d50a0e) (w 0x30414485a8814f 0x87427340a7814e 0xe92053c253014e 0xd9c1ad82fd0652)))) (q (q (q (w 0x35622a80de8187 0x80c10f80270691 0x1402980190016 0x8408a81730242) (w 0x17340f4816702be 0x117c1bb82fd065e 0xe2c12980c306f6 0x161448283071e)) (q (w 0x135426280ed05b1 0xd240fa814103ba 0x11240a7813309d6 0x115c22984190a8e) (w 0xdcc276818101c2 0x554144828302ce 0xbf42e6835b06f6 0xe9200cc2530506))) (q (q (w 0x6422f832906ce 0x66002825904a6 0x162010c2dd05e1 0xdcc07084570a8e) (w 0x8415180a309da 0x96414482f101ca 0xa0c00c8399000a 0x73c2f2400584a6)) (q (w 0x1600283b10c72 0xdea00cc15f0295 0x29a010c35d028a 0x3c2474005800a) (w 0x158a002c00505d6 0x72414180278572 0xbb412f837a80a7 0x9a02cc1d305de))))) (q (q (q (q (w 0x14c1418059039e 0x1792013c00506fe 0x9c0e680538572 0x1144039402789de) (w 0x394002801f0802 0x41c13a802706e6 0x104040401f83f6 0x1060528092804f)) (q (w 0x6a202cc21501a1 0x854036408187d6 0x18e03180d6814f 0xcda061c2c90959) (w 0x4dc0ed40db8222 0x4860ac852e8213 0x94c2f4832b0931 0x50c09e81a28283))) (q (q (w 0x50e1b281c4827b 0x17720a2c03f0125 0x8341a2414b86b2 0x11640a383ce829f) (w 0x6b20a3c3650b02 0xabc201419587d2 0x736128837a838b 0x17920e7c2c70b11)) (q (w 0x95c03641d9858e 0x16140d641db8076 0xf5416b84ae83d3 0x92c2ed41ed869e) (w 0x37612280dc83f7 0x762101c2c50209 0x112c0d441d981f6 0x9740fb80e2843b)))) (q (q (q (w 0x38e27784eb09ea 0x6a2117c215045d 0x9360ee80d581aa 0x8c216cc2430ac9) (w 0x7a41a1420f841e 0xb7602a84ee83d3 0x10b2172c2b90209 0x40406142e7855a)) (q (w 0xba604080928187 0x177a176c2050695 0xfc14d42ef8586 0xb2407d82f0807f) (w 0x18e03280628537 0x382032c10300d9 0x67c228842d038e 0x20604080d28207))) (q (q (w 0x10c20e3c23f0255 0x29401f41338266 0x8fe1ce838a807f 0x37214fc0e7053d) (w 0x3fc0e740dd87ba 0x73e10d825e81ff 0xb8210dc2890bf5 0xf74171425f87ae)) (q (w 0xb8e17583e485c3 0xbae31983150469 0x4ea188c1af06a1 0x5ec1a3431d8c9a) (w 0x4fe103813e864b 0xa8c017835f0691 0x118c1a4402f8416 0xbc100835f079e))))))))) (q (q (q (q (q (q (q (q (w 0x8542d3402f857e 0x21411c843c8417 0xca4105432b810e 0x11a422283708417) (w 0x7dc09243198632 0x7de1a7836a824b 0xfac27580bf0979 0x4dc14c40bf8352)) (q (w 0xcbe05a84ee8653 0x13d219ac58f0045 0xaac01a43378c7e 0x6560ca8370806b) (w 0xd220a4c1ff0291 0x432015c2090056 0x175c2f2410d8866 0x7fc010813a8413))) (q (q (w 0xa02010c2490952 0xe2c1c7830d00ee 0xbb42cf40778762 0xc360fa85b08277) (w 0x154219dc1070ab1 0x3b4013414b8296 0x94c1ad82da804f 0xd160d8826285b7)) (q (w 0x9821a3c39503d9 0xaa42b2434b85f6 0xb3616684f886a3 0xd5627b83dd09e1) (w 0x12f427a8137007d 0xf5427b403f89b6 0xf6427d435789fa 0xf5c27e435989ee)))) (q (q (q (w 0xf4c27d436589e2 0xdae00f836789fa 0x3c1ac82530ae9 0xdd60b1857686e3) (w 0xd941b5841d0bc9 0xbe617c833e86d7 0x13e219fc00f06d5 0xb1419f436b8722)) (q (w 0xcfa104c33f0412 0xfca104c20906ea 0xb142ce415f82be 0x304074803e867f) (w 0x82427b84bd02b2 0xfc06184da807f 0x30e1048355067e 0xd5426d833f007d))) (q (q (w 0xfe06181c10412 0xf3a061c39f0b21 0xb2417881c1042e 0x82401f8356867f) (w 0x69c0998348807f 0x83426d835f09da 0xcfc30e8283004a 0x96266803f06ae)) (q (w 0x94c00c835b0625 0x17941bf820b05fe 0x1601f8025000a 0x17aa012c5fd0291) (w 0xfc1ab81c9058a 0xd9c002c005003e 0xfc0a58358803f 0x1512099c0050376))))) (q (q (q (q (w 0x52600f803f058a 0x44c2ce82c5003d 0x44e00f81330292 0xc4a099c5e309f1) (w 0xd8408e414985f6 0xe8401f8113022a 0xd62089c00506ce 0x44c00f8141000a)) (q (w 0xd9a002c03f000a 0x16002828906e2 0x58c1b2401f86aa 0x73200fc005003e) (w 0x8c2e5403f82ce 0x1400f85768227 0x1402582e8800b 0x12e0028194803f))) (q (q (w 0x2fe002832f017d 0x476002821d08d1 0x13e20a0c26509f1 0xe2c27c414b82e6) (w 0x65617d84f882e7 0x2120ddc37f0601 0x140434085800a 0x72600283aa810f)) (q (w 0x13e2104c26909f1 0x141b6420b84ce 0x94e00283bc843b 0x5f2132c005077d) (w 0x163c27c417d800a 0x9a61bf82fe84cf 0x13e2174c0050859 0x14d427c42fb890e)))) (q (q (q (w 0xb5e00282d685ff 0xc2a0ccc0050331 0x140ce4301800a 0x67e002819e833b) (w 0x6a20d0c0050341 0x140d641a9800a 0x78600281e0835b 0x9b2185c5d309f1)) (q (w 0xdfc2e7426d86fe 0x61e1bf81868693 0x13e21aac54109f1 0x1fc27c4185830a) (w 0x8a6002822880ff 0x13e2115c0050455 0x54427c43578822 0x84e10984f882a3))) (q (q (w 0x13e2196c37f0659 0x1413843598bc2 0x1413c84f884e3 0xd861e584f884f3) (w 0x9f21b2c37f0745 0x1414a427d800a 0xd9e0028536852b 0x53214bc005052d)) (q (w 0x14199414d800a 0xa6600282988667 0xb520e8c00503a1 0x1416842d5800a) (w 0x73e1bf81ce85a3 0xb8a1b6c37f075d 0x1ec27c42e386fe 0x8e01184f880f7)))))) (q (q (q (q (q (w 0x7121b8c58d09f1 0x54a0e2c4f9000a 0x8fc27c4153800a 0xdd631d84f8847f) (w 0x7a2126c0050499 0x1417341e9800a 0xde61bf85f285cf 0x352081c0050205)) (q (w 0xdfc2fa40d5800a 0x86e1bf821a8703 0x13e2188c0050621 0x1418c4335866a) (w 0x42600281088633 0xcaa040c0050101 0x14194432b800a 0x1de03b84f8800b))) (q (q (w 0x13e2194c34b09f1 0x52427c40c38186 0x44e08984f88293 0xabc0d8827d0345) (w 0xbd423b41a3815e 0x1584316427d835a 0x3ac174434b8382 0x13f416284f106ff)) (q (w 0x136c15384fb068a 0x13c407a82e8858b 0xb141438283099a 0x97a162c4db054e) (w 0x18ac119438b81ea 0x91427584bd03ca 0x12f20f2c23705c2 0xb14079c0f30b3a)))) (q (q (q (w 0x8ce14284cd09b6 0xb142ce857b0081 0x136c0d483eb0466 0x7e418d82228467) (w 0xcf409c8135072e 0x13cc19b827d00e2 0x16140cf849308f2 0x11040ea844f035a)) (q (w 0x13da09ac3390aca 0xb84275413985c2 0x8cc04c828e835b 0xcdc12c83888447) (w 0x12542ab829d005e 0x90427581d503fa 0x58c27784f705c2 0xa9c15682b3046e))) (q (q (w 0xba4114849309fa 0x13c407a819f0716 0x88c1d484db0466 0x3d617584ea805f) (w 0x21a111c2b50689 0x90409a429d81d6 0x14e4075822903ca 0xd341af821109ea)) (q (w 0x13bc1b684f7030e 0xb1414e82ad0566 0xb5c233822309fa 0xbc266828709f6) (w 0x136c13a823309e2 0xb841bc84ea805f 0x136c15684ef054e 0x58c1454135805e))))) (q (q (q (q (w 0xb7c017813509ee 0x136a09ac4db01d6 0x9b209ac13506fe 0x12f20b1c201057e) (w 0x86c07141e58406 0x1cc05783730ab6 0x13bc0d48455064e 0x13c401784ed09b6)) (q (w 0x152c27840af826a 0x61a071c02f026a 0xaec0718187839e 0xbc09a84f1015e) (w 0x2bc15d818681c7 0x61e017813509e2 0x35427981d7061d 0xf240dd824d0762))) (q (q (w 0x7f40e7816309d6 0xaec13680e3030e 0x13b409a84f1015e 0x28c0f040af805e) (w 0x3cc07082590542 0x13bc15c8289099a 0x13b40d4845500e6 0x97a071c4db005e)) (q (w 0x38c079c4f101d6 0x38e05784fd09b6 0x152c27e80f309b5 0x38e01780af01c6) (w 0x14c27a834709ed 0x14415784ef0692 0x6cc0da830881e7 0xdcc047810701e6)))) (q (q (q (w 0x72409484a509b6 0x13b41b782d70936 0x38c27d818b005e 0x136a047c0af09fa) (w 0x13ec05784fd0446 0xa7c266413581c6 0x13b40d483eb09b6 0x41c0794187805e)) (q (w 0x96c0c38433064a 0x23c06a80e103e2 0x724094813509e2 0x38c27d836f0316) (w 0x6a424d84a508aa 0x13b405784fd05ae 0x2a2017c4db005e 0x15940b58481008e))) (q (q (w 0x3840f881df04b6 0x6a422a83eb01aa 0x12f40c081c6808f 0xb74029855309ee) (w 0x13ac07d84550896 0x1084188840c811f 0x8ac0b681910612 0x23c13b81dd07c2)) (q (w 0x6a419d84eb008e 0x4a40cf8493094a 0xe5416b849b0392 0xa1427680990316) (w 0x74a023c02f058e 0xbcc115408f801e 0xc8427a826f0626 0xd342d184f703da))))))) (q (q (q (q (q (q (w 0x6f41d6805104a6 0x63c080808f034e 0x72418b8047099a 0xb5c0c6849b094a) (w 0x11e01783950316 0x9c051807d09d5 0x9642a984bd0b2e 0x115403980e109de)) (q (w 0xb1c26681a907d6 0xa24013c4ed06e6 0xbc02384fb0506 0x9e013802e808f) (w 0x9c16482e30ad9 0x9e017804709fa 0x8dc225812509dd 0x10141b284f50302))) (q (q (w 0x80c2ac829b0352 0x9c14480fb0436 0xbc02384fd0592 0x1cc228819e804f) (w 0x13340cd808e808f 0xba4278407381de 0x19203ec2a7004e 0x6e41d68069003a)) (q (w 0x1cc26684bd019a 0xbc03e80ef01e2 0x1f610a802709e2 0x69c0e0805109f9) (w 0x6bc0d5830880a3 0x62c13181c90252 0x13f2054c4fb06de 0x126c07780a90596)))) (q (q (q (w 0xa9c03e82d705d2 0x1f601384f1005e 0x13f4047809d0695 0x3c426680a9097a) (w 0xbc174805101de 0x126c27d802709e2 0x662028c2d7094a 0x23c054c18d0b06)) (q (w 0x5b408640af8382 0x6241a3831f06a6 0xd342d184f70642 0x23c0d383ad04a6) (w 0x7240c68129062e 0x13f41b7818b0562 0x13c40178051015e 0x129424d84fb004e))) (q (q (w 0x1f40cf849305ae 0xb841bd84f680a3 0x9c2788229046e 0xcb408e84f2815f) (w 0xc2c27a40d589da 0x11a409784f303ee 0x122c22582b10256 0x35416b81a9012a)) (q (w 0x92c106849f09d6 0x19427b8237042e 0xa1c01d81db09da 0x48c0e084fd0752) (w 0x66c0e983ad003a 0x19607280eb09b6 0xb2404ac0e709b5 0x35626680ef09e2))))) (q (q (q (q (w 0x3ac07481e509e1 0x13c206ac0d501c3 0xb2c26d40e381e2 0x2a427d40d581aa) (w 0x3940e08073011e 0x2a610184f101aa 0x2a605480e109b5 0x25605480950999)) (q (w 0x254077833f09e1 0x25607280a9099a 0x13c4047809d0c79 0x3b407881c1099a) (w 0x2a604a84bd01ca 0x12f405480e909b5 0x3ac2784095812a 0x13c408284bc8153))) (q (q (w 0x39c07580e9099a 0x2a426d40d589b6 0x13f40e284da8153 0x85429d84ef004e) (w 0x39404a80a901aa 0x35604580688153 0x1ae072800f00d5 0x2a407280c903a5)) (q (w 0x3860dc80688193 0x354054821500c6 0x394035821900ce 0xd427a40638152) (w 0xa041aa84ef04b2 0xa2c028833106e2 0x540088131041a 0xf404a84fd0026)))) (q (q (q (w 0xeb427584f1046e 0x4e07281d30152 0xaac05a826304f1 0x2c01682a309de) (w 0x3140c184fb0026 0x74c03281a70196 0x13f4044824b04ae 0x13c4031805f012a)) (q (w 0x4e07280a90aa6 0xa403a80110015 0x86400980590142 0x4e03180a901ca) (w 0x39403680e1019d 0xb340d040158152 0x25427e80e500a2 0x33415084ef00ca))) (q (q (w 0x5402d81d3034e 0x1e403a80ff09e2 0x4400980a90016 0x5603180e50142) (w 0x25c068807d0669 0xdc026802d0052 0x28400880150012 0x4603180a901ca)) (q (w 0x4c07280c900d9 0x4404580690022 0x29c06b40118152 0x64c0cb8069075a) (w 0xe404e80a901ca 0x4600880a90c5a 0x3941d6809f03a5 0x4402e801d0152)))))) (q (q (q (q (q (w 0x562a980a88027 0x4400e83ad0151 0xb6072807c803b 0xa2c011824b041d) (w 0x13c40398013005a 0xb0400a801d01ca 0x1a40e940138152 0x2a4072808b0136)) (q (w 0xd631681d2805b 0x4c06b803900c2 0x394008801d005a 0xc5c10940118152) (w 0x45c02584f309ea 0x56427684fb0632 0xa1414484eb046e 0xcec17884f7004e))) (q (q (w 0x3c42bd84f103b2 0x2a404a84fd01ca 0x38a009c011097a 0x12f40548013058e) (w 0x3b425e40118022 0x4e00884cd002a 0x133400980ef09e1 0xb1c30b40118022)) (q (w 0x5604084ee8027 0xd9c05f80a302b9 0x440808553097a 0x57a00ec01309d6) (w 0x1ec1b0402d837e 0x80417e4037830a 0xdc0a0828103ce 0x440f0403986e2)))) (q (q (q (w 0xa840518039011a 0x5841f840398282 0xa040eb81fd09d6 0xc401c800b00ea) (w 0xdc415081f50146 0xba2018c1410022 0xae427882a70022 0x15bc25e40318062)) (q (w 0x4400e82e509b6 0x8ec00882288073 0x95c0c0812a8097 0xc5c1bb8221046e) (w 0x9841ad82f3060e 0x6a40cf844b08f2 0x12c27b832909e6 0xdcc08380528097))) (q (q (w 0xe427b40538062 0xdcc02584f100a6 0x29400f40398062 0x13c4025c01d09b6) (w 0x98427b801105c2 0xe40ee84f3032a 0x2a01cc03109da 0x14e29f813f0a72)) (q (w 0x1660fe802f0582 0xb040fe824900a5 0x11ec1804053805e 0x12740e481f30866) (w 0xba40cf82290562 0xc0c05684fb06de 0x13dc01384f10022 0x14c27b405b8376))))) (q (q (q (q (w 0xd1c0bd819080a7 0x10cc212847b0602 0x62c0e481f30252 0x9c27882b106de) (w 0x9740f1405d89f6 0x17c17584ec80bf 0xc8a02fc30309d6 0x8f427b84bd06c6)) (q (w 0x13f4207805f0476 0x11440dd82ab06a2 0xba41148237033e 0x17e008802709e2) (w 0x13f2030c62706d9 0xba4153806100b6 0xb8427b8229046e 0x18e01384f10022))) (q (q (w 0x5fc1cd406589de 0x5bc05b838704e2 0xf7c02280d280d3 0x10cc2b2849700d2) (w 0x154154800d03de 0x8a4174804704ba 0xfac0cf849308a2 0x18c279400d8352)) (q (w 0x13d40e581f5052e 0xe040b1826d09d6 0xa2c1d4800d09de 0x9c278801109da) (w 0x3601784fd0596 0xa4419b806501e9 0xe0c17983bb05e6 0x30415b827304de)))) (q (q (q (w 0x13f40068291005e 0x4401384f105d2 0x13da023c19f0926 0x8dc023824100c2) (w 0x9c27880110452 0x11e01784fd0596 0xa3c01780f700a1 0x89c27b4051804e)) (q (w 0x8a402884bd048a 0xb2c01384f10022 0xa4c3044051805e 0x7a412182a90926) (w 0xcdc11482e9033e 0x8b202ac4f50022 0x8f402180850ad2 0x72c02a82eb09d6))) (q (q (w 0x17b2021c0110376 0xea427e80430596 0x4540b280ae8087 0x50c1b183cf0386) (w 0x13c4008823b09ee 0x15601782cb004e 0xf3c1be81c30229 0x186165814306c6)) (q (w 0x72c02f833703d1 0x17e0fa81ff09ea 0xd7c27a81cb04f9 0x155c10f84f3069a) (w 0x18427b824100be 0xec11b805509d6 0x13bc0288043097a 0xbc165800d008e)))))))) (q (q (q (q (q (q (w 0x8a401384f109fa 0x3601384f10022 0xa3c04c82f500b9 0x7cc0ea844f00e2) (w 0x8a427d849d0392 0xba4158819f0926 0x44278843b06de 0x10e013828b04ea)) (q (w 0x13d417b826104a9 0x113c03882f30086 0x7cc23781d508ea 0xac424e84930392) (w 0xba40cf822909de 0xa2c1b782750876 0x9c278801109f6 0x1640d64043801a))) (q (q (w 0x8dc006843b09de 0x9c27880110452 0x98402d8336808f 0x13c421d84ef05e6) (w 0x13dc008800d004e 0x49c2794051808e 0x10c1d484f500b6 0x11fc0cf849308f2)) (q (w 0x11bc23d80510342 0x13ac11c81d5089e 0x10ec277804700a6 0x4417482b10452) (w 0x10e006802709e2 0x10c100835b043d 0x13ac11e84bd0076 0x8dc02384f700a6)))) (q (q (q (w 0xba411484ef054e 0x13c401780110876 0x2a006c00d004e 0x13c2017c0b90176) (w 0xee00884eb0272 0x16aa021c1950259 0x8542ab402d805a 0x6540038358808f)) (q (w 0x8c16d835480a3 0xc54028826b046a 0x1fa003c007032a 0x65400380238762) (w 0x7aa003c04305fe 0x128c1e7404384fe 0x6541af814f0266 0xa0c1d8821280a3))) (q (q (w 0x654021817305f6 0x7fc003c051000e 0x44400b40438616 0x9200bc175032a) (w 0x10c0038195042e 0xa8c29c80bc800f 0x10e0ca83ba804b 0x53c1ad80190291)) (q (w 0x8c0ca835506b6 0x660ca81e705fe 0x44c18981470c95 0x10c1af830b03fe) (w 0x82c17d4023832a 0x5d406d80168087 0x54408882d2802f 0x640218195002e))))) (q (q (q (q (w 0x2c019830b06b6 0x65405580190086 0x4b413f8358802f 0x260ca80190012) (w 0x52c08f810f0639 0x82c03b836b06ea 0x6400b80090016 0x2601181950156)) (q (w 0x12f2005c0eb05cd 0x5e27b84f101ba 0x5a200cc2070829 0x8e00c804d027e) (w 0xae419d40338026 0xcc028c4bb0087 0x8e00c804d0046 0xce10382b90545))) (q (q (w 0x8c00c804d002d 0x5e0d4854f0066 0x106421b81550839 0x9a41768017033a) (w 0xf415182a7008e 0x5e10382670032 0x13b40d484550105 0x96400b822f03ae)) (q (w 0x5e10382a50546 0x6a41f581450979 0x2ec0fd81688033 0x142011c0170052) (w 0x8c405d8023049e 0x8e10380170052 0xa405181fb0031 0xa6200bc023002e)))) (q (q (q (w 0x72c26d84fd0362 0xa611280de8047 0x9241ad802b0041 0x122c182821c8043) (w 0x732015c2d7029a 0x28c081403386ba 0x5f422a8028808f 0x13aa014c2290352)) (q (w 0x2c277404d8072 0x146278800b89b6 0x14e0b88385083d 0x34a02ac17700de) (w 0x11c0f040018002 0x7600e84f0808f 0x102202cc2470c21 0x98202dc0b30162))) (q (q (w 0x28c15e405d84d2 0x13aa02fc1e105aa 0xcbc00f404b8096 0xc17c406189d6) (w 0xdec00f81cb069a 0x68411b847f001e 0x24427a803b0452 0x12c27883030072)) (q (w 0x3401884ed09d6 0x12c278802900c2 0x3401884ed09d6 0x182c049400f80c2) (w 0x21c11b82a70aba 0xfac16b84670452 0x10c27840298352 0x70430740298052)))))) (q (q (q (q (q (w 0x8dc15384fd0462 0x2c11480870876 0xf416b8467001e 0x13d2021c4ef0102) (w 0x1c26d84fd0346 0x10c27880130ab6 0xc9c1f6802909de 0xb5c0d4819d094a)) (q (w 0x1e1b9800d001e 0x13bc27a803d0001 0x1c0188009046a 0x6006800f0606) (w 0x29426d80470039 0x1e27681e1065e 0x1c01882d109dd 0x23a000c00d0002))) (q (q (w 0x10ec07c84fd0382 0xd2004c4ef0016 0x6c03385f1018e 0x600880008017) (w 0x13dc0e5827b09f9 0x92007c33709ea 0xd340fa82ef057e 0x13cc19b827d0686)) (q (w 0x3c0d0847f026e 0x5e27a80170002 0x1041a682ef09b5 0x4dc279816104fa) (w 0x3c0d483eb002e 0x10ba00bc00109ea 0x1bc0b681b707c6 0x1409e8049008a)))) (q (q (q (w 0x9f406082d1034a 0x144277832f002a 0x6741f6813709e6 0x4400b80010022) (w 0x13d4000800f0772 0x13c0058372801f 0x17e4051802f03c2 0xa34011400b81fa)) (q (w 0xac0fa81550016 0x13f41a784390682 0x11fc00780370076 0x48425e84f30342) (w 0x106427a813709ee 0x2e00082fd033a 0x8fc1ab820902e9 0xee406181d109f6))) (q (q (w 0x13cc27884f70016 0x2e00082fd001e 0xb0c17783b50545 0x2e008800a802f) (w 0xb4408480550009 0x13d419784ef002a 0x2e008800b001e 0xcca007c2050bf1)) (q (w 0x136c00784eb009a 0x3e05180a5065e 0x24c25e803d0a65 0x6a410283eb028a) (w 0x15ea00ac03909d6 0x204275803d0c0a 0x5400dc4ef003e 0x2c00ec00d001e))))) (q (q (q (q (w 0x2c006800f03c2 0xf142bd400b8022 0x3e2be82cf02c2 0x5c0fc832b09f9) (w 0xcbc00184db0886 0x28c05280b50166 0x11fc09b82d708ce 0xfc27540038342)) (q (w 0x46c001801f0032 0xd3423c8419001e 0x9f40cf819d03d2 0x42798137066e) (w 0xac416c82288007 0x6ac14a817904ca 0x55c048805b0902 0x15ec21b817d0afa))) (q (q (w 0xb5c25284f3097a 0xa52007c19d0832 0x56c08581af02e2 0xf8c08c841b083e) (w 0x24421b857d0902 0x2c405984f301b2 0x67420c803109da 0x68423f801709fa)) (q (w 0x28c05284db0002 0x15c003832f026e 0x11fc00b84fd001e 0x136c01884ed0342) (w 0xda405180a5065e 0x1e00181370002 0x1bc0bb80530125 0x42400281e107d6)))) (q (q (q (w 0xc00380058352 0x13b2001c00b09ea 0x17419740078206 0x13bc1868230801f) (w 0x12f401e813b04a2 0x7c0a2809309d6 0x13f41f58327001e 0x3e134802d0352)) (q (w 0xc400380210099 0x2c00780a3065e 0x6a003c0030002 0x4005800f0062) (w 0xca00bc0070006 0x2425e862d02ce 0x13ac1b98015028a 0x6a400f81e107d6))) (q (q (w 0xc0078007002e 0x44278800b0002 0x401883c08007 0x202000c00d0006) (w 0xc2778059007a 0x17c00140018002 0x54c2a983f4800f 0x74003800303c2)) (q (w 0xa000c0110002 0x29400240078026 0xc27a84db004e 0x600880070002) (w 0x44000804b0005 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2208230 : (runProg 5 (evenMask 217) (s2208230,get4 s2208230 0) p2208230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h27 h55 h59 h61 h95 h96 h97 h102 h108 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u23 := (R (R (R Z4017 u27 27) u87 87) u91 91)
  have u29 := (R (R (R Z4034 u27 27) u91 91) u93 93)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have good : Claims4 f s2208230 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u102 Z1886 102),Z3463,(R u1 Z9 1)⟩,⟨Z459,(R (R Z2222 u111 111) u123 123),Z3806,Z459⟩,⟨(R u96 Z819 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4105,(R u96 Z819 96)⟩,⟨(R u82 Z1316 82),Z2922,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z193 u66 66) u100 100),Z1958,Z3581,(R (R Z193 u66 66) u100 100)⟩,⟨Z612,(R (R Z2325 u111 111) u125 125),Z3866,Z612⟩,⟨(R (R (R Z965 u81 81) u87 87) u91 91),Z2665,Z4139,(R (R (R Z965 u81 81) u87 87) u91 91)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z3004,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z309 15),Z2028,Z3661,(R u15 Z309 15)⟩,⟨Z671,(R u102 Z2364 102),Z3908,Z671⟩,⟨(R u18 Z1089 18),(R (R Z2724 u55 55) u61 61),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u96 Z1542 96),(R Z3201 u61 61),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z391,(R Z2086 u33 33),Z3741,Z391⟩,⟨(R (R u15 Z749 15) u31 31),(R Z2456 u44 44),Z3952,(R (R u15 Z749 15) u31 31)⟩,⟨(R u96 Z1225 96),Z2788,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1765,Z3318,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1894,Z3488,(R u65 Z28 65)⟩,⟨Z486,(R u108 Z2268 108),Z3823,Z486⟩,⟨(R u96 Z823 96),(R (R Z2616 u55 55) u59 59),Z4112,(R u96 Z823 96)⟩,⟨(R u82 Z1334 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1982 u55 55),Z3591,(R u65 Z231 65)⟩,⟨(R u29 Z624 29),Z2330,Z3875,(R u29 Z624 29)⟩,⟨(R u18 Z985 18),Z2678,Z4161,(R u18 Z985 18)⟩,⟨(R u29 Z1506 29),Z3071,(R u29 Z1506 29),(R u29 Z1506 29)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R u102 Z2040 102),Z3684,(R u23 (R u15 Z317 15) 23)⟩,⟨Z714,Z2371,Z3915,Z714⟩,⟨(R u82 Z1109 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z3224 u125 125) u128 128),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩⟩,⟨⟨Z401,Z2109,Z3759,Z401⟩,⟨(R u15 Z779 15),(R Z2460 u44 44),Z3959,(R u15 Z779 15)⟩,⟨(R Z1231 u87 87),Z2859,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R Z1793 u97 97) u100 100),Z3335,(R (R Z1793 u97 97) u100 100),(R (R Z1793 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u102 (R u98 Z1937 98) 102),Z3496,(R u65 Z125 65)⟩,⟨(R u15 Z530 15),Z2276,Z3831,(R u15 Z530 15)⟩,⟨(R u82 Z907 82),(R (R Z2642 u119 119) u123 123),Z4127,(R u82 Z907 82)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z2964 u123 123) u125 125),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2008 u111 111) u119 119),Z3613,(R u65 Z238 65)⟩,⟨(R u29 (R u15 Z630 15) 29),Z2341,Z3883,(R u29 (R u15 Z630 15) 29)⟩,⟨Z1021,(R (R Z2694 u100 100) u114 114),Z1021,Z1021⟩,⟨(R u29 Z1510 29),(R u108 Z3111 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z2047,Z3719,(R (R Z347 u79 79) u87 87)⟩,⟨Z719,(R u63 (R u15 Z2392 15) 63),Z3930,Z719⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2762,(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R u96 Z1643 96),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z2125 34),Z3764,(R u1 Z426 1)⟩,⟨(R u15 Z786 15),(R (R Z2485 u111 111) u128 128),(R (R Z4041 u27 27) u91 91),(R u15 Z786 15)⟩,⟨(R (R Z1259 u17 17) u27 27),(R Z2884 u55 55),(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩,⟨(R u34 Z1802 34),Z3395,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨Z139,(R u102 (R u98 Z1944 98) 102),Z3543,Z139⟩,⟨Z565,(R Z2300 u61 61),Z3854,Z565⟩,⟨(R u23 Z924 23),Z2652,Z4131,(R u23 Z924 23)⟩,⟨(R u96 Z1438 96),(R Z2990 u50 50),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨Z287,Z2016,Z3637,Z287⟩,⟨Z651,(R u102 Z2357 102),Z3895,Z651⟩,⟨(R u29 Z1043 29),Z2700,(R u29 Z1043 29),(R u29 Z1043 29)⟩,⟨(R u96 Z1538 96),Z3177,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z377,Z2064,Z3733,Z377⟩,⟨(R u15 Z735 15),(R u63 Z2399 63),Z3937,(R u15 Z735 15)⟩,⟨(R u23 Z1192 23),Z2781,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z1751,(R u63 Z3269 63),Z1751,Z1751⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2191 u44 44) u59 59),Z3787,(R u65 Z447 65)⟩,⟨(R u96 Z815 96),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z4047 u27 27) u91 91),(R u96 Z815 96)⟩,⟨(R u18 Z1297 18),(R (R Z2907 u119 119) u128 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z1874 u33 33) u38 38),Z3452,(R (R Z1874 u33 33) u38 38),(R (R Z1874 u33 33) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u102 Z1888 102),Z3464,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z460,(R u108 Z2255 108),Z3810,Z460⟩,⟨(R u96 Z820 96),Z2594,Z4109,(R u96 Z820 96)⟩,⟨(R u82 Z1319 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1959,Z3582,(R u1 Z207 1)⟩,⟨Z618,(R (R Z2326 u111 111) u125 125),Z3868,Z618⟩,⟨Z970,(R Z2670 u50 50),Z4155,Z970⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z3015 u106 106) u114 114),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u23 Z310 23),Z2029,Z3670,(R u23 Z310 23)⟩,⟨Z694,Z2365,Z3909,Z694⟩,⟨(R u18 Z1094 18),(R (R Z2726 u55 55) u61 61),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1545,Z3220,Z1545,Z1545⟩⟩,⟨⟨Z395,(R Z2088 u33 33),Z3745,Z395⟩,⟨(R (R u15 Z750 15) u31 31),(R Z2457 u44 44),Z3956,(R (R u15 Z750 15) u31 31)⟩,⟨(R u96 Z1226 96),(R u102 Z2793 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z1769 u33 33),Z3325,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1898,Z3489,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z497,(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3826,Z497⟩,⟨(R u18 Z894 18),(R (R Z2620 u55 55) u59 59),Z4113,(R u18 Z894 18)⟩,⟨Z1337,(R (R Z2959 u123 123) u125 125),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z232 65),(R Z1983 u55 55),Z3595,(R u65 Z232 65)⟩,⟨Z625,Z2332,Z3880,Z625⟩,⟨(R u82 Z997 82),Z2680,Z4163,(R u82 Z997 82)⟩,⟨(R u29 Z1507 29),(R (R Z3092 u44 44) u59 59),(R u29 Z1507 29),(R u29 Z1507 29)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R u102 Z2041 102),Z3686,(R u23 (R u15 Z320 15) 23)⟩,⟨Z716,(R u102 Z2375 102),Z3918,Z716⟩,⟨(R u82 Z1115 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z3225 u125 125) u128 128),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩⟩,⟨⟨Z404,(R (R Z2112 u97 97) u106 106),Z3761,Z404⟩,⟨(R u15 Z781 15),(R u108 Z2472 108),(R (R Z4038 u27 27) u91 91),(R u15 Z781 15)⟩,⟨Z1235,(R Z2880 u55 55),Z1235,Z1235⟩,⟨(R (R Z1794 u97 97) u100 100),Z3337,(R (R Z1794 u97 97) u100 100),(R (R Z1794 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u102 (R u98 Z1938 98) 102),Z3500,(R u65 Z126 65)⟩,⟨(R (R Z561 u79 79) u91 91),Z2281,Z3837,(R (R Z561 u79 79) u91 91)⟩,⟨(R u82 Z910 82),(R (R Z2645 u119 119) u123 123),Z4128,(R u82 Z910 82)⟩,⟨(R u96 Z1432 96),Z2965,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2009 u111 111) u119 119),Z3620,(R u65 Z239 65)⟩,⟨(R u29 (R u15 Z632 15) 29),Z2342,Z3884,(R u29 (R u15 Z632 15) 29)⟩,⟨Z1023,(R (R Z2696 u100 100) u114 114),Z1023,Z1023⟩,⟨Z1519,Z3112,Z1519,Z1519⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R u102 Z2051 102),Z3721,(R (R Z350 u79 79) u87 87)⟩,⟨Z720,(R u63 Z2394 63),Z3931,Z720⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2768,(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R (R u96 Z1658 96) u128 128),(R u63 Z3265 63),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z2134 34),Z3765,(R u65 Z437 65)⟩,⟨Z788,Z2488,(R (R Z4044 u27 27) u91 91),Z788⟩,⟨Z1271,Z2898,Z1271,Z1271⟩,⟨(R u34 Z1811 34),Z3397,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩,⟨⟨⟨Z172,(R u102 (R u98 Z1948 98) 102),Z3545,Z172⟩,⟨Z605,(R Z2302 u61 61),Z3858,Z605⟩,⟨(R u23 Z936 23),Z2655,Z4135,(R u23 Z936 23)⟩,⟨(R u96 Z1439 96),(R Z2991 u50 50),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨(R u102 Z288 102),Z2019,Z3639,(R u102 Z288 102)⟩,⟨Z653,Z2358,Z3896,Z653⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2710,(R (R (R Z1070 u81 81) u87 87) u93 93),(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R u96 Z1539 96),Z3194,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z382,Z2067,Z3735,Z382⟩,⟨(R u15 Z746 15),(R u63 (R u15 Z2401 15) 63),(R (R Z3944 u27 27) u91 91),(R u15 Z746 15)⟩,⟨(R Z1208 u32 32),(R u102 Z2782 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1752,(R u63 Z3270 63),Z1752,Z1752⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2193 u44 44) u59 59),Z3799,(R u65 Z449 65)⟩,⟨Z816,Z2525,(R (R Z4048 u27 27) u91 91),Z816⟩,⟨(R u18 Z1299 18),(R (R Z2909 u119 119) u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z1877 u33 33) u38 38),Z3458,(R (R Z1877 u33 33) u38 38),(R (R Z1877 u33 33) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1892,Z3465,(R u65 Z24 65)⟩,⟨Z471,(R u108 Z2256 108),Z3813,Z471⟩,⟨Z821,Z2598,Z4110,Z821⟩,⟨(R u82 Z1323 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1965,Z3586,(R u1 Z213 1)⟩,⟨(R u29 (R u15 Z621 15) 29),(R (R Z2328 u111 111) u125 125),Z3873,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u18 Z971 18),(R Z2671 u50 50),Z4158,(R u18 Z971 18)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z3016 u106 106) u114 114),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z2031,Z3680,(R u23 (R u15 Z314 15) 23)⟩,⟨Z703,(R u102 Z2369 102),Z3912,Z703⟩,⟨(R u82 Z1103 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1546,Z3221,Z1546,Z1546⟩⟩,⟨⟨Z399,Z2102,Z3756,Z399⟩,⟨Z777,(R Z2458 u44 44),Z3957,Z777⟩,⟨Z1227,Z2794,Z1227,Z1227⟩,⟨Z1789,Z3327,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u102 (R u98 Z1932 98) 102),Z3491,(R u1 Z103 1)⟩,⟨Z512,(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3829,Z512⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2623,Z4121,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1394,(R (R Z2960 u123 123) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z233 65),(R Z1984 u55 55),Z3596,(R u65 Z233 65)⟩,⟨(R u29 Z626 29),Z2333,Z3881,(R u29 Z626 29)⟩,⟨(R u82 Z1000 82),Z2682,Z4166,(R u82 Z1000 82)⟩,⟨(R u29 Z1508 29),(R (R Z3094 u44 44) u59 59),(R u29 Z1508 29),(R u29 Z1508 29)⟩⟩,⟨⟨Z330,Z2045,Z3697,Z330⟩,⟨Z717,(R u63 Z2385 63),(R (R Z3923 u27 27) u91 91),Z717⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2753,(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z3226 u125 125) u128 128),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩⟩,⟨⟨Z405,(R (R Z2114 u97 97) u106 106),Z3762,Z405⟩,⟨(R u15 Z782 15),(R u108 Z2474 108),(R (R Z4039 u27 27) u91 91),(R u15 Z782 15)⟩,⟨(R u29 Z1242 29),(R Z2881 u55 55),(R u29 Z1242 29),(R u29 Z1242 29)⟩,⟨(R (R Z1796 u97 97) u100 100),Z3339,(R (R Z1796 u97 97) u100 100),(R (R Z1796 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u102 (R u98 Z1942 98) 102),Z3536,(R u65 Z127 65)⟩,⟨(R (R Z563 u79 79) u91 91),(R Z2297 u61 61),Z3847,(R (R Z563 u79 79) u91 91)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2646 u119 119) u123 123),Z4129,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1433 96),Z2966,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨Z247,(R (R Z2010 u111 111) u119 119),Z3632,Z247⟩,⟨(R u29 (R u15 Z634 15) 29),Z2345,Z3885,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u29 Z1032 29),(R (R Z2697 u100 100) u114 114),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1520,(R u108 Z3117 108),Z1520,Z1520⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R u102 Z2052 102),Z3722,(R (R Z351 u79 79) u87 87)⟩,⟨Z721,(R u63 Z2396 63),Z3934,Z721⟩,⟨Z1182,(R (R Z2778 u38 38) u50 50),Z1182,Z1182⟩,⟨(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u38 38) u50 50),(R u63 Z3266 63),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u38 38) u50 50)⟩⟩,⟨⟨(R u65 Z443 65),Z2170,Z3773,(R u65 Z443 65)⟩,⟨Z790,Z2499,(R (R Z4045 u27 27) u91 91),Z790⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2901,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨Z1852,Z3399,Z1852,Z1852⟩⟩⟩,⟨⟨⟨Z184,(R u102 (R u98 Z1950 98) 102),Z3553,Z184⟩,⟨(R u108 Z607 108),(R (R Z2323 u111 111) u125 125),Z3860,(R u108 Z607 108)⟩,⟨(R (R Z941 u17 17) u27 27),Z2656,Z4136,(R (R Z941 u17 17) u27 27)⟩,⟨(R u29 Z1455 29),Z2992,(R u29 Z1455 29),(R u29 Z1455 29)⟩⟩,⟨⟨Z300,Z2020,Z3641,Z300⟩,⟨(R (R Z665 u79 79) u93 93),Z2359,(R (R Z3901 u27 27) u91 91),(R (R Z665 u79 79) u93 93)⟩,⟨(R u18 Z1083 18),(R (R Z2721 u55 55) u61 61),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u96 Z1540 96),(R Z3199 u61 61),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z385,Z2076,Z3738,Z385⟩,⟨(R (R u15 Z747 15) u31 31),(R u63 (R u15 Z2402 15) 63),Z3949,(R (R u15 Z747 15) u31 31)⟩,⟨(R u96 Z1222 96),Z2783,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1763,(R u63 Z3272 63),Z1763,Z1763⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2195 u44 44) u59 59),Z3801,(R u65 Z450 65)⟩,⟨(R u96 Z817 96),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4049 u27 27) u91 91),(R u96 Z817 96)⟩,⟨(R u18 Z1303 18),(R (R Z2910 u119 119) u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u102 Z1880 102),Z3460,(R u102 Z1880 102),(R u102 Z1880 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1893,Z3467,(R u65 Z25 65)⟩,⟨Z472,(R u108 Z2259 108),Z3817,Z472⟩,⟨(R u96 Z822 96),(R (R Z2615 u55 55) u59 59),Z4111,(R u96 Z822 96)⟩,⟨(R u82 Z1332 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1979 u55 55),Z3589,(R u65 Z226 65)⟩,⟨(R u15 Z622 15),Z2329,Z3874,(R u15 Z622 15)⟩,⟨(R u18 Z974 18),(R Z2673 u50 50),Z4160,(R u18 Z974 18)⟩,⟨Z1500,(R (R Z3017 u106 106) u114 114),Z1500,Z1500⟩⟩,⟨⟨(R u15 Z315 15),(R u102 Z2039 102),Z3682,(R u15 Z315 15)⟩,⟨Z705,(R u102 Z2370 102),Z3913,Z705⟩,⟨(R u82 Z1107 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z3222,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩⟩,⟨⟨Z400,Z2106,Z3758,Z400⟩,⟨(R u15 Z778 15),Z2459,Z3958,(R u15 Z778 15)⟩,⟨(R u96 Z1228 96),(R u102 Z2795 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1792,Z3328,Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u102 (R u98 Z1936 98) 102),Z3495,(R u65 Z118 65)⟩,⟨(R u15 Z519 15),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3830,(R u15 Z519 15)⟩,⟨(R u82 Z906 82),(R (R Z2641 u119 119) u123 123),Z4124,(R u82 Z906 82)⟩,⟨Z1410,(R (R Z2961 u123 123) u125 125),Z1410,Z1410⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2005 u111 111) u119 119),Z3603,(R u65 Z237 65)⟩,⟨(R u29 Z628 29),Z2339,Z3882,(R u29 Z628 29)⟩,⟨(R u82 Z1009 82),Z2691,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u29 Z1509 29),(R (R Z3096 u44 44) u59 59),(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩,⟨⟨Z333,Z2046,Z3703,Z333⟩,⟨Z718,(R u63 Z2390 63),Z3928,Z718⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2755,(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z3227 u125 125) u128 128),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z2122 34),Z3763,(R u1 Z420 1)⟩,⟨(R u15 Z784 15),(R u108 Z2479 108),(R (R Z4040 u27 27) u91 91),(R u15 Z784 15)⟩,⟨(R u29 Z1254 29),(R Z2883 u55 55),(R u29 Z1254 29),(R u29 Z1254 29)⟩,⟨(R u34 Z1800 34),Z3341,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u102 (R u98 Z1943 98) 102),Z3540,(R u65 Z130 65)⟩,⟨(R (R Z564 u79 79) u91 91),(R Z2299 u61 61),Z3848,(R (R Z564 u79 79) u91 91)⟩,⟨Z917,Z2647,Z4130,Z917⟩,⟨(R u96 Z1437 96),Z2969,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z275,Z2011,Z3635,Z275⟩,⟨(R u29 Z637 29),(R Z2354 u38 38),Z3886,(R u29 Z637 29)⟩,⟨(R u29 (R u23 Z1038 23) 29),(R (R Z2699 u100 100) u114 114),(R u29 (R u23 Z1038 23) 29),(R u29 (R u23 Z1038 23) 29)⟩,⟨(R Z1526 u32 32),(R (R Z3119 u123 123) u128 128),(R Z1526 u32 32),(R Z1526 u32 32)⟩⟩,⟨⟨Z353,(R u102 Z2053 102),Z3724,Z353⟩,⟨Z723,(R u63 (R u15 Z2398 15) 63),Z3936,Z723⟩,⟨(R u23 Z1185 23),(R (R Z2779 u38 38) u50 50),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨Z1746,(R u63 Z3267 63),Z1746,Z1746⟩⟩,⟨⟨(R u65 Z446 65),Z2185,Z3774,(R u65 Z446 65)⟩,⟨Z814,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4046 u27 27) u91 91),Z814⟩,⟨(R u18 Z1293 18),(R (R Z2906 u119 119) u128 128),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1866,Z3451,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R u102 Z1955 102),Z3560,(R (R Z191 u66 66) u100 100)⟩,⟨(R u108 Z611 108),(R Z2324 u111 111),Z3861,(R u108 Z611 108)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),Z2664,Z4137,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2998,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z2021,Z3642,(R u23 (R u15 Z308 15) 23)⟩,⟨(R (R Z670 u79 79) u93 93),(R u102 Z2363 102),Z3906,(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z1087 18),(R (R Z2722 u55 55) u61 61),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u96 Z1541 96),(R Z3200 u61 61),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨Z389,Z2080,Z3739,Z389⟩,⟨(R (R u15 Z748 15) u31 31),Z2435,Z3951,(R (R u15 Z748 15) u31 31)⟩,⟨(R u96 Z1223 96),(R u102 Z2787 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1764,Z3317,Z1764,Z1764⟩⟩,⟨⟨(R u65 Z452 65),(R u108 Z2198 108),Z3803,(R u65 Z452 65)⟩,⟨Z818,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4104,Z818⟩,⟨(R u18 Z1306 18),Z2912,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u102 Z1881 102),Z3462,(R u102 Z1881 102),(R u102 Z1881 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2208230 ok2208230)
