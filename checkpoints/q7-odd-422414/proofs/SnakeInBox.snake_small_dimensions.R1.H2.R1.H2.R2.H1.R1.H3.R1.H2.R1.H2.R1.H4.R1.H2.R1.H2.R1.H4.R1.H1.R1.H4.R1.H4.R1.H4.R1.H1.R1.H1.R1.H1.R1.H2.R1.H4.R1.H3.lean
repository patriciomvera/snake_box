import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2576214 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15704342595) (lf 155659) (lf 155659)) (lf 1384489) (lf 15638012103) (lf 3359007)) (node (lf 2080497671) (lf 792729753094504590) (lf 14430134423) (lf 3473761)) (node (lf 84023517438318590189256710) (lf 12685058227) (lf 108807751488355205353373736) (lf 100065759117336)) (node (lf 35736342749213) (lf 103916399583387) (lf 133605898215603) (lf 15704809578))) (node (node (node (lf 2617434119) (lf 827488) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 7315497035) (lf 3244331)) (node (lf 82209907429036952849072136) (lf 106114751783085) (lf 119311441666201) (lf 3342697)) (node (lf 118209782145159) (lf 1396146674501730326) (lf 7181459531) (lf 12214255644)) (node (lf 53330676293649) (lf 12685107373) (lf 1990839) (lf 126455514972206))) (node (node (node (lf 92919001391241) (lf 16644874360) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 7583965201) (lf 3522871)) (node (lf 1812127763) (lf 7084346957107568115856) (lf 1859683) (lf 3424633)) (node (lf 32437673631771) (lf 35737953542169) (lf 16175177901) (lf 100066161770526)) (node (lf 1466531) (lf 106115489988768) (lf 16712016057) (lf 133053121708086))) (node (node (lf 11476787339) (lf 12685025453) (lf 5973385299) (lf 3342667)) (node (lf 14161436819) (lf 102816619585683) (lf 57731273252903) (lf 102264245534736)) (node (lf 10551681742394114621454) (lf 106115288604825) (lf 7852679267) (lf 12214255651)) (node (lf 56628540203047) (lf 1630279) (lf 3285391) (lf 117660629778496)))) (node (node (node (node (lf 1335431) (lf 16241279043) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 14027399305) (lf 3490079)) (node (lf 96216999387275) (lf 1450033) (lf 53332287348821) (lf 3162467)) (node (lf 87421443301511) (lf 12416622741) (lf 136905372803273) (lf 13087473688)) (node (lf 53328528793625) (lf 103366643761306) (lf 66528306159669) (lf 16241680498))) (node (node (node (lf 11208302727) (lf 16107044960) (lf 11208302727) (lf 11208302727)) (lf 32438747488267) (lf 183623811153990) (lf 3457327)) (node (lf 114909770817679) (lf 97318524493969) (lf 119311374549144) (lf 3375473)) (node (lf 7896026205551422750854) (lf 100617327796375) (lf 130307900137643) (lf 1597468)) (node (lf 106113677861009) (lf 1581121) (lf 1117025763931635894) (lf 136351119769646))) (node (node (node (lf 900812294115631238) (lf 136354877866086) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913991695749628042) (lf 132505178546321) (lf 3375425)) (node (lf 5570256915) (lf 8855301943827497287824) (lf 8634112179769926238370) (lf 3187075)) (node (lf 10671579283) (lf 66524816023577) (lf 1657386792527921200) (lf 13087522846)) (node (lf 1417379) (lf 614467) (lf 942187) (lf 13087752250))) (node (node (lf 13624500363) (lf 8707709976289488486540) (lf 7852433429) (lf 3490127)) (node (lf 1237015) (lf 8929043885775664726162) (lf 1612345298024710182) (lf 117657408552976)) (node (lf 1288046537603203086) (lf 9150449853405433594024) (lf 7718330451) (lf 12885426211)) (node (lf 100617059377319) (lf 6912794631) (lf 3449251) (lf 126456722931776)))) (node (node (node (node (lf 1597579) (lf 14362083414) (lf 1597579) (lf 1597579)) (lf 11342766217) (lf 8560262142083443769480) (lf 3227941)) (node (lf 96217938911371) (lf 62125695688745) (lf 53332287348761) (lf 3342691)) (node (lf 118207768879239) (lf 16443154581) (lf 9150666052579048063144) (lf 126454038577176)) (node (lf 18143888220177) (lf 35738222026781) (lf 16712114357) (lf 102266258800686))) (node (node (node (lf 11208417415) (lf 15436914790) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 1712209) (lf 3277107)) (node (lf 7674638247921714299016) (lf 132503030849681) (lf 14161633435) (lf 3506545)) (node (lf 7969714099905612644488) (lf 1515577) (lf 129758144315562) (lf 15435874332)) (node (lf 105563922038928) (lf 1441187618913386528) (lf 1693419988130267224) (lf 13087719478))) (node (node (node (lf 5033287691) (lf 133057014022256) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 47834460741651) (lf 3522881)) (node (lf 10403094675) (lf 63225610018867) (lf 860261) (lf 3416479)) (node (lf 12550627475) (lf 106115288719513) (lf 132507057660081) (lf 15369224222)) (node (lf 1876137) (lf 1663171) (lf 2007277) (lf 15369453626))) (node (node (lf 25839664226315) (lf 1360113478899417102) (lf 1540279456911474710) (lf 3359063)) (node (lf 47832447000599) (lf 3825639475) (lf 15504007335) (lf 128652524994576)) (node (lf 720663361889681550) (lf 4094124075) (lf 13651113095330339110962) (lf 14362001443)) (node (lf 127004935774343) (lf 963880284776317062) (lf 3383707) (lf 136352327729216)))) (node (node (node (node (lf 1105927) (lf 128657222615126) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 7181262859) (lf 3162407)) (node (lf 783713206178758790) (lf 62126769446957) (lf 66526963769417) (lf 3506535)) (node (lf 118209782145171) (lf 31339772698647) (lf 1925227) (lf 136349643374616)) (node (lf 53328528777233) (lf 106115557187765) (lf 2040023) (lf 117659421818926))) (node (node (node (lf 84122371432583) (lf 16108003440) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 6510223433) (lf 3408183)) (node (lf 1204243) (lf 106114751733905) (lf 193520556769312) (lf 3309941)) (node (lf 7969822190145161560200) (lf 35737953558553) (lf 13429720636300764741676) (lf 16643981340)) (node (lf 417827) (lf 106115288670369) (lf 1693419987324829752) (lf 15369420854))) (node (node (lf 9597722763) (lf 11879686315) (lf 16309215443) (lf 3342661)) (node (lf 12013723795) (lf 102816619602099) (lf 1908965) (lf 86871082516496)) (node (lf 10478020867438799962124) (lf 136901614297241) (lf 132506990543024) (lf 133051511095326)) (node (lf 1026919682631073954) (lf 11953940565911115726914) (lf 3162371) (lf 133053390143546))) (node (node (lf 25840603750411) (lf 97318524510351) (lf 14564384967) (lf 3539287)) (node (lf 30238650327047) (lf 3825639445) (lf 66528037642343) (lf 10200776728)) (node (lf 87421510402190) (lf 3959775259) (lf 134706483585203) (lf 1876131)) (node (lf 8486322024707362447522) (lf 7047094345) (lf 3293463) (lf 1597536))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15705071722) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 13490512009) (lf 3408159)) (node (lf 3154239495) (lf 96768768688270) (lf 14430036119) (lf 3490145)) (node (lf 87421443301523) (lf 12148170901) (lf 132506789404873) (lf 102264782405656)) (node (lf 53328528793629) (lf 102816351084699) (lf 1099011914909499570) (lf 16107044899))) (node (node (node (lf 4764917767) (lf 1876064) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 7315529805) (lf 3359023)) (node (lf 88520417992841) (lf 97318524526737) (lf 136903762043033) (lf 3244397)) (node (lf 7896026205551489900690) (lf 1396146124410372118) (lf 7181459499) (lf 12482723868)) (node (lf 88521357598865) (lf 12953559221) (lf 1892567) (lf 128654538260526))) (node (node (node (lf 110511187435657) (lf 128658296356966) (lf 110511187435657) (lf 110511187435657)) (lf 8633913991695816810658) (lf 62128917192781) (lf 3391803)) (node (lf 3422740499) (lf 8855301943827497320616) (lf 63229100089443) (lf 3449251)) (node (lf 32437673615379) (lf 66524816023605) (lf 1080994218402152620) (lf 102265185058846)) (node (lf 1859747) (lf 106115221553312) (lf 16711884985) (lf 136351656640566))) (node (node (lf 13624270987) (lf 11879686285) (lf 7852433491) (lf 3359055)) (node (lf 7748434236364146507923) (lf 133603213631667) (lf 1612345848116297798) (lf 105562780467216)) (node (lf 1288047087694594070) (lf 136902151184553) (lf 7852679251) (lf 12215148598)) (node (lf 56628003266567) (lf 5839069255) (lf 3293443) (lf 12885688384)))) (node (node (node (node (lf 1597575) (lf 16241942642) (lf 1597575) (lf 1597575)) (lf 7046897705) (lf 15638143177) (lf 3522847)) (node (lf 87420906365063) (lf 35737416622125) (lf 66526426882133) (lf 3228003)) (node (lf 100615985504407) (lf 16443187381) (lf 136905372803241) (lf 117657945423896)) (node (lf 35736342749201) (lf 846779546229620890) (lf 13724904574675183108148) (lf 16643981347))) (node (node (node (lf 10134610055) (lf 16241279072) (lf 10134610055) (lf 10134610055)) (lf 58827831894059) (lf 183623811153934) (lf 3506479)) (node (lf 97317584773257) (lf 132503030849705) (lf 1728715) (lf 3441009)) (node (lf 1253401) (lf 12282388647) (lf 129207851638955) (lf 14362001436)) (node (lf 88521290481808) (lf 35738222010417) (lf 2039929) (lf 102266795671606))) (node (node (node (lf 1138699) (lf 131957099724906) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 14027391120) (lf 3440961)) (node (lf 5570453523) (lf 8855301943827363070096) (lf 8929260084949279064226) (lf 3219847)) (node (lf 102815008776331) (lf 106115288719541) (lf 1657386792527724592) (lf 117658348077086)) (node (lf 1482915) (lf 680003) (lf 942139) (lf 117660227125306))) (node (node (lf 9664831626) (lf 1433647) (lf 1761367) (lf 3539279)) (node (lf 17044108140563) (lf 8929061900174174208146) (lf 15638257891) (lf 9664462864)) (node (lf 88521357615255) (lf 9150418326558640242840) (lf 7718330419) (lf 12886237248)) (node (lf 96218610196615) (lf 98531217821732469624815622) (lf 3482023) (lf 128655746220096)))) (node (node (node (node (lf 1335443) (lf 14362124374) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 1663051) (lf 3260709)) (node (lf 96217938911367) (lf 35737416622097) (lf 66526426882121) (lf 3359079)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 8855486620552901755048) (lf 128653061865496)) (node (lf 35736342732825) (lf 33539064438813) (lf 1117027414004498612) (lf 105564793733166))) (node (node (node (lf 13356032135) (lf 15704342629) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 6510223437) (lf 3309875)) (node (lf 7674638256168252850316) (lf 106114751766673) (lf 14094516378) (lf 3539313)) (node (lf 7969822190145161576596) (lf 35737953558581) (lf 1062978719843958954) (lf 15704342556)) (node (lf 1335331) (lf 1441187618644951072) (lf 1693419988130267192) (lf 117659958689846))) (node (node (node (lf 2885902347) (lf 136355548954736) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 63227757748243) (lf 3547567)) (node (lf 12013707411) (lf 32439284424723) (lf 893029) (lf 3383707)) (node (lf 12550627467) (lf 136902151184567) (lf 132506789224625) (lf 126454441230366)) (node (lf 1482925) (lf 1728707) (lf 2007229) (lf 126456320278586))) (node (node (lf 25840603766799) (lf 1360113478899384334) (lf 1540279456911376406) (lf 3424599)) (node (lf 30238650327059) (lf 4094074931) (lf 15503777959) (lf 131951059927056)) (node (lf 87971601793174) (lf 4094124059) (lf 16443662563) (lf 14362632278)) (node (lf 100617059360903) (lf 1035945575395639430) (lf 3522833) (lf 14362001475)))) (node (node (node (node (lf 1543626759) (lf 131955757547606) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 12175328511995280900106) (lf 3211559)) (node (lf 1187857) (lf 35737416572945) (lf 53332287234073) (lf 3539303)) (node (lf 100615985488007) (lf 30239992635415) (lf 7315742819) (lf 10603446300)) (node (lf 53330676293661) (lf 106115557187757) (lf 2039991) (lf 11677728814))) (node (node (node (lf 110510650499207) (lf 16241279077) (lf 110510650499207) (lf 110510650499207)) (lf 129205167055019) (lf 7583965257) (lf 3424567)) (node (lf 1812111379) (lf 132504104607913) (lf 193520556703776) (lf 3342709)) (node (lf 1269787) (lf 66524816023607) (lf 16175177963) (lf 10603487262)) (node (lf 811043) (lf 869298094524989600) (lf 16712114409) (lf 126456051843126))) (node (node (lf 11476770955) (lf 12684992683) (lf 14430134419) (lf 3342663)) (node (lf 14161207443) (lf 102816485367955) (lf 1941733) (lf 10939924496)) (node (lf 1302559) (lf 106115288703129) (lf 132506722107568) (lf 136350046027806)) (node (lf 1368103) (lf 1646787) (lf 3187075) (lf 136351925076026))) (node (node (lf 2080497675) (lf 97318524477583) (lf 14564384919) (lf 3318163)) (node (lf 47830836371463) (lf 7852236853) (lf 66528037642281) (lf 86871619387416)) (node (lf 1318945) (lf 11584825526706189451290) (lf 16309313747) (lf 15435874339)) (node (lf 8486285992611741450374) (lf 7047159881) (lf 3522841) (lf 1876163))))) (node (node (node (node (node (lf 1138823) (lf 16107044931) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 14564335817) (lf 3440927)) (node (lf 3154370575) (lf 96768768655502) (lf 972895731106496662) (lf 3514795)) (node (lf 100615582834835) (lf 16443154611) (lf 132506789404841) (lf 105563317338136)) (node (lf 18144022437905) (lf 103366643826858) (lf 2007157) (lf 16107462768))) (node (node (node (lf 9597689991) (lf 15435874400) (lf 9597689991) (lf 9597689991)) (lf 32438747504683) (lf 5436448781) (lf 3408175)) (node (lf 97316511015049) (lf 132503030849709) (lf 136903761928345) (lf 3342701)) (node (lf 7896026202252887867526) (lf 101717107957927) (lf 7181262891) (lf 12885426204)) (node (lf 106113677910169) (lf 12953559213) (lf 1892535) (lf 131953073193006))) (node (node (node (lf 110512261177481) (lf 131956831289446) (lf 110512261177481) (lf 110512261177481)) (lf 8633859947400709554314) (lf 53331750395921) (lf 3522875)) (node (lf 5570224147) (lf 8855234388183685070992) (lf 106994141370980030466244642) (lf 3506553)) (node (lf 32437673615371) (lf 35737953443865) (lf 1974385) (lf 105563719991326)) (node (lf 10773348927599370633250) (lf 1597507) (lf 136905641238713) (lf 105565599039546))) (node (node (lf 11476885643) (lf 15906250925) (lf 7852466261) (lf 3440975)) (node (lf 10201768082) (lf 133603213598867) (lf 1612345848116297766) (lf 9664225296)) (node (lf 1288047087694594062) (lf 136902151184537) (lf 7852679219) (lf 12482723875)) (node (lf 88858040197222780681601030) (lf 6912925767) (lf 3326211) (lf 12885729344)))) (node (node (node (node (lf 1204363) (lf 16643981379) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 14564270217) (lf 3178789)) (node (lf 96216999387271) (lf 62125695688749) (lf 53332287348809) (lf 3260771)) (node (lf 118208171548823) (lf 12685058197) (lf 132506789159081) (lf 10201333784)) (node (lf 53328528793617) (lf 102816283967642) (lf 16712114419) (lf 16644333688))) (node (node (node (lf 11208351879) (lf 16643981408) (lf 11208351879) (lf 11208351879)) (lf 58827026554891) (lf 183623811121166) (lf 3522863)) (node (lf 6493974569610265067656) (lf 106114751783057) (lf 1728667) (lf 3457393)) (node (lf 84628054252200188107210772) (lf 12282388631) (lf 129758144512202) (lf 786460)) (node (lf 105563922088088) (lf 1441187618913452080) (lf 66528306077753) (lf 105565330604086))) (node (node (node (lf 1812062219) (lf 133056611369066) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 16107839632) (lf 3473729)) (node (lf 82814444134824463330082835) (lf 1466419) (lf 8929278099347788546210) (lf 3244411)) (node (lf 10671579275) (lf 101717107974297) (lf 1657386792259289136) (lf 10603986974)) (node (lf 1417385) (lf 811075) (lf 876603) (lf 12483035194))) (node (node (lf 11543879818) (lf 26941189316623) (lf 48934106587159) (lf 3293523)) (node (lf 30238650343447) (lf 8929061901273685835922) (lf 128108608643239) (lf 15369109520)) (node (lf 88521357615247) (lf 1531963) (lf 7718199347) (lf 1597475)) (node (lf 127005338443943) (lf 118210990497927) (lf 3514795) (lf 131954281152576)))) (node (node (node (node (lf 1597587) (lf 15369683030) (lf 1597587) (lf 1597587)) (lf 12416589993) (lf 7181279307) (lf 3309861)) (node (lf 711647915559436422) (lf 62126769446959) (lf 66526426882073) (lf 3424615)) (node (lf 100615985488019) (lf 1499191) (lf 9150634525732254580904) (lf 131951596797976)) (node (lf 53328528777241) (lf 35738221977629) (lf 2040051) (lf 11677491246))) (node (node (node (lf 7305658333200028598407) (lf 15705350250) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 7583965261) (lf 3326259)) (node (lf 7674638256168252850312) (lf 132504104607917) (lf 53332287299617) (lf 3359091)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 129207784521898) (lf 16107044892)) (node (lf 319523) (lf 106115557171377) (lf 1693419988130136120) (lf 12214599734))) (node (node (node (lf 5033385995) (lf 136355683172466) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 12470512451469814947906) (lf 3178821)) (node (lf 14161191059) (lf 63225878470707) (lf 958565) (lf 83572547584016)) (node (lf 837756402512576650) (lf 101717107875993) (lf 132506990739664) (lf 128653464518686)) (node (lf 1876141) (lf 1859779) (lf 1941693) (lf 128655343566906))) (node (node (lf 2080514063) (lf 1360112928808026126) (lf 1540278906820018198) (lf 3473751)) (node (lf 47830836371475) (lf 7852171315) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 87971601793166) (lf 3959840811) (lf 16443662515) (lf 786467)) (node (lf 127005875364007) (lf 1646665) (lf 3391763) (lf 14362894422)))) (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 15772246155) (lf 3309863)) (node (lf 26939175854093) (lf 62126769446953) (lf 66526963769369) (lf 3211625)) (node (lf 118208171532423) (lf 1396146674501828646) (lf 7315742795) (lf 1335324)) (node (lf 53328528744465) (lf 12953559227) (lf 1990887) (lf 11677769774))) (node (node (node (lf 92919001325703) (lf 16242221170) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 7584096337) (lf 3473719)) (node (lf 3422724115) (lf 132503030800529) (lf 1585320401054597152) (lf 3252619)) (node (lf 17044376608787) (lf 66524279136297) (lf 132507057873069) (lf 10940039198)) (node (lf 1368227) (lf 106115490054320) (lf 16712114393) (lf 128655075131446))) (node (node (lf 13624254603) (lf 11611234445) (lf 16309182611) (lf 3244363)) (node (lf 12013756563) (lf 133603213615283) (lf 2007269) (lf 95667175669776)) (node (lf 18144022454287) (lf 136902151184565) (lf 1085497268139327664) (lf 11677319203)) (node (lf 30239724216359) (lf 1876169) (lf 3195139) (lf 12885450816))) (node (node (lf 3154239499) (lf 792729753094504590) (lf 14430134471) (lf 3375457)) (node (lf 47832447049751) (lf 7852171285) (lf 108807456308923179341512744) (lf 10939990040)) (node (lf 18144022470681) (lf 103916399648939) (lf 16309313715) (lf 15436374118)) (node (lf 8486322021408760414342) (lf 14027399367) (lf 3391773) (lf 15435874371))))) (node (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 15638077641) (lf 3473695)) (node (lf 87420906365067) (lf 96218677297294) (lf 1777753) (lf 3539297)) (node (lf 118207768879251) (lf 12685090997) (lf 136904835915977) (lf 10201096216)) (node (lf 35736342749209) (lf 103366643826842) (lf 66528306159701) (lf 16241279011))) (node (node (node (lf 10134560903) (lf 15704342624) (lf 10134560903) (lf 10134560903)) (lf 58827026571307) (lf 5436432455) (lf 3440943)) (node (lf 97317584773263) (lf 106114751783081) (lf 136354006221000) (lf 3285391)) (node (lf 7896026205551489900678) (lf 12416639155) (lf 130307900334251) (lf 548892)) (node (lf 106113677910161) (lf 864795044787683500) (lf 1761463) (lf 133052584837166))) (node (node (node (lf 110512261243017) (lf 133056342933606) (lf 110512261243017) (lf 110512261243017)) (lf 8633913990596238000266) (lf 62128917192721) (lf 3350935)) (node (lf 3422773267) (lf 8855301943827497320592) (lf 133606435250403) (lf 3539321)) (node (lf 102815008776339) (lf 66524816023593) (lf 1657386792527921232) (lf 10603749406)) (node (lf 1384611) (lf 581699) (lf 1121530463204868280) (lf 12482797626))) (node (node (lf 13624369291) (lf 15906218125) (lf 5973385237) (lf 3457359)) (node (lf 12080816274) (lf 6863008549520194945170) (lf 1612345848116068390) (lf 13087408144)) (node (lf 1288047087694561294) (lf 136901614182553) (lf 64329148424243) (lf 12483584058)) (node (lf 88859811084653856798556166) (lf 5839052807) (lf 3350935) (lf 15369502784)))) (node (node (node (node (lf 1335435) (lf 16644595832) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 15638012041) (lf 3195173)) (node (lf 96217938927759) (lf 35737416622121) (lf 66526963769431) (lf 3309923)) (node (lf 100615582834823) (lf 16443220149) (lf 136904835670185) (lf 15369175064)) (node (lf 53330676293663) (lf 1548349) (lf 16443662517) (lf 100067235512366))) (node (node (node (lf 13355835527) (lf 15435874405) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 183623408467982) (lf 3162419)) (node (lf 7674566190327676371080) (lf 132504104607919) (lf 1663131) (lf 3482023)) (node (lf 6789122479188201341064) (lf 828762948696850582) (lf 129758144512170) (lf 1875996)) (node (lf 105563922088080) (lf 1441187618913452064) (lf 66527500640313) (lf 12214362166))) (node (node (node (lf 2885804043) (lf 136355146301546) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 1728595) (lf 3506497)) (node (lf 10134659219) (lf 32439284441139) (lf 827491) (lf 3342715)) (node (lf 12550660251) (lf 106115288719529) (lf 132507057856689) (lf 10604027934)) (node (lf 1482921) (lf 1630403) (lf 207815348928570) (lf 12483076154))) (node (node (lf 1171471) (lf 1360113478899417126) (lf 1540279456911474758) (lf 3342675)) (node (lf 47830836387863) (lf 1482805) (lf 15638257831) (lf 126453501706256)) (node (lf 88521357582479) (lf 4094124083) (lf 63228563054643) (lf 1597603)) (node (lf 100616656707719) (lf 127007083520135) (lf 3547567) (lf 133053792796736)))) (node (node (node (node (lf 873787397950750854) (lf 126458199326806) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653513) (lf 5167996939) (lf 3326245)) (node (lf 783705509597364358) (lf 62125695688721) (lf 66526963769429) (lf 3457383)) (node (lf 118208171532435) (lf 31339772796951) (lf 9150666052578913616040) (lf 133051108442136)) (node (lf 35736342732817) (lf 35738221912093) (lf 2040039) (lf 13087653934))) (node (node (node (lf 1122313) (lf 16107044965) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 5436448785) (lf 3359031)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 193520556769360) (lf 3277173)) (node (lf 7969822190145161576584) (lf 35737953558569) (lf 1941613) (lf 16241279004)) (node (lf 352291) (lf 106115557105825) (lf 13872496542763149099064) (lf 12214640694))) (node (node (lf 5033517067) (lf 7315365933) (lf 12470512450370236071954) (lf 3293509)) (node (lf 10403111059) (lf 92487031319405306755432466) (lf 1876195) (lf 9663905808)) (node (lf 10478020867438799962132) (lf 136901614297257) (lf 132506990739632) (lf 131951999451166)) (node (lf 1876149) (lf 696397) (lf 16376496316) (lf 131953878499386))) (node (node (lf 3154255887) (lf 97318524510375) (lf 14564384979) (lf 3490135)) (node (lf 47832446984211) (lf 4094107701) (lf 1908841) (lf 136349106503696)) (node (lf 87971601760398) (lf 3959840795) (lf 134706483716275) (lf 1335392)) (node (lf 127005338427527) (lf 5973352521) (lf 3162391) (lf 786499)))) (node (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 128656485138570) (lf 3162411)) (node (lf 44533509398543) (lf 62126769446929) (lf 136903762043081) (lf 3309929)) (node (lf 118209782210711) (lf 1396146674501828630) (lf 7315742763) (lf 11677319196)) (node (lf 53330676293657) (lf 12685107381) (lf 1990871) (lf 15369355310))) (node (node (node (lf 110511187370119) (lf 16643981413) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 6510223377) (lf 3506487)) (node (lf 5570207763) (lf 132504104607889) (lf 1585320401054597152) (lf 3375481)) (node (lf 17044376608779) (lf 66524279136281) (lf 15906726061) (lf 95668115193886)) (node (lf 1400995) (lf 106115490054304) (lf 16712114361) (lf 131953610063926))) (node (node (lf 10403045515) (lf 15906218155) (lf 1089988771729391762) (lf 3293515)) (node (lf 14161240211) (lf 133602810945683) (lf 1892455) (lf 100065222246416)) (node (lf 17044242358287) (lf 136901614280857) (lf 1990771) (lf 11678277678)) (node (lf 56628003282983) (lf 15302459586) (lf 3227907) (lf 13087801408))) (node (node (lf 25840603750407) (lf 96768768688294) (lf 118211661586583) (lf 3440993)) (node (lf 47832446984199) (lf 12416622771) (lf 108807751456828358694338600) (lf 95667712540696)) (node (lf 18144022470673) (lf 103916399648923) (lf 16309182643) (lf 15704342563)) (node (lf 8486322024707295297670) (lf 14564270279) (lf 3522845) (lf 15436636262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e37582970f35 0x1e4a269c4d30a71 0x1b8a42cc297053e 0x216642c86dd052a) (w 0x138a42dc43d0851 0x139242ec3c7079a 0xf7a42fc1b50376 0x21642a64861880a)) (q (w 0x2196039827090c7 0x1802433c6d30d25 0x21a632486018da6 0x1b0c313486b82c6) (w 0x20b2437c69510db 0x1c42438c82509f2 0x1b4c3244873893a 0x20a424e871490eb))) (q (q (w 0x17bc328487790a6 0x181243cc3b30ca3 0x209243dc6950d86 0x193a439c84910e6) (w 0x21f630483b30bda 0x1b0243fc13b070d 0x220e32588818d86 0x1aaa442c3b30b66)) (q (w 0xf7a443c6c10d86 0x1b4c31148898942 0x1b04361867e9117 0x16d4447c4bd111b) (w 0x224e27c85b09123 0x59c44ac6010cf9 0x226636986be912f 0x1b062f486c10b69)))) (q (q (q (w 0x1afa44dc6d30cf9 0x111c36c489d90ce 0x17ac34b489f8eae 0x21d643a86229143) (w 0x1aa244cc8990c6d 0x22342da48a38da6 0x182e2f7860a914b 0x14e430886bd0d45)) (q (w 0x1a8e11d82868a73 0x1aa2453c1e104dd 0xa541d948a99116 0x18a435786069157) (w 0x22be1c88734915b 0x22c61e883d50a59 0x22ce223819d0979 0x1532431c4f910c5))) (q (q (w 0x1aa41d984bd0b5e 0x5a45ac6490cfa 0x18ba45bc1c105ca 0x47c0bc462f8d92) (w 0x22ee19d831c9173 0x1522349c8a30d25 0x592443c5b9110e 0xe3c43f48bd915a)) (q (w 0x192430383af02ca 0x188c31485f10bd6 0x62407681668be3 0x21fe17f82e68c47) (w 0x22fe12d825f0bad 0x14b2460c53b0aa9 0x21a40b348c38a76 0xd6c0ec48c58762))))) (q (q (q (q (w 0x23260868176918f 0x1cfc3cc810d02e5 0x1fd43b980169197 0x1d8c0488016919b) (w 0x4ba467c78f0f62 0x1a1434148d186aa 0x12ec46ac64f11a7 0x2366357866691af)) (q (w 0x19a246dc2bb0785 0x237631586698d0a 0x12ea46fc5e90c75 0x1b4432148e1912a) (w 0x238e46b83b08c87 0x1dae3ef876b002d 0x23963bb87f9002d 0x1d9e3e48767002d))) (q (q (w 0x18a2463c361118d 0x193413986298bd6 0x4400a815491cf 0x1de63bc801682ab) (w 0x16d2474c6d30c6d 0x23a432448eb9106 0x18fa477c32111db 0x182419088f18bda)) (q (w 0x19ce361867291e7 0x23de23988f58c0a 0x1afc338c6d30ce1 0x23ee46f860491f3) (w 0x23f62a685ef0d65 0x23fe30488f10645 0x5a094c0d70251 0x4ba480c7b10ec6)))) (q (q (q (w 0x18b2481c3510216 0x241e13989058bde 0xf02484c6730cc9 0x207a485c3a50542) (w 0x24363f087b30676 0x1ed43d9848f0f85 0x2446338867c921f 0x20b2304c5ed0c11)) (q (w 0x244e3da87e30676 0x17b62f686830975 0x1e641cc82a703b1 0x9843e588150ee6) (w 0x245e15081d8922b 0x18c248cc14b002d 0x178630982d70bc2 0x184e40a877303b1))) (q (q (w 0xe12318c65507b1 0x175a32ac1bf0382 0x231c48dc4db09ba 0xe941e046558caa) (w 0x7142f38616918f 0xf6417c86590bcf 0x185e048817485f3 0x51c48ec10302e5)) (q (w 0x1dcc3fa8918923f 0x245e15389168ee7 0xe6c1de82590709 0x240e0d289029233) (w 0xefa490c39d070d 0x222c33e4923873a 0x1d8c48f8016924b 0xec23b1c7ab0f62)))))) (q (q (q (q (q (w 0x53c0bc492791aa 0x1e6c11c88e49253 0x24b611d827e9257 0x24be0a5809102f1) (w 0xef2498c23b0a61 0x14e40e24933855e 0x24d647383b08a73 0x5a49bc14902e5)) (q (w 0x1b4c33149398292 0x10b449ec67d1277 0x250634a84e6927f 0x25024a1c8d90c0d) (w 0x245c46345e98bd2 0x1ddc411879b03b2 0x231e45086748eef 0xf0231dc86d0c75))) (q (q (w 0x39a436c3a5056a 0x23dc0b34917861a 0x251636186649283 0x251e3e983910e61) (w 0x252639b83910fb1 0x59a4a5c4f909cd 0x1e5c00b494d90fa 0x344073475f8ebe)) (q (w 0x254618180e6929f 0x59a4a9c2390505 0x7ea4aac273115a 0x101c28a41fb837a) (w 0xa124abc5590aae 0x1cc24acc1e9054e 0x256e3e987530282 0x25761cc82d90709)))) (q (q (q (w 0x257e202840b0ab5 0x1ea24b0c5eb0d59 0xdaa4b1c799091e 0xeca4b2c1cd03a6) (w 0x155c41449678526 0x1ad636986b492d3 0x7e24b5c2150581 0x2224242496d841e)) (q (w 0x25c6166838492df 0x167c42349738446 0x167440e49758b46 0x25d64ba8977902e) (w 0x25e617f8307070d 0x9d24bdc2150c25 0x1b242ec497d8c76 0x25fe0e280030c1a))) (q (q (w 0x16d2113c227045a 0x12742da422d8b0e 0x260e1c783869303 0xefc097839901cd) (w 0x21242d1881e930b 0x165c2cc8816930f 0x20724c3c9871313 0x207a4c5c5950b32)) (q (w 0x262c42a898d8b3e 0x1ecc2d0881c931f 0x169c2cf87c09323 0x21d41d849919322) (w 0x1764001499384e2 0x22642dc45d98bb6 0x6fc14345db8642 0xcec38c4995837a))))) (q (q (q (q (w 0x6f40fc49978672 0x266619d879283f3 0x17bc322499b8f1e 0x191619f85b48bdf) (w 0x223c4c0c33f1301 0x3a40bc488f893a 0x267e0f084e8933b 0x26860e184d70995)) (q (w 0x14d24d1c5eb0c79 0x14ba4d2c06500ce 0x26a611189a78a6e 0x244c19f81a50e19) (w 0x112a4d5c82d062a 0x26b62ab8559080e 0x26be03080630a69 0xeca4d8c8a904e5))) (q (q (w 0x22342dc49b38676 0x13e42dc44bf897e 0x26de29d852e936b 0x1932451c8a30cc5) (w 0x15322f5c6ad0bd6 0x1d12356c4f9088e 0x16643d949b98676 0xcec40749bb8b36)) (q (w 0x1840ba49bd8fbe 0x165426549bf80ca 0x169426549c18b2e 0x116c25949c38b42) (w 0x5ca4e3c151138b 0x164c45f49c981b6 0x23b418f49cb83a6 0x12124e7c3af139b)))) (q (q (q (w 0x274600a8889020e 0xa0a4e5c9cb0489 0xa0a4e9c25b04c2 0xc40fe49d5841a) (w 0x275e1418287041a 0x12ca34bc9a30d2d 0x27660bc89a38902 0x1c2a4edc5850bad)) (q (w 0xc54486833f034a 0x277e1a783bc93bb 0xa122a8c5510a85 0x140c2aa49e18552) (w 0x22a6454827093c7 0x27961e883d30965 0x279e22384f9097d 0x138a4f4c5850b69))) (q (q (w 0x3c438649eb89ee 0x24e6407893893db 0xa543d282930de5 0xcfc3f849ef84d6) (w 0x27ce22c84b293e3 0x5e2361c6c30d29 0x74c16549f58292 0x156410c851493ef)) (q (w 0x12542da45158aaa 0xb240e682c693f3 0xb26166838c858f 0xc824fdc8e90d51) (w 0xa1a34bc4e70d2e 0x107425949fd847a 0x22a6454854a93ff 0x5a316c8fd0c59))))))) (q (q (q (q (q (q (w 0xc7a37ec7090dfa 0xc1c1e048fd91be 0x74c1628a018786 0xc041df4a03839e) (w 0x25fa43fc87f05ce 0x5a502c2cf05a6 0x8541b541c7838e 0x5d2503c3c1077e)) (q (w 0xb8c1c64a09810e 0x28361cd83889417 0x283e1e18261077d 0xf7a264c4d70991) (w 0x12e2508c1d1008a 0x111c25e4927924e 0x285634286b09427 0x27fe2e489ff0f45))) (q (q (w 0xeca50bc4910971 0x286e18f8a1991da 0x28763c780730dbd 0x15942f0c5e10389) (w 0x23d42384a1f85ea 0x225425c4a2182c6 0x289607781629447 0x132e2cf85a30995)) (q (w 0x289e18f88fb02cd 0xe1a475c8eb075d 0x14ac1c64a29829e 0x28b60a784b31457) (w 0x12da517c2bb0aad 0x10f42158a31927a 0x11cc48884bc9467 0xa2427b855a946b)))) (q (q (q (w 0x28de1a483b30b72 0xc3e182830f0709 0x59451cc8950979 0x28f603a843f1477) (w 0x12fa51fc14102c5 0xa1a25fc4f9093a 0x68c0bb49d593aa 0x1a0e50a86829483)) (q (w 0x12ea50ac43d0a95 0x107429a4a43887a 0x12f449e8428948b 0x23c64788676948f) (w 0xc7a524c2cd063d 0x29360b18a4b91f6 0x151a527ca3902c5 0x23dc0b14a51887a))) (q (q (w 0x282a529c0fd11ef 0x10e425e4a55847e 0x296615c83c294af 0x1c7a52dc20d03f5) (w 0x19641ec4a5d8306 0x4ec52e81628cb3 0x297e08986fe94bb 0x12e431bc89b0c6d)) (q (w 0x28d2530c31f1137 0x138a531c0f1033e 0x13e421e85470d26 0x19de342867694cb) (w 0x1902342c17b02e9 0x1a0c25b46418ca6 0x8741e14a678a8e 0x151a534c2bb0ab6))))) (q (q (q (q (w 0x29ae21e885b1146 0x11ba536c2bb0779 0x3f40b14a6f87ca 0x29ce1e0879294e3) (w 0x11c253ac4f909c5 0x12da53bc67f0ce6 0x244425b4a79887a 0x195c1ec491188e6)) (q (w 0x195e44685b087b3 0x29ee2eb8585096e 0x12ea53ec19b0e3d 0x2a062158a7f927a) (w 0x104c21f818d00ea 0x1abc30381649507 0x24fc25e46678cce 0x1b4c331885a8d5f))) (q (q (w 0x1b4e0a984b28cc7 0x28d249fca3110b5 0xc7a518c0ef0312 0x29d43d24a8581fa) (w 0xd2452f4a878f42 0xeba52fc7931336 0x1a52544c5b91106 0x104c2964695928a)) (q (w 0xa2427b8556928b 0x266c0d083b30b72 0x10f449f499b8f26 0x24fe259841307ca) (w 0x2a2e06e80d902e5 0x902546c3e510b5 0x5da547c37d04b6 0x592548c17300be)))) (q (q (q (w 0xf842164a9380ea 0x2a5e19c83b2952b 0x25424d0c3d51341 0x70c264495181a6) (w 0xbae0e082ea8993 0x164a0ffc1bd03fd 0x70c266459389ba 0xfce1e783f2899b)) (q (w 0xba21f8c3cf07e1 0x6fc12042e98382 0x90e0df82428483 0x912123c1bf048d) (w 0xf4c22f4245837e 0x7f60de81fc88bf 0xb9a176c1c105d9 0x6fc12442e78382))) (q (q (w 0x150e26d85428493 0x144220fc3d1083d 0x1364289451189b2 0x145e26c85168a27) (w 0x27024b6c1bd12d9 0x70c4e149c18386 0x132e0e184ca9387 0x13f2547c1c1151d)) (q (w 0x13542c544fd89a2 0xfae1e383ea8b17 0x8ba20dc3c90835 0x134427f422f836e) (w 0x1406268850089ff 0x79216bc1b905ad 0xf2c22b41e5836a 0x11561e5845488af)))))) (q (q (q (q (q (w 0x13120f3c1b503cd 0x136c2a844c58376 0x27f604889fc8aa3 0x207a32ac39d0ca9) (w 0x26544eb49dd93ba 0x24e63c68938932b 0x287a43fc1c110fd 0x6dc11349d789aa)) (q (w 0x272e0df89ca844f 0xa50fc49114c5 0x179400145e38bc6 0x17762ee80028bcb) (w 0x332001c5df0005 0x18340e240cd8bea 0x17d630781c48bbf 0x712306c6110389))) (q (q (w 0x1b342e741c58c2a 0x173e36785ce8c1f 0x3322fec6d10bf9 0x194c2f940cd8da2) (w 0x17ee32985fa8be7 0x1a222ffc6530bfd 0x1b242fb46118d92 0x185636486188bef)) (q (w 0x177230cc6c90c3d 0x1b2c2fa45dd8d96 0x187e35e868a8beb 0x1832001c6bd0005) (w 0x1a9c346460d8d7a 0x17e633d85f88ca7 0x19b232fc67b0cbd 0x19ec2f1466d8cf6)))) (q (q (q (w 0xf6633d83d88bc7 0x179231ac6470c69 0x6f400b45e58c8e 0x72e0e58016837b) (w 0x5a0e1c1c3002d 0x6fc00b41b38366 0x7060e08016837f 0x5a0e4c1c9002d)) (q (w 0x1df400b46478e7a 0x1a263c480168cf7 0x5a345c785002d 0x1e3400b468d8e3a) (w 0x1af63c080168d4f 0x76200bc6db002d 0x3c0ec40098012 0x4e00981d8801f))) (q (q (w 0x13120ecc76f03b1 0x1de2262c4cf079a 0xf5426444cf8ff6 0x133626b84cc8d93) (w 0x270a365c3d51381 0xf5426546cd87aa 0x70e1ea81c28997 0x7620d9c76d0365)) (q (w 0x1d2432341d98ff6 0x19ee3ff867a8c8f 0x1a2a344c80b0d11 0x1ca4346468b900e) (w 0x1a9e40786a68d1b 0x5a35ec8030d79 0x6e44eb40178dce 0x1b460c68a3c8d9f))))) (q (q (q (q (w 0x1b6e249848b07b1 0x1b9e00780090381 0x91238ec391075d 0x96c122472980ca) (w 0x37c39ec38d070e 0x17ac2a5476d801a 0x18ca3bcc3b10edf 0x23e423846338bc6)) (q (w 0x2424217477d8b6a 0x1e06074806f08e6 0x152a3c2c667085d 0x1794348478992c2) (w 0x1fee03082448f1b 0x16e24e0c2090bcd 0x13dc441c3b31106 0x270e2ac85550512))) (q (q (w 0x3c00980090ebd 0xd841ad82b513af 0x28f63cf83bf0782 0x10aa531c60b02cd) (w 0x1d422086678cce 0x2a6e28e854a9533 0x1df254ec0ef1441 0xd8c4eb477d81e2)) (q (w 0x14b254fc79f06ba 0x3c42384aa18a6e 0x2a9601681bc9547 0x1a7a3bec33f0ef9) (w 0x1a7427e43d987b2 0x22c0bb44fd8bea 0x18142b186c08beb 0x16d234eca25153a)))) (q (q (q (w 0x1d7a34fc31f0ace 0x5da360c9d10222 0xa242a649d181d2 0xcc42d683c3144b) (w 0xefc13082c4954f 0x2a9c2dc4aa98786 0x1afc2d886a90d7e 0xad41cd83c0954f)) (q (w 0x2ab629e85569557 0x17ae1d985eb0a99 0x275a557c3e509c5 0x66c49349d78f3e) (w 0x2ace51789d69563 0xe8c1e1836113ad 0x1e4c1e083a5156b 0x12ec2a68a7d0512))) (q (q (w 0xeba53ec43d09f2 0x81c2d94ab7833e 0x1c7a27dc4fb0a9a 0xff42aa4ab9832a) (w 0x101c2ab4abb8802 0xc4409a4abd8ab2 0x14400d85e4957f 0x115a560c42d0852)) (q (w 0x2b0e2378473018a 0x1b7415f8ab51479 0x5ec0cd81990f26 0x19ba51ecab90dfe) (w 0x11cc06284571582 0xafc1e140c588de 0x10a4028841a956b 0xe8c5594ab9885a)))))))) (q (q (q (q (q (q (q (w 0xe3c13089270f26 0x179c3504ab38512 0x230428183de8d43 0x2b1e46a84b8958b) (w 0x1b042424ac9875e 0x1e5c1ef8abb0d83 0x14b420e84ab0f3e 0x2b2e29d85a31342)) (q (w 0x27fa566c04b0bb1 0x27fe2e5879102a6 0x224a567c14f02e5 0x19c4440846f0ac6) (w 0x1982568c67d0cfe 0x164a569cab91582 0x2b143d24ad5860a 0x1e7c3cb8431087a))) (q (q (w 0x53c538873e958b 0x275c18283870276 0x2acc51782b50bae 0x112436e81991336) (w 0x2304328860b1102 0x2af438f86870cfe 0x14ec1ef84b70a06 0x266e3c7879f0f2e)) (q (w 0x5e408481030ebd 0x12cc2098a3300de 0x18740f34ad7829e 0xf9c2f184fb0646) (w 0x4fc09e85630ada 0x60c538847108e6 0x13ee3ae879501fa 0x172c3c889ff15ad)))) (q (q (q (w 0x5e40d1809695af 0x1c00680db123e 0x1e440a78ad708be 0x11c256bc7a70b96) (w 0x3c44c08ad98ac6 0x13ec39f8ad70dfe 0x190433889611102 0x19f4340867f0c16)) (q (w 0x1e9425b871f0d0e 0x16943c78ac51336 0x258c3cc87a909be 0x17243d185cb0f22) (w 0x12bc1c344fb8f4e 0xb64562c39f1337 0xaf415b852d13ae 0x1e9436e853b0ab2))) (q (q (w 0x2684218843d087e 0x10a429d894495af 0x2b4449d89458f4a 0xf9456b84b70cfa) (w 0x13ec3d089a10b52 0x172c2e487910f46 0x258c3cc87a90f4e 0x2b46305816289f7)) (q (w 0x12da56bc39d0711 0x288c53848a5914a 0x4ec0a7873f0306 0x29de53b84b895b7) (w 0x2a9a56ec59d09f5 0x118c4494aa789f2 0x19c444080c508de 0x12dc33e867f1276))))) (q (q (q (q (w 0x5ca56fc3e5087a 0x2ac23c0c1750f02 0xe8c2eb4ae18722 0xad415d89d70b1e) (w 0x2af41448ae10f26 0x2b8e2e687a30a76 0x10c443389eb1181 0x2b9625c8a470cfa)) (q (w 0x5ec0c187810e7d 0x183c30f84c515ca 0x2b7c3d283e50a32 0x155a3c0c7950eba) (w 0x275c51e850d1566 0xe2416e85d50742 0x1e0420f8069071a 0x1e4456d84b30826))) (q (q (w 0x1e3c1ef871f15c6 0x1e943cf87970b42 0x157c56e87a115be 0x1ea43cc896309f6) (w 0x151a3c0c7950eba 0xadc5394ab39542 0x28f40cd87910742 0x1b741ef871f15c6)) (q (w 0x12dc3d2817b087e 0x19cc33f8adf0972 0xf943c0844f08de 0x13ec2af8add0f42) (w 0x1d743ca879f0f2e 0x13ee4b187990f52 0xe243c0c30105d1 0x58a539c38d12c7)))) (q (q (q (w 0x167c3d34adb91c2 0x28f44e14add8b96 0xadc242879314be 0x230436e840b057e) (w 0x2aec55e8431087e 0x102c4604a5f8a76 0x159418f4adf880a 0x1214074888f067e)) (q (w 0x8dc51e85a70f1e 0x19042d189a10a5e 0x2aec52f84b70d0e 0x17243d18adf0a76) (w 0x168c4d0488f8f4e 0x1e4444784ab0a5a 0x14ec38f87a915ba 0xf7c56f8acb0dfe))) (q (q (w 0x17243d187970f3e 0x1bfc24e84fb0f4e 0x13ec3d48adf1596 0x1e9c1ef85c90f46) (w 0x792447c7970f3e 0x29ec30a839d1332 0x14dc10383e90bbe 0x16e454384e504aa)) (q (w 0x15842c4854d0a8e 0x168c3d0889309f2 0x1e9421e875d0f3a 0x19fc43389611102) (w 0x185625b867d0d02 0x1b023cec7a5087a 0x5ec53e46c18f3e 0x24ec34086a90976)))))) (q (q (q (q (q (w 0x12cc209885b11b2 0xf841f6875f02a2 0x1bfc2d187a10d82 0x27fc3ce8487093a) (w 0x1e9a360c7a5087a 0x18563d2843d0c2a 0x232a3cec6411491 0x2aca465c17b0306)) (q (w 0x168c3d089a109f2 0x232c25d868112c2 0x185424e86ff08d6 0x10f436084ab095a) (w 0xf7c38f888f0f4a 0x1e5c3d385c90f46 0x13ec56e87910f3e 0x13ee27d859f0f52))) (q (q (w 0x1db230ac44f08dd 0x1db622f86c181c2 0x160a447c3e508e5 0x39a465c4ad0a4e) (w 0x33e09b8139019e 0x230209cc4fb0f35 0x10c421e87a50a12 0x1e6424886fe89f7)) (q (w 0x21c3af81170206 0x1d7e0b981750056 0x24fa4ccc2bf0ab1 0x117a49fc3e50c2a) (w 0x12cc37f81790206 0x10b4209849100de 0x1e641f28a8d127e 0x251249fc6711276)))) (q (q (q (w 0x16643cc893f07ca 0x26843d0814f1276 0x13ec2e587910b2e 0x1e8c3cb879f07be) (w 0x1b7249fc7a70b92 0x12dc0bd81990ebe 0x1c7c49f867d0976 0x1e8c0a783df09f6)) (q (w 0x1cfc2e585c90f22 0x1e9c09c879f0f2e 0x3d423a46dd8f36 0x12941ef445388a6) (w 0x24fe1b283c28ebf 0x1e3a4a2c5970271 0xd5c3c986ff143e 0xba21abca9f06ce))) (q (q (w 0x27fe1c2838901ba 0x13dc28485470f49 0x29744bc89d6947b 0x14fc07e85c706ae) (w 0x166c296878f0ba2 0x198455c8421147a 0x104c03d80810bca 0xf94214842d08a6)) (q (w 0x25143d0875d0f2a 0x19c449d86870c16 0x12ec34089610cfa 0xf7c27d871f0306) (w 0x4e43d187970f3e 0xd5c2cc879886af 0x1b743cd89451342 0x1e9c2e485cb0f22))))) (q (q (q (q (w 0x165c3d043578272 0x1bfc3cc8a3107ca 0xf7c27d84a5093e 0x17243d18357090e) (w 0x1e7c3cb879b0dba 0x2a821abc7a70272 0x235425e44538826 0x12960768162893f)) (q (w 0x175a27dc14f0711 0x16541ab46dd8a82 0xe6c1de41398272 0x131430885de86af) (w 0x1c7e12f82408dff 0x2a8a3aec53f0bad 0x1a0c2a547918922 0x1e8656f84a68f3f))) (q (q (w 0x12e23d1c67108dd 0xe8c4eb488d911a 0xa742f34945874a 0x159c18f49d78532) (w 0x28c607e81668acf 0xefa51ec4311181 0xacc32a4a5d86a6 0x297e1ce83bf0782)) (q (w 0x1a1a53dcadf07bd 0xc041734a7d90f2 0x2a7e2828a2e950f 0x12f2550c2e50719) (w 0x12f2551c5470d06 0x195c25e4acb891e 0x2b7617d85b28caf 0x284c56fc6830a99)))) (q (q (q (w 0x4540b94ae3888e 0x25164a283be95cb 0x175a573c0ed144d 0xc2c1df4ae98b1e) (w 0x2bb618585d695d7 0x1e7e223879f1425 0x2852577cadf0979 0x13142714af192c2)) (q (w 0x85c0528aa895e7 0x290a052c13702ee 0x146c2624af591a6 0x8e41c44af78ac2) (w 0x109423382f895f3 0x5640ab820704a6 0x81e0a787aa82af 0x25a129c3490f85))) (q (q (w 0x8ec1c642f984d6 0x119e03281be884b 0xa1257dc4c70a69 0x8fc1c64afd855a) (w 0x12741a48ac895ff 0x2c0e43a82709603 0x2c160a181450bc9 0x2c1e145828f0bbd)) (q (w 0x2c26145828f0389 0xe32585c14f0965 0x2c3e1c48b0d8602 0x1ee4009800f1201) (w 0x2c4e21f86de9623 0xa12588c0091621 0xac41414b15811a 0x2c6611d8388962f))))))) (q (q (q (q (q (q (w 0x2c6e0a4810302f1 0xa124a0c0ef1281 0x23c36f4b1d8562 0x160c2d44b1f82ea) (w 0xb741c24b218992 0x52c0a389009647 0x2c9e49e842a964b 0xf0a588c7b91621)) (q (w 0x2cae15c8b2986c2 0xe1a596c35b077d 0x168c4874b2f85ca 0x26ec3e14b318b2e) (w 0x220a599c49d0922 0x7f2441c29509f2 0x227427344f389e6 0x2cd627c889d8b72))) (q (q (w 0x224a59bc21303f9 0x69c1e14b399102 0x2cf60f6827e9677 0x2cfe1c480dd0709) (w 0x2c4a5a0c2610ab1 0x2c42589c78f011e 0x162a5a1c35b06c2 0x151a35cc2f50d72)) (q (w 0x19a421a84290842 0x2d1643386a90d32 0xe2a5a3c1990e35 0xc141744b498baa) (w 0x2d3629b854a9697 0x702349c69309c9 0x255a5a7c0d90056 0x9c25a8c1cd054a)))) (q (q (q (w 0x1aa42a64b53920a 0x18b6316827296ab 0xeca5abc11713e9 0x3640e048ef91de) (w 0x2d6e08b893696b3 0x29ca5aec24d12fd 0x6f41434b5f8472 0xce44774b61837e)) (q (w 0x2d8e08e817691df 0x2d961c881970761 0xe241c6839905d1 0x14d438f852c96cf) (w 0x2da608b81728e3f 0x78e0f181df12fd 0xb225b5c2970dc1 0xb2613783230446))) (q (q (w 0xc725b6c6190bbd 0xa5454b4b6f85aa 0x21d643a826e952f 0xc725b8c2b506ad) (w 0x264a5b9c64911d2 0x117c2594b75852a 0x52406d817896ef 0x2dee22f86d296f3)) (q (w 0x2df6002800d0249 0x2dfe2eb82650a85 0x7844124b81877a 0x2e160ed826e9707) (w 0xbaa5c3c06f02f1 0x14242aa4b898602 0x1dc04286d89717 0x2e3e1f2842c971b))))) (q (q (q (q (w 0x2a8a5c8c4410a99 0x2e0c3da4aa3887a 0x2e4e22086ea9707 0x10f4593cb270979) (w 0x2e5e07e8954972b 0x11c25ccc3e51281 0x3b44a64b9b81fa 0x14f629e852e973b)) (q (w 0x10aa5cfc0fd144d 0x2e8e3358ba1887a 0x2e9642283e5085d 0x2a342f4c5e90cc9) (w 0x2143a24ba787ca 0x15a62b484e29753 0xf94338886708de 0x1bd415687ee9757))) (q (q (w 0x3c0048688975b 0xa840044baf907a 0xa843734bb1854e 0x243b34bb3854e) (w 0xe325dac7d1001e 0x24c0bb4bb7829e 0x24725ddc1091773 0x6f413f491d8292)) (q (w 0x7640078009037e 0x9fc02f8aa4977b 0x4c5da4aa58506 0x2efe0a58388976b) (w 0x2ef25e0cb3f1549 0x2f041c44bbd8026 0x1d4a5e1c2311783 0x3c3234bc587ca)))) (q (q (q (w 0x1d4400987510012 0x2f262c985d6978f 0x245e5c0130ed5 0x2f363f382310472) (w 0x1f9c004800f1795 0x2f3e049876a9797 0x2f46081814702f1 0x72e04880930395)) (q (w 0x16d25e7c091179d 0x123c3f0488d911a 0x51c0a5876a97a7 0x2f5e07084b297ab) (w 0x2f663f483e50fc1 0xe125edc59d0b3e 0x83c13f4bdd860e 0x14fc5e44bdf842a))) (q (q (w 0x68c2fa4be18742 0x2f9649e84bc97c7 0x12ca5f3c3a113fd 0x2fae0708be9883e) (w 0x1e8a5f6c09702f1 0x15045a84bef87ca 0x2fc629f852e96a3 0x274c1c44bf38466)) (q (w 0xbfc5ee4bf58462 0x52c0a388e497bb 0x10f425e4bf78f9a 0x2fee22084be97f3) (w 0x24ec2154bfd833a 0x300629d855697ff 0x5a5b4c14716d1 0x300e049808f0122)))))) (q (q (q (q (q (w 0x20d437882a30dcd 0x301e0498178980b 0x116c5f44c09823a 0x279460481bf1817) (w 0x303611d8239029e 0x303e1ae83630011 0xe1a608c93b085d 0x2d645f64c1385d2)) (q (w 0x304e4bc8c12982b 0x52c0ba80610711 0x3066174838c982f 0x2d3e0ba8b4f070d) (w 0x28d260dc58d0bad 0x1b40564c1d87ca 0x2d3e60b8b4e983f 0x4ba610c0770dbd))) (q (q (w 0x42401e8c2381ce 0x309e1cc83be984b 0x30a62eb823b0a85 0xe12615c30b17ba) (w 0x85c0974c2d873e 0x30c611d8534985f 0x2442590c59d1641 0x27245f44c338922)) (q (w 0xd8c1e149c9801a 0x8ec2ce84c8986b 0x2cbc06f8b3f0b06 0x150c2eb44c9802a) (w 0xefa61bc30b165f 0x160a615c3991856 0x6743cf4c39895a 0x7ac58a4c3b893a)))) (q (q (q (w 0x7ac046827c987b 0xc41424c3f8552 0xa945e34c418056 0x1841234c438556) (w 0x7345ef8c45850a 0x1522623c215041e 0x312e14a8c4989f2 0x313615b82bd178d)) (q (w 0x1d62627c39d0779 0xe7c2eb4c518b96 0x1ca44bc4c538b22 0x315e2e4875898ab) (w 0x314c29d87550b2a 0x174410a85c698b3 0x316e28585550ab6 0x230462ec5c90ea9))) (q (q (w 0x142c3a8874910c2 0x1a1c5c6890698bf 0x1d140d081e10976 0x310c15d86d90e7e) (w 0x10c43a08289189a 0x1cfc6008c5c8e7f 0x1d643a98c5f18b6 0x1d342cd85950b2e)) (q (w 0xd8c627473f8a16 0x310e15d8c4e920f 0x2f1a62dcc5d0eb1 0x314239fcc590e7e) (w 0x1cfe39f87430b2a 0xf7a62cc53b0bad 0x102c28b4c5d8892 0x317e46e82728817))))) (q (q (q (q (w 0x1c0a3bec4950ef9 0x1c2a630c7db092a 0x1c02631c7010b4e 0x145a632c7c3092a) (w 0x12543534407880e 0x12543864c678dfa 0x12444164c69891e 0x1c2a635cc690e32)) (q (w 0x1bea636c811093a 0xd3c1e14c6f893a 0x139a639c2a718e3 0x31de4338c7587ca) (w 0x31e60a4814d0379 0x31ee6358c6d103d 0x1c4a63ec5a71199 0x20aa63fc8270922))) (q (q (w 0xef2640c7170922 0x9fa641c2a1074a 0x2f4c3f84c8580c2 0x1d2a5e9c59b0b4e) (w 0x166c2d3875b091e 0x32166428284990f 0xa12644c59d0eb1 0x1292109c2190426)) (q (w 0x10fc37844a582fa 0x323604889529917 0xe1c1c4823916b1 0x324611d830e991f) (w 0x14c2649c43d0f7d 0xae45884c958446 0x2140b34c978566 0x326e04281649933)))) (q (q (q (w 0x238e1c8819b11c5 0x1b2a266c3d50999 0x135c36646cb89ae 0x132e26b84ca8d9b) (w 0x2d0a2a8c2650aa1 0x6a45954b4386a2 0x13ce01984f29657 0x31b2598c5a51661)) (q (w 0x4c3734c6998d2 0x1ae62b286b88dcf 0x2d425f1c10917c5 0x74c5f04b5183aa) (w 0x30ae0e98c2a97c3 0x2722612c1cf1849 0x6d40f149c98292 0x30164018c0483c7))) (q (q (w 0x48e0918007024d 0x1322093c1d90dcd 0x345af44c985ca 0x2d7e0038c248dcf) (w 0x150a580c19f1601 0x6a40914c2584be 0x1dc2164123834e 0xd5a636c3e5087e)) (q (w 0x15d456a4c9d92ca 0x1f463e88bb495ab 0x2672576caed077d 0x25941de499d80de) (w 0xd2c1d183bc976b 0x328612f8246993f 0x3282651c86709cd 0xef2650c27f190a))))))))) (q (q (q (q (q (q (q (q (w 0x329e5de8ca58696 0x328a654c1db0509 0x136c2ab4ca389ee 0x16940fd4cab89b2) (w 0x2541424cad839e 0x16845c44caf990a 0x32bc003802b065e 0x16e463b86be9713)) (q (w 0x32be0ca872498ef 0x10b2658c4131741 0x1d32659c3e5087a 0xe8c5e34cb5887a) (w 0x32e60858172996f 0x14bc29680690481 0xed61da85d69977 0x215227fc6a109fd))) (q (q (w 0x2d82350c84709f2 0x4c3534cbd8026 0x32fe4208009001e 0xe1a660c4af0a59) (w 0x1ca41c34cc381ae 0xe640e9895d198b 0x277e15d89de998f 0x9a2664c5930db9)) (q (w 0xc941c2406b80d6 0x4c0e1426984fa 0xc9626b8009001e 0x49a665c2230709) (w 0x4c0de4ccd85b2 0x257413b83bc999f 0xa9c1de42778732 0x13e42d94cd186c6)))) (q (q (q (w 0x5445eb838699a7 0x335611d8bc097af 0x335e09f813d0bc9 0xe6c1cc82b9178d) (w 0x1b4a66cc3bf0786 0x2341434cdb883a 0xacc15c8ccc99bb 0x3386171838499bf)) (q (w 0x2f8261bc1d3186d 0x338e1cd823719c2 0x2fe2672c593165d 0x7cc1434ce791a6) (w 0x26be4d786a299d3 0x33ae67282651791 0x2a92676c2970db1 0xf942744cef82a2))) (q (q (w 0x3161f280c499e3 0xcfc24a80f10bb5 0xb5616a831e8bb7 0xeb2679c39f070d) (w 0x4c37e4cf591ce 0x1c3c004870f001e 0x3c00486bc99ef 0x2cfa67cc8350026)) (q (w 0x240df4cfb8462 0x7ac13f4cfd8026 0x21be437827299ff 0x130c1f2807709d2) (w 0x19ec34488cd03c2 0x165c48085950b32 0xa2429d88030b36 0x1e5c00a80110016))))) (q (q (q (q (w 0x4400a80170bae 0x173467c44c38016 0x3941898d018fa2 0x3545f442ed85da) (w 0x30540a4800d0626 0x1c00680130292 0x1a45bb42ed85da 0x13ec0a78245001a)) (q (w 0x20aa176c1ab05da 0xbb2681c5c90972 0x16542cc859b0ebe 0x136c29d854f0b8e) (w 0x24cc1df84c30bae 0xef415a82bf14da 0x26dc2e48cf885db 0x3c0048baf037e))) (q (q (w 0x164419281d90026 0x29b417684dd0b1a 0x1f42176c3bd056a 0x2ebc1ce84c38b96) (w 0xe741d284c294db 0x1cc5cb4d058746 0x16545364b978e7e 0x29b617683a50746)) (q (w 0x7840cc891d172d 0x1bb44a288230952 0xa2415f83b7055e 0x32ac418872f0b8e) (w 0x4c1ee84dd09b2 0x165c3098b1114da 0xe8c1d285990b36 0xf6428044a985da)))) (q (q (q (w 0x17342e487d887b3 0x25162e687aa8a03 0x140442685cb0fa9 0xbb4600839d0a03) (w 0x12a428585950576 0xe142e687d085db 0x7645d781bf1a0a 0x49c009800919f2)) (q (w 0x136c29d8541001e 0x1654176836306ba 0x12a41da85568953 0xbb617685c10b7e) (w 0x175a1dac39d0709 0x32ac5de44a9873a 0x1ae124806a8b83 0x29b62e585c90fa9))) (q (q (w 0x2e5e3e985cb108d 0x34163d585cb0f81 0x341e07e80ed0e15 0x239234bc1e10d2d) (w 0x342600780130012 0x342e3468199002d 0x34360cc81950da9 0x1401682470505)) (q (w 0x1c0407787b29a1f 0x3c00b4d079a0e 0x34264118d089a23 0x19ea492c92504e1) (w 0x20c400780130012 0x344e1d183be9063 0x25525d7c013175d 0x345e0398d1583c2)))))) (q (q (q (q (q (w 0x346613888dd0855 0x346e3e181e11091 0x16843e580fd0f55 0x21444b4d1d8b3e) (w 0x2142174d1f9486 0xc82691c3e51a43 0x5042524d2581fa 0x34a60d383c09a4f)) (q (w 0x16cc695c56109c9 0x2fc611b8bf09a5b 0x1d32697c3e50f09 0x88c1374d31810a) (w 0x34d614a83b09a67 0x30469bc2d30645 0x41c08881be9a73 0x34f604289549a77))) (q (q (w 0x1fb231ac6350d75 0xb0a69fc9ef10b2 0xab41e042c3842a 0xce44e68a969a83) (w 0x2c5e0478b16939b 0x26626a1c2b30781 0x7ac14249998a76 0x351e03981649a8b)) (q (w 0x206a6a4c0730e95 0xd2455b4d4b887a 0x2d3e5a781729a9b 0x8ba35dc9d70d75) (w 0xaa4309404f809e 0x13c1394d4f8546 0x126452b404f84de 0x35460a988cc94af)))) (q (q (q (w 0x354e19e83350bcd 0x19326aac0850e95 0x13e440b4af195e2 0x356604781749aaf) (w 0x254a6adc23d0505 0x7dc46649538112 0x160c29584b29abb 0xa943094d5f88ba)) (q (w 0x13044d34d618556 0x359621f86e89ac7 0x1ba26b3c1db0645 0xabc156881b0d5a) (w 0xd8430946ad8512 0x35ae0c1872a9ad3 0x24326b6c08f0dd1 0x3e42ec4d6f8b2a))) (q (q (w 0xa8417f86129ae3 0x35ce1e083bf054e 0x35d618082ff1265 0x20626bbc5051801) (w 0x35ee29f8d798b9a 0x17546becabd07bd 0x360621e88e29aff 0xebc6c1caf50c9d)) (q (w 0xb459b4d85921a 0x362630081649b0f 0x58c302836f11f9 0x362e2e5881c91fb) (w 0x16546c54d8d8f96 0x3646223854a9b1f 0x263a6c9c595103d 0x19441d785cb0676))))) (q (q (q (q (w 0x20440cd84bb0d0e 0x365639585590862 0x262a6c2cd850fc1 0xac46b24d978b96) (w 0x1f2c395881111c6 0x238c6a582890fc2 0x1f843e5872b1022 0x13bc59b4d4b8512)) (q (w 0x1504650855b1a1e 0x12ec6ca84310a76 0xebc40d864f11a6 0x1ecc408819b1b0a) (w 0x1f843e5872b0722 0x1f2c6cb890d1a96 0x2cde2098a9889df 0x1ab44bbc5cb12ed))) (q (q (w 0x66425d868112c2 0x1ba440884470e56 0x207c157881b055a 0x311a356c4ef0f96) (w 0x1ac2650c21d1802 0x184a687c8110bda 0x172c4ba4d4b9af6 0x2ca60d28b289af7)) (q (w 0x35f26c2c43d097d 0x1ba26cac7f5102a 0x2cac0b28159013a 0x1a1c683860b0bfe) (w 0x343c25d8adb0a9a 0x172c4ba843d09f2 0x207c4088d6b0282 0x184c3958d951036)))) (q (q (q (w 0xe3c1d183a50baa 0x27627786ad0f96 0x1a1c3058d270e55 0x1ecc3858c7b0972) (w 0x15046be41599022 0x355a2ffc7f5102a 0x16142c985b30b3a 0x12ec33f85d71102)) (q (w 0x17fc40d8d4b088e 0xd840d486130dd2 0xef4198815906b6 0x1f2c6b5809d0782) (w 0x207c40886ad09de 0x206c27c8976813b 0x16e427b8a2f02b3 0x65425c867f1102))) (q (q (w 0x2ca43858c7b067e 0xe942ea86130e56 0x17fe40f88110746 0x5643e58c011af1) (w 0x19fc44085b909ee 0x6944ee8c7b0972 0x1d2c2ff83c102f6 0x1ecc3e58811013a)) (q (w 0x276356881f09de 0x12ec343860b1525 0x1f2c6cb809c82b3 0x13be1d28612813b) (w 0x9d4274822b0989 0x17dc080801b0046 0xb3c1698b070c22 0x78418e832116de))))))) (q (q (q (q (q (q (w 0x17de4af83de8457 0x177c262820909c9 0x1fc2f285d90d22 0x784137827500f2) (w 0x1ab60798d708bff 0x1c2a4bbc4c509c9 0xc84466833f0212 0x5d407480d7029a)) (q (w 0xd741df4a2f82ee 0xa24037827296df 0x17fc145826e9a1f 0x22ec16782d306ea) (w 0x192444588e910ce 0x63c1d785cd0b96 0x2c0411545ff83c2 0x222c474886704de))) (q (q (w 0x1fcc2ff81e10c92 0x8ae40987711022 0x17fe1d7819b0e55 0x8ac47483751175) (w 0x207c48685ff0c92 0x1ecc0f087e11022 0x1f2c04e87991b1e 0x8ac6bd87ca8457)) (q (w 0x312c4fd88ba8457 0xe4439545ff83c2 0x8ae3f087cb0456 0x1cac0a08b290e95) (w 0x27ee1d183a50c26 0x3a40af81790e95 0x13ba693c06f0276 0x14ec6be44ef8746)))) (q (q (q (w 0x2054146881b1a97 0x28ba6abc2890fea 0x1c43a586e9034e 0x255a038c06f00f2) (w 0x804148881b0a76 0xa246ab8071140a 0x1fcc13a826f0036 0x207c3b888151026)) (q (w 0x30026b5c1e109be 0x13dc27c881b0576 0x1314011878c9ae3 0x2ba23c6c4e509ce) (w 0x206c27786130a76 0x162a6b8c4f91ae2 0x131424b86530d6e 0x194e27285b30b72))) (q (q (w 0x35c440d82b51801 0x194a35bc4f709f2 0xc826b8c8810d86 0x194a6b5c1e11ad6) (w 0x18f447488a10d7e 0x207c6b886271ad6 0x35ae16781e11032 0x1fc3a589dd145d)) (q (w 0x1bc0388d57140a 0x204c3f9827504de 0x281640f833d0ee2 0x24742778b5f1199) (w 0x5a43a589dd077e 0xfa42f1804b00e2 0x139427384c50d1e 0x189c31586c30c12))))) (q (q (q (q (w 0x7843b887f3140a 0xc5c198837705a6 0xdd46b5833f0e16 0x172c40c881d0d6e) (w 0x1e64408822b0b9a 0x1ecc40f87cb013a 0x13946ab86fe862f 0x18f431488a104de)) (q (w 0xdd46b5833d062e 0x20443b88813059e 0x2743cc87b303c2 0x20642e5881d0d6e) (w 0x8ac40f87cb0b9a 0xc5e69486e8859f 0x2c144fd80770e96 0x9d4137801f0512))) (q (q (w 0x13be3b887f306f6 0x6940b984b10a69 0x3cc173874b0b06 0x1fcc074878d0172) (w 0x130440e88190ee2 0x1e643d981e109ca 0x3342f146ff813a 0x8a41bc86ff07d2)) (q (w 0x19b422a84ef0446 0xbbc17e868f0d22 0x13142c28c7b092e 0x139c2d985b90ca6) (w 0x228432186bf09ca 0x18f431c88e90c52 0x20443b887f3063a 0x2743cc87b303c2)))) (q (q (q (w 0x20642e5881d0d6e 0x8ac40f87cb0b9a 0x349c1bd40cd859e 0x1a6c32085ef0646) (w 0x354c34884c509ca 0x204c13a826f1aae 0xbf60f088190ee2 0x1a3c0a285f90201)) (q (w 0x34e401184c50f1a 0xdec19184e509ce 0x189c32188df0d86 0x1dc43f982fd0c4a) (w 0xf0a011c33f03c2 0x1d2c4ee8a2f1a1e 0x241432083230d5a 0x1a4426284e50d36))) (q (q (w 0x8a41128d530bbe 0xcc419a833d0046 0x78435b82cf019a 0x1ecc3b888130fe6) (w 0x207c115809d0f32 0x172c40e85cd1032 0x2143cc40238f96 0x172c0118974819b)) (q (w 0x1e42f140238f96 0x363c011410180fe 0x1adc4bb40238f96 0x5da112c55f0a32) (w 0x3a4079874b034a 0x8a61c9872a81e7 0x228435f8add0ca5 0xb3e18e863d11d2)))))) (q (q (q (q (q (w 0x1c4079801b0bc5 0x190413a832300de 0x1a44112869b120a 0xcf46a9870b038a) (w 0x8a4167833f066a 0x204c3f981e10d6e 0x207440c87b30ee2 0x204404e879912ea)) (q (w 0x8c1b8836f0456 0x364c3e585cb0b9a 0x6e3e585cb103a 0x1d2a011c53b0ab1) (w 0x22b413840719a0e 0x9641328530813b 0xaf415b861281e7 0x8a618385d6844b))) (q (q (w 0x8a2115c2ab1941 0x172c4c842298616 0xb3e00d83150f96 0xeca17ec1051199) (w 0x11244f143939b06 0x16e4232858a87d3 0x1dc37444558b66 0x140c224855a88cb)) (q (w 0x17e62c7861289df 0x9c2079c06301e5 0xeba312c29300ee 0xcec39046398676) (w 0x18ce31982d68c7b 0x26ca321c0751461 0x225c25e46538526 0x1bfe03788c48d6f)))) (q (q (q (w 0x29c43c6c8fb1a49 0x25de5218852912f 0x28c24d9c0851299 0x22b413a49fb810a) (w 0x2c2502c167115b 0x21a40b24a2f8862 0xf1c1e5847495bb 0x328611d8138960b)) (q (w 0x9b4687c2850271 0x9b6144806f03b6 0x31e0dc80c70c65 0x4e2319c09d1461) (w 0x292c5384d27954a 0x10c0584d3981fa 0x35ae24381349aaf 0x2e6a6b8c3e5133d))) (q (q (w 0x8ec66e4d798ce2 0x35ee0ed86a299bb 0xf8c24684391469 0x181446f8d668873) (w 0x363e24784b89acf 0x364e21f843d0de5 0x12e4223848f10a5 0x18dc18f4d958976)) (q (w 0xce407889ce8c6f 0x8c415182829b2f 0x366e04287409b33 0x36763808b9f0df5) (w 0x94e4cb82530e01 0x27c64cb89f10e09 0x11ac68380f10df5 0x14f611b853c9b3f))))) (q (q (q (q (w 0x33f26d0c0ef1931 0x4d267ec1d9001e 0x34226d1c04106ce 0x49a6d2c3a1073e) (w 0x22326d3c2b7057a 0x33141c24da98b0a 0xa5457883b0998b 0x36ae2e4885095e3)) (q (w 0x20f45d74dad9096 0x1bd26d7c5c9175f 0x1dc4c94db180ee 0x127c3294db38526) (w 0xcec36f4db5887e 0xebc1498db78dee 0x1e243034db98762 0x1a4294841e8f13))) (q (q (w 0x36f614a8a149b77 0x36fe34485c90d79 0x212a6e0c41d0a61 0x17243f74dc38b92) (w 0x371e2e487ea9b8b 0x20d26e4c43d0fd9 0x17244214dcb8b92 0x373e1f28dcd908e)) (q (w 0x37466de86831485 0x374e521868314a1 0x290a6eac2951751 0x375e21e8adf95be) (w 0x376652188d51155 0x22ea6edc395075d 0x206231dc2750c76 0xdc41384ddd8b92)))) (q (q (q (w 0x21be43784e69bbf 0x317e0f08c5f171d 0x3786247833b1591 0x21426f1c93b18d9) (w 0xde46c44de58a76 0x36261d889930c92 0x377e30386291bbd 0x2146ef837302c9)) (q (w 0x377c0428d889bbf 0x135426885b09b13 0x23b64768d2489ab 0x33ca6efc23713fd) (w 0x20e26f3c00f199a 0x4c6884de99956 0xc140934d118012 0x1d9c2e686bc9bd7))) (q (q (w 0x25f64be83229bdb 0x4ba6f7c09d02d1 0x68436b4df18082 0x4143234df38336) (w 0x37de4b988ba9beb 0x31649d86710189 0x16e263ac1e118e9 0x2c1a6fcc33b091e)) (q (w 0x18f439c46118c22 0x2c4419d8cbe8c7b 0x24009868c960f 0x66c5644dfb801e) (w 0x24009868a9bfb 0xf4438f4dff801e 0xc8a700c3d50022 0x1c92701c385059a)))))))) (q (q (q (q (q (q (q (w 0x37143f54e058306 0x381e2e587c49b8b 0x1c8a704c25919f9 0x2e3c3a94e0b8306) (w 0x339415d81269c1b 0x2072707c39d1236 0xe946644e119bba 0x38560a081649c27)) (q (w 0x213a70bc2b90fa1 0x31d270cc84b05da 0xe8c1924e1b89f2 0xe8c6804e1d874a) (w 0x17344274e1f874a 0x17343a14e218fb6 0x63436b4e238eaa 0xe8c5974e258306))) (q (q (w 0x49c6624e2783a6 0x594706874a9c53 0x1a1c33e860b1276 0x33b667687569c1b) (w 0x38ae37085cd0de1 0x38b63d585cd0f79 0x1f32596c3a31659 0xb12717c8270b9a)) (q (w 0x2ad2718c1cf03a6 0x2d1c36c4ab58352 0x2143a14b479c4a 0x2dae5b587d69c67) (w 0x22a271ac4db1975 0x12f2454c2230a6e 0x5fc3964925924a 0x38e6335842a9c6f)))) (q (q (q (w 0x71a2f6c5ed0c55 0x2b8a71dc3d1083a 0x1b643a5875b091e 0x2cba71ecced0eae) (w 0x350a71fc1d30b1e 0xad41de4e418736 0x63c0c487049c87 0x63c0cf86fa9c8b)) (q (w 0x6240c186f89c8f 0x1bec0ca871a9c93 0x14ec54f4e4b9c92 0xef415f81aa9c9b) (w 0x20e46ff4e4f877e 0x368421e8a389bff 0x394e2e687029ca3 0x28ea72ac5cd0fad))) (q (q (w 0x1c0c042843d0282 0x214272bc6f90e2a 0x394472cc7d70b96 0x211272bce571cb7) (w 0x39444a08e5d87ca 0x383425e4e51810a 0x1d0a72fc085087a 0x12743ed4e6198a2)) (q (w 0x399627c8ae29cc7 0x399e3e285cd0fd5 0xed2734c2b31a51 0x246c6668e6b99fa) (w 0x34463768d109cdb 0x343437c819d0dad 0x33dc0ca8dfa8daf 0x39be1d28e689a1b))))) (q (q (q (q (w 0x1c0a738c4f90fd1 0x172c38b4e639cc6 0x21da73ac7031ce7 0x21de25c84bb087a) (w 0x1cd246dc34f11b5 0x1cba73bc715032a 0x34366868cf7032a 0x39e615982b51b25)) (q (w 0x1ada1ddc2b30775 0x212a73dcb8d1b26 0x6247284e559caa 0x74c7094e518922) (w 0x32ee29d8cba9c27 0x39f62d28e131342 0x4ac13585011cae 0x16842cd84910312))) (q (q (w 0x39fe0428b989caf 0xe1467e834b1c9d 0x246c1768e13199a 0x16947284e4f873a) (w 0x4ac72b85a11c9e 0x1f4c2e688429ca3 0x140465d8e5a9caf 0x1b34248818904d6)) (q (w 0x396e72881cd0b42 0x313c15c82bb1cf5 0x3bc728834f1cb6 0x2b6a728c1890922) (w 0x10f44284e5b8276 0x3a0621f86f49cf7 0x207a5cac0851729 0x1ada741c5a70b36)))) (q (q (q (w 0x3a1604286b7887a 0x2ffa663c2d9198d 0x14d2743c67d087e 0x12747414e89847e) (w 0x390e1d28e429d17 0x333a746c5850db9 0x333e00781d90012 0x393c621c34f1885)) (q (w 0x393c65d85009c9f 0x9ac2d086cd1c26 0x1d72747c2ed0256 0x3a462c9875d874a) (w 0x2152749c4c3175d 0x114c5514e958b96 0x206c70884f9172a 0x26842d38e83102e))) (q (q (w 0x39440c48e8b0b4a 0x1d5a5cac5a11d1e 0x16846284e51887a 0x3a0e5ca8c518e86) (w 0x10f425e8bab0cf9 0x13e42d3874b1757 0x5ec3ac859b0eb6 0x393c3ab839d077e)) (q (w 0x1d4c0958e830b42 0x2e546438b950b4a 0x1d542d08c569c9f 0xd4c1a78bc719c6) (w 0x2e547418e4f0696 0x315e13282c4972b 0x1532727c3030269 0x3a0e27c8447052e)))))) (q (q (q (q (q (w 0x39ca745cb8d04e1 0x39ce5ca87030b42 0x2f92747c5cd0e65 0xae46fd4e97891e) (w 0xf0c507872f0746 0x5ec0c18e25077e 0x389673e8500941f 0x214442380851965)) (q (w 0x1f4c7198cb29d33 0x3a6674c85cb0fae 0x166c74ace950fb5 0x123c72f4e9b8b42) (w 0x214439b881d0282 0x2f9474c4e5f8b96 0x1f5c3e5843d091e 0x9ac73e85a71cbe))) (q (q (w 0x16842d28e9b0b56 0xd4450785a10a02 0x2962507cc511ce6 0x22f41384be58352) (w 0x37ee3978dfa917b 0xeea6f1cde30cf9 0x172438943bb8736 0x39ce29d8cc09cbf)) (q (w 0xed41c38cfd198e 0xe7448d8b71199a 0x315c2cd8bc896e3 0x16944d08b711c62) (w 0xe74627826b0b42 0x36444294e99941e 0x2e340b24d918dee 0x88c74dcad70276)))) (q (q (q (w 0x1acc482860b04e2 0xa2437b8d9100e6 0xe741df817b189e 0x152c247881a9b23) (w 0x258433e8e9d897a 0x3a6c30386011b26 0xefc0bd8c4f0512 0x1aa474e4e9b873a)) (q (w 0x9c4315888b11a6 0x3a6c1118d93171a 0x166c5e485371b22 0x73c15d85a10b4e) (w 0x5ec62782891d32 0x3646507839d077e 0x88c09d80851179 0x364466f83b5070e))) (q (q (w 0x313c1df828902f6 0x337e507839d1236 0x16846c8c5c90e2d 0x33dc1a98ce30e26) (w 0xd44507834f0696 0x336266fcb9519be 0x2dc266cc3510352 0x313c2d282bb1342)) (q (w 0x13e42d38e3c96e3 0x16943a9859b0eb6 0x33645a38b710eae 0x337c37d83510b42) (w 0x283e1358b95141e 0x2e5638a84911035 0x1f2a63fcc7f1031 0x90266cc7030922))))) (q (q (q (q (w 0x5340ba49bf937e 0x46c2fa4cdf810e 0x3a660a48ae49c7b 0x1b274dc0770ded) (w 0xc444a7426784ce 0x34fe1358d3e9d3b 0x30da6cfc3151b3d 0xe7470f4c37860e)) (q (w 0x384e1768e129c3f 0x330a748c1d31d21 0x32ac4ab4cc381b2 0x13fe26884fe92af) (w 0xe22664c1d31991 0x6944644e9f895e 0x9de1a582769d43 0x10aa2fbccab0bed))) (q (q (w 0x18c5bd4ea3887e 0xe1426d81269d4b 0x6fa753c95d0a5e 0x2fa2754c11b022a) (w 0x9643fd4eab88be 0x3aa40e0838c9d5b 0x5cc572802b1d4a 0x3abe0a789e502ea)) (q (w 0x3ac634681950df9 0x5e40378d931249 0x96466682bb065a 0x246c56b83870446) (w 0xa240d3817b073a 0x249650781a518f6 0x9941228e0f0709 0x3ace1ce8cc71792)))) (q (q (q (w 0x313c507814f1249 0x97c67e49258b36 0xd4c5e484fb1d6b 0x283c492834f0696) (w 0x39aa1a9c39d1236 0xd2c6718925824e 0xf0452e8eb3069e 0x246c1a98c17077e)) (q (w 0xd4e507826b073a 0x399252ece3119d5 0x1f6c3708ce3852e 0x211a735c7d70fa6) (w 0x1bd442888551d06 0x12f434085cb12c2 0x39f42d28e6b1b26 0xd4c2808e6b84d6))) (q (q (w 0x69463d81a702f6 0xd4c2804e7d941e 0x3ade0eb83de9d67 0x121c63d810b0149) (w 0x253c0b940a58786 0x85c36b89030216 0xefc1d183c30572 0x3a4c15c8e6a9207)) (q (w 0xf0c1a98eb31d22 0xe8c1358a0f014a 0x3a4a052ce7d077e 0xefc1d180a51206) (w 0x3a4473e8353141e 0xd2c74940a59d66 0x3a440528903869e 0x9ac71283531d66))))))) (q (q (q (q (q (q (w 0x38c465240a586a6 0x166c05243538746 0x283e12c8244814b 0x344a638c2b918e1) (w 0x16840524e258696 0x3475240a58b4e 0xcb457f88e49cd7 0x39f60b5811b022a)) (q (w 0x313a759c5cb0f99 0x310c6844eb9869e 0x310e1ce8cc9198e 0x13ec22f85290965) (w 0x39f419782e1029e 0x313c52e8c57041a 0x2f2429b88870662 0x694635882d073a))) (q (q (w 0x69c42b83531022 0x3acc2d2882910e2 0xb6451443539056 0xe74621853b1792) (w 0x9ac41583531d66 0x228c5c74353814a 0x173441348578a9a 0xd4e2d08352910f)) (q (w 0x1d3252ec5cb0e85 0x3ae2621c353014a 0xe1c75a825f1c1e 0xe745e4891b15ae) (w 0x88c09d8ad6998f 0x2414305827102ca 0x21c429b85490d66 0xa2471888291792)))) (q (q (q (w 0x6ac1a88c4f16e2 0x29413586eb00e6 0xd4e1ce835302f6 0x1c325b8c0851281) (w 0xd4c0d48c7b1cfe 0x310c0bd85a5104a 0x20ac75980a51022 0x172c3704353814a)) (q (w 0x1c0a707c6f51887 0x394c3894e7d8b96 0x166c2d083529ca7 0x3ae646c8b8e86a7) (w 0xe1275dc34b184d 0x31843e54ebd864e 0xc04656832e98c3 0xe6c1cc8cbe995b))) (q (q (w 0xe6c1cc8bae9d7f 0x3b0e759882a9d83 0x5544f24ec5814a 0xefc1ce8ec482ab) (w 0x33341da4ec586a6 0x2f24675853f1d6a 0xd3c1e08ec31236 0xd4c71280a51d8a)) (q (w 0xe741d28e929d8f 0x3894762834f1d8e 0x2946844ec586a6 0x3b1471288db10da) (w 0x2e3a1a9c59b06a6 0x2c143f94ec58882 0x206424a8712960b 0xd4e2d083529d8f))))) (q (q (q (q (w 0x702764c1e91259 0x43c1974ecb85c2 0x72404681aa9d9b 0x13ec134838902a6) (w 0x3a9a0e4c23119f6 0x123c3e64ea78476 0x5bc19747cb8f96 0x2e244ac416f850a)) (q (w 0x123c59c4b8983d2 0x1bac71b874c9673 0xd4c09c4e37968e 0xabc50085c086a7) (w 0x1cb22e0c8db0272 0xa5c37748db82fa 0x5f439b4ecf908a 0x169c1a9417d8e2e))) (q (q (w 0x3ad40b6826886a7 0x32941a78bc9198e 0x3b461ce891b189e 0x33cc13b816b065d) (w 0xa841538ceb199a 0xe7448d8ed10772 0x3b4615681aa82d7 0x1a9c00b848f1cc9)) (q (w 0x2334495868b0cf6 0x5ec1358ed1021e 0x8e4156828902d6 0x9dc19780d712ba) (w 0x33346758cf30772 0x246c1a982a70542 0x13e4551416b873a 0x1a2c33d86a711ca)))) (q (q (q (w 0x9dc00581c884ef 0x17c67d817b18f6 0x331c29b8eb504d2 0xd441a78bc91cda) (w 0x246c0b58c4f194a 0x3b220b5c353073a 0xe747488ea7054e 0xf0475d8cea8393)) (q (w 0x7241ce85a702d6 0x329a0b5c3531342 0x7264ef82af16a2 0xd4c0e485a102d5) (w 0x14040b5c39d1236 0x1f5c73287d28393 0x1a8457142698fb6 0x9a613485cb10a2))) (q (q (w 0x38425984131d45 0x5bc037816d05d6 0xe8c74981e912b2 0x24ec1348289077a) (w 0x364c25e8e0f0cfa 0x69c0d28c7b1906 0x3b0c0b5835302f6 0xa9c749416f82d6)) (q (w 0x5ac0b78e250786 0x5be2d083531906 0x20c46848bfb0dd9 0x33dc6ff8cbf177a) (w 0xcc41a981c91d22 0x5ec1a783510696 0x16840b783b9034e 0x172c2d08bae84ef)))))) (q (q (q (q (q (w 0xd3c13b890b0fa2 0xd4c0b5816f0696 0x7a4622827e82df 0x123c6844277854e) (w 0x2e62175c613197e 0xd2e73a895900de 0x2e5a1a7c5cb0fa5 0x39847498d8d0696)) (q (w 0xab41de83a318f6 0x724748817b0356 0x240c0b5835302de 0xd2e0e48e9102d6) (w 0xef41d18b891d25 0x383c74882690512 0x1bb62e587d684d3 0x5bc1a982691d85))) (q (q (w 0x7241a581a906a2 0x20a20b7c16b02f6 0x726429881b091e 0x1f2a134c5cb0fb5) (w 0x3b0c74a848f1b16 0x5be0b5816f0697 0xd461f2843d1469 0xd4441349038f9a)) (q (w 0x1f6a1a8c9030b9a 0x16840b747cb8f96 0x38842e68ec682df 0xa9c1e1490398c2) (w 0x31cc0b58e9292bb 0x5bc71283531216 0x112a0b7c5a70b42 0x14ec0118abd0152)))) (q (q (q (w 0x2ef42e0895904ee 0xabc5a88cab193e 0x5ac0b7835304d6 0x5be1d28d4282d7) (w 0x284a0b5c5a502d5 0x8c467e4277831a 0x170663c817486a7 0x220a4acc0891ab5)) (q (w 0x1a2c37e89df8692 0x1d125c4c67b0ed6 0x7ea622ce451c8e 0x67437141fb8422) (w 0x9bc6ea8274833b 0x31ce0a38ae498c3 0x22044558e710b71 0x12f4343867f0ca2))) (q (q (w 0x2f3c0d08c029907 0x32960cf86fc993f 0x327c0ba814b17aa 0x31146398c4502f6) (w 0x67c3814c7382f6 0x339c3274ca78f8a 0x42c64f8176998f 0x68c48f4ce782f6)) (q (w 0xe3c66383b099d7 0x1cd26a1c38719ef 0x247c6734d5b8336 0x23c5204d8b82f6) (w 0xe241d08de69bab 0x391e04781b09c4b 0x1f82639cd8b18e5 0x16843f785a71756))))) (q (q (q (q (w 0x12746c5c7e909f2 0x39b63828caf0e0a 0x379a753c5d50a59 0x362a6f3ce25046a) (w 0x38143a24d8b97a6 0x38960bd8cb91c0b 0x3894768cbd51c09 0x362e0b58e6d1b16)) (q (w 0x1c441a4843d1905 0x22d430081669907 0x389614a843d010a 0x220c1a48e6d8df6) (w 0x38943a94ed381d2 0xa544934e259da6 0xe2411f8e5e9da7 0xd2438b8ed3071e))) (q (q (w 0x5ac2d08c831106 0x350a641cd8b0272 0x5ac6418b8905c2 0x320e09c8d8b052a) (w 0x320c0a981511711 0x318a5c4c13902d6 0xc545c4848f093a 0x66c0cf86f89713)) (q (w 0x2e266c58b8918c7 0x320e111838f1325 0x291a6a1c38d070e 0x169c5bd4e5f87ca) (w 0x3b5600680691da7 0x3b541c4838f124d 0x4e46c582950b42 0xe1c17081be9dab)))) (q (q (q (w 0x279467b8ed78712 0x4e46c582951daa 0x1a2276ac15319ef 0x13e42d08c7d1756) (w 0x33dc76a81510cf6 0x33de6e5883c9757 0x345bd841d1c21 0x2eac24785a10b4e)) (q (w 0xbf608982fc9b97 0x1924197888b1709 0x88c67e83b106aa 0x33cc40a838f0742) (w 0xb842d38ed7071a 0x372c17e8c7d002a 0x2e2409c8d8b052a 0x31f217ecbab091e))) (q (q (w 0x123c17e815302a2 0x32e438d42fd9756 0x63c0cd817b1712 0x1c6a5c2cd8b05fa) (w 0x42c6fa4b898296 0x31f60a3868c9757 0x63c5c28b890e36 0xbf66c582fd0336)) (q (w 0x345bd841d1b85 0xbf42d085a710a2 0x1bc4f78934970b 0xec25c4c17919d6) (w 0x28bc523487590ea 0x3a9c209809907ca 0x2e24036887513de 0x1b340ed8a5b03f6)))))))))) (q (q (q (q (q (w 0x1c541aa8105065e 0xe841118cfd1602 0x33cc40d81c9071e 0x169c76b873d071a) (w 0x2e14345801505c2 0x20e40b587ed0272 0x1a2a04cc2fd108a 0x27be0a981fb82a2)) (q (w 0x1fb46ad82fd0132 0x28d204cc16b05fa 0xb3c074843d17b2 0x2b8437c42fd823e) (w 0xa5444183490e06 0x1f4c5708730945f 0x31ec17e8295145e 0x26409c816b023e))) (q (q (w 0x12745d486b685fb 0x1ade07487050e8a 0x3894074849d1cd9 0x4e40b582fd0d6e) (w 0x113c53b42fd81d2 0x123c1a846b78966 0x123c35b841d1cae 0x3a417e8113059e)) (q (w 0x251c1d841138132 0x19444b088630fd2 0x364c25d86870d02 0x5ac0bc808710b2) (w 0xa5421e8aee85fb 0x504706485989f2 0x2ea425c8725087a 0x1d142e587ef0b3e)))) (q (q (q (w 0x28be2e587ee90c7 0x218c24782cf0b3e 0x169c16748638f8a 0x2164570c48f14b7) (w 0x251c49348598272 0x21645708295170b 0x5ac08982fd10c6 0x1b52089c0990272)) (q (w 0x1c1217eccb91412 0x5ec65c8a09033a 0x1c6a431ce05033b 0x6840c7819f05fa) (w 0x44c0bd88630336 0x16843f7411382d6 0x5ac17ec7c50b96 0x2b845c248638132))) (q (q (w 0x218c14a809910b2 0x2eac0b948598272 0x1c6a5c2c6fd0c8e 0x63c0cf8b8515ca) (w 0x218c42c817b0336 0x65438241138226 0x5ec0bb87250216 0x42c37c486380be)) (q (w 0x1c6c02f81771713 0x1c6c0a4868c9757 0x66c0c7819f1756 0x44c17e885902f6) (w 0x19f2089c09902d6 0x1684428485997de 0x44c5d5c7d70b96 0x36bc60240998132))))) (q (q (q (q (w 0x26bc13e809b0552 0xe7c1d083290362 0x1684647838d1342 0x44e00680110472) (w 0x1adc20e83511cad 0x42c63d8113059e 0x5e445c817501d2 0x44e04c816b0122)) (q (w 0x1fbc0f489af1b8d 0xe3417189a11796 0x136c6f34bef8472 0x8e44d7852f03d2) (w 0xec41448c84935f 0x360c11c8389071e 0x26bc67b8de703d2 0xe8417189a117de))) (q (q (w 0x8e41c4838d073e 0x1aec22a4bef82d6 0x16cc1d783b305f6 0x1adc20e835088ab) (w 0x139457b8c4886a3 0x186c34881e50532 0x17941a383430bbe 0x224c2dc85d90bba)) (q (w 0x220442e885f09aa 0x1a0433f886712c2 0x3ec07a84f90cfa 0x296c5fc804b06a2) (w 0x211a0f2c26b062a 0x1f4c2e583518b42 0xbf462881e509ab 0x177611e8a4483cb)))) (q (q (q (w 0x44c5f78ae103c9 0x1402089c09902d6 0x1a4c2a441e58b42 0x14c429a85370982) (w 0xa1c14481db03ca 0x3400884f9154a 0x54c032805f00ce 0x1de230dc0990226)) (q (w 0x2a9429b89470512 0x1fa472b843d0a62 0x19c03281530c36 0x5ac008800d0226) (w 0xb841c640678132 0x6fc1c641138476 0x1a2230dc9e50382 0x1a4e3b385cb0b42))) (q (q (w 0x364438946bb8c36 0x217e0828b0110bb 0x217c19783311511 0x7a46e2848f05c2) (w 0x16847088cf719fa 0xe34679838f0742 0x5417081131dae 0x19f449d8a8c90bf)) (q (w 0x2a8c2298a46928f 0x2684522c43d07ca 0x123c0f285a114b7 0x79627c885f059e) (w 0x44c42185c906a1 0x1aec2d381e509aa 0x796033809902d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,117660227911766),(17,132506923434160),(39,747805852612901954708832616486),(51,41210936217145000017240463316699848736),(53,4787228079226556281432398797865098),(56,7896026205551489368087),(76,614090803521052022405155725409),(78,1292559484488859662),(82,106115153797167),(98,8376917447770183825685918350065698),(99,282270278373146871828672757766),(102,963865983540518927),(103,7969822201140747640968),(121,1058443230822129803),(128,122406174417886809864421391),(137,8670811988390866796691),(145,7896075758342134489233),(147,1026919683100868776),(148,7896026205551691227270),(156,1425454),(170,13087752350),(171,25942769221037435847080815516898551768567796441114),(172,3579028655864109285393),(181,16644579511),(183,106114483224721),(190,1089954680358051871),(206,475424289308591641050827194401),(217,80273610948643),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,14905419600110310195234),(227,873791246241448070),(228,1117024663345430617),(229,7158151948349799022735),(236,107214464712872),(241,2089335797133173826439968242941962),(242,41210936217145000570642785527986397216),(243,10847144907794660253702),(252,1035927981531660455),(253,8855279413732316332144),(254,1035927981128999046),(255,1035927981531652230),(259,819742553758187574),(265,128104850071694),(274,8892294512816187121750),(275,2170465435547780508135207559380998),(276,15839207605),(277,1085469777194246313),(278,13872496542212319518776),(279,10994736881380184383498),(288,837765199746654346),(289,1053944579064430763),(290,1053937981860438154),(291,1053944578930204810),(292,1053944579064422538),(297,1116992773347090489),(307,15905955978),(308,136351925076083),(310,3288653839),(315,12987016787981636984849),(353,8855301948225745174700),(355,1080969475564880016),(356,6288294749438710112992674367979542),(359,14362820694),(362,11437499272096421175318),(363,11289920815357093109778),(371,837769598330101906),(372,1089971177462849682),(373,9150548929847785488473),(374,16712081601),(380,648596970684858415),(382,105565600014400),(391,134702725243050),(395,64684652639368610373615632),(402,124806650757288),(421,1117025762857664601),(423,126456320385126),(425,8412557569709665771688),(427,869297544769175725),(457,4169401045560099995680),(474,106115422896298),(477,7121285486748886106257),(492,2434166482744992868098160277864488),(500,1085497268072161425),(501,12027736550504451858438),(504,117661167575174),(505,126458200121478),(515,1117024664621293736),(517,1117024664621359272),(525,1486246156249423882),(527,15705137290),(530,1058448728716075162),(540,436896997509955606),(553,129207783759947),(554,511837851423376692210632527136391405256736),(555,1522279351851835410),(559,133055269986450),(562,963849490866233359),(563,873792346357121158),(591,1445708812606111776),(594,10551785325185745502233),(596,134156257861819),(607,299615645461932312132019552281),(609,837768498281513075),(610,194621209395299),(612,9003105586046356021395),(613,1859799),(614,16242262243),(615,125903880405126),(617,1639370194860736556),(618,126456320942182),(631,1085494517279621265),(633,109413622153383),(637,103366643761311),(638,2271889873848535090615370251567138),(639,297137347494716228791800496162),(640,16242262202),(648,1117024664621465768),(649,1080992019110232232),(650,74962293209726508034818248),(651,1117024664621220008),(668,269902968788123804504984715298),(670,1085496717980688557),(673,131957302050988),(680,130307833077937),(691,93696068076206599713513494),(692,13208386727914704101446),(709,1675403390463148084),(713,136355885498548),(736,7158088889708678594694),(743,224308023345210),(748,14351864145614343323654),(749,4464580488031405129753),(750,129207784300683),(751,14315123789751604543522),(752,2312442300355490579888528234397714),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(756,1508763056686546982),(757,34155991687204313848217632),(758,166582521823264),(759,3547451),(760,750248187656341085507639566350),(761,3547409),(762,720663361621205127),(763,132505715359920),(764,9039999088486419595350),(765,3547417),(766,3416349),(767,299615645646426766220475121711),(768,3383583),(772,3514655),(773,3547423),(774,14647165183078376472610),(775,217710953578554),(776,107295856132375647535620130),(777,963869287847886934),(778,1540347076943732806),(779,788217906391629963),(780,3186987),(781,842257802512646278),(783,3252579),(785,10551974489564368805902),(786,1360122824748253201),(788,3481903),(790,34155991687194967395319822),(791,3186995),(792,14315123807345938333762),(793,215418191336774992334095114254),(794,3055923),(795,1589801458478759958),(796,11806461178467179749408),(797,299601136580997818180438376462),(798,1116992767508553756),(800,3547447),(801,10551929453568162258961),(802,13872496542762075086873),(803,711649014735487006),(808,3547457),(809,96718529974000387191210001),(810,869297544836251801),(811,36574286156395326617550880),(812,15052993570294320398402),(815,3318091),(817,1860048775021150278),(819,2951812335760220307470),(820,3514703),(822,3318099),(824,3383639),(825,3449175),(827,3514711),(829,1035908187906162790),(833,3023201),(834,87421510336545),(836,1089951383434608754),(837,1080944184179867760),(838,80273610948636),(841,837770145803878534),(842,2941263),(843,31435871654542306642878486),(846,2454456314850465775970684909076505),(847,7626953570371634206016490371997718),(848,9150675058121249792105),(849,1058448728514674830),(851,1116972981198831736),(854,117570471175457090184601610),(855,3579064711052024610830),(858,3383667),(859,61056435924611024069853206),(860,222109201236019),(862,1053922586415644778),(864,1053958323832209555),(865,3449191),(868,15705358563),(869,2040035),(870,1859767),(871,4316799350066922192914),(872,436897544447148049),(873,115462278439051),(875,83572548182049),(877,122408203798455938494070850),(878,134156593365165),(883,8929066404873044705419),(886,131953878524016),(894,684627416971264024),(895,43221496398194943306489878),(910,11806208973589243494429),(911,8670987639222433071242),(916,1053937981860438171),(926,8633918497494601515146),(927,1121528809910419486),(942,134156190752941),(943,1121521666105032857),(945,450658537199416747288189943862),(947,837749804301860922),(949,864771402066083904),(950,8929278091650133352622),(951,1445717610041311280),(953,64684431147823790921138262),(955,7121253952754528550958),(956,34156139261156903793066016),(958,4464634531228745654297),(960,1089975025887764626),(962,2730433392477196206094),(964,1292595222710714416),(966,10588822942266880737311),(968,12618009843415447429145),(974,1950157048700657686),(975,34156139337730741036646417),(976,1117025214511390934),(977,1860035030454779974),(997,1117010367815032890),(1000,837768498281513018),(1021,1053937981860438159),(1048,1035926881885814886),(1067,34155991790799201516257294),(1068,1589827299216908370),(1069,1504264404458881094),(1070,133056611680280),(1072,125358889902274),(1073,475424289308596144650454564897),(1074,11142049619144025038865),(1075,3383655),(1076,2629919),(1077,1445673074652561430),(1078,132504104575136),(1079,31435871654537908059422734),(1080,1117019159009239136),(1081,1117019161626460249),(1082,19647258394225192691089440),(1083,12987624852550708895776),(1084,1950094376537817120),(1085,2941215),(1086,1292568830941724704),(1087,7121280982050149761170),(1088,3449209),(1089,299615645461891771489036132384),(1090,36574286156377732283760672),(1091,15704260667),(1092,1026940026482081945),(1093,3383599),(1094,4464634536726706454560),(1095,1540287703315832854),(1096,36574286124865180886564896),(1097,13872496542763753201752),(1098,2892063),(1099,26296202859673312393682970),(1100,3088695),(1101,170980568399904),(1102,36573843430029008950460454),(1103,8855148803293056737310),(1104,3481959),(1105,3023183),(1106,4464634536726706651192),(1107,11142297321521979711530),(1108,71635164107590728847581198),(1109,11806425149669892284448),(1110,1292558934397468686),(1111,1080925487582650427),(1112,15839617219),(1113,12987016787981636935697),(1114,1020099166546597742856454406176),(1115,8965991420966902775942),(1116,968374535870169230),(1117,11437526296992653131814),(1118,14508844018487257410519054),(1119,16375980203),(1120,132506923630800),(1121,132506923581642),(1122,19647258394216945615552526),(1123,2941271),(1124,968361891486441614),(1125,73753441181594518749012123),(1126,963850593868234838),(1127,55011991514685236757053486),(1128,55314591967526261657600136),(1129,3514721),(1130,2892097),(1131,176478126473248),(1132,3481935),(1133,52778772979737),(1134,2744623),(1135,3449143),(1136,157786428801056),(1137,3579028674007930372125),(1138,80273610948704),(1139,1445681871819423758),(1140,3383607),(1141,36574286084320138514333728),(1142,11843201539279130247199),(1143,19647073926779507122053142),(1144,2810167),(1145,1292563883072208918),(1146,2810143),(1147,26599578080260235488083990),(1148,3088727),(1149,2547999),(1150,151046518514938761147261861910),(1151,1292563332980850710),(1152,819735405792378934),(1153,9150639020532969963609),(1154,3547439),(1155,1121502422638133417),(1156,2810191),(1157,106114617548960),(1158,9150548936445525671993),(1159,1117010367546597430),(1160,3579064714900986707990),(1161,1116998272918749241),(1162,64684652643872754857623598),(1163,12684796050),(1164,869297544769192109),(1165,1876156),(1166,87971601784979),(1167,842261101920067731),(1168,106115422896282),(1169,106115422945440),(1170,8412584595156056244392),(1171,3579064702805016444960),(1172,102815008735374),(1173,6899852479376994861102),(1174,1058448728581857446),(1175,842269348257251467),(1176,1062978718233223343),(1177,1085473625686343855),(1178,19647258394225192422604814),(1179,87971601760403),(1180,9150301218122102784120),(1181,3383631),(1182,2892111),(1183,1121502421899804825),(1184,26599578080260235488075790),(1185,2744607),(1186,102266796073014),(1187,13023910279428195409994),(1188,1089973372055986237),(1189,13208413754460270542886),(1190,19647110820264355939139598),(1191,12080865429),(1192,1466517),(1193,842269899086766219),(1194,14508844000472858901004302),(1195,9150670557827942449320),(1196,1058442681200550027),(1197,1035930179480633371),(1198,869295894897696928),(1199,132505715417264),(1200,3481969),(1201,73146911988722182323912850),(1202,1116994424628682904),(1203,11806208971939372072977),(1204,1062977067220336736),(1205,7084382987553988771984),(1206,1035929631336022183),(1207,68916704763850344484774038),(1208,103366643761203),(1209,103366642786347),(1210,7651246166),(1211,12987624852548561412128),(1212,102816753819802),(1213,7896039728446677811286),(1214,16624574905800796888285198),(1215,2028404384168011861222355525255174),(1216,13872496542762679066649),(1217,102816283836477),(1218,477901379235346249213180788872),(1219,8053899350),(1220,16710942806),(1221,16711041110),(1222,136355750281302),(1223,8053997654),(1224,7651115062),(1225,19647258394225192691040270),(1226,8486322025257252348046),(1227,1116976274834137143),(1228,1085496716772778129),(1229,111613048217778),(1230,87421509361679),(1231,13208332681418425950255),(1232,16242229475),(1233,118211057238167),(1234,129207784136843),(1235,129207784259693),(1236,129207783759915),(1237,9150310227517561577527),(1238,132506990280848),(1239,71032730672954528108855435),(1240,1661854653933207566),(1241,19647110820272602343530518),(1242,13872496541113814548536),(1243,132506923581610),(1244,7084261359569871495198),(1245,16710811702),(1246,1116999922856960055),(1247,6862972516324592582815),(1248,123616539322239865447612450),(1249,596758433233301074223644999712),(1250,118211057238163),(1251,118211057508499),(1252,128653599170707),(1253,74962330094206353063370890),(1254,279794095952431733781381193750),(1255,19647258430258388293386262),(1256,87971601694743),(1257,103915594293390),(1258,96218677321870),(1259,123616834470152191827386402),(1260,968384981230633102),(1261,15839232117),(1262,74961296747737513472761911),(1263,299615645461891771488432029721),(1264,788222854663643278),(1265,1085497268072218825),(1266,1597594),(1267,299615645461932316530066063377),(1268,1693488158186602552),(1269,1612416766616289350),(1270,684599925757370391),(1271,1080966725309087856),(1272,1116998270905163831),(1273,133605092835482),(1274,87421241942158),(1275,8855301946026721869968),(1276,13872496542762007986201),(1277,10551929453569168900127),(1278,1058442130840871051),(1279,8929070911221921120426),(1280,106115020226720),(1281,8855306449626147848336),(1282,14206428078128464511811598),(1283,74960522106096258303393944),(1284,720663361889640587),(1285,1094477526070542490),(1286,869297544030929050),(1287,1053939631262097546),(1288,106663970480265),(1289,12987016787981636993041),(1290,1657386792527863856),(1291,1585320400987095065),(1292,1400655221998616608),(1293,19647110851799450076315670),(1294,6715398548333900587023),(1295,29319661219450040407744537),(1296,26599578134303431016529942),(1297,157786428866592),(1298,1657421977235554384),(1299,16926990841650492131688462),(1300,103366643826847),(1301,8670992143371883397274),(1302,8670992147220174094495),(1303,133053792387131),(1304,10551929453568162258958),(1305,508960090112999438),(1306,29319698144468883111936022),(1307,7626978365443625745080110658355225),(1308,1292586425275514912),(1309,29319698112917294823981070),(1310,132506923630673),(1311,10551803340134145040406),(1312,716156463458951310),(1313,193521630584864),(1314,4766925839911891332316558067949600),(1315,3579064711052293357600),(1316,1396214294534086678),(1317,1292563883072307222),(1318,16926990841650492131721238),(1319,29319698112917294823981078),(1320,1657386792527921249),(1321,26599578080272879938953242),(1322,8966176068551893532811),(1323,1585333595798052896),(1324,869295894494970001),(1325,40213913808237137360955522330741366816),(1326,102265185525790),(1327,869297543158374545),(1328,29319698004843549425926166),(1329,1950076232918024206),(1330,36574175493948582075834438),(1331,4169450606599229603920),(1332,1085481872358973600),(1333,4169450606599229489222),(1334,15704998003),(1335,1540287703315832914),(1336,10551929453568162258970),(1337,8929066404872709161106),(1338,13208413754460270772294),(1339,3579064714901120614422),(1340,193521630584920),(1341,1085496718115152066),(1342,1589806406348177440),(1343,184174707867680),(1344,436893149286367246),(1345,111606940033041),(1346,11437373169657520209951),(1347,851282596369686674),(1348,36573843362462369485094944),(1349,98417029406867),(1350,12322934004627232448586),(1351,851278747542053002),(1352,87971601760395),(1353,1288047087694594065),(1354,183631797157902),(1355,96718234826095207838384153),(1356,4169297444625050714129),(1357,13577312603837364265008),(1358,26599578134303431016529945),(1359,1085497268072095913),(1360,1094477525197996179),(1361,4169450606599229603872),(1362,7158129430352400441490),(1363,1020120928945452853645846184016),(1364,72542670448848202592682128),(1365,1085473625619144864),(1366,1085496718383251629),(1367,1612345848116297815),(1368,3579064702805016444957),(1369,111229846392185101606518864),(1370,1085473625417654417),(1371,11806353092076122865689),(1372,12323911287394498347078),(1373,132506990485703),(1374,132506990485680),(1375,74054676273597726984421512),(1376,1012735900393173226457181380626),(1377,103375628089503363965288518),(1378,111612981059762),(1379,176478126538784),(1380,3579064702805016510496),(1381,12987052816778589241376),(1382,14352192925980401221638),(1383,102815075917974),(1384,1950076232918056982),(1385,6774587275089307034896707971375122),(1386,16645005491),(1387,106115422830746),(1388,12618099930801560543254),(1389,3579028655864109285398),(1390,1445673074652561422),(1391,4169432588351288246304),(1392,837770144125821017),(1393,34155991763778151360233489),(1394,824246703410593939),(1395,16926990841650492131713038),(1396,133606502006965),(1397,1103488024195801248),(1398,1062955627549466784),(1399,34155991763778153507848224),(1400,34156139337718097458356256),(1401,108211921663782136115421254),(1402,235852828254240),(1404,846779546028163211),(1405,1094503917571096746),(1406,869290946491195534),(1407,1058448728715903115),(1408,544988885588344857),(1409,1445681871819456526),(1410,188030850195478),(1411,74960116241692341310070841),(1412,122105197422654854925770786),(1413,115462278439071),(1414,851283146058317978),(1415,102816485294234),(1416,819754099772031030),(1417,55011991501149145550733358),(1418,792729752825897095),(1419,1085463728873529489),(1420,1058449279075868826),(1421,87421443268750),(1422,1085463728604979342),(1423,55012581873554787681091600),(1424,5030641769895663112414069523923122),(1425,1094478076094881962),(1426,6899902026121131114550),(1427,3579064711052293046286),(1428,869291496448450713),(1429,106114214731921),(1430,106115020095641),(1431,1099010266178748588),(1432,15502876726),(1433,819708464468508697),(1434,36574175471422335722389542),(1435,7489887018278237454353),(1436,127243907148985244444270679),(1437,869295894964723857),(1438,1040428282691272873),(1439,103366643761299),(1440,1085497266528559277),(1441,869296444452053046),(1442,1616854395612930118),(1443,86871083065377),(1444,1067455927970775194),(1445,1103514961828012178),(1446,1657454962584191024),(1447,7158183480144327598234),(1448,1117025214175502509),(1449,1950085030084952078),(1450,1855545175863590960),(1451,118208171499662),(1452,873796744135131270),(1453,118208238706835),(1454,16616688737389691836617105506075492358),(1455,6789163015433742393479),(1456,7158124910807975280774),(1457,968361891486351495),(1458,11806208973588706598929),(1459,73147133372170714242826386),(1460,968376734960574611),(1461,8855274904080005603375),(1462,11031603344631304355874),(1463,1121502422705283232),(1464,26599578080268481892442137),(1465,1445686270402904102),(1466,34154552751084675411476494),(1467,1089988771125084306),(1468,116009148244110),(1469,8929188013058905227403),(1470,963870386017198219),(1471,1099010266178748593),(1472,9003092100536644108472),(1473,1035927976296177703),(1474,453134417093488541903500853272),(1475,87421510402063),(1476,824246153116876824),(1477,1121528814205796553),(1478,86871082655759),(1479,1504258906229702670),(1480,1657386792259026961),(1481,79172421288017),(1482,8855401009271242760281),(1483,133056343523430),(1484,31133086873864435977625614),(1485,12617969311018801094687),(1486,160949132097932079029763121166),(1487,26296202859679909463449614),(1488,1504264404458881038),(1489,1945617167941189646),(1490,100954161410866409458188302),(1491,34155991790804699544371238),(1492,864777994169081871),(1493,131953879081072),(1494,8929021365024385925136),(1495,1089970077414260850),(1496,8412584591307564245127),(1497,564559297937638673671957897362),(1498,74960522106096258035064984),(1499,102816283967647),(1500,788217906391597191),(1501,788217906391621767),(1502,8412526042313250930856),(1503,846779545692659851),(1504,7158183480145401471146),(1505,7158183480145401471149),(1506,1035914781552861214),(1507,810742502202261534),(1508,1117025764334076084),(1509,864790096045736000),(1510,58035339234529919429312576),(1511,7084337941660231131200),(1512,842260551761551502),(1513,864791740279365696),(1514,7084391984856363483200),(1515,111063292403859),(1516,1035945574924869696),(1517,133603548258368),(1518,102816753819818),(1519,101716571013289),(1520,1117025764266959021),(1521,87421443252359),(1522,869295894494912657),(1523,8929066404873380405418),(1524,128656954572938),(1525,1053940729431351434),(1526,52594139911488624389079174),(1528,129207784399021),(1529,129207784300717),(1530,842269349196808334),(1531,716157561896435770),(1532,1585329197751664672),(1533,299615645461932298936269348881),(1534,36574175471427282584936465),(1535,227054520451086),(1536,132506923630768),(1537,788217355763310608),(1539,788217356300238983),(1540,968370137823658119),(1541,1053960520640651402),(1542,968376735967305887),(1543,9187505475537685807239),(1544,227054117765134),(1545,73146948904731627220058258),(1546,480374841093338395980164317318),(1547,846779545021571211),(1548,73146911988722732079726738),(1549,136905507045564),(1550,31133418919791602235080726),(1551,53199082463660704275710088),(1552,819734300642893839),(1553,55617229250799540561395848),(1554,131957302050987),(1555,869297544769216672),(1556,73753330280427306270163115),(1557,8855306452925152616608),(1558,102816485359786),(1559,55617118610871343442477204),(1560,1058470170803527855),(1561,3579060207452397182998),(1562,1121502421899878560),(1563,131957100322997),(1564,1099011914909237403),(1565,36574175493945280184918033),(1566,792729753027223687),(1567,788223404620783751),(1568,96768768532615),(1569,102264246001680),(1570,864778000075071521),(1571,1053944579802652841),(1572,13577348635934797389872),(1573,111225640025577860217970735),(1574,8892141388778314014750),(1575,106115422945456),(1577,136905036882101),(1578,70729060363004822636822699),(1579,8855504605810728960144),(1580,134156593750204),(1581,133056611729438),(1582,1085492868549197969),(1583,31133049948863736691679246),(1584,91280983642259673844105254),(1585,83569393803297),(1586,9150404799260976144438),(1587,74959009283906837427200087),(1588,117657945710681),(1589,136349643120727),(1590,12322888965331752443921),(1591,5829855740962542395422),(1592,869295344739156113),(1593,475425499119949557807834734625),(1594,13208337187767973240879),(1595,36573843430029010091311142),(1596,873790147602374790),(1597,136353804386393),(1598,6899798441129537486876),(1599,1053959970750283865),(1600,1089954680358510679),(1601,57128054056024804384047118),(1602,96768768655499),(1603,824245599737683998),(1604,127004197142558),(1605,1053921484756230225),(1606,842269899086880907),(1607,58639839069350577686372486),(1608,1103511113872875695),(1609,1080963972637270070),(1610,129758144315435),(1611,7121262966551994310710),(1612,1288055334098952214),(1613,1288055334098952218),(1614,74960522101592658407694488),(1615,58034896418080613427060769),(1616,129205167022126),(1617,1860114746121437222),(1618,45944568216195854194188321),(1619,7084387477404552478753),(1620,96768768458791),(1621,16175112368),(1622,57128534202868602909147270),(1623,864744459064320025),(1624,1504313883556061198),(1625,12322934004627232448526),(1626,86869002559518),(1627,7121294487350735519774),(1628,824246703410593945),(1629,8892389113697733558444),(1630,4624869764775942602002249773301894),(1631,1116991675178483832),(1632,129758144512155),(1633,103366643605651),(1634,8633923006042299809964),(1635,1445717609303179296),(1636,1117025764669620397),(1637,103366643826731),(1638,8412557571359201657000),(1639,1026919682631073959),(1640,1121502422705234089),(1641,13872496542763753201720),(1642,8670843516337842946223),(1643,123615100178952994481725446),(1644,7896044216647773003834),(1645,129206710657163),(1646,8670811983992216232071),(1647,87971601719435),(1648,1094478076094898346),(1649,299615645461932316529462083601),(1650,74962330121231250302075052),(1651,475424289898909977107539697697),(1652,824254950485901447),(1653,842260551761551505),(1654,8855148803289835233310),(1655,7158178970498392998043),(1656,1612345298024849446),(1657,102816485359770),(1658,19647258430254539801411598),(1659,16242262245),(1660,1053941280395296874),(1661,846779546028318867),(1662,1026919682631098536),(1663,792729753094529159),(1664,1053944579467083944),(1665,1585400116922744864),(1666,133053390700598),(1667,963870386016215063),(1668,98967590600800),(1669,5387097863744826122273),(1670,6641602578040524382241),(1671,96768164479022),(1672,810742502202146832),(1673,106115221594272),(1674,255032272593907155633241767950),(1675,255032272593907155633241767953),(1676,2951812344557387202574),(1677,9150620988537844391975),(1678,1094476967924981783),(1679,4169401035662884593686),(1680,1504242962169978911),(1681,12322888959833321889823),(1682,11437373169657520111647),(1683,7158129427602614665262),(1684,869298093987979409),(1685,13208395741161340067878),(1686,931039112868091513011654033446),(1687,31133049921829493402714126),(1688,86867861430287),(1689,1360181098931675174),(1690,11806425149670160719904),(1691,11437247068317056942099),(1692,26296202859679909463449626),(1693,7932973744041330139274),(1694,1771099121151472033814),(1695,1080969473349263407),(1696,869298093920878737),(1697,463043377573595008880301309966),(1698,792729753027199111),(1699,10551749296938616569873),(1700,7895918079570966880271),(1701,1085496718114963632),(1702,11806461196059701379097),(1703,7896017208799139078230),(1704,7896048721899956518998),(1705,123617129618052973334986786),(1706,963857187447627791),(1707,62871559003796005113151628),(1708,788217906391629969),(1710,69823362077430136337154134),(1711,73753441172555982942978195),(1712,8892294512816187367510),(1713,129204025663587),(1714,963849491604750417),(1715,1292624905967648790),(1716,64684652625860011387723862),(1717,6789090952341407989849),(1718,7895994680903249608720),(1719,8966081495708430155833),(1720,13208332681419566800943),(1721,64684652639370260715405398),(1722,1085473625216540847),(1723,1085496718316142761),(1724,15237406969485557424159),(1725,1058448728514478119),(1726,1085497267870777520),(1727,1085492867542524080),(1728,4169401045560301322269),(1729,176479200354336),(1730,36574175471427282584993817),(1731,1049465169229701263),(1732,2398342468351690014751),(1734,133055269781590),(1735,1585333595798167584),(1737,131951059804241),(1738,106394622792065170033344529),(1739,26296534923593984359268377),(1740,842269349196734606),(1741,819741997224288271),(1742,3691789782859409328379071029248014),(1743,711652309847171095),(1744,10551929449170115747865),(1745,75263602025642968384438417),(1746,103916399558752),(1747,8892357563211104788625),(1748,9039449585004812107808),(1749,133057014005867),(1750,133057015005296),(1752,1089950282311655439),(1753,2398346971401226027025),(1754,299610809205107402471458996241),(1755,9150404794861318774800),(1756,792356585258722879859044245536),(1757,15906463915),(1758,13577312604388260847663),(1759,1089999762483134598),(1760,129758144053387),(1761,131957099749488),(1762,133056612008000),(1764,1080969470195408960),(1766,133056612319334),(1767,1089999768119861319),(1768,4169450602748791087136),(1769,508966138500882464),(1770,788217356233130129),(1771,508963939007463456),(1772,4169401045560099987488),(1773,11806208971939774726173),(1774,128657222688854),(1775,73148682903179255057121453),(1776,36573585103541737923993632),(1777,13023865240132715405329),(1778,1090001417723068528),(1779,8412557571358463312011),(1780,15369371760),(1781,1103507265045233832),(1782,1053944577185104006),(1783,14508844018486707319128078),(1784,55616823422429918951276689),(1785,79171347292193),(1787,767579650770084912868771586086),(1788,113643491624268673533354039),(1789,98967590600732),(1790,3579064702805016510493),(1791,1080962878159519856),(1792,129205704016046),(1793,93698687838172068329078806),(1794,864777996383813665),(1795,105565599457344),(1796,1026919682966642856),(1797,837722860897443871),(1799,133053390389264),(1800,133056612188246),(1801,133057081778349),(1802,10551803340134145040398),(1803,58337533795946528882434106),(1804,1053948423730757738),(1805,108203325476538537428312111),(1806,124807523311784),(1807,128655814009000),(1808,136355146842232),(1809,128655343992862),(1811,1099010266178789557),(1812,579424854094094046328582930600),(1813,128655343878160),(1814,128655344189494),(1815,15704997984),(1816,1080963428250927248),(1817,837756396002205711),(1818,8671001163215454716076),(1819,10604380193),(1820,237499880914958),(1821,1058457524204880006),(1822,824246703410520199),(1823,1094506666551378101),(1824,869297544030847121),(1825,132504104665261),(1826,864774697848676383),(1827,7084337942760615248015),(1828,83569393541151),(1829,86871619936289),(1830,1085496718316282025),(1831,65288783476259049662759048),(1832,1080950778497736734),(1833,128655343943704),(1834,131957100331120),(1835,128658297012326),(1836,133057014612080),(1837,5718927555996428787734),(1838,1080990361923018823),(1839,31133418919791602235424800),(1840,133053390503966),(1841,9150422813660022513722),(1842,299615645461932316529529192465),(1843,128655746875456),(1844,869298093786652817),(1845,1089988770118361227),(1847,106114483216529),(1848,8486367031562886520896),(1849,132506923581595),(1850,133053390454808),(1851,1080947480969617441),(1852,869292046472192081),(1853,1090003058870198353),(1854,102264782872600),(1855,31133086873872682381991961),(1856,1089950282312065105),(1857,111225640025575111036100625),(1858,34155733468806181718056982),(1859,1589823999741927438),(1860,1058470170803527819),(1861,11142545068429752524842),(1862,132503769030773),(1863,15703957532),(1864,1117025764267008173),(1865,1089973376486047912),(1866,136355683713144),(1867,12359863518272464486432),(1868,100616052662419),(1869,1116971880478531599),(1870,16442941589),(1871,111613048217770),(1872,968380033428299918),(1873,1504255606821888014),(1874,8929188004809816531083),(1876,7158160953350030549130),(1877,8929278091646307811466),(1878,1053939631262097551),(1879,8929188004812299698335),(1880,5608467799828595482657),(1881,12483190880),(1882,1067478468093370536),(1883,13423362229),(1884,1914086472320417806),(1885,869297544702107808),(1886,846779546699489450),(1887,9150454359204419666040),(1888,8929093430319905046642),(1889,16241868896),(1890,12322934004626560786446),(1891,8634040080387332194393),(1892,8670811988390934077609),(1893,7158178974346951868550),(1894,6789226075724599992455),(1895,8855473062466562695215),(1896,58035339121917383789772833),(1897,8929133961616771137675),(1899,58639839069354975732777094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576214,get4 s2576214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a242e48a450d79 0x70c466848f0b42 0xd4633d85a709f2 0x169c2808a5b059d) (w 0x135457084f90b42 0x19c0f2835102a2 0x66c0c7871a80cf 0x2e121a8ce0503cb)) (q (w 0x318c43144d5833e 0x1a4a35dc00d19ce 0x3292349cae50c2e 0x1aec0a4876b19ce) (w 0xd440bd8c730d26 0x19e04c816b00ce 0x268442889af1b85 0x2eac11c838d05c6))) (q (q (w 0x212c2d08daa8d27 0x2eac34581130d77 0x26603380990d26 0x19c04c89ef1755) (w 0x26604888b880cf 0x2dec2e4841d109d 0x1a4e00685a110aa 0xa5437b89590f51)) (q (w 0x10f44718289053e 0x1a4c3ed8e210e72 0x360c1d846938fe2 0x1ea63d4885f852a) (w 0x213c2e485a110a9 0x3b5c1c787a90226 0x1fc434986a7101e 0x1ea6033885302d6)))) (q (q (q (w 0x12cc20989471485 0x1a9c3d48e9508ba 0x2124429881f0d26 0x1a4e2d3816b00ce) (w 0x1ea60a3814b0d4d 0x19c0a881530d4d 0x168474a46938d26 0x1ce2349c0670d26)) (q (w 0x19c3f886930336 0x25e4656406782d6 0x14d41e881c08d27 0x251e089823b071a) (w 0x33224d7c105065d 0x27be65d89b704b6 0x291615581e904fd 0x1a452dc00d16f5))) (q (q (w 0x2bde57c8ed695c3 0x44c4a3841d16f5 0x3b5c570838895f3 0x29c0114b7b93ca) (w 0x3abc49480970152 0x26dc2d3823f1d52 0x2fbe0e0873c970b 0xa24602ccab1afd)) (q (w 0x4d2628c38f124e 0x1bc21ffc3ff0806 0x157422486f50b92 0x175449382890526) (w 0x379c1c4850d071e 0x186a631ccf700d2 0x384230dc73d05c2 0x186c631848f0b4e))))) (q (q (q (q (w 0x4e467b8dc507be 0x2ea45ec8c1098c7 0x304625c8c510cfa 0x2146bf82891a85) (w 0x123c5e98c87102a 0x336c5bd8a8f1822 0x318c4db85a7170a 0x27940b584b30826)) (q (w 0x2e1609c80671342 0x12ac30d86c11da5 0x2e1425588c3170a 0x140230dc9a100ce) (w 0x2684033861b13de 0x2bdc2478c508c37 0x5ac2808dc51c22 0x19c30d85a713ca))) (q (q (w 0x38c0828e74970b 0x22042da83110692 0x19fc2c28ad50b26 0x12ac62884b90bae) (w 0x14b41a581bf05fa 0x14ec4db8af90bba 0x268430d85a7170a 0x38e4f2806702d6)) (q (w 0x4162868a110821 0x6fa071c5a101c5 0x26dc4d2852d07a2 0x5440a98dbf0a76) (w 0x140403389a101c6 0x38c03389a11ce6 0x67c36a40e38b42 0x6740858a090342)))) (q (q (q (w 0x13543b5410b82f6 0x56c57281730216 0x66c63e410b82f6 0x2e220ceced10296) (w 0x218c0bb819b033e 0x1a3217ec17b00be 0xbf426ac76b0336 0x42e0bd8e990216)) (q (w 0xd4217eca2f0f89 0x38e071816b0216 0x37cc39281990dc5 0x1d5c4ef86fa8217) (w 0x135c0ea8e348c37 0x277e170873c90c7 0x136626c84db0aa9 0x239a196c32d0719))) (q (q (w 0x9d2508c8ab052a 0xa7c2f54a2f920a 0x1c66cf80708bd7 0x33f257cc5110821) (w 0x78445d4b85856a 0x2f4e0a78b4e9713 0x37522fac11d0be9 0x2e244224c11821a)) (q (w 0x2df40bc4b898f7e 0x318e328871c98a3 0xe1c67983a119f9 0x23044f789b70a1a) (w 0x98c03643dd87ba 0x1e92057c0af016a 0x52c34542639712 0x16544ff47a5828e)))))) (q (q (q (q (q (w 0x4dc18480e69713 0x64c3914c738262 0x27c43d64c7d8e06 0x209c0c787ea990f) (w 0x32b615886e2994b 0x10fc03b8e870975 0x56621f815899cf 0x96c4df4d5b8de2)) (q (w 0x5e03b80169b17 0x32aa4aec36112b9 0x6043a64d918512 0x367e1a887e30e5a) (w 0x13ba6d5c8f302c5 0x14ec55e4daf8562 0x371e14a83ac9b7f 0xeca457c8af0fd9))) (q (q (w 0x2ffc3244dcb84a6 0x1bbc0f086de97ff 0xb7411881269bcf 0x2c526fac389070e) (w 0xaac6a24b1583ee 0x383621e884a9c0b 0x2f02712c0ed1931 0x38d61d78289071e)) (q (w 0x34ca736c08515cd 0x7843df4d338512 0x26c45c84e87908a 0x3a5627b8dd29363) (w 0x3122479c8f31931 0x1dc316451b8a36 0x1fb43718d3f0882 0x3a9e07688f29d33)))) (q (q (q (w 0xeca520c10d1481 0x66c4144e359c6a 0x23401a4eaf8e6a 0x3a9e0f08ea69da3) (w 0x281a769c88b1d15 0x2f0c32a4a039406 0x3b561ce8933055e 0x49a5c2c2bb1709)) (q (w 0xed45e082dd054e 0x3b661ce891b0476 0x391e0b98e4702f1 0x34d276dc50b0aa9) (w 0xac1434edd90d2 0x3b7e17083290382 0x4e2674c02b19d1 0x1c43a04ee18506))) (q (q (w 0x7844be40719a0e 0x3b8e47a84749a0f 0x1042772c3e508e9 0x1eea773c02f004a) (w 0x3ba640b8753173e 0x2ef2775c02d03f9 0xa0a776c36306ba 0x205a6c3c27f1b0e)) (q (w 0x34563a587b31a2a 0x27fa6a4cd490dd1 0x3bbe627839d06ba 0x3bbc1ae891b06a5) (w 0xd4e627839d120e 0x13fa777c07502cd 0x3bc62a6854b04ae 0x2312779cdd50271))))) (q (q (q (q (w 0x1a2277ac075053e 0x5dc0b980df00be 0x30d61448c3481bf 0x12ea77bce810975) (w 0x6b40564ef98cfa 0x3bee0428758815b 0x12f277ec9431741 0x2740b34eff9d02)) (q (w 0x2812780c073013b 0x8145ae4f03810a 0x9c406080530042 0x24140b3816504e6) (w 0x2d02010c2f70c16 0x127c4b340c18a82 0x2d0610584fe893f 0x19441d980210761))) (q (q (w 0x4b405d81628043 0x21c34440bb81d6 0x165c42340eb8116 0x424081868896bb) (w 0x1c5c37a8cdf1e0b 0x5ec39b81950332 0x3c261ad8bae9e0f 0x3c361e18f0b86c2)) (q (w 0x1d64787c1830e6d 0x2eba783cf071e23 0x5cc7884a5994b2 0x2eba788cf0702f6) (w 0x5240754df19be2 0x5dc39b81990dea 0x5ec7888f0f0eb2 0x52c57f40eb9e0e)))) (q (q (q (w 0x3c1449b868895ff 0x3c1e19d87c0926f 0x2642075c0eb1055 0x8ec4ea4f0f81da) (w 0x331e66388aa9e23 0xcec789c5a50f81 0x1a8434386511156 0x3ac21e8aef097a)) (q (w 0x2bbe3d3829510aa 0x37c0378a950909 0x4340d18be302ee 0x3ac21e88b51276) (w 0x127440e8717052a 0x21545778487091e 0x10f435740df8f4e 0x162c31a82d68d5f))) (q (q (w 0x18d60d281728b17 0x219245ac49d0971 0xa2437f4865852e 0x333461646ff8fde) (w 0x28254ac83d175e 0xe32050c66b0be6 0x2fa22f9c2e101ae 0xa1a577c15101b6)) (q (w 0xca4666827f01e6 0x38c3f840f38472 0xc9e193838c985b 0x8e45fa89d5001d) (w 0x228e451842a9e2b 0x1daa78bc59d0fd1 0x1e4a78cc11d022e 0x1cfc3ad4cad995a))))))) (q (q (q (q (q (q (w 0x2de65bc845e9e37 0x32f600780091979 0x3c761b3835f19f9 0x1e0278fcbdd13fd) (w 0xd7c2e34f2181b2 0x3c9614381389e47 0x2c82570cae10489 0x1eb2590c5830d9a)) (q (w 0x321a793c70501e2 0x1a8c09c4c8784a6 0x17162e284109e53 0x306600680691831) (w 0x90a795c8b11005 0x4ec3c2424395c2 0x14ec45883de95c3 0x2f0e1528bc29e5b))) (q (q (w 0x3cbe076818711dd 0x3cc624a80ef08e1 0x6040cb8d6d0e95 0x3cce5d088109adb) (w 0x104c13f8d611036 0xe3418080e10966 0xec4324893b00de 0xb3c0a387e11ada)) (q (w 0x2cfc0488093119a 0xb3c0488093119a 0x2546a7827e9adb 0xe341808007001a) (w 0x59409d82cf0712 0xec432486010e96 0x24c26a7c06f0fc2 0x16846b74f358a6e)))) (q (q (q (w 0x3ce625d88109e6f 0x2cf42768aad0c25 0x13b611d8d6104fe 0x6c18a89bb02d5) (w 0x31c475d8612955b 0x31c60bd8aad1c82 0x5ec556839917a5 0x2146f74ebb8fea)) (q (w 0x25e409d8bdd0446 0xa2475d874b00e2 0xd6c50082ad0f32 0x5ec5568399077e) (w 0x6544084c7198e2 0xf0c1b0872b0e16 0x390463886130572 0x2042556c17b155a))) (q (q (w 0x1cac55687e10336 0x20440cc872a955b 0x6a556caad0dd2 0x166c0b54c71829e) (w 0xf408788d09bdf 0x21f643e816491a3 0x8275dc5050ab5 0x1fec6284f3b810a)) (q (w 0xa845e04f3d848a 0x184a79fc2310736 0x12927a0c3990736 0x1ecc3a580711496) (w 0xa2464e4f438e16 0x88c0328271048a 0x181c1da83870c52 0xcfc5738167059a))))) (q (q (q (q (w 0x1ecc556870b00e2 0x1e6400d839d103e 0x147c4324c9d8e96 0x181c4b086290a96) (w 0x2145814f45852e 0x350a7a3c2951156 0xe3c03789cf059a 0x5cc5a7817501d2)) (q (w 0xa0c775827e9e93 0x3d067a083be9dd7 0x1c2c47780e91251 0x23be14a806f155a) (w 0x68c5f1877302e9 0x784477846517a2 0x6c03787990f66 0x241432082c888cb))) (q (q (w 0x1dce34384ba8593 0x1ba414b84470592 0x5e40ba80e9034e 0x3d02477caad029e) (w 0x23bc3f04f418572 0x1ecc0f0801b08ca 0x1e646aa806f0f32 0x23be7a083c288cb)) (q (w 0x1ab2232c4651021 0x1d2c68a8165027e 0x1ecc55687f30ee2 0x2f8c60b88cc9aab) (w 0x177c6aa81a3123e 0x1c2c304872b072e 0xcdc199862b071e 0x284413989350672)))) (q (q (q (w 0x204c00d87e1052a 0x78426f8aad0ee2 0x313a60bc7990f66 0x6a40388d150512) (w 0x6c60b88ef034e 0x11943cc84df155a 0x345622384ba982f 0x234c5568d559022)) (q (w 0x1ba414b82730c56 0x119460b879903c2 0x24347a444658f66 0xea414a814f0b2e) (w 0x1e643d98aad0fea 0x1f8260bc01b102e 0x6c2328c171246 0x2f2429b8c3a9247))) (q (q (w 0x38c42cb8c17903e 0xe74374870b0512 0x15140d381a5189e 0x204423288170b3a) (w 0xe4a7a0c9230036 0xa54556859713ba 0x248c7a087e10f32 0x204423288170f66)) (q (w 0x34c6b582768727 0xe1c46982e91022 0x4ec07480710c56 0x22f404e8865042e) (w 0x38c44ff82231c12 0x352414b8c4f073a 0x151440a8aad0dd2 0x16741c9874b0f32)))))) (q (q (q (q (q (w 0x9de23288170036 0x88c491c0850139 0x3d065568ad71ad7 0x31a424d824f09fd) (w 0x2742a5854d03ba 0x21421e8d3d1d0a 0x4ec0b1860712c2 0xacc30982ef1e82)) (q (w 0x1dc462782890572 0x23bc0d4870b155a 0x23bc0d480711022 0x1e643d9801b04ee) (w 0x7761c9874b08ca 0x9de5568a431021 0x9da232c0e105d1 0x1dc44098f3b0d0e))) (q (q (w 0xe4c3a58aad0fe6 0x1e640ee87e1052a 0x20445568dd883bb 0xe4e3cc81dd0662) (w 0x126e32a81a91c81 0x13fe78f825f1791 0x352427c82971361 0xd9424d881f0dd2)) (q (w 0x126c03888f28937 0x2ab42ce881703c2 0x77419887990f66 0x56c00d83930fc2) (w 0x22044c088108937 0x2b9c0b385650c0a 0x1ecc556881f019a 0x77424d881d0662)))) (q (q (q (w 0x3360ad80710e16 0x33f4477c2371c21 0x2054066836306ba 0xe740ee849b1e3e) (w 0x33600d83930fc2 0xd941ad84ff0ca9 0xe740ee849b019a 0x33600d83930fc2)) (q (w 0xe743fa81a517a5 0x1d2c00d83930fc2 0x2fec374449b819a 0x26c655681a71022) (w 0xc2c4bc88cb1c4d 0x281c17f822917ba 0x15142ce88171362 0x1c2c00d839d0662))) (q (q (w 0xa5c18b48cb903e 0x14dc11443178512 0x1ba44088c171876 0x2fee40f839d1a52) (w 0x854704814f12f1 0x20544658f1f17f6 0xc5c24d870b03ba 0x6c1ce80cd0e96)) (q (w 0xc5e3cc83930fc2 0x9641328c1b1e3d 0x306c4778f1e8937 0xd74309801b073a) (w 0x97c27d48cb86c6 0xd8c1ae86131196 0xe74066874b062e 0x77400d83930fc2))))) (q (q (q (q (w 0x7767a1872a819b 0x178218bc35b1ad1 0x1b1c32883af05e6 0xa7414c86cf0b66) (w 0x258428d84e48533 0xecc324864d10ce 0x165440f84f90532 0x2ab43b888130186)) (q (w 0xe4e40b8819103a 0xa642728d631891 0x193427c886712c2 0x8ec71a898f0c92) (w 0xc7419080c30726 0x2ab41b688170fea 0x38d2061c8130ee2 0x234c13b42998476))) (q (q (w 0x167479b80c30c7e 0x6c06687b3103a 0x1b2c29740c38fc2 0x184c1cf8e9e8727) (w 0x14d43518283041a 0x146e00d823b0d96 0x104c28d806f1e65 0xe4c29f86cb0a6a)) (q (w 0x157c0668e110476 0x146e00d893b121a 0x146c367c67d04ed 0x8ec4b8451b8186) (w 0x232e4748e11063a 0x1fd432482991c21 0x30c2af851b155a 0x23be00d80cd0fc2)))) (q (q (q (w 0x8340b2806f0d45 0x4ec0a78cef0e96 0xe7c1668613084a 0x232c18e823b0742) (w 0x23bc30088e91c22 0x3343d98aad0fea 0x146c061855f0036 0x33440a78df48187)) (q (w 0x27744d8451b902a 0x2f4c40f81a50e16 0x25ea28dc7f50a36 0xefc1e0890b1856) (w 0xa842fc8b7e9197 0xc7447d8a928bf3 0x195411883b5059a 0x4ec2fc83bd0662))) (q (q (w 0x17e640a8aad1bea 0x17e415383610779 0x1d2c04d88cb0356 0x26d204dc5450a36) (w 0x1afc1b1881f18f6 0xc8409d88e91bea 0x6a419880711b56 0x34a46a083bd0e96)) (q (w 0x20543d98aad055a 0x33440e859d102e 0x17e60618ddd0036 0x1ecc2fc809b0dd1) (w 0x33440e859d102e 0xe740618ddd0036 0x3b6204dc0c30036 0x30c066809b1e7e)))))))) (q (q (q (q (q (q (q (w 0x1d2a2fcc01b0fea 0x357414348cb82ca 0x3542477c14b02da 0x2c6459f86a303ee) (w 0x19f46aa49718476 0x2ab403781650c02 0x23bc4b8874b0276 0x2f0415686e9167e)) (q (w 0xe146b98b190fea 0x12bc29a48ef8476 0xe7458c88ef1342 0x30c04d823b0bf2) (w 0x12a204dc01b019a 0x2584220854b0a6e 0x4ec3a581650c0e 0x2cfc374830f0396))) (q (q (w 0x245415686131632 0x9fc0378289054e 0x1fd411d86a31e7e 0x334135836d155a) (w 0x30e04d81db0036 0x1bc0b286010d9d 0x72e556874b0276 0x16cc0388ad10d8d)) (q (w 0xa9c1de8331062e 0x16142c784f919fa 0x2ab42ca8b2f103e 0x205c3a58545102a) (w 0xe1411880c30b3a 0x9f22fcc0cd0036 0xe0c06e82dd1766 0x33440a87f50bf2)))) (q (q (q (w 0x4ec04d81db0036 0x31c40618e110396 0x167428d88168397 0x384400d80cd0f66) (w 0x1bc142451b8186 0xcc418b870b15ce 0x2ab46fa82a7077a 0x26c0ed88150f66)) (q (w 0xe241188387059a 0x1d2c00d80cd0396 0x334467e41cb8a36 0x8c4597830519ca) (w 0x30c0e58e10862f 0x2cba061c01b073a 0x11520e5c1d30b22 0x1a1c33f86511102))) (q (q (w 0x1dc440984f904ee 0x205c2e487e1155a 0x30c28c8e110b3a 0x38446b785c9131e) (w 0x2c6213bc0c30a32 0x14bc29a85d5095e 0x6c06686cb0476 0x1d2a22ac2771032)) (q (w 0xe3c0b2872b1ada 0x2ab421283850276 0x9fc14486a300de 0x35b46a7451b8476) (w 0x2ab41c787810e56 0x9fc14486a30186 0x26c0ed801b0476 0x17e606682771032))))) (q (q (q (q (w 0x73c367ccdd0595 0x2cfc4ff805f119a 0x15f45f085f91632 0x9fc35185450a36) (w 0x180404d81db0476 0x115448682990c92 0x30c3f082771032 0x6c3fa8aad019a)) (q (w 0x73c0e986ce8a37 0x2cfc4ff805f119a 0x1a8c06185451632 0x76c00d823b04fe) (w 0x33413b88190136 0x1cae049874a8d9f 0x4ec02f8165119a 0x1a8c0378781084a))) (q (q (w 0x1924300809b03b6 0x206422a890d0532 0x33406187e104ee 0x1b3c00d87f5155a) (w 0x4ec0a388ca8ee3 0x17e42124813955a 0x167436787711026 0x14bc29b8c49102e)) (q (w 0x193430089610a36 0x207c48682990c92 0x9fc037828908aa 0x9dc40c823b0d46) (w 0x26c0ed80c30fc2 0x2ab43fa801b019a 0xe7c18785d68137 0x33611d89b68187)))) (q (q (q (w 0x13f213bc2291791 0x1d7c2e344558412 0x6c0668e1089fb 0x30a28dc09b1036) (w 0x2684276823b0a76 0x206c00d851b099a 0x234c79c44ed8136 0x1f8421883b10c9e)) (q (w 0x2a7c1c788c10512 0x184c4ff85051aee 0x268455680c317ce 0x206c266853b0036) (w 0xb046df451b8136 0x22122fcc3df18ba 0x15642aa828909ee 0x207c48685f90aab))) (q (q (w 0x2ab43fa86130b22 0x175c2c287e1102a 0x17e604d881b0a76 0x73c29d85971791) (w 0x36ca367c4cd1342 0xaf437486cf071e 0x17e2367c7e1155a 0x17e600d8613073e)) (q (w 0x1e642fc86cf1aed 0x268404d881b09da 0x6c28d82370446 0x5643a5451b899a) (w 0x12b45568811145a 0xafc67986e90276 0x9dc5e48c4f060a 0x146c176839d0952)))))) (q (q (q (q (q (w 0x206c266801b0a76 0x339c374451b8136 0x14b42098c5d1022 0x2ab43fa8e110a76) (w 0x1e6404d881b102a 0xf72367c51b09da 0x12a41ef84af060a 0x86430985f918a6)) (q (w 0x8c46082370a5a 0x20543fa89b70a76 0x146c276809b1036 0xdaa1eec6cf0036) (w 0x195478f821d18aa 0x384c176855b189e 0x153c27e44ed873a 0x384228dc59118a6))) (q (q (w 0x34cc4db43dd87ba 0x14ec39446cf8046 0x1dc61148bdd12f2 0x204e12280651e79) (w 0x204c3a580851939 0x30041b082ed0f32 0x6c1ce83bd043a 0x204e04d881b0576)) (q (w 0x182c46686230e55 0x12f42c286870992 0x2ab44088c7b1122 0x1c2e037870b103e) (w 0xa14642855b0862 0x8741b0833105da 0xe7415d83bd041e 0x4ec27d81dc8e57)))) (q (q (q (w 0xe741c282cd0712 0xd8439588130036 0x184c15d83bd0662 0x6c1ce83dd0f66) (w 0x255a0eec09b1036 0x7342a082b50b3a 0x26c40d82ed07ba 0x204e2568b208e57)) (q (w 0x163c67984a90a76 0xbb439581dd05ba 0xf7404d881b0fea 0x204c6fa41dd8036) (w 0x1c2a395c1cf05ba 0x6bc4af843f0262 0x1ba41ef881101ce 0x351404680250126))) (q (q (w 0x2f0411c88cd1882 0x14ec39586131ac2 0x20543fa85d70992 0x35842e88d7c8993) (w 0x1fd448684c90b1e 0x6c1ee88150f66 0x165404d881b03ba 0x3e466b44c987ba)) (q (w 0x3ce2385c16502ce 0x234c2ea85590862 0x165448683af0c9e 0x7743f083dd155a) (w 0x6c1cf8d61071e 0x1326264809b1036 0x1ba440888d70ca5 0x1fd42aa843118ba))))) (q (q (q (q (w 0x156a2aac815155a 0x1ba4144872b98ba 0x2ab43fa86530766 0x8946b246e9902a) (w 0x204425d84310ab6 0x1434374864f11a6 0x205455687f507be 0x157c4c7833b0f32)) (q (w 0x1ecc04d881b07ba 0x132430981dd0fc2 0x33cc3948384844b 0x73c16e839f0bf2) (w 0x77400d83dd044a 0x24342aa42258992 0x306c2c28799103e 0xe842a086dd1786))) (q (q (w 0x206c3d987f5044a 0x1f8400d83dd0136 0x7844ba401b83ba 0x1eb4625878e8137) (w 0x2e0412f8bc10a6e 0xcc45978b7f0bae 0x22042d885b90b0a 0x1ec4340867f12c2)) (q (w 0x1efc53c87bf09f2 0x1224246865883bb 0x192435f8a36844b 0x118c2b18ac287bb) (w 0x1962246c66f08de 0x2d6221ac43b086a 0x10ee35184250062 0xf041df82151c11)))) (q (q (q (w 0x45c37389008993 0x26522aac59f023a 0x17e611c86e70b3a 0x1ba62ce84cd09e9) (w 0x7f2394c06913b1 0x1eea3ccc28713aa 0x1f043d9c3e50b3a 0x205621289c89027)) (q (w 0x2fa2442c5cb0f55 0x2de425948cb88ba 0x1eac209806f029e 0x24ec2e58429171e) (w 0x23be1f2846b0abe 0x68c36f843f1df2 0x2cc459987bb0e02 0x2cf2486c17b0f6a))) (q (q (w 0x2c443d683b10512 0x2f8456b838f073e 0x17243de823b1632 0x172c3d585970abe) (w 0x19442e587ab029e 0x19f447787bb0d0e 0x10fc0bd890d097a 0x2bbc75548ef8f6a)) (q (w 0x53c49486e70876 0x1b7c04788850877 0x11ac2af87b111de 0x24042e089fc91df) (w 0x1ec448e8bbb119e 0x66439045c184d6 0x205248ac7b5121b 0x185c0b988cf16b2))))))) (q (q (q (q (q (q (w 0x9ac3d88b2502ea 0x20562e587ab11de 0x205421dc0930875 0x1eac235855f0f62) (w 0x45c46748158b96 0x2212467c17502e6 0x6c13588cf164a 0x24c5b148cf902a)) (q (w 0x233e40a801b119e 0x4740bc85cb040d 0x81e04988150036 0x24ec75184131389) (w 0x23c36f84bb0cfa 0x24040bc806f1626 0x1eac59286e70aaa 0x233c0bd82070b96))) (q (q (w 0x9ac2af88150036 0x8ec46542078f6a 0x1f0400681471542 0x1b40584555840e) (w 0x8e414289010052 0x1efc6cc8b170562 0x2c4c21f843d0dbe 0x15543da826b0862)) (q (w 0x24a40498900902b 0x2c7a2aac555125e 0x3a451a817b122a 0x1ed440a814f0aaa) (w 0xf942cf8595121e 0x26443e0859d0f76 0x6543804555840e 0x28d40bd85c10e42)))) (q (q (q (w 0x243c2aa87b51c5a 0x1eec1f2859f0b2a 0x81c4c887c10b3a 0x1efc15880228b83) (w 0x10c421f843d0dbe 0x15543da8e2d0b82 0xf740ed8ca28b83 0x1c043d682850ab6)) (q (w 0x5ec0d181a70562 0x10f40bb86df0f7e 0x9ac2188b13087e 0x165448787c30f6a) (w 0x16743dd83e50b3e 0x3a410389910f82 0x318c34343dd8b82 0x12f43d68c870e42))) (q (q (w 0x37540bb817b034e 0x165448787b5011e 0x1eac10387c10b3e 0xf742e080e90aaa) (w 0xf5c2288ad2902b 0x24ec33880c508de 0xf9425e867d0b9a 0x205436f890d08a3)) (q (w 0x15543d585c107ba 0x16742ca87bb121e 0x81c3e089910b3e 0x81e3b087af0f6a) (w 0x1a2a1eec68f15e5 0x2bdc59f855582a6 0x7ea2e0c1f3100e 0x201c57b85c10472))))) (q (q (q (q (w 0xe846ff41fb83e6 0x7ee0f481fb073e 0x169c2e0cea5050d 0x8e400681fb0b42) (w 0x2f7c1308dfe902b 0xcba465c30704fe 0x24b46e148cf9d7a 0x62c69748ef90a2)) (q (w 0x24c09d84130eae 0x8ec58c853500de 0x26844228dad0d46 0x2e942098534921b) (w 0x19242e4893b1096 0x24c3ab818b0762 0xe3c1be828700de 0xa2415486f3121a))) (q (q (w 0x23be4d0885111de 0x9fc132852f1b59 0x206c4778dff0462 0x16842d289a10b4e) (w 0xb8434582d903f6 0x20566f787ed102a 0x205419788cb119d 0x8ec35d41fb83f6)) (q (w 0x33920fdc1fb0d77 0x21ac1d74815986e 0x33a402f868a90d7 0x1552465c1fb050e) (w 0x17cc1c688cb03e6 0x62c462455583f6 0x24437987ed0eae 0x1bc04482891766)))) (q (q (q (w 0xca4143827f1dbe 0x201c1c7855505b2 0x7ec2f980e91072 0xa1c02f8ede8aab) (w 0x15541c283890652 0x7ee35d81fb100e 0xca63ed833b0f89 0x15563f881810e71)) (q (w 0x1f043ac80eb1461 0x1aee72287e28be7 0x258a403c4250271 0xe1a465caff047e) (w 0x175a467c5750ba6 0x1f3441583850aea 0x99412c85cd0b92 0x255a477c82704c2))) (q (q (w 0x36aa486c1cd0a82 0x313c1e0833102f6 0x1d342ff80fd0fc6 0xe2427d82cd0276) (w 0x369429b825f070a 0x244a2ffc1e1039a 0x4e248ac331077a 0x175c45f85ff1dd6)) (q (w 0x20943da81cd1b4a 0x1e6c0f08d248bff 0x1b1c118874d0c82 0x233c2d98385029e) (w 0x24542ff85850aea 0x2044486882910e2 0x167c3da882d104a 0x16846d285950b3a)))))) (q (q (q (q (q (w 0x17342e487cd1056 0x17fe41381cd11de 0x13d2477c29504dd 0xcfc37b491587de) (w 0xaac59e495f8daa 0x12a429383b492c7 0x16742b9857d0d92 0x11d423084568afb)) (q (w 0xdc4453446188e6 0xdc632889050762 0x1b2364cadd0761 0x2d405b805980b2) (w 0x2a7c70e49718082 0x2c402181ac92f7 0x2ce1ef806d0166 0x2fa2451c8a30a95))) (q (q (w 0x1b0600681510d82 0x265615a82bb175d 0x4d24d8c46b1e1d 0x86446049b5807e) (w 0x7ac14049c58046 0x36c06a81348503 0x1d7c1b3859908be 0x2945a549dd808e)) (q (w 0x843434a798952 0x2b0e04282951486 0x3cd2568c3391739 0x286445d4ad38826) (w 0x1a842a64a198676 0x37e06f87588d43 0x29429d8e3105d1 0xbfc26440a594f2)))) (q (q (q (w 0x88c45e4add877e 0x2bce6a183850276 0x4ec1c78edd02c9 0x2bce14a8d4315e6) (w 0x2efa57bc43f11ad 0x36a462c4b13847e 0x15942b6877c963f 0xd7c2c884fc8efb)) (q (w 0x1cc473896689fb 0xf8c77848e78526 0x2c96042813887c7 0x2cc634d86c71a59) (w 0x28c205bc1a9016d 0x3bd2599c0fd1dc6 0x2a8c3a64b638316 0x2e06152812696f3))) (q (q (w 0x2e7616c8a4504fe 0x1d344088b990e19 0x6245b84b99904a 0x61c35d4b7187ca) (w 0x3114386874d0d77 0x2c412e8244977f 0x1d5c14a874484bb 0x305e5ca882897f7)) (q (w 0x34825bccb790ead 0x1d4a4a1cc991286 0x2e4c4144c45810a 0x14ba638cd9318ab) (w 0xabc6554c9d8476 0x1f242e5880a9947 0x33460d283c29957 0x335e0bd82b30785))))) (q (q (q (q (w 0x2d02674c4410859 0x25e467e43f987f2 0x149c3744d29841e 0x7b42828b3d09ea) (w 0x3c42394d2d953e 0x3a7a699c4911a5f 0x32e43894d45873a 0x5ec0c081930eaa)) (q (w 0xd643af89b49a93 0xae41878e2886b3 0xafc5bf82b3141e 0x56462d4b7f873a) (w 0x4ec0a786f51a9f 0x20ac55e83870562 0x174c1ef85d115aa 0x3ac280880b19ee))) (q (q (w 0x35561558bae9aa3 0x174c2e88bc3157a 0x16445e1c80b07be 0x35462808cf71aa2) (w 0x35521c0c38119dd 0x14245c5855b0a82 0xf9469987c09717 0x37342cd898b10ba)) (q (w 0x38d411885971e3a 0x19f419886510ce2 0x218425d85c70d0e 0x14242808b8b0862) (w 0x66c4058cf707be 0xbb46e2882b0e6e 0xf9450f885c9717 0x262c6e68d5d86be)))) (q (q (q (w 0x10c443085970b8e 0x164441582ed1b8a 0xf7c284859b0f82 0x35726b0c80b19ee) (w 0x171c6e6898b087e 0x20ac1768dc50b2e 0x14242cd87c10b22 0x35764058cf707be)) (q (w 0x2174343833910f1 0x3574243875f1a06 0x156c14482b10dea 0x21342cd87c11ac2) (w 0x202c67b83df0a12 0x371441587370336 0x2f0c5c5487985da 0x21e62808cf710f2))) (q (q (w 0x1bd462d80750be5 0x33dc1ef85a91b5e 0x12e4343860b1016 0x21e442a8e11091e) (w 0x35fa5c5c0eb1056 0x202c1cf83a11aaa 0x4ec0a78d4e9787 0x107c5eb82e9070e)) (q (w 0x8e42ad8c5d0dea 0x2ebc4ff82ab0a1a 0x3ac415880b07be 0x33dc2808bc31992) (w 0x26c45304d4f90f2 0x26d442e89f1093a 0x304c16683031aea 0xfb424284ad070e))))))))) (q (q (q (q (q (q (q (q (w 0x21e442a8c5b1716 0x3ac415880b07be 0x1f0467b85011786 0x303421d49b19a9e) (w 0x2f5c3448c411362 0x2f0c5e082390bee 0x107c280880b19ee 0x2f0c4058bc10472)) (q (w 0x3bda21dccf70a02 0xecc32789b191a6 0xabc1588dc50676 0x21543e0843b0512) (w 0x10ee43c80eb1056 0x28dc1988ecd0e2d 0xaac2a883b3199a 0x2f0c2eb8cc90512))) (q (q (w 0x37bc6e28d5119ee 0x19442d280e303e6 0x12e433f88810d0e 0x10ec18a8991091e) (w 0x20ac43c88550a02 0x3a045c7455181d6 0x1544142806f011a 0x123c25c867d1276)) (q (w 0x38c4c88dcd03e6 0x3ac21d83150b4a 0x10ee43c88551056 0xf436189eb0441) (w 0x1c5c290860506aa 0x21473f878502ca 0xf9409d814f18b6 0x1442685011d56)))) (q (q (q (w 0x24341218a95000e 0x16942d389911b9a 0x140418a843b0272 0x90c54a45518b56) (w 0x15442d3890d03de 0x140421d85ab0b4a 0x21e6247882a8aa3 0x215418a85511322)) (q (w 0x38c41545518b36 0x215407585510b4a 0x74c5f345518b36 0x4e409d8c9a921b) (w 0x196c0f083ea93d7 0x1c2c216827501f2 0x24ec2928c990be6 0x19f467389050c16))) (q (q (w 0x317425d86f50d0e 0x202c40487870862 0x2140ad80eb0f82 0x33143b88e4e87d7) (w 0x23cc07480ed0e2e 0xcec6e68baf03c2 0x3714281850d081e 0x14041f584ed0ab6)) (q (w 0x1f0421d8139109a 0x20ac42a80eb0aa2 0x1cdc1ef83f50bee 0x202c67b8d7f1992) (w 0x9143fd872889db 0x1d640a784fb0486 0x33dc6bf8cc909da 0x13b621d880b0a02))))) (q (q (q (q (w 0x2af427d85410485 0x140e1ef8d7f0b32 0x20ac39b83eb0ab5 0x202c1ef83f50a12) (w 0x33dc276850318b6 0x4e4426880b0a02 0x2c921f5c5510876 0x3f44c544ed8876)) (q (w 0x165c6e681e11a7a 0xfac14480eb0272 0x9ca281c7c10876 0x192407e888b0136) (w 0x4e419d83b3129a 0x10ec1f5828901d6 0x140c42a87c109da 0x180433e8d028137))) (q (q (w 0x20ac07585f3091e 0x9cc4d8862a8a1b 0x20ac286897503c2 0x213404d87ef057e) (w 0xfac14480eb0272 0x1f04276815b0876 0x340a04dc50310aa 0x84343850390f2)) (q (w 0x37bc4c888551b8a 0x13b404d83150b36 0x213441d88090f0e 0xfac14480eb0272) (w 0x145f4409b8876 0x16942d380e30eda 0x29ca276c501029e 0x1436360841f00d2)))) (q (q (q (w 0x2762292c76d0966 0x1b042868a731d5a 0x53c42a84ed0a4a 0xfac280809b0eb2) (w 0x14921f5c82b0876 0x53c1f5859b0b32 0x10ec280809b0eb2 0xfae0a986888137)) (q (w 0x262c4e584ad14e5 0x6c1f68889090a 0x3a407680fd0e2e 0xc5400380051016) (w 0x214468f882a8877 0x9ac21d80eb0136 0x224a21dccf70a02 0x9dc1de44ed891e))) (q (q (w 0x21421a9c39d06a6 0x1546075809b1b0a 0x17ce612890d0a85 0x175a2a8c33f0aa1) (w 0x17de13b8bc9157e 0x4c40f58ed1035d 0xe7c1d08917175e 0x222408885f7073a)) (q (w 0x20ac2a88717007e 0x202c67b898b131e 0x4e42f9815b000e 0xfb4280809b0876) (w 0x10ee4ba83150036 0x1421e8e5b1d55 0x3ac4288551800e 0x10ec235882b01fa)))))) (q (q (q (q (q (w 0x148453a443b8136 0xf841f78a471b9a 0x7cc037803f006a 0x3bc09c81650e2e) (w 0x1544561813b01d2 0x20243c38eab087a 0x1404d88511076 0x123c0b58dc5000e)) (q (w 0x219c343860b1056 0x215470885030cfa 0x3ac21d87c10b36 0x10ec3e085a7109a) (w 0x5ae2d38eaa81df 0xfbe0a78007000a 0x1cf412281d305d1 0x3aaa21dc007000a))) (q (q (w 0xfbc539843b181a 0x14040778759029e 0x29ca077c007000a 0xfbe003814f0876) (w 0x202c67b80ef07bd 0x15460a889de81df 0x26c07785a500cd 0x1a2232dc59b1056)) (q (w 0x5441f547298d82 0x1db61d08bae87d7 0x1b0243ccb731155 0x1a24280889384d6) (w 0x8d41c549b181de 0x306452d49cb8742 0xfac2a18c530b32 0x26c4d8865b01de)))) (q (q (q (w 0xba44e549d98a02 0x26c400689d903a6 0x196c28080ef07d6 0xba40e98b2e9397) (w 0x20aa4ecc7811696 0x350c0428db101be 0x276413580ef07d6 0x196c0758295001a)) (q (w 0x140404d89cb10a2 0x9ac28080ef0e52 0x174453c882a81bf 0x26c40068235165e) (w 0x1fbc1ce8ad7070e 0x3bc1f5809b01be 0x166c03340df8a02 0x26c373882b0b4a))) (q (q (w 0x37c09c80ef07d6 0x2b0411242358a02 0x10a42378475082a 0x113c33e893b0ce2) (w 0x1e1c1f2843d1486 0x2144426883b1012 0x1a2405c80eb0136 0x384441580ef046a)) (q (w 0x8d41f58be91b9a 0x175a20ac50101de 0x19442c283af071e 0x123c19d8687111a) (w 0x1f042f988550a06 0x384420a85a50b2e 0x1404075809b109a 0xfac6058dc51056))))) (q (q (q (q (w 0x3bc11a86890a02 0x2b5c18b8386846b 0x37c09c8235073a 0x140467b80ef07d6) (w 0x1a1c521409b8136 0x212c521882681bf 0x3be343809b0b92 0x10fc37882bd0ab5)) (q (w 0x172428584bb0862 0x3bc41386870136 0x3be04d85c919f2 0x8d636e8a431095) (w 0x14242ae82b70de1 0x12ec4258431087e 0x200c1ef85d11486 0x33dc1d08827046a))) (q (q (w 0x1a1c04d85c90a02 0x1c4c2438f22846b 0x14244138a170972 0xe7c2c881cb07be) (w 0x140467b823501de 0x1a1c04d85c91006 0x72e6c7882681df 0x156a11ac09b0b92)) (q (w 0x1a1c6c743178562 0x213c34381ca882b 0x3be04d85c901de 0x2e3c0e5c5971b99) (w 0x140e518860711b2 0x2b622a8c00d0aa1 0x158c54e455d8ce2 0x4ec62d834911d6)))) (q (q (q (w 0xcb408d885d1d8e 0xe746e2838f021e 0x17242cd884f0a02 0xcb62d38e110136) (w 0x196e197837f1d55 0x7bc2d38243065a 0x33e42a88803038e 0xe7c04d85c90742)) (q (w 0x53c62d432d8a02 0xe746e28d490302 0x140404d85c90e66 0x1407188268e53) (w 0x213c2d28729065a 0xcb604d85c90b36 0xc9e2d38243064d 0xcb2426cb01104d))) (q (q (w 0x14040a983a1064e 0x316c0a78eaa864f 0x38444fc85631e62 0x26c642e809b0a02) (w 0x19c444083270b4e 0x64c1d786490c96 0xcb4198835510ba 0xe746e2838f0aa2)) (q (w 0x1ccc1cf83a119f2 0x17242cd884f0a02 0xb844d743278136 0x71c087865a865b) (w 0x15460f48355065a 0xcb42a882390b81 0xc9c0f4880306aa 0x26c2e483a119f2))))))) (q (q (q (q (q (q (w 0x7a62d38501073e 0x19c423785a51b9d 0x23ac1d785630c92 0x7a442e8ec70692) (w 0xe3c39485a71c22 0x213c280839d1b8a 0x7a604d85c90b36 0x11d442783e50395)) (q (w 0x365c078856d0efa 0xebc32486711c22 0x64c0f487bd0672 0xe3c04d85c90e66) (w 0x1664280839d1b8a 0x72c426884e8397 0x37141c7809b0b92 0x209a0e5c501073a))) (q (q (w 0xe746e2838f1bfa 0x26c2e485010e66 0xe746e2884f0676 0x17240f487bd0a02) (w 0xf9430a43278136 0xa241c086e717d2 0x19f432886710762 0x37141c788030d0e)) (q (w 0x166470881e9073a 0x26c2e48501064e 0x1ccc0cd884b17f2 0x26c2e4839d1b8a) (w 0xc9c2cb8dcd0a02 0xcb41558d7e865b 0xe8467c880319ee 0x26c2e48501073e)))) (q (q (q (w 0x53c5298c5a865b 0x373453983e50276 0x384412185970d82 0xc9c0f487bd0b32) (w 0x3714399819b0742 0x17241968501073a 0x26c2e488270136 0x196422284ba864f)) (q (w 0x193c30088d30e16 0x126424b83af0c92 0x10fc281432d8676 0xcb442785991c22) (w 0x1dfc41986f1104e 0xe746e2838f1002 0x7a43de85010e66 0x1116193809b0b92))) (q (q (w 0x892285c50b0ab5 0x142c42589d70886 0x20043bf88330862 0x19241d783330a06) (w 0x3f451888c50c02 0x37141c785991c22 0xe7c1d08cf9073a 0xc9c0f487bd0a02)) (q (w 0x89604d85c9104e 0x1c2c32c84330975 0x1924327860111a6 0xcec24c8497075e) (w 0x20cc4138225109e 0x37141c788010efe 0x7a43de8733073a 0xe8467c82a9064e))))) (q (q (q (q (w 0x14041cf809b0b92 0x12ac2424225888a 0x11162e985c68887 0xe8467c821306ce) (w 0x121c0e58713073e 0x8940378501064e 0x212a281c09b0b92 0x234c1098a430e56)) (q (w 0x213c19d83af0c9e 0xe3c4018cf70a06 0x7a43de839d1b8a 0x1bc03a86f10552) (w 0x17241d08cf9044a 0x209c280839f0136 0x71a112c09b0b92 0x140e0bc8bd10212))) (q (q (w 0x212c5c7829f0141 0x33dc2cb8d7f1b9a 0x14041ce8dc51006 0xdc708809b0b92) (w 0x123c4278367026a 0xe34708843f04f2 0x354070845b104e 0x1af45f486f115de)) (q (w 0x140c0378093011e 0x89462d814f0dce 0xe7c1d08cf91006 0x17240e5871303d2) (w 0x140419384870136 0x1ccc0cd8826806f 0x356039832c8143 0x33d44f181e11b99)))) (q (q (q (w 0x345403784311096 0xf7c2ea81790976 0x35462d814f021a 0x20043bf88330526) (w 0xdc09c87331006 0x234c413848f0036 0x1ef419d83af0c9e 0x1c4c19380a103d2)) (q (w 0x33dc04d85c90396 0x14041ce8dc5071e 0x4340d1817281ab 0x3439e4225829e) (w 0x1042196c0e712a2 0x85410c813508fe 0x1b4c25d84310162 0x1fec02d8c1907be))) (q (q (w 0x1b041748a730e7a 0x6c01b8803065a 0x193c4698827091e 0x7a43de833b075e) (w 0x33dc19384870142 0x1041ce8dc5071e 0xe8467c80d50de2 0x72c3898501073e)) (q (w 0x27aa020c09b0b92 0xe746e280a1006e 0x10404d85c90a02 0x354378822518b6) (w 0xebc00d86490c02 0x1ef41c7833b091e 0xc9c050882703d2 0xe746e281cb0e26)))))) (q (q (q (q (q (w 0xde04d85c90a02 0xf7a020c599109d 0x33dc04d85c91006 0x16c287844480b7) (w 0x121c01b884f06ce 0x33e40e58713064e 0x1724280839f0742 0x46c0bc40378136)) (q (w 0x2860a7805b8126 0x217476383490d39 0x316c09d809b0b92 0x3567088501029e) (w 0x213c06a834d1d99 0x33140f985a70b36 0x54c0a886bd03a6 0x17242808037070e))) (q (q (w 0xd5419741cb8136 0xf7a0f4c10f03de 0x22fc5e48e9d06b2 0x43c0f48cf91d6a) (w 0x54435e83851006 0x213a0f4c38702a6 0xe1c2cd85a701aa 0x172401b81cb03d2)) (q (w 0x72e67b85010136 0x5aa0f4c59b109d 0x5ae280800505c2 0x213c0b585a701a9) (w 0x166c0e5809b0b92 0x312c341823481ab 0x9944258bc10272 0xdc40185011992)))) (q (q (q (w 0x14dc04d85c9109e 0x15842d68aae83df 0x39c46843278136 0x13dc11082bd035e) (w 0x339401e83270b62 0xcac6e681ef19f2 0xea444086c30b4a 0x38440b5838305c2)) (q (w 0xcc42cd8bc9109e 0xb6404d85c901aa 0x6be01b85010396 0x213c0d7867f0469) (w 0x384404d85c90b36 0x1bc401c80b0835f 0xa2404f806f0862 0x19fc1d98165097a))) (q (q (w 0x4e201cc64b0c0a 0xd4080809f83e6 0x944104806f038a 0x182c1d983af02ca) (w 0xf8407a803f0ca2 0x11bc51083df0d0e 0x16e42b18589046a 0xe444086730b6a)) (q (w 0x33dc4278bc904ce 0x200c400877f1066 0x1401b809b0b92 0x209c0d7859b021e) (w 0x35416c809b0b92 0x38440e5816b0276 0x7a201cc15b0a02 0x172401c8827091e))))) (q (q (q (q (w 0x316c2d38e110136 0x14040e5816b029e 0x54c2d38b7a8073 0x72c17080390d7a) (w 0xdc04d85c90a02 0x2f4c6528c5a8073 0x37bc6e2803902f6 0x26c2e488030a02)) (q (w 0x1e245494039806e 0x15142f940d5853e 0x1042087c5010072 0x12e400d848707da) (w 0x4e479d868701de 0x20cc144854f0562 0x26c2e488010efe 0x31d4708416b8076))) (q (q (w 0x121c208848509ee 0x1804361867d0972 0x37340b281390c0a 0x1bc046802f0056) (w 0x31740b580b309de 0xec087884b0dba 0xea401c87bd006e 0x5440a986bd0276)) (q (w 0x53c62d87330302 0x200c67b83df0a02 0x26c2e48827095a 0x60409d8d5b0ba2) (w 0x14040a78c5b0e66 0x43e04d85c9104e 0x1c4c00d83ed12dd 0x200c07480ed01fa)))) (q (q (q (w 0x171409a416b8f7a 0x121463f803f0bee 0x16ca0d7c4870bae 0x212c284884f0676) (w 0x9c20884f7087a 0x3a742c287bd035e 0x10c401b810f0bae 0x121c302888115b6)) (q (w 0x58c300867d0972 0x200c1ef84ad02d6 0xe40a881530d7a 0x1ccc0c0813b19ee) (w 0x209c280814f18b6 0x3842087c09b0b92 0x182c08783ed01de 0xf7c256816b02c6))) (q (q (w 0x316c39986bd0302 0x4ec0a8814f02a6 0x1724401850119ee 0x2ca077c0390136) (w 0x26d404682b11c8e 0x304c21d8cc912a2 0x142cc8389070e 0x1bc423b83df000e)) (q (w 0x10c421e843f1096 0xdc1d480390a02 0x1724413880319ee 0x2fa40038eab0136) (w 0x13ea059c00501de 0x2b9a087c3ef181a 0x22ec42e8dcb04da 0x11dc42789b50676)))))))) (q (q (q (q (q (w 0x304c16689510b32 0x33dc1ef87bd070e 0x43c62d8be91006 0x3bc00280071d56) (w 0x194428080370072 0x2cc25d86870c82 0x172439988270336 0x3aac5f484810136)) (q (w 0x2ce003800501de 0xe1c2f98b4b0bad 0xe1c5f586bc821f 0x2cc36081af8dce) (w 0x172401b803901de 0xe1a0e2c5010136 0x72e280803701de 0x89425c849d10b9))) (q (q (w 0x18fc3788c5b11a6 0x18ec45d8293010a 0x1ccc413819b1432 0x7841c48223059a) (w 0x143452d85a31b9a 0x4e40e281cb0d7a 0xdc07780b3035e 0x172401c87bd0a02)) (q (w 0x143452d80410136 0x2cc0d781c50d7a 0xdc04d85c90a02 0x1212020c0ef0072) (w 0x386419889b10802 0x3b54157855b1882 0xdc2f985451266 0x2b6c21880410fd6)))) (q (q (q (w 0x121c30286731102 0x58c300867d0972 0x200c1ef84ad02d6 0xe40a881530d7a) (w 0x316c0c1813b19ee 0x209c3998501029e 0x364a059c09b0b92 0x2cc1a982af055a)) (q (w 0x1043f58037198a 0xf7c256816b15b6 0x5440a986bd1006 0x316c0c18cf70072) (w 0x1ccc4138501029e 0x2ce09d809b0b92 0x389c62782bf1915 0x2b6c0598b4b05fe))) (q (q (w 0x316c35e816b0306 0x5440a78153095a 0x1fac01c85010276 0x200c67b83df0082) (w 0x26c2e48733104e 0x17b445340ef83a6 0x4e42d18dcd087e 0x5ec6ba86f10a4a)) (q (w 0xefc0878289057e 0x25e411182db189e 0xdc0778ad7070e 0x1043f580390f7a) (w 0x26c2e488270a02 0x3420f8bd681df 0x3bc01c838705d2 0x2b6a087c501006e))))) (q (q (q (q (w 0x2cc0b58e131c1a 0x12b41c18c5b0d7a 0x4ec0a8814f02a6 0x27fc264817b021e) (w 0x1fac1ef882701de 0x140467b80390082 0xdc04d85c91006 0xe60c08f02806f)) (q (w 0x1bda020c4db1d69 0x221c3e5409b80ea 0x2ce2d582cf091e 0x3952077c3a31c7d) (w 0x168401b410f8a82 0x6be2ca803682d7 0x37b20e2c44f1af1 0x1c8a0e5cbe319be))) (q (q (w 0x24740e541e99d1e 0x38ac0ca8e530397 0x5ec0c18e230332 0x6fa0f7ce2f03d2) (w 0x5d4030802b1392 0x53c1c689e502e6 0x8260bd839d1b3e 0x367c6a08b7f0781)) (q (w 0xe1c0a9814f1c6e 0x7bc104891b02f6 0x8d609586ba8413 0x2e22136c18715a1) (w 0x62c47343278b36 0xcb626c85148657 0x32f21a9c18d02b1 0x134422a41d983b2)))) (q (q (w 0xd660e9877086ab 0x27721f7c2610935 0x75c27e441f83a2 0x11160a58f148877) (w 0x35222ac00d1195 0xe8427f40d58882 0x12060c78ac288ff 0x38a24dc23b0505)) (q (w 0xf6c20f40e38b56 0x4162248104883f 0x352222c0910889 0x74c23f40d58316) (w 0x13661af851a88ff 0x6a277c19915ed 0xd6c00444fd8b3e 0x4ff86c2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,5387097863744825712655),(13,14362787926),(16,71946493676246668789299004826024402958),(17,132506923434160),(27,1982698),(28,19646778751852729937928214),(32,130304208887976),(39,747805852612901954708832616486),(44,11543896205),(45,824254949747802247),(51,9150666050926625734753),(53,4787228079226556281432398797865098),(56,963870386419859479),(76,7932924206644854997131),(77,1116971880478400527),(78,14508844018487257410486286),(79,100616522227758),(80,842273747377578119),(82,329432381166812711721739652234337059610671),(86,475422173651504823404653019272),(87,7674566190327676354696),(89,1053959973032108121),(91,62871263855890825760309384),(93,708186330525489717430808944659),(96,132505111339181),(97,129754922918058),(98,8376917447770183825685918350065698),(99,282270278373146871828672757766),(102,1085496717980688559),(103,7969822201140747640968),(106,4169450585154323169297),(111,237502095695904),(113,1035928528602734689),(117,16241279009),(119,1094506666551419061),(121,4766930814040091064588401508540555),(128,122406174417886809864421391),(130,72845750530553640075468945),(133,105562780737569),(135,1067481767030923376),(137,8670811988390866796691),(145,7896075758342134489233),(147,1026919683100868776),(148,7896026205551691227270),(156,1425454),(170,13087752350),(171,25942769221037435847080815516898551768567796441114),(172,436866758121570321),(181,1917111),(183,106114483224721),(190,1089954680358051871),(206,58035339139943329654644769),(215,2040042),(217,80273610948643),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,15237960912789815353375),(227,873791246241448070),(228,1117024663345430617),(229,8633913983998362853521),(236,8412526041763293757582),(238,39881586422916709446523217757747216438),(241,2089335797133173826439968242941962),(242,86867928686625),(243,10847144907794660253702),(244,15704997916),(247,15704997921),(252,1035927981531660455),(253,1080966727188471920),(254,1035927981128999046),(255,1035927981531652230),(259,100067303481398),(260,15704932385),(265,128104850071694),(274,968376734893416593),(275,2170465435547780508135207559380998),(276,15839207605),(277,1085469777194246313),(278,13872496542212319518776),(279,10994736881380184383498),(282,105555331112985),(288,837765199746654346),(289,8929278091647650201771),(290,1053937981860438154),(291,1053944578930204810),(292,1053944579064422538),(297,1116992773347090489),(302,4746598883509989897574609851596936),(305,6288141257870824840332470433357874),(307,15905955978),(308,136351925076083),(310,2398324453952106733582),(315,1117025764334076089),(320,6494042137350382928007),(332,792352656692724705340707766304),(353,8855301948225745174700),(355,1080969475564880016),(356,1072112596985051201050039861270),(359,14362820694),(362,11437499272096421175318),(363,11289920815357093109778),(371,837769598330101906),(372,1089971177462849682),(373,9150548929847785488473),(374,16712081601),(380,648596970684858415),(382,133053793386560),(391,134702725243050),(395,1085495067505189009),(402,124806650757288),(403,1121499673859096746),(404,9150449853946866901047),(405,2398328957002448101393),(406,9150670557827942711496),(421,1117025762857664601),(423,126456320385126),(424,105563720261665),(425,53328394534929),(426,277330306866150144393750085666),(427,869297544769175725),(428,1085470326950109358),(440,1072087206259336866963938205728),(448,7158187983745028841627),(457,136905037275306),(474,106115422896298),(477,7121285486748886106257),(492,2434166482744992868098160277864488),(494,122114716163302961300955206),(497,4103500470843171170172291728889250162424479778),(500,1085497268072161425),(501,1089973924563828850),(503,9187320823554715820205),(504,117661167575174),(505,126458200121478),(508,297137347494756763937762803746),(511,7416487435122425118868),(515,1117024664621293736),(517,1117024664621359272),(522,1945621565987807264),(525,1486246156249423882),(527,9187568535829147361433),(530,1058448728716075162),(538,15053052125886106181698),(540,436896997509955606),(541,1121523863584678041),(545,972895730636734614),(546,8412557569709665673355),(552,155185875094005305429377068496044394020887),(553,129207783759947),(554,73148682898672905106964619),(555,1522279351851835410),(559,133055269986450),(560,103375628089502813068115986),(562,1089987120515678387),(563,873792346357121158),(575,9150675034486515089581),(576,279804675602951931468911493151),(582,15054083459546891345990),(589,1058448728581857422),(591,240186966941167111731060932625),(594,10551785325185745502233),(596,134156257861819),(607,299615645461932312132019552281),(609,837768498281513075),(610,194621209395299),(612,8412584595705812050080),(613,1859799),(614,16242262243),(615,125903880405126),(617,1639370194860736556),(618,7084207325725359611937),(620,616566985757340257063290675353),(630,113643491678320666228826199),(631,176478126055441),(633,109413622153383),(637,103366643761311),(638,16308944982),(639,8412584594056007590023),(648,1117024664621465768),(649,1080992019110232232),(651,1117024664621220008),(668,269902968788123804504984715298),(670,1085496717980688557),(673,131957302050988),(682,1116998268757483551),(686,15237537589268316872726),(691,93696068076206599713513494),(692,13208386727914704101446),(702,133605898068155),(709,35365286459710967164330002),(713,136355885498548),(743,224308023345210),(748,14351864145614343323654),(749,4464580488031405129753),(750,129207784300683),(751,14315123789751604543522),(752,2312442300355490579888528234397714),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(756,1508763056686546982),(757,34155991687204313848086545),(759,3547451),(760,750248187656341085507639566350),(762,968361891486376071),(763,614091408205471385089817624712),(764,56523997470041351514079371),(765,3547417),(766,3416349),(767,15704891488),(768,3383583),(772,3514655),(773,3547423),(774,14647165183078376472610),(775,217710953578554),(776,107295856132375647535620130),(777,963869287847886934),(779,788217906391629963),(780,3186987),(781,39880044870635198900265773264640671774),(783,3252579),(785,10551974489564368805902),(786,1360122824748253201),(788,3481903),(790,34155991687194967395319822),(791,3186995),(792,14315123807345938333762),(793,215418191336774992334095114254),(794,869282149592932502),(795,1589801458478759958),(796,11806461178467179749408),(797,299601136580997818180438376462),(798,1116992767508553756),(800,3547447),(801,10551929453568162258961),(802,13872496542762075086873),(803,711649014735487006),(808,3547457),(809,96718529974000387191210001),(810,869297544836251801),(811,36574286156395326617550880),(812,15052993570294320398402),(815,3318091),(817,1860048775021150278),(819,2951812335760220307470),(820,3514703),(822,3318099),(824,3383639),(825,3449175),(827,3514711),(829,1035908187906162790),(834,87421510336545),(836,1089951383434608754),(837,1080944184179867760),(838,80273610948636),(841,467997858884264306003884032134),(842,2941263),(843,31435871654542306642878486),(847,7626953570371634206016490371997718),(848,911198831244116011604052148272),(849,1058448728514674830),(851,1116972981198831736),(854,117570471175457090184601610),(855,4169401058205423108110),(858,3383667),(859,61056435924611024069853206),(860,222109201236019),(862,1053922586415644778),(865,3449191),(868,19647258394216945615585294),(869,2040035),(870,1859767),(871,91282791770018201899229222),(872,436897544447148049),(873,115462278439051),(875,83572548182049),(877,122408203798455938494070850),(878,134156593365165),(883,8929066404873044705419),(884,1053969871657287846),(886,131953878524016),(894,684627416971264024),(895,4908818546559033628816563004235798),(901,8296213649545309759541139105619982),(910,11806208973589243494429),(911,8670987639222433071242),(926,8633918497494601515146),(927,1121528809910419486),(942,134156190752941),(943,1121521666105032857),(945,450658537199416747288189943862),(947,837749804301860922),(949,864771402066083904),(950,8929075414821414174834),(951,1445717610041311280),(953,237501021814816),(955,7121253952754528550958),(956,34156139261156903793066016),(958,4464630027627306311705),(960,1089975025887764626),(962,2730433392477196206094),(964,1292595222710714416),(966,10588822942266880737311),(968,12618009843415447429145),(972,8486322025257252274310),(974,1950157048700657686),(975,34156139337730741036646417),(976,1117025214511390934),(977,1860035030454779974),(978,8855279415932480438384),(980,9150427321111833264248),(985,1094474770848210998),(997,1117010367815032890),(1000,837768498281513018),(1021,1053937981860438159),(1027,1058448728715903022),(1033,819717810183266358),(1034,74962330121231250302116012),(1048,1035926881885814886),(1067,34155991790799201516257294),(1068,1589827299216908370),(1069,1504264404458881094),(1071,4169401045560368422944),(1072,125358889902274),(1073,129207985717422),(1074,11142342353119804121105),(1075,3383655),(1076,2629919),(1077,19647258430245742634549270),(1078,132504104575136),(1079,31435871654537908059422734),(1080,1117019159009239136),(1081,1117019161626460249),(1082,19647258394225192691089440),(1083,12987624852550708895776),(1084,279794095989347741577211330592),(1085,2941215),(1086,19647110820264355939172366),(1087,7121280982050149761170),(1088,3449209),(1089,299615645461891771489036132384),(1090,102266796138550),(1092,1026940026482081945),(1093,3383599),(1094,4464634536726706454560),(1095,1540287703315832854),(1096,36574286124865180886564896),(1097,128655411011631),(1098,2892063),(1099,26296202859673312393682970),(1100,3088695),(1101,170980568399904),(1102,36573843430029008950460454),(1103,8855148803293056737310),(1104,3481959),(1105,4169450593403546238990),(1106,4464634536726706651192),(1107,11142297321521979711530),(1108,71635164107590728847581198),(1109,11806425149669892284448),(1110,1292558934397468686),(1111,1080969471201878075),(1112,15839617219),(1113,12987016787981636935697),(1114,1585333595797717017),(1115,8965991420966902775942),(1116,968374535870169230),(1117,11437526296992653131814),(1118,14508844018487257410519054),(1119,16375980203),(1120,132506923630800),(1121,132506923581642),(1122,19647258394216945615552526),(1123,2941271),(1124,968361891486441614),(1126,963850593868234838),(1127,134706483388570),(1129,3514721),(1130,2892097),(1131,176478126473248),(1132,3481935),(1133,52778772979737),(1134,2744623),(1135,3449143),(1136,157786428801056),(1137,3579028674007930372125),(1138,80273610948704),(1140,3383607),(1141,36574286084320138514333728),(1142,11843201539279130247199),(1143,11142342363015744405542),(1144,2810167),(1145,16926990828142991851642902),(1146,2810143),(1147,26599578080260235488083990),(1148,3088727),(1149,2547999),(1150,151046518514938761147261861910),(1151,1292563332980850710),(1152,819735405792378934),(1153,9150639020532969963609),(1154,3547439),(1155,1121502422638133417),(1156,2810191),(1157,106114617548960),(1158,1089973926376087722),(1159,1117010367546597430),(1160,3579064714900986707990),(1161,1116998272918749241),(1162,8560329705973458714759),(1163,12684796050),(1164,869297544769192109),(1165,1876156),(1166,87971601784979),(1167,842261101920067731),(1168,106115422896282),(1169,1771099123350495289366),(1170,8412584595156056244392),(1171,3579064702805016444960),(1172,102815008735374),(1173,6899852479376994861102),(1174,1058448728581857446),(1175,842269348257251467),(1176,1062978718233223343),(1178,19647258394225192422604814),(1179,73145915760945114779795570),(1180,9150301218122102784120),(1181,3383631),(1182,2892111),(1183,1121502421899804825),(1184,26599578080260235488075790),(1185,2730433400723600564246),(1186,102266796073014),(1187,581900129672843494267743715462),(1188,1089973372055986237),(1189,13208413754460270542886),(1190,19647110820264355939139598),(1191,12080865429),(1192,1466517),(1193,842269899086766219),(1194,14508844000472858901004302),(1195,9150670557827942449320),(1196,1058442681200550027),(1197,1035930179480633371),(1198,869290946692645017),(1199,9150269686871960772624),(1200,3481969),(1201,1085494515534741673),(1202,1116994424628682904),(1203,11806208971939372072977),(1204,1062977067220336736),(1205,7084382987553988771984),(1206,1035929631336022183),(1208,62870636648586718225834129),(1209,103366642786347),(1210,7651246166),(1211,12987624852548561412128),(1212,102816753819802),(1213,8892393620048891617469),(1214,16624574905800796888285198),(1215,2028404384168011861222355525255174),(1216,13872496542762679066649),(1217,102816283836477),(1218,477901379235346249213180788872),(1219,8053899350),(1220,16710942806),(1221,16711041110),(1222,136355750281302),(1223,8053997654),(1224,7651115062),(1225,19647258394225192691040270),(1226,8929309605300572397682),(1227,1116976274834137143),(1228,1085496716772778129),(1229,111613048217778),(1230,87421509361679),(1231,13208332681418425950255),(1232,16242229475),(1233,118211057238167),(1234,129207784136843),(1235,129207784259693),(1236,129207783759915),(1237,9150310227517561577527),(1238,132506990280848),(1241,19647110820272602343530518),(1242,65289410679054060817121415),(1243,132506923581610),(1244,7084261359569871495198),(1245,16710811702),(1246,1116999922856960055),(1247,6862972516324592582815),(1248,123616539322239865447612450),(1249,596758433233301074223644999712),(1250,132506923434153),(1251,118211057508499),(1252,128653599170707),(1254,279794095952431733781381193750),(1255,19647258430258388293386262),(1256,87971601694743),(1257,103915594293390),(1258,96218677321870),(1259,123616834470152191827386402),(1261,15839232117),(1264,788222854663643278),(1265,1085497268072218825),(1266,1597594),(1267,299615645461932316530066063377),(1268,1693488158186602552),(1270,684599925757370391),(1271,74962330125735402235445422),(1273,133605092835482),(1274,87421241942158),(1275,8855301946026721869968),(1276,13872496542762007986201),(1277,10551929453569168900127),(1278,1058442130840871051),(1279,8929070911221921120426),(1280,106115020226720),(1281,5030631851262078839599242801250448),(1282,14206428078128464511811598),(1283,74960522106096258303393944),(1284,720663361889640587),(1285,1094477526070542490),(1286,869297544030929050),(1287,1053939631262097546),(1288,34154552733070276633559054),(1289,12987016787981636993041),(1290,1657386792527863856),(1291,1585320400987095065),(1292,36572404367797585294180384),(1293,19647110851799450076315670),(1294,6715398548333900587023),(1295,29319661219450040407744537),(1296,26599578134303431016529942),(1297,157786428866592),(1298,1657421977235554384),(1299,16926990841650492131688462),(1300,103366643826847),(1301,8670992143371883397274),(1302,8670992147220174094495),(1303,1950084479993561102),(1304,10551929453568162258958),(1305,508960090112999438),(1306,29319698144468883111936022),(1308,1292586425275514912),(1309,29319698112917294823981070),(1310,132506923630673),(1311,10551803340134145040406),(1312,968361341327909006),(1313,193521630584864),(1314,1085468127255675049),(1315,3579064711052293357600),(1316,1396214294534086678),(1317,1292563883072307222),(1318,16926990841650492131721238),(1319,29319698112917294823981078),(1320,1657386792527921249),(1321,26599578080272879938953242),(1322,8966176068551893532811),(1323,1585333595798052896),(1324,599221316474133020535635976306),(1325,1089988771125354635),(1326,102265185525790),(1327,869297543158374545),(1328,29319698004843549425926166),(1329,1950076232918024206),(1330,36574175493948582075834438),(1331,4169450606599229603920),(1332,1085481872358973600),(1333,4169450606599229489222),(1334,15704998003),(1335,1540287703315832914),(1336,10551929453568162258970),(1337,8929066404872709161106),(1338,13208413754460270772294),(1339,3579064714901120614422),(1341,1085496718115152066),(1342,1589806406348177440),(1343,184174707867680),(1344,436893149286367246),(1345,111606940033041),(1346,11437373169657520209951),(1347,851282596369686674),(1348,36573843362462369485094944),(1349,98417029406867),(1350,12322934004627232448586),(1351,851278747542053002),(1352,87971601760395),(1353,1288047087694594065),(1355,96718234826095207838384153),(1356,4169297444625050714129),(1357,13577312603837364265008),(1358,26599578134303431016529945),(1359,1085497268072095913),(1360,1094477525197996179),(1361,4169450606599229603872),(1362,7158129430352400441490),(1363,1020120928945452853645846184016),(1364,72542670448848202592682128),(1365,1085473625619144864),(1366,14362001441),(1368,3579064702805016444957),(1369,111229846392185101606518864),(1370,1085473625417654417),(1371,11806353092076122865689),(1372,12323911287394498347078),(1373,132506990485703),(1374,132506990485680),(1376,1012735900393173226457181380626),(1378,111612981059762),(1379,176478126538784),(1380,3579064702805016510496),(1381,12987052816778589241376),(1382,14352192925980401221638),(1383,102815075917974),(1385,1058448728514207819),(1386,16645005491),(1387,106115422830746),(1389,3579028655864109285398),(1390,8412584595705744941216),(1391,4169432588351288246304),(1392,5718823967707441127438),(1393,34155991763778151360233489),(1394,824246703410593939),(1395,16926990841650492131713038),(1396,133606502006965),(1397,1103488024195801248),(1398,1062955627549466784),(1400,34156139337718097458356256),(1401,463043376060961994285355622414),(1402,235852828254240),(1404,5030631862445675805811126671048840),(1405,1094503917571096746),(1406,869290946491195534),(1407,1058448728715944075),(1408,544988885588344857),(1409,1445681871819456526),(1410,188030850195478),(1411,74960116241692341310070841),(1412,122105197422654854925770786),(1413,115462278439071),(1414,851283146058317978),(1415,102816485294234),(1416,819754099772031030),(1417,1058449279075737739),(1418,1040428282691068039),(1419,1085463728873529489),(1420,1058449279075868826),(1421,87421443268750),(1422,1085463728604979342),(1423,596758130263976412567315087392),(1424,614092012926716688527108096178),(1425,1094478076094881962),(1426,11677196303),(1427,3579064711052293046286),(1428,869291496448450713),(1429,106114214731921),(1430,106115020095641),(1431,1099010266178748588),(1432,130568453148416927244681254),(1433,26297162157928485549760526),(1434,36574175471422335722389542),(1435,7489887018278237454353),(1436,127243907148985244444270679),(1437,869295894964723857),(1438,1040428282691272873),(1439,103366643761299),(1440,297137347494716231541116469282),(1441,869296444452053046),(1442,1616854395612930118),(1443,86871083065377),(1444,1067455927970775194),(1445,1103514961828012178),(1446,1657454962584191024),(1447,7158183480144327598234),(1448,1117025214175502509),(1449,1950085030084952078),(1450,1855545175863590960),(1451,118208171499662),(1452,873796744135131270),(1453,118208238706835),(1454,136905438937190),(1455,6789163015433742393479),(1456,7158124910807975280774),(1457,4169256927621567135761),(1458,11806208973588706598929),(1459,73147133372170714242826386),(1460,968376734960574611),(1461,8855274904080005603375),(1462,11031603344631304355874),(1463,1121502422705283232),(1464,31133418919791600020480025),(1466,34154552751084675411476494),(1467,1089988771125084306),(1468,72541378834450982967181342),(1470,963870386017198219),(1472,72846193157825370428661928),(1473,1035927976296177703),(1474,8892357570357997478059),(1475,87421510402063),(1478,86871082655759),(1479,1504258906229702670),(1480,1657386792259026961),(1481,79172421288017),(1482,8855401009271242760281),(1483,133056343523430),(1484,569517101432480036332486524942),(1485,12617969311018801094687),(1486,596756014607177867081553363110),(1487,26296202859679909463449614),(1488,1504264404458881038),(1489,1945617167941189646),(1490,100954161410866409458188302),(1491,34155991790804699544371238),(1492,864777994169081871),(1493,131953879081072),(1494,8929021365024385925136),(1495,1089970077414260850),(1496,8412584591307564245127),(1497,564559297937638673671957897362),(1498,74960522106096258035064984),(1499,102816283967647),(1500,788217906391597191),(1501,788217906391621767),(1502,8412526042313250930856),(1503,105563720712225),(1504,7158183480145401471146),(1506,1035914781552861214),(1507,810742502202261534),(1508,1117025764334076084),(1509,864790096045736000),(1510,58035339234529919429312576),(1511,7084337941660231131200),(1513,873801694353555615),(1514,7084391984856363483200),(1515,111063292403859),(1516,1035945574924869696),(1517,133603548258368),(1518,102816753819818),(1519,101716571013289),(1520,1117025764266959021),(1521,87421443252359),(1522,869295894494912657),(1524,128656954572938),(1525,1053940729431351434),(1526,52594139911488624389079174),(1527,579414578187675272742492520582),(1528,129207784399021),(1529,129207784300717),(1530,842269349196808334),(1531,716157561896435770),(1532,1585329197751664672),(1533,8855301933373747224606),(1534,36574175471427282584936465),(1535,176476985573390),(1536,132506923630768),(1537,788217355763310608),(1538,132504171815088),(1539,788217356300238983),(1540,968370137823658119),(1543,9187505475537685807239),(1544,968370137823649937),(1545,73146948904731627220058258),(1546,480374841093338395980164317318),(1547,1080981568514555993),(1549,136905507045564),(1550,31133418919791602235080726),(1551,53199082463660704275710088),(1552,819734300642893839),(1553,55617229250799540561395848),(1555,869297544769216672),(1556,73753330280427306270163115),(1557,8855306452925152616608),(1558,74961887183172657987985472),(1559,55617118610871343442477204),(1560,1058470170803527855),(1561,3579060207452397182998),(1562,1121502421430042673),(1563,131957100322997),(1564,1099011914909237403),(1565,36574175493945280184918033),(1566,792729753027223687),(1567,788223404620783751),(1569,102264246001680),(1570,1035914782559297551),(1571,1053944579802652841),(1572,13577348635934797389872),(1574,8892141388778314014750),(1575,106115422945456),(1576,64684246680382504472526987),(1577,136905036882101),(1578,131951059796049),(1579,8855504605810728960144),(1580,134156593750204),(1582,1085492868549197969),(1583,31133049948863736691679246),(1584,91280983642259673844105254),(1585,15975173134247602159645),(1586,9150404799260976144438),(1587,74959009283906837427200087),(1588,117657945710681),(1589,136349643120727),(1590,12322888965331752443921),(1591,5829855740962542395422),(1592,16107307089),(1593,7969714099905612628104),(1594,13208337187767973240879),(1595,36573843430029010091311142),(1596,873790147602374790),(1597,136353804386393),(1598,837753097937174561),(1600,1089954680358510679),(1601,57128054056024804384047118),(1602,96768768655499),(1603,1116998272919207993),(1604,127004197142558),(1606,842269899086880907),(1607,58639839069350577686372486),(1608,1103511113872875695),(1609,1080963972637270070),(1610,129758144315435),(1611,7121262966551994310710),(1612,1288055334098952214),(1614,1062978719843836079),(1615,58034896418080613427060769),(1616,129205167022126),(1617,132506520658095),(1619,7084387477404552478753),(1620,96768768458791),(1621,16241942714),(1622,8892195431967533416464),(1623,864744459064320025),(1624,1504313883556061198),(1625,12322934004627232448526),(1626,86869002559518),(1627,7121294487350735519774),(1628,824246703410593945),(1629,8892389113697733558444),(1631,1116991675178483832),(1632,129758144512155),(1633,103366643605651),(1634,8633923006042299809964),(1635,34155733468816078933450784),(1636,1117025764669620397),(1637,103366643826731),(1638,8412557571359201657000),(1639,1026919682631073959),(1640,869295894964723865),(1641,13872496542763753201720),(1642,8670843516337842946223),(1643,869295894763282465),(1644,7896044216647773003834),(1645,129206710657163),(1646,8670811983992216232071),(1647,87971601719435),(1648,1094478076094898346),(1649,299615645461932316529462083601),(1650,74962330121231250302075052),(1651,436889848939544593),(1652,1504264402646474766),(1653,842260551761551505),(1654,8855148803289835233310),(1655,7158178970498392998043),(1656,1612345298024849446),(1657,102816485359770),(1660,1053941280395296874),(1661,846779546028318867),(1662,1026919682631098536),(1663,792729753094529159),(1664,1053944579467083944),(1666,133053390700598),(1667,31131869222130632009891854),(1668,98967590600800),(1669,5387097863744826122273),(1670,6641602578040524382241),(1671,96768164479022),(1672,810742502202146832),(1673,106115221594272),(1674,1585329197751205905),(1675,255032272593907155633241767953),(1676,2951812344557387202574),(1677,9150620988537844391975),(1678,1094476967924981783),(1679,4169401035662884593686),(1680,1504242962169978911),(1681,12322888959833321889823),(1682,11437373169657520111647),(1683,7158129427602614665262),(1684,68915671633577930871070874),(1685,13208395741161340067878),(1686,72846303919362302492926121),(1687,12617969311017995788313),(1688,86867861430287),(1689,12618009843414642122777),(1690,11806425149670160719904),(1691,11437247068317056942099),(1692,26296202859679909463449626),(1693,7932973744041330139274),(1694,1771099121151472033814),(1695,1080969473349263407),(1696,869298093920878737),(1697,463043377573595008880301309966),(1698,111613383762090),(1699,10551749296938616569873),(1701,1085496718114963632),(1702,11806461196059701379097),(1705,123617129618052973334986786),(1707,62871559003796005113151628),(1708,788217906391629969),(1711,73753441172555982942978195),(1715,1292624905967648790),(1717,6309002671831451426838),(1720,13208332681419566800943),(1723,1085496718316142761),(1725,1058448728514478119),(1728,4169401045560301322269),(1729,176479200354336),(1730,36574175471427282584993817),(1731,8597218666330316988586),(1732,2398342468351690014751),(1733,6973707025061889966239),(1734,133055269781590),(1735,1585333595798167584),(1736,16175112241),(1738,106394622792065170033344529),(1739,26296534923593984359268377),(1740,842269349196734606),(1741,819741997224288271),(1742,3691789782859409328379071029248014),(1743,12886196257),(1744,10551929449170115747865),(1745,75263602025642968384438417),(1747,8892357563211104788625),(1748,9039449585004812107808),(1749,16926990787607296603275286),(1752,1089950282311655439),(1753,2398346971401226027025),(1754,299610809205107402471458996241),(1755,9150404794861318774800),(1756,792356585258722879859044245536),(1757,15906463915),(1758,13577312604388260847663),(1759,132506923376816),(1760,129758144053387),(1763,11806425149670160793647),(1764,1080969470195408960),(1765,96723215973969593341706272),(1768,4169450602748791087136),(1769,508966138500882464),(1770,788217356233130129),(1771,508963939007463456),(1772,4169401045560099987488),(1773,11806208971939774726173),(1775,73148682903179255057121453),(1776,36573585103541737923993632),(1777,13023865240132715405329),(1778,1090001417723068528),(1779,8486322008206566809616),(1780,15369371760),(1781,1103507265045233832),(1782,1053944577185104006),(1783,1581239),(1784,40212879281571180919325734689263722610),(1785,79171347292193),(1786,73450656103665879947215002),(1787,767579650770084912868771586086),(1788,113643491624268673533354039),(1789,98967590600732),(1791,1080962878159519856),(1792,129205704016046),(1793,93698687838172068329078806),(1794,1085463728806281351),(1795,105565599457344),(1796,1026919682966642856),(1797,837722860897443871),(1799,133053390389264),(1801,133057081778349),(1802,10551803340134145040398),(1803,58337533795946528882434106),(1805,108203325476538537428312111),(1806,124807523311784),(1807,128655814009000),(1808,136355146842232),(1809,128655343992862),(1810,10551785333982039891993),(1811,1099010266178789557),(1813,128655343878160),(1814,128655344189494),(1815,15704997984),(1816,1080963428250927248),(1817,837756396002205711),(1819,10604380193),(1820,237499880914958),(1821,1058457524204880006),(1822,824246703410520199),(1824,869297544030847121),(1825,132504104665261),(1827,7084337941660768075926),(1828,83569393541151),(1829,86871619936289),(1830,1085496718316282025),(1832,1080950778497736734),(1833,128655343943704),(1834,131957100331120),(1835,128658297012326),(1836,133057014612080),(1838,1080990361923018823),(1839,31133418919791602235424800),(1840,133053390503966),(1841,9150422813660022513722),(1842,299615645461932316529529192465),(1843,128655746875456),(1844,869298093786652817),(1845,1089988770118361227),(1846,16926990841658738536079385),(1847,106114483216529),(1848,8486367031562886520896),(1849,132506923581595),(1850,133053390454808),(1851,1080947480969617441),(1852,869292046472192081),(1853,1090003058870198353),(1854,102264782872600),(1856,1089950282312065105),(1857,111225640025575111036100625),(1858,34155733468806181718056982),(1859,8855473083357954695207),(1860,1058470170803527819),(1861,11142545068429752524842),(1862,132503769030773),(1864,1117025764267008173),(1865,1089973376486047912),(1866,1049400842832846880),(1867,12359863518272464486432),(1868,72542633375177580191539238),(1869,1116971880478531599),(1871,111613048217770),(1872,968380033428299918),(1873,1504255606821888014),(1875,31131906138136776894832665),(1876,7158160953350030549130),(1879,131948912058401),(1880,5608467799828595482657),(1881,12483190880),(1883,13423362229),(1884,1914086472320417806),(1885,1085494517749383337),(1887,9150454359204419666040),(1888,8929093430319905046642),(1889,16241868896),(1890,12322934004626560786446),(1892,8670811988390934077609),(1893,7158178974346951868550),(1894,6789226075724599992455),(1895,8855473062466562695215),(1897,15237722252793272983594),(1899,58639839069354975732777094),(1901,1121528814205796521),(1904,96768432914478),(1906,1540287703248683030),(1907,8560262142083443318919),(1908,4665484102188652763256395961466894),(1909,8486322025807343861928),(1910,75264044855604722401665196),(1911,1288047087694561297),(1913,716156463458951214),(1916,226505905537056),(1917,1089957978893049871),(1918,1292595221972467726),(1919,106394400998800067811541024),(1920,14508844018487257410486289),(1922,8928940288138948984946),(1923,8929043853335708835897),(1924,73147133363158017295720562),(1925,8929093428119875035250),(1926,73147133322625620112515186),(1928,1058448728514699406),(1929,133056410042422),(1931,133603548512320),(1932,7932964730244871307328),(1933,1085462078800461854),(1934,9187505471138766872729),(1935,8929070911222122463402),(1936,1089975025887764631),(1938,93469629595694),(1939,7084369463005371957271),(1940,1058448727910498350),(1941,15839289450),(1942,132506923598024),(1943,2398324453952576544793),(1944,12618117929806504124441),(1949,8782530966338704686193726175051807),(1950,4746613740603850056077746822660248),(1951,873804443132747949),(1954,86744597003439445391958033),(1955,34154552733070276901994527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576214 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda280c67d0971 0x233c2c145038b3a 0xf9403a8b328a17 0x14560848c068a1b) (w 0x3c5a28dc0e90d6d 0xaac2dc87ed09f2 0x1afc1d78bcd0fe2 0x11c433c86710ca2)) (q (w 0x82401b828518f6 0xe3c1c68cf308d6 0xe1c1ce816b190e 0xdc4678b21089e) (w 0xc400580e908d6 0x49401b859502f2 0x4960bc816b08d6 0x5406d85d31641))) (q (q (w 0x16542358179024a 0x6fa06dc387006e 0x2794092cbe908ba 0x8e401b80db0126) (w 0x2f42c540db871a 0x4b418f82f508d2 0x1254078833f0c8a 0x1afc33c86410bf6)) (q (w 0x53c06d40bd8ce2 0xe341d08f3c81b7 0x5ac06d814f1452 0x167468d40db88d6) (w 0x1baa292c48f08d3 0xc8423885251b66 0xebc32488e90ce2 0x1f8c24786b68aa3)))) (q (q (q (w 0x149443a45618fe2 0x26ac6db86b70526 0x243c23845258aa2 0x36e432486710a4a) (w 0x68c22785950ac2 0x5e40ba8b0b01d2 0x4e439e87fb00d2 0x11ac104816b006e)) (q (w 0xe741d0838f01b6 0x53c1c682231452 0x8e428a81248a4b 0x53c4f2838d0a4a) (w 0x38ba06dc0db006e 0x145624381258972 0x42400380e7026a 0x8541d9864f11a6))) (q (q (w 0x36d471545258512 0x7347108e2f12e2 0x15462438bbb0272 0x4c42a88405094d) (w 0x4240b58e2d0412 0xa060498280880b 0x194c32788d30249 0x2cc71582810272)) (q (w 0x149407384050346 0x1410481cd048e 0x38b4710833b000e 0x284c087424782d6) (w 0x194c32788d300d6 0x68c71780b31c56 0x308c1358e21000a 0x1452035c109000e))))) (q (q (q (q (w 0x39c327813511a6 0x3952087c38f075e 0x395c5a883e5166a 0xffc01a81db03ee) (w 0x39c0598135094e 0x424003846b0126 0x3a342da42819c42 0x4d40d18487058e)) (q (w 0x192c44080e7025e 0x4e403582890766 0xda4680810f0502 0xea42358209048e) (w 0x388419d8109000e 0x1ae0b580db1c5a 0xf468081d507bd 0x36c005806b007e))) (q (q (w 0x75c00583de807b 0x43e2ce8e5680d7 0xe5c3b283e506a9 0xecc38e846f0b72) (w 0x19443388881075e 0x494343867d0cfe 0xfd4177854503d2 0x4e46ea86e0824b)) (q (w 0xecc455871d053e 0x7a45fc86870ca2 0x1ac0928e551c5e 0xf42c78b21089e) (w 0xdc710833b0166 0x5ac716846b0412 0x1654084800b01b6 0xce4446403d806e)))) (q (q (q (w 0xebc1b7831e80d7 0x19e405e86510c82 0x1614590844f08e2 0x38844818e2f00d6) (w 0x394c0788339035e 0xdc2af800b007a 0x36c716846b0412 0x19c4280403d82d6)) (q (w 0x4962478a7680d7 0x1d9c123cacd0bbd 0x91c35e42818eca 0x91e14085cd0efe) (w 0xa6c1478ef31c55 0xa6e1ca81e88503 0xb1e41985cd0f9d 0xfd640085cd0f8d))) (q (q (w 0x91a202c48f158d 0xebc1d982510502 0x91e1fa82c7080a 0x11bc2dc84e1021d) (w 0x23a43388881063a 0x23ac324864b05ea 0x394c123829b075e 0x3a407880f701fe)) (q (w 0xdc227845d024a 0x160a087c48f0676 0x36a4123cb2107aa 0x82401b848f021e) (w 0x388419d803d08d6 0x38bc0b580db1c5a 0xf601b859501b6 0x38b4104806b0f21)))))) (q (q (q (q (q (w 0x43e248816b01b6 0x3884123833f1b51 0x38b42358209006e 0xa06227849102d6) (w 0x36c01b810f0b2a 0xd841ad8d00821f 0x4e46718e548537 0xf0c70f895d0576)) (q (w 0x279c72a42f5877e 0xbd4198829b10da 0x3884247859d1cae 0x6940e58e2b035e) (w 0x82401b810f1ca6 0x38bc06d803d1cce 0xaec226403d81b6 0xefc1e18e1f0572))) (q (q (w 0x91c2c288910662 0x19f43388b9b089e 0x6bc710848f097a 0x11ac10480370862) (w 0x5ac716803d1c46 0x399472a40db9c5e 0xa2415c82bb1c56 0x43e1df83c31c3e)) (q (w 0x7840e5c4f90bb5 0x4e47298e550537 0x395c623836114d2 0xdc2ca8e210b3a) (w 0x2b8c0b78e2a85eb 0x395461b84f91a02 0x395c2ca8e21021e 0xf0414480370b3a)))) (q (q (q (w 0x345c71544a79c3e 0x129c15782bf0272 0xbd470f83c10512 0x395c710848f021e) (w 0x3f401b859d0b2a 0xddc3208a84821f 0x2e6c54e8679017a 0x82401b855f0502)) (q (w 0xf4711816b1c5a 0x43a140c33f0b56 0x38b47118e2f01b6 0x36e01e820902d6) (w 0x33142c782af1c4d 0x246c1e082590992 0xdc06d839d076a 0xe1c2be8c3881b7))) (q (q (w 0x123c446410f873a 0x1a9c446892a85eb 0x6ac0468c6b02a2 0xcc432a820f050a) (w 0x33f413582a7189e 0x246c01e8209198a 0x163c2c283b500ca 0x36c01b810f0b1a)) (q (w 0x225a253c39d070e 0xbd43ad87c31a36 0x8c419881390bfe 0x16342ce84a71232) (w 0xe1c09d810f0b0a 0x5ac01b839d076a 0x190a253c03d0412 0x123c0d48e2b1446))))) (q (q (q (q (w 0x5ac1408e2c8a2b 0x129c0d78e21091e 0xa0428a8e528503 0x5ac71680db0412) (w 0x6bc710803d1c46 0x36e2538e2f094e 0x82422781251c5d 0x38b401e8e2301fa)) (q (w 0x11ac059412582d6 0x6d4179897e8167 0x80c064804d003e 0xc7c5cd847304a2) (w 0xecc5388a310642 0x194430586410ce2 0x23ac2da86c70d7e 0x49412385850166))) (q (q (w 0x82401b85ab0676 0x399c1fa82c708d6 0xf471180fd01b6 0x388200fc16b1c5a) (w 0x7e01b801f0b2a 0x2ce1d0839f0649 0x212409c81e10071 0x1bc4f040398446)) (q (w 0xf942868b330dee 0xe411c81bf03d6 0x33cc1c683a1197e 0xf4c10484ad070e) (w 0x3f406d87f1089e 0x5ac3e1803d0eb6 0x1ce42ce884908ba 0xe60d7801f006e)))) (q (q (q (w 0x283a064cefd02cd 0x1bdc092cabd0562 0x20b4521835310a6 0x8242e985d1070a) (w 0x19f41ef80370b2a 0x4ec0a98a710c02 0x1f0c4078247119e 0xe42ca88410eb6)) (q (w 0x11ac104816b006e 0x239201cc01f007a 0x2c3d889bd05ea 0x5440a985ab07be) (w 0x77409286de8407 0x1eec48787b50da2 0x13e44b441258b56 0xecc2d9828909ee))) (q (q (w 0x363c3f188251226 0x180444086490cfa 0xe140928a710c0a 0x5ac10185d30ba2) (w 0x13742c280db0412 0x233c0a9813b0b3a 0xe42d5846b048e 0x1d32092c01f006e)) (q (w 0x1d043a2833b05ea 0xf4104816b024a 0x11ac123858501b6 0x49601b80390b56) (w 0xd520eec9b90e81 0x3f42b042038516 0x10141d742518f5a 0xb1e3a2874d0503))))))) (q (q (q (q (q (q (w 0x2094202c0fd1dc9 0x19c44698d8f0f6a 0x942253c6490c9e 0x16ac16384a7075e) (w 0x5ac01b859d1306 0x7c06d803d0412 0x12ac256844f0072 0x1ecc237401f824a)) (q (w 0x1adc33e80fd0ce2 0x244c0ee848f1b1e 0x8240b58037003e 0xe42d580db007a) (w 0x49425584ad089e 0xe62778966803f 0x31a01ec59d1789 0x2a141ca804d003a))) (q (q (w 0xebc5188a711a4a 0x76328860b0c82 0x13f206dc33f1119 0x49601b816b003e) (w 0x8261ce891b1249 0x1bca128cb4d0a61 0x17a45c742c780ee 0x236c38644a787ca)) (q (w 0x22d43ad44ad9c96 0xd243ed44fd8e9a 0x23fc64c450d8e06 0x14961198eea8a2b) (w 0x15465d0893d1485 0x1586003800d0129 0xd5c1598e7918a9 0x16260ee875a86af)))) (q (q (q (w 0x214a194c3290f55 0x162e3df87ed0676 0x1fb225fc349097d 0x1fa43f887051b0a) (w 0xcfc5fe45ad8fc6 0x1d4c30d875a8b83 0x10ac5d08b928b8b 0x17b61668cc48bd3)) (q (w 0x36122f9c0850ead 0x12840244615867e 0x186e1558b808093 0x5441728d5f0719) (w 0x194e19d89ce8c87 0x10629680410a69 0x196e21686951295 0x1a0e0a681490ed5))) (q (q (w 0x1a763dd80fd0ea5 0x1d7c23980f11ce9 0x216c72c46bb890e 0x29ec33a8ec311b2) (w 0xf442098d050d76 0x166400d803707ca 0x1b062cb8b970b36 0x75c0e881d51d25)) (q (w 0x5ec61a8ca68da3 0x3c44b08a350a96 0x3b0c73a8675087a 0x1f243eb875f0d76) (w 0x14ec29b8d05090e 0x1b2c36886c10a5a 0x166400d83e5006e 0x1ca62cb8b970b36))))) (q (q (q (q (w 0x3b0c338867d17f1 0x202c42880eb0d76 0xf9439486bb8b96 0x34142cb8b97090e) (w 0x14ec2cd85990036 0x1b2c36886c10a5a 0x5ec6894729806e 0x287c51a87c50e57)) (q (w 0x3b0c73a843d01e2 0x121c3e487d70ebe 0x14b429d8d050b86 0x166c2cc801b07ca) (w 0x1ca40208597172e 0x1b4436080370d96 0x14b429d83e50d76 0x1b045cb8d050036))) (q (q (w 0x165c2cd86cb0b32 0x1aee24386d1006e 0xc8c30e820503cd 0xf9c32085e3150a) (w 0x5141bb814307ca 0x12f45278a350d0e 0x172c3c3880901fa 0x39d459687c48287)) (q (w 0x172c39181950336 0x11c20a2c17b01d6 0x36343ec8cd90ada 0xdbc55b87ee83cf) (w 0x19c418f81e705aa 0x1a1c33e86510c82 0xd7c73a80f1142e 0x3a542e3833106ba)))) (q (q (q (w 0x175c62c85371cb2 0x166c6828591006e 0x5142cc8d8d0d76 0x81628483de83cf) (w 0x275c55c84210ef1 0x1a3c348865f151a 0x24ec43384e3098a 0x290a1afc43d07ca)) (q (w 0x1fbc1af83e78cfa 0xdc28c87871076 0x219c2b4847486bf 0x4d407483e70ce2) (w 0x172c3e28a1f1cea 0x144c21e840f06be 0x13dc1f282051cb2 0xe8c18683070b8e))) (q (q (w 0x1b440a281e7071e 0x164417781cf1956 0x2e5c35d859b1a0a 0x3b0c2cc8d8d0b2e) (w 0x32ac36883de828b 0x16ec45f852e83cf 0x143c4d08e930a7e 0x51401b81e70a0e)) (q (w 0x8160788c3283cf 0x318425d806f0d09 0x24ec482867d04ea 0x104c2578a8d0cd6) (w 0xef40f0843d0082 0x16fc5cb8d051b1a 0x165c2cd86cb0b32 0x1b4470482231cb2)))))) (q (q (q (q (q (w 0x3b0c1198139117e 0xdc0a28e9304b6 0x104c5468ec28467 0x14fc119839286bf) (w 0x8ce0a280371d26 0x108607585cb18f9 0xc7c238856d1291 0x19443208671156e)) (q (w 0x124450b86870cfa 0x3b0c2cc8d8d01e2 0xd8c73a82fd0842 0x166c682833106ce) (w 0x11c06743638466 0x8145218e7502f6 0x24ec21e83e50cfa 0x1744761852d06be))) (q (q (w 0x7ac09c4047806e 0x363402383de819f 0x165c3658599172e 0x166c68283630b8e) (w 0x1b4472c81e70466 0x11e0a28cab0d76 0x382412c82ab1975 0xf7c55e86cb0726)) (q (w 0x32ac0a280470a76 0x1c42023c0370da2 0x29bc23887bb01e2 0x1f8c0cb86ea828b) (w 0x10ba085c10b0e5a 0x10f43eb419780de 0x424012817683cf 0x19dc447423382f6)))) (q (q (q (w 0x11e2ca804686bf 0x1a721b1cc5f1089 0xd9e238846f07ca 0x55a1c9c85917f1) (w 0x167c167415787ee 0x7dc14343f7891e 0x141e18281248843 0x317a289c4f910ad)) (q (w 0x4c229fc077052e 0x2d2098c1370612 0xb34092405980b2 0x4de15d8eba816b) (w 0x492184c8fb02d1 0xa542a545698706 0x12ec0ab84b88b77 0x192433e83b1075e))) (q (q (w 0xe4430186010bfa 0x17f60cd882c82af 0x14d2301c17b02e5 0x8ec30ec3d507a2) (w 0x132214cc2990cbf 0x1a161c3838905ba 0x34da347c35d184d 0x159c238469d81ee)) (q (w 0x4922b3c67111d2 0x345235dc03705ba 0x66c38246c191a6 0x1cb2368c6f90e1a) (w 0x34e43a641938326 0x3ae430346f98f6a 0x1ca6777843f00ea 0x1c146c285a7190d))))) (q (q (q (q (w 0x1c1465787f10fd2 0x1bc6bd87c48ee3 0x1ece46087ec8eff 0x8d424e8a3d0979) (w 0xc8416a877e9007 0x3b430586410c46 0x13dc4018dc885ab 0x1a1c36384bd0b72)) (q (w 0x1eb43f8849d05aa 0xb563828235190e 0x22d23bfc06f15cd 0x40435c4803846a) (w 0x2ec18f8981045a 0x17ec32088810c46 0x200c343867f0c16 0x8d407682d50272))) (q (q (w 0x1c1424e87690fba 0x2ee64387ad0fe2 0x119a080c4cb0a69 0x356458b8bbb0206) (w 0x2714160422d9baa 0x148c6b842358046 0x199448286c304ea 0x1f8a16ac1e10cd6)) (q (w 0x140a16ac2d518da 0x16543f844678a32 0x148e300867d1b1e 0x200e3a28d9f1462) (w 0xb5616a84670fd1 0x21c09c86e300de 0x1f843f18803179e 0x399c17189f30f5a)))) (q (q (q (w 0x3403787eb024a 0xfa2401c05f00c6 0x10bc3f68bd90a76 0x42c25d48339742) (w 0x2f6c216893b0cfa 0x1f8c371843f00de 0x22dc516850a9097 0x7841118a2e909b)) (q (w 0x20cc3f4852f0cd6 0x160c2cf859d0ba2 0x215e3f387df07be 0x28cc3f68da71b7d) (w 0xb7c2cf87e1091e 0x1a546b842df8fce 0x1fa42cf87e11066 0x1eb442b84c1098e))) (q (q (w 0x1fc41ef82df0b42 0x12cc209884d008e 0x1dac341813908ba 0x212c0458087011e) (w 0x1f8c03787df0fce 0x131e2d087ac85bf 0x178430c8001045d 0x2ccc26345e18bbe)) (q (w 0x1bc2918164898f 0x167c3f082df0e8a 0x59c23684b88a47 0x19ac49d860b0cfa) (w 0x113c2598413085e 0x148c09d84c708db 0x1f8416f874500de 0x1f8c2ce859f17b2)))))))) (q (q (q (q (q (q (q (w 0x109216fc2df1b3e 0x13e43d944c7916e 0x276c2d8452389ee 0x189c67e8881073e) (w 0x1b3c4db853b138a 0x34ac2d8469597e2 0x29422d8c8810d86 0x189c3558c611352)) (q (w 0x3a643b882250b62 0x1f8c29186950fda 0x132c3f3803705fa 0x167c3f785990fe2) (w 0x1eb42d187e903c2 0x3c6449445238b4e 0x9d4630806f0d2b 0x14dc2978223047e))) (q (q (w 0x1fa40f084cb0a8e 0xdc2d387ad0b46 0x2ea2367c59f05fa 0x9d434ac06f0d2a) (w 0x1fb44db8223047e 0x16c431386ab0d9e 0x7842cc87f10996 0x169c3d685a30fd2)) (q (w 0xbf401b85230862 0x34622d8c59f0fde 0x14b414484130d2a 0x14ec6008223047e) (w 0x13dc27c87ed136e 0x132c01b82fd0b62 0x168c3f485990fe2 0x148e29184310b3e)))) (q (q (q (w 0x1f8a2d8ca510fc5 0x16c4354893b1742 0x26dc29b87ed09f2 0x16643f884cb0a5e) (w 0x110a34ac5a30fd2 0xf843f180bb1a76 0x9d43158669085e 0x104c20e86950446)) (q (w 0x148c24381e10fbe 0xdc2cc87450fde 0x1eb42d187e91752 0x16c205dc59f0b4e) (w 0x1fb444584f90d52 0x88c29b853b04ea 0xdc05d85350a5a 0x16643f884cb1752))) (q (q (w 0x168c3f481e10b3e 0x1f8a05dc5a70f5a 0x148c1128705093a 0x1fb427c8e9905fa) (w 0x7842cf85990fe2 0x169c3d685a30fd2 0x2aec22142fd8176 0x14b411f8f1907be)) (q (w 0x27bc53d89b70a76 0x167c2cc87df0fce 0xbf426580bb04d6 0x2c8a05dc59f006e) (w 0x22a429a42fd8732 0x30f445b44438a5a 0x49401b86bb199e 0x254c24d8d99050a))))) (q (q (q (q (w 0xa4c03980208a47 0x976507825c8b63 0x1a5637980730ead 0x205c4248acb1049) (w 0x33341a6832e8d9f 0x754680432f9c12 0x73c073434d83a2 0x337c3464771826a)) (q (w 0x1f9e0e789f68f67 0x87e207821f0a2d 0x323c22282391619 0x205e08686348a2f) (w 0x27f435180930381 0x1d9a419c4250226 0x185e0ba86170126 0x1ed438685db1059))) (q (q (w 0x212e3c882ce8bb7 0x19b635c866d08ad 0x3c43c8831f0196 0x19f433886870c82) (w 0xd6c1cd8dde8d73 0x2b12426cdef1e16 0xe742548bc9060a 0x84a42bc0370a76)) (q (w 0x8c60089570152 0x215c12082af135a 0x14ec4db852d083a 0x132c2d185991d22) (w 0x8ac4ab4859806e 0x215c12082af0786 0x14ec4db852d083a 0x168c2cc80371d22)))) (q (q (q (w 0x1ac2120c8590996 0x14b429b85470d82 0x3ac01b8a83088e 0x5cc0d380968a8f) (w 0x5e40a3800d000e 0x37bc174814701b2 0x1ac41cc84fa8d63 0x3406c8bec8d63)) (q (w 0x37bc6098857800e 0xdf456e81a70706 0xda42cc83d0d62 0xef44ca82db014a) (w 0x20ac56e81a710b2 0x1e9c41e86b106fa 0x234c68a882a8d63 0x36c414b82710c56))) (q (q (w 0x1e9c35888510dea 0x3c840b946b181d6 0x21660a78def169e 0x1ac4003822316cd) (w 0xdc0a78455182a 0x202c42c81a71bde 0x20ac54184b28d63 0x1bd407080dd0eb2)) (q (w 0x90440e48598d62 0x25d2443c0fd10bb 0x7845ae488f9b1e 0x225e30288df0646) (w 0x22a60d48e411e15 0x6a445483bb1be1 0xeee1dd8a589153 0x22d607680eb1931)))))) (q (q (q (q (q (w 0x1c5c0be877f183d 0xcc45d782b90436 0xeec7208def0f82 0x215444b88b482fb) (w 0x5f40bd8e6d067e 0x2164454871701da 0x3406c82db01a6 0xb346f787c10f4e)) (q (w 0x29ca06cc6b10eb2 0xa240becdef1ad6 0x3b41df817b077a 0x1ac43ac87c10f4e) (w 0x36417482ff0f02 0x1b04315421b9bde 0x3f40be43bb90ca 0x9041de881d0512))) (q (q (w 0x29cc11183bb10a2 0x37bc3e081a90dea 0x20ac1df80eb0eb2 0x1ac43d3821b0e2e) (w 0x36417482ff0f02 0x2d7442a417d9bde 0xc7c191833f03c2 0x3b4252860511be)) (q (w 0x20aa10dcdef0f82 0x86c38b81a9014a 0x1d6416687a7077e 0xba417f87810d62) (w 0xdc09d8def01b2 0x292a052c17d0e6e 0x5f607684a5067e 0xba417f80a50779)))) (q (q (q (w 0x2966f780d90f02 0x20ac1dd81a90de9 0xed41ce8223077e 0x29401b884d01d6) (w 0x229c44740d98f4e 0xef40bd82891056 0x384c32a8223077e 0x1f043d383b5073a)) (q (w 0x181c31480a51bde 0x36442886010cfa 0x2f9476040d990aa 0x6a47208f0b077e) (w 0x12960bf8d468437 0x1e9c252821b0de9 0x248206cc73701b2 0x36605280d90276))) (q (q (w 0x2bfc0a78f050c69 0x43473544a5806e 0x69431a81751e0a 0x9442689848d63) (w 0x52c3448f0502ee 0x1d640d2891f0d62 0x283c1e046c181b2 0x2d7a3bfc0a5070a)) (q (w 0x6941cd8ec11e16 0x52c34486c10efe 0x1d640d2891f0d62 0x29425240d981b2) (w 0x78444389548737 0x5fc5ae8def0f82 0xef4144875900e6 0x86c37a839b073a))))) (q (q (q (q (w 0x3641b287a70e6e 0x214466583ba81b3 0x5fc415839d01b2 0x1cdc37a839b0eb2) (w 0x36605287a70436 0xa3414882f10bc1 0x255450283230642 0x181446f883b0f0e)) (q (w 0x118c336421b82ce 0x207479889f90196 0x215419f8ae70b46 0x86c0f088470b2e) (w 0x181428c88810ce6 0x1f040768167006e 0x32e38b836d1bde 0x29410dc14f1241))) (q (q (w 0x1e9c06c80cb0eb2 0x161425440cb90a2 0x2dbc264439b8a6e 0x32e07580ca894b) (w 0x53c0ba81a71b61 0x3bec06587a700de 0x2172065c7a70196 0x14a454f45e19902)) (q (w 0x211c585838d1d82 0xf94227814f1452 0x368469987910eb2 0x19f440e860b0ce2) (w 0x12e401b82410d0e 0x20ac2f08def0f82 0x36407580cb0e2e 0x3252052c7a7014a)))) (q (q (q (w 0x30ec065c2710a6e 0x16a206cc855052e 0x14ec4f78c5912f6 0x104c06c88510482) (w 0x1614482893b1d46 0x12f444886870cfa 0x36c438b849d067e 0x69c0d286f51d02)) (q (w 0x3ac3d38def0f82 0x2940238855006e 0x3646f285308bc3 0x241449d8ea30826) (w 0x127425e86870cfa 0x36c474086f510aa 0x38ec2ea853081b3 0xefc1d18e9316be))) (q (q (w 0x11c748891d1e16 0x118c35c46b1806e 0x19c440e87910d73 0x2244423867d0b46) (w 0x3ac21e861517f2 0x16a2360c33f093a 0x9044f78c0109d6 0x3643608851057e)) (q (w 0x17844df86b10e2e 0xdc02388551d22 0x37bc3e087a701d6 0x266474040d9814a) (w 0x3a1425e88510862 0x11c33e8855093a 0x6243118601006e 0x2146f787c101da))))))) (q (q (q (q (q (q (w 0x2ad41a58efe8bc3 0x11c7488f0b0482 0x290c4284241806e 0x3854300867d0482) (w 0x1c5c07587d90e6e 0x3643ac80850bc2 0x29641587a7014a 0xd240cf8cc70f4d)) (q (w 0x36624e80a50fde 0x9062c2838f18b1 0x214401b888d1602 0x67c1a4849d01b2) (w 0x36605287ef0e2e 0xe3c01b858518b1 0xa2462e80228bc3 0x67c405883d0766))) (q (q (w 0x188e01b80a50fde 0xce4358c59b0f81 0x188e05287ef0c46 0x374412b85e70b9d) (w 0x22ac69a83450682 0x1a1c328862310a2 0x1e9c41d87870972 0x146405287ef033e)) (q (w 0xd06023836d006e 0x1c5c1a08c811315 0x127a06cc0d910aa 0xd060cf8349093a) (w 0x67c19c88d712cd 0x1e9c05287ef087e 0x10fc1a088550d62 0x1e9c05287ef0dea)))) (q (q (q (w 0x366415871701b2 0x20ec40487870901 0x1e9c05287ef1056 0x348c4848a6e8683) (w 0x2141f2848f08da 0x103c1cf85f6868b 0x27bc4db8e09065a 0x271453d853b1182)) (q (w 0x364405883d0046 0x214401b89a10b56 0x88c04e43498682 0x11b601189b70512) (w 0x127e1f2848f08e5 0x26841a480e908d9 0xd04428803701d6 0x16ca1a4c7a7010a))) (q (q (w 0x1784179828b06aa 0xcec51383af0766 0x2141a088510f0e 0x1814440834909be) (w 0x180433e8a570c92 0x3ac41587a71932 0xd2478980a50fde 0x1f0407e897485e7)) (q (w 0xd2426f82f30b4a 0x12cc2098a8085e7 0x20f462e82f28693 0xbce1a088511016) (w 0xd2409d88e102c9 0xadc26c8bae88db 0x202c41e8023138a 0x1e9c042846d0862))))) (q (q (q (q (w 0xdc02380eb1056 0x2144179885501b2 0xf945ae42b78682 0x1f04075898f1666) (w 0x113c17988550b36 0xade3d38085056e 0x20243c385b10ee5 0x1fbc075882b1076)) (q (w 0x1e9c15b86f5014a 0xade15b882b1d02 0x30611a80c11991 0x68c5f18cdf126d) (w 0x36615b875901b2 0x8d614984ef16c9 0x263c4c883971aa5 0x13bc28c83b10b9e))) (q (q (w 0x20ec3c380370072 0x1bd414980eb1056 0x1e9c05287ef01b2 0xd24070845f08d6) (w 0x8d43ec814f1a86 0x10c4075882b1b62 0x1fbc06c86f50526 0x1d6439b87a7014a)) (q (w 0x14240604039856e 0x214211ac8c107be 0x234c01b82351a2a 0x1bd414983b10c9e) (w 0x1e9c405883d01b2 0x2943f780eb1056 0x1a1c68a42b78072 0x173c1b6894885e7)))) (q (q (q (w 0x25842dd82570bce 0x1e1c10584bb0d02 0x259c17b84471076 0x8d442882f30ca2) (w 0x146441e880b0072 0x2943f780eb1056 0xadc06c86f50f4e 0x8d4428844715be)) (q (w 0x3ac415880b107a 0x36437a82930072 0xe63d380a50fde 0x82c1fd85af07b1) (w 0xe601c8036814b 0x25741df890b1e11 0x268206cc039034a 0x1b0442a420b89e2))) (q (q (w 0x2c643ec4235808e 0x8ec6a28c30856f 0xd06211853885e7 0x37bc78886ff1d91) (w 0x1094539838f01e6 0x34074883d1632 0x1fba079c0390472 0xac35143d98762)) (q (w 0x35c21244238062 0x108c405868916b2 0x3cc3ac40d78072 0x108c405883d0a2e) (w 0x1a8a079c0d70072 0x3cc02f89a50416 0xdc075803901ae 0x3ce19f832081af)))))) (q (q (q (q (q (w 0x82e14482af07b1 0x1db21ecc4951a5d 0x82c01c44d9873e 0x13be6df8f2c8417) (w 0xdc405883d1a95 0x1cdc74088e28a13 0xabc15887ef1056 0x145e01c85090512)) (q (w 0x21444158d810e6d 0x14e614487ef0a2e 0x26043c8833f0d71 0x3642d18717103a) (w 0x16ac3508a930eb2 0xe8c6f787c10512 0x111c15382a1175e 0x19f433886870c16))) (q (q (w 0x19fc440868112c2 0x145c428882b1a2a 0xe429c83a9175a 0x145c02388548a2f) (w 0x8ec01b451786da 0xb346b381668a73 0x8ec212806f04fe 0x148e07e80370a46)) (q (w 0xada2d5c2b11cf5 0x4ec01c803706e6 0xaa45d742b7871e 0x3342151c0390546) (w 0x169407145af9e16 0x7cc0fa80e28b63 0x202c1ce8cd48b77 0x16bc3ac45cf8072)))) (q (q (q (w 0xd2c11a81430e2e 0x10f43ec80471d22 0xe413588510b9e 0x37bc3e0803701d6) (w 0x151c3ac4143903a 0x3c340d481a50dea 0x8d426584f90e2e 0x11ac748885512ea)) (q (w 0x21442e78143008e 0xdc6f787c10a12 0x1c7419d89908287 0x21546c1846b01d6) (w 0x3ac3ec80470e6e 0x11922a3c1430fde 0xc0421e83490b4e 0x8ec677806f084a))) (q (q (w 0x202c2a38cd50936 0xc0601c803701d6 0xc06180850910a1 0x1f042d28393108d) (w 0xa0607582810676 0xa1438e81f51e0d 0xf940378651108e 0x2fe45238a330d0e)) (q (w 0x113c2598413087a 0x3b342d841f58502 0xcec38b87c10b76 0x3ac01c871d1a9a) (w 0x151e0758bf88503 0x3741bd82231549 0x19442f78281059a 0x142442885470d0e))))) (q (q (q (q (w 0x252401c880b0276 0x11c42a87370fb2 0xe407581f48503 0x1cdc4a487d90502) (w 0x151a0fac04710aa 0xcc41d7864f11a6 0x21444a480eb03ea 0x20f4023834b09de)) (q (w 0x20740a187ef006e 0x148c3ac41438602 0xd243e08e81011e 0xb4344811301c2) (w 0x33bc037827f071a 0x50c24d823b1cd6 0x202c41e8301103a 0x50e01c803701d6))) (q (q (w 0x7d601c85ab1d01 0xa060a1839f0545 0x9840e783990595 0x24ec65889308603) (w 0x1bc3bc8ef90a6e 0x2ebc1538f110fde 0x3ac01c85450602 0x9841c78289006e)) (q (w 0xa060a181f50502 0xa0442882ab09b1 0x1bd2140c1430072 0x50c07582a302b2) (w 0x13ec3ac8b190276 0xe401b823b0502 0x33741a986f482b3 0x181446f832303b6)))) (q (q (q (w 0xb643e080fd14e2 0xfac09d80eb02b2 0x13ec3ac8385059a 0xdc1408b190476) (w 0x4ec1a941598072 0x2c6411d84fb0eb2 0xd4e01c80370502 0x1c5c42a84a30269)) (q (w 0x76c0148f2f1432 0xe437a8bad19ba 0x35c144803701d6 0xb645ee83030f82) (w 0x20741a986f50546 0xfac166875902b2 0xa0458c838509f6 0x50c01b80390476))) (q (q (w 0xe8c06c871681af 0xa9c3e08baf046a 0x1fbc4288def0542 0x3ac01c83b10416) (w 0x235c06b81430512 0x50c0fa80eb056e 0x1f640a180eb0a2e 0x50428b403981ae)) (q (w 0x50c07580390eb2 0xe606b87370fb2 0x20aa06bc1f719b9 0x19bc23040398072) (w 0x3ae2a78d8681b3 0xda0a1c1851ddd 0x167401c41598b3e 0x7d62ca8038830b))))))))) (q (q (q (q (q (q (q (q (w 0x1b42105c4b508e5 0x167c01c42358752 0x17d45ad86fc8503 0x5ec72586d719be) (w 0x19f468a42a38e1a 0x24c45b8920856f 0x15a45e042d982da 0x2cba1a9c39d19aa)) (q (w 0x3ba21bdc39d0aea 0xdec696894107ca 0x246c7768ae718ca 0x167c00d82cd1b3a) (w 0xef419883c102f6 0x11ca1bdcdef073a 0xc7c31f8677007a 0xdec3ad8741092a))) (q (q (w 0xb3445b802f1b3a 0x1bc1a989211bea 0x33541e0817b0662 0x3bb400d8bc10472) (w 0xe741de891b1e7e 0xf62cf8def00e2 0xe0c104858f021d 0xe7448d8d29041e)) (q (w 0xa1416c803c86a7 0x3cfc5e0823906a6 0x19541ce83c1077a 0xf61ce83bd1e7e) (w 0x181427088810b6d 0x1d240b08a531b56 0x1bc0b687ff0b0a 0xe0c142859d021e)))) (q (q (q (w 0xf040bd833106a6 0x2c0088c67101e 0x1c2407880150b2a 0x6c1ce83bd0caa) (w 0x4ec6f7803d0f62 0x2f7c17e812682c3 0x2c2c3a442d9870a 0x248403782cd15ce)) (q (w 0xb641a98161050a 0xcc448d86550e12 0xe741e0817b077a 0xf4c6f787b107a2) (w 0x34e43a44161807a 0xe140d2813b059a 0x73411889651bea 0x37bc3d8817b0662))) (q (q (w 0xf0401e859502c2 0x246c6f7801b077a 0x163c614403d873a 0xa9c150820905fa) (w 0xf61ce803d055e 0x5861ce81531631 0x29c216cc4871475 0xb643da88290f12)) (q (w 0x1d5c3cf874c85b3 0x4d424382d90db2 0x5b401281ab18e2 0x108c0fb86a300de) (w 0xbcc4d081610382 0xe1459f83030cbe 0x14dc58c823b0276 0x37bc00d84a9165e))))) (q (q (q (q (w 0xab4144803d073a 0x82461583b902f6 0x141a0b0c2af054e 0xa9c10481611922) (w 0x37bc29c8f1e82c3 0xe7401e8161077a 0x584118890c82c3 0xda01ecdef007a)) (q (w 0x5866f7890d046e 0x22fc12c858d1769 0x281a0b6c39d1bde 0x37bc1df83c107de) (w 0x1a12153c1d3073a 0xe7448d81a5029e 0x34e43ad42d982c2 0xbce37c82f50f86))) (q (q (w 0x1d6c37b818d1059 0x16d444c8a8485fb 0x6360c6848f0dbe 0x2a1407e80730611) (w 0x6360c687b50dd6 0x1d3444f848f1149 0x161417982fd031a 0x4ec1c285d7059a)) (q (w 0x1324198836504ca 0xf0455586851c82 0xe7448d801b077e 0x37bc09c816103a6) (w 0x5920c6c2d9007a 0x8dc0924309943a 0x6c17982cd070a 0x6340bd82d9073a)))) (q (q (q (w 0xbce6f783650662 0x1bac3a68073173d 0x248416682f50f6a 0x4e400d82f30276) (w 0x6a40bd82d9007a 0xbce6f78331031a 0x1d5a1a9cd390611 0xd4c67686d90f3e)) (q (w 0x363c24786870c16 0xb34506813b0df2 0x1b7408788bf0a6e 0x6c17985850952) (w 0x37bc09c8161073a 0x6a40bd82d9007a 0x3492179c331031a 0x59c30288df08d2))) (q (q (w 0x1d6c37b80fd00e6 0xcc41b282f30f86 0x37bc09c81610036 0x6a40bd82d9007a) (w 0x365441642f3831a 0xd5c7a243538dee 0x363c37588271052 0xd4e300867d06a6)) (q (w 0x37bc1a98a710611 0x147c74543098272 0x123c15b879f1116 0x1d5c3a6875b0eaa) (w 0x15dc29983090db2 0x175c60d813b1d3e 0xa2412c8265141a 0xbcc48c8c4f1c86)))))) (q (q (q (q (q (w 0xb640c6817b0352 0xe746f7801b0272 0x6aa0c6c161007a 0xa9c62782b309f6) (w 0xe740b0818d02da 0x74c2ca836a82db 0x5840c6816d039a 0xae40d541619bde)) (q (w 0x5840b6c209120e 0x16546f789ff0992 0x6362c8839d1236 0x27fc174852917ad) (w 0x2cbc2548def0b2a 0xbb41ce8161031a 0x14a41c18b7684cb 0xa9c6a28534854f))) (q (q (w 0x1b2c2ca826505b6 0x5840c68b2f0952 0x392132c2ed073a 0xd7418940e581a2) (w 0xe1425280e502da 0x246c0c68265070e 0x2c2a072c161073a 0x37bc4ff84650a52)) (q (w 0xbb41ce8b2f0952 0xefc0d38c5682db 0x5b40e782ff189e 0xbb41ce84a90436) (w 0x2d2c1c1885682db 0x27fc26481a71452 0x37bc072816d0b22 0x58401e839d1236)))) (q (q (q (w 0x31c429f40e58b2a 0x1ed43758829104a 0x1bac29f882882db 0x31c43cd88250f6a) (w 0x3c7c7188c4e831b 0x86e1ce8def13fe 0x289a132cdef1405 0x1bba153c09d12e6)) (q (w 0x1b5437b8de70396 0x1c42039c69500e6 0xa9c68d81e1067e 0x1d4a0e5c07312aa) (w 0x1d043ab875b0536 0xcc4692429b8df6 0x18141de81e111be 0x72c0b382891d9e))) (q (q (w 0x1ce6f7829b00e6 0x181411188df1c05 0x72e0f08167140a 0xc2c17f810f0b51) (w 0x37bc1df8a07054f 0xa9a16cc0e5073a 0x43a153c0e51bde 0x3a1a179c58f05ba)) (q (w 0x21469e8b991a3e 0x69c03881390536 0xa9c62782891c62 0x5ec63d8def0036) (w 0xa9e01e80e505b2 0x209441484f90bb5 0x16a2184c82d1706 0x214513430b8aea))))) (q (q (q (q (w 0x1cc15c83bd0662 0x1efa039cdef0536 0xe7416680731d0a 0x82416c817b18f6) (w 0x1c41848161054e 0x39401e81390536 0x3972039cdef0036 0xe1c09d88f71d0a)) (q (w 0xe74038829b00e6 0xc2416c817b18f6 0x6c072803d0272 0x3c43df40739bde) (w 0x3a0c388429b8e2a 0x1b7a153c7190daa 0x3c43e187bb1d06 0x2852189c29b054e))) (q (q (w 0x212476786450736 0x39741f282a70f76 0x25844408313146a 0x31c425e86810cfe) (w 0x4e41848073034e 0x5ec63d8def0036 0x1ce01e80e505b2 0x5ec153cde30979)) (q (w 0x1c4403881a70daa 0x39463d82d90272 0x10fc01e8def0036 0x37bc03881a70daa) (w 0x10fc153431385b2 0xc4c07887bb0dbe 0x39463d813902f6 0x1c40d3803d0036)))) (q (q (q (w 0x1ed2153c2d91bde 0x37bc00d82a713da 0xc841af863e854f 0x20943da870d067e) (w 0x31ec09c882d1706 0xf46f7801b01ca 0x17b45134313854e 0x2124042833f163e)) (q (w 0xd4e09c839d0ea6 0x3894190833f1e35 0x11cc33c860b0c82 0x5841a981e107ca) (w 0xb64039813902f6 0x37bc00d80e518f6 0xd4e18982a7007a 0x23641908c6d12bd))) (q (q (w 0x11cc33c86750c82 0x4e41abc1e107ca 0x37bc00d80e518f6 0x69c18982a7007a) (w 0x1a1a1aec2d906a6 0x2c7c25e8cc50f3a 0x2124377833f087e 0xe741a981a706ba)) (q (w 0xb64039817b02c2 0xa9c01e80e518f6 0x69c1ab40738626 0x1cc3888313054e) (w 0x39463d82d90272 0xd4e01e8def0036 0xd4c37d80850395 0x5ec1ce80730e22))))))) (q (q (q (q (q (q (w 0xa9c01e82d90272 0x4e45b8874080e7 0xc4c01e801b18f6 0x1cc3dd870101ca) (w 0x10fc51a43539bde 0x69c36f835787ca 0xc4c03987bb06a6 0x31ec16c817b054e)) (q (w 0x1ce6f780e50036 0x33146728305165d 0x53c5eb8b76854f 0x3a8c2ce841305b3) (w 0x10fc25e867d1276 0x3194039839d0f6a 0x1e3c03b80e50036 0xc4e0bd803d1bde))) (q (q (w 0xd4e21384bd0f69 0x19f41a98ea30f69 0x2504303860111b2 0xc4c03887411dde) (w 0x39400d8c6502f6 0x37bc3c780770e02 0xd641324313807a 0x1b7c18983bf140e)) (q (w 0x39401e839d1bde 0x1ed4724892284cb 0x88c0a780710e82 0x281c144897917ba) (w 0x3941ce83bf0782 0xc4e01e8def0f1e 0x10c41ac81370411 0x19f415f84bd077a)))) (q (q (q (w 0x326474286010f7e 0x69c3da80710e82 0x1e3c132831302f6 0xe746f7801b18ca) (w 0x1cc0728161007a 0x11cc1f086e8826f 0xb3418f863f0cee 0x2052132cd77198a)) (q (w 0xc4e6628b2f0aea 0x29c437d877d0eb5 0xc7c16683870276 0x11cc33c860b0c82) (w 0x9dc29384f507c2 0xc4c2ce80391e3e 0xcc4107821d04ca 0x37bc1ce82b9077a))) (q (q (w 0x1bec33e84fc843b 0x9de2398a530ce2 0x18fc37d88d309f9 0x2882189c3211b56) (w 0x1bc5bc8a270ada 0x13dc203821f0162 0xf8418981db09ea 0x149c29b806d04ee)) (q (w 0x2f74114813b00ca 0x5ec19883b912f2 0x14d210fc209034e 0x36ec6a242779ad6) (w 0x9de0bd84eb04ee 0x9da189c5291a89 0xa9c10f8c4f0512 0x8241798039073a))))) (q (q (q (q (w 0x31ec038821d0272 0x1cc09b817b034e 0x6c01e816101ca 0x13ac29642779bde) (w 0x175c1828387095e 0x82417982a704ee 0x69c63d8071043a 0x37bc00d813702f6)) (q (w 0xe7401e816101ca 0xb6c5bb427780e6 0x58410482f31242 0xd40e184f486a7) (w 0x237c2b6832303b6 0x23dc30283e11442 0x4ec0a9815102c6 0x4dc6f7801b06a6))) (q (q (w 0x824179803918f6 0xd4e039816101ca 0xc4c2eb83051335 0x9dc1a94313873a) (w 0x313c05580a70246 0xa9c1898039043e 0x874104839d05e6 0x4dc0bd8c7b00e2)) (q (w 0x6c01e80e500e6 0x2ae0d381611bde 0x224425e85670cf9 0x1d3419f8e510247) (w 0xe405586fb0eb6 0x1c410e820905e6 0x4dc0bd81a718f6 0x6c01e80e500e6)))) (q (q (q (w 0xef2055c1611bde 0x82405582bf06b2 0x69c63d8071043a 0x58401e839d0036) (w 0x4dc0398def01ca 0x8760d580ab82f6 0x12a210fc5670a01 0xb6418282430a52)) (q (w 0xbcc10e8a2909f6 0x8760b0803d073a 0xef4198820f04c9 0x87410482bb0a0a) (w 0x58401e839d0036 0x31ec03981371bde 0x35dc281420f81ca 0xc14514421d8576))) (q (q (w 0x87410486bb18b2 0x5841ce820f00e2 0x175a107c0731bde 0x28a416c852915aa) (w 0xe74153821b0356 0x2ac0728161007a 0x2ae039859d041e 0x13dc25c85b91059)) (q (w 0x76c27a88810cfa 0x36ac1f086050c02 0x6ae2568a5314e2 0x1c6c0ca821f1119) (w 0x6ac37d875b0e9a 0x1cc00d8a2900e2 0xe417f8331026e 0x283c293813b05e6)))))) (q (q (q (q (q (w 0x2f744bc80650782 0x37bc5038c7b0452 0xe7405583bf01ca 0xc4c2964073807a) (w 0x13c401b80ab8a76 0x8240fc82c505e6 0x6a46278def041a 0xe740b08655077e)) (q (w 0x3ada072c073007a 0x4de27a83cf122a 0x4dc09483ff07bd 0x30c2a784f5079e) (w 0x2ac66283830606 0xaec10482f30b52 0x313c48d8def05da 0x19541df80e5034a))) (q (q (w 0x1cc01e839d02c2 0x16a41f884f48157 0x22f422187568253 0x14d209bc2230a52) (w 0x2e3409b8b3f1c76 0x6ae09d813918e2 0x6ac662830b165d 0x4da094c1290b3a)) (q (w 0x2cfc09bcc71171a 0xf6c2a189a5038e 0x4a609d81390252 0xc9c0328137141d) (w 0x4ec14481390252 0x19616282191c62 0x246c3af85d10b8d 0xefc0d482c50432)))) (q (q (q (w 0x1954627803d073a 0xf7a094c16100e6 0x246c6f785a9122a 0x43a09bc00b073a) (w 0x8641c181370ba2 0x1940058129058a 0x5ec0d481a501ca 0xefc0558def189e)) (q (w 0xf41ce81610caa 0x3a7c29a410f80e6 0xa9a087c39d021e 0x43c6628b2f0aea) (w 0x37bc032800b0252 0x6940d4817b189e 0x58432a83bf01ca 0x2ac039803d073a))) (q (q (w 0x3742ba8b4a80cb 0x2ac6608cc48157 0x5846f780650bae 0x1d32032c03d073a) (w 0x3a425d86eb1e02 0x10242188687026a 0x3cb44608b8d16a6 0xc4471882230f42)) (q (w 0x246c2eb8bc9061e 0x5ec62782890272 0x19541df81a50352 0x1cc01e839d02c2) (w 0x14ec293821a8157 0x1b2c4d084eb0156 0x6a4032857d099a 0xe740b08655077e))))) (q (q (q (q (w 0x272032c073007a 0x2ae36f80fd171a 0x1d5c3a68ed3056d 0x39656b82230db2) (w 0x4e46f783bb0155 0x18ca055cad70446 0x37bc05587bf0d2a 0x2ae56b82230272)) (q (w 0x1ed437580fd1e01 0x4e46f780e50156 0x2ae56b82230512 0xbcc1828c590485) (w 0x2b5c49080ab170a 0x5ec0d481a500ca 0x1cc32a8c4f077e 0xe7448d803d02c2))) (q (q (w 0xd8a032cdef0036 0x1ce3df86f300ee 0x2ae1e383c91a41 0x13746f540e591b2) (w 0x4a62b781f4821f 0x2cea09bc2ff0779 0x15cc01c4161857e 0x83e03a8ec48357)) (q (w 0x8666f78c971841 0x207a10dc4410a7d 0x2d8c10ec0fd13e6 0x186c37b87f110a6) (w 0x9fc04480631766 0xe34550880f050e 0x11143ad8389071e 0x282c3e18841161e)))) (q (q (q (w 0x90e47f8eee843f 0x1bdc39c817f043a 0x834141895300c6 0x1d6c10f81db03fa) (w 0x1f0c5878841088a 0x141c682cd1416 0x2ec467f8ebe82ff 0x87e144827e843b)) (q (w 0x7ac132c3a1197d 0x231407e898c83d7 0x7ac13e821f00de 0xe3c50587c3161e) (w 0x28c44c641eb8712 0x192461f86010136 0xa2413083b1197e 0x1f0c3ad838f03d6))) (q (q (w 0x15545058b0f0712 0x210410e875b0fe2 0x274a0f5c389161e 0x275465f421d8126) (w 0x22dc0f58093043a 0xe34587838902fe 0x1a8c01b417f901e 0x269c01b41eb83e6)) (q (w 0x1bdc0c584410ef2 0x16c3ad81eb011a 0x1fc45ce821f10a6 0xe3c3c08def03e6) (w 0x1c0bf89a11082 0x2cfc353405b8712 0x1754297405b80b6 0x16c0bf89a1006e)))))))) (q (q (q (q (w 0x16c2ee803680b7 0x16e1c6817f1342 0x5fe58782650711 0x7ae54c851d01a9) (w 0x2c3c7888bf5197d 0x8ec0bf421d8476 0x15842d2878082ff 0x180c1a4882c843f)) (q (w 0x24c4198b5908ca 0x2c3c1c6880f043e 0x167410e806f0712 0x258c429844103da) (w 0x16c59e82a90dee 0x1b9a0bfc23b02fe 0x16c2ce817f0b4a 0x3b40a1417f8476))) (q (q (w 0x4d435987190c16 0x13dc429840b1722 0x13d426580648287 0xa2462c87e70286) (w 0x1bdc211880f19aa 0xc0c0e787c31e3e 0x2d2c11d859d13fe 0x50e3ad859d0b4a)) (q (w 0x210430d8c9118b1 0x203c0bf837f19aa 0x30c418987e6843b 0xdfc11d89a113fe) (w 0x2a6456980d4843f 0xb745d987f10316 0x210410e8853043e 0xdfc66a80dd0276)))) (q (q (w 0x1bdc3ad880f02fe 0x62c59b8c3081ab 0x2e743f889a110a6 0x50c06a8def19c2) (w 0xbc012875b0dee 0x1a9c13d8093011a 0x21041bf80dd19aa 0x5fc02f813b101e)) (q (w 0x62c364402f8476 0xc045d880d58fe2 0x2542b08aa50512 0x203c420806f0eb6) (w 0xe3c0bf805f0276 0x1bdc11d802f070a 0x12b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,5387097863744825712655),(13,14362787926),(14,589388002770738417019819339684221330645021),(15,15704932439),(16,71946493676246668789299004826024402958),(17,132506923434160),(23,74962071628093200675233912),(27,1982698),(28,1982578),(30,117660697714863),(32,1058470170803470504),(35,2039994),(36,65592158570734187537571974),(39,747805852612901954708832616486),(44,62870636648581769416777864),(45,74961887160650264221007992),(50,14362878139),(51,9150666050926625734753),(53,188572754444320),(56,963870386419859479),(57,4868347812305910135883642096189487),(74,5030631863955763020530707158130808),(76,7932924206644854997131),(77,1116971880478400527),(78,14508844018487257410486286),(79,100616522227758),(80,842273747377578119),(82,277330306792439746886575341625),(85,183622938517535),(86,475422173651504823404653019272),(87,7674566190327676354696),(89,124807254859944),(90,1916979),(91,62871263855890825760309384),(93,118210385412143),(94,849263441162063704976221536281),(96,614091408390024405217566900368),(97,129754922918058),(98,8376917447770183825685918350065698),(99,282270278373146871828672757766),(100,34155733405747540530479118),(101,91282570260406197513740302),(102,1085496717980688559),(103,92919940833326),(106,5030512986950688265082026258997262),(107,8671010148973494280327),(108,123323051687096784127180818),(109,36574286124865179208646681),(111,237502095695904),(113,1035928528602734689),(114,233650717581343),(117,72846525437937515333279914),(119,1094506666551419061),(121,11437526291493953937430),(128,129207046324394),(130,72845750530553640075468945),(133,12886081569),(135,134702188298408),(137,8670811988390866796691),(145,20106906153538239719257918478580187158),(146,1917106),(147,1026919683100868776),(148,136895842115635),(152,7969808679346279465096),(155,869298094323687600),(156,1425454),(162,103371643899063401802555474),(170,13087752350),(171,47688082829924539403196348378600677402),(172,1917143),(176,1085473625417703569),(181,1917111),(182,72544035498885960337907759),(183,106114483224721),(190,36572035410387666330664985),(191,9150643509288452178040),(194,1892466),(198,72544035498902456233623639),(201,52780920479769),(203,183628039012422),(206,58035339139943329654644769),(213,16443531378),(215,2040042),(217,80273610948643),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,15237960912789815353375),(227,873791246241448070),(228,1117024663345430617),(229,3813556026193075980536481566605326),(236,8412526041763293757582),(238,7084369466306188484638),(241,2089335797133173826439968242941962),(242,86867928686625),(243,1080966171660525626),(244,15704997916),(245,34156102300096618075209745),(247,15704997921),(250,2039922),(252,1035927981531660455),(253,1080966727188471920),(254,1035927981128999046),(255,1035927981531652230),(257,2271889873847502041422045460684834),(258,3579060207452397428761),(259,100067303481398),(260,869297544500707496),(261,103366736637258796590440470),(263,12322934004626560901137),(265,128104850071694),(268,7121253957695216934927),(269,4169428079252425007121),(274,968376734893416593),(275,2170465435547780508135207559380998),(276,15839207605),(277,1085469777194246313),(278,72844938756699913473695889),(279,10994736881380184383498),(281,716156462586454049),(282,83567246057496),(288,132506922688573),(289,16624574865262902214049809),(290,1053937981860438154),(291,74962403921718345767469234),(292,1053944579064422538),(296,111229846284081118363385904),(297,1116992773347090489),(302,579418808948415062281202778248),(305,6288141257870824840332470433357874),(307,15905955978),(308,136351925076083),(310,2398324453952106733582),(320,1761394),(332,96722736381154319414001696),(333,8855256894083166822423),(337,118207700803608),(353,8855301948225745174700),(355,1080943082922696719),(356,1072112596985051201050039861270),(359,14362820694),(362,475401317061282446333024804878),(363,11289920815357093109778),(364,8929188013058972672159),(367,1094503914953367616),(371,837769598330101906),(372,1089971177462849682),(373,9150548929847785488473),(374,16712081601),(378,4464634536726639345696),(380,648596970684858415),(382,1116979578671136801),(388,614090803521047506708350033967),(395,1085495067505189009),(402,124806650757288),(403,1121499673859096746),(404,9150449853955188408377),(405,2398328957002448101393),(406,9150670557827942711496),(407,37886791143605540932545076570524688534),(416,269902968788146322503121567778),(418,3123790691585283222595255853645855),(420,7748326118632309653518),(421,1117025762857664601),(422,128658229903540),(423,126456320385126),(424,105563720261665),(426,277330306866150144393750085666),(427,31133418919791599013773329),(435,103371643899066700337438802),(440,1072087206259336866963938205728),(448,7158187983745028841627),(457,34155954870290006558785568),(474,106115422896298),(492,12618117929805699014681),(494,122114716163302961300955206),(497,4103500470843171170172291728889250162424479778),(499,226506979418144),(500,1085497268072161425),(505,126458200121478),(506,15704997955),(507,1094476972153380953),(508,297137347494756763937762803746),(514,12618036865013211652127),(522,1945621565987807264),(525,1486246156249423882),(527,9187568535829147361433),(528,1040427732599685255),(529,1058448728514551943),(530,1058448728716075162),(538,15053052125886106181698),(540,436896997509955606),(541,1121523863584678041),(545,581900130225930512271197724686),(546,8412557569709665673355),(552,155185875094005305429377068496044394020887),(553,129207783759947),(554,73148682898672905106964619),(555,1522279351851835410),(559,133055269986450),(562,1089987120515678387),(563,1892459),(566,7748069404104479465486),(575,9150675034486515089581),(576,279804675602951931468911493151),(582,15054083459546891345990),(591,12618117938603604238358),(595,3837386685927330725902),(596,134156257861819),(598,86871619411999),(607,299615645461932312132623532057),(609,837768498281513075),(610,194621209395299),(611,601709890642776143012215996550),(612,8412584595705812050080),(613,1859799),(615,125903880405126),(617,1639370194860736556),(618,7084207325725359611937),(630,113643491678320666228826199),(631,132506923598000),(633,109413622153383),(637,103366643761311),(639,8412584594056007590023),(645,8966135548799899549850),(646,9150422813657874776121),(648,1117024664621465768),(649,36574175471421786637598734),(650,16624574905798597462450198),(653,61056436167810351817744416),(658,71032878224385271357874344),(670,1085496717980688557),(680,508960089173131278),(686,15237537589268316872726),(688,86871284777103),(691,1022573837773095336522956595222),(708,9150449851754554531870),(709,9150666030035837517881),(713,136355885498548),(726,614090803521092542702476001312),(728,100614307520609),(733,824254950284402785),(736,36574175471427282517827601),(738,41210936217137444710276021427191939102),(748,14351864145614343323654),(750,129207784300683),(751,14315123789751604543522),(753,14942159955973048975366),(754,15089733908562725388294),(756,1504281447962853390),(757,34155991687204313848086545),(760,750248187656341085507639566350),(761,1080950779504091151),(762,968361891486376071),(764,56523997470041351514079371),(765,3547417),(766,1116958682647896093),(767,15704891488),(768,3383583),(772,3514655),(773,3547423),(774,14647165183078376472610),(775,217710953578554),(776,107295856132375647535620130),(777,963869287847886934),(778,36574175471427282517884953),(779,56221507693169416856551482),(780,3186987),(781,8892357563211104788655),(782,15772180650),(783,3252579),(786,1360122824748253201),(788,3481903),(790,34155991687194967395319822),(791,3186995),(792,14315123807345938333762),(794,869282149592932502),(795,1589801458478759958),(796,11806461178467179749408),(797,299601136580997818180438376462),(798,1116992767508553756),(800,3547447),(801,1099011915513290899),(802,13872496542762075086873),(803,711649014735487006),(808,3547457),(809,36572404390318332344270870),(810,869297544836251801),(811,36574286156395326617550880),(812,15052993570294320398402),(813,36574175471417937675730958),(815,129205704024239),(817,1860048775021150278),(819,2951812335760220307470),(820,3514703),(822,4317051569790614134802),(824,3383639),(825,3449175),(827,3514711),(829,1035908187906162790),(833,864778550032515136),(837,1080944184179867760),(838,80273610948636),(839,1121502422638174368),(841,467997858884264306003884032134),(843,31435871654542306642878486),(846,11437373171306787553299),(847,7626953570371634206016490371997718),(849,1058448728514674830),(851,1116972981198831736),(854,117570471175457090184601610),(855,4169401058205423108110),(858,3383667),(859,61056435924611024069853206),(861,15705006261),(862,1053922586415644778),(865,3449191),(869,2040035),(870,1859767),(871,106394622747093496196890656),(872,105563317084184),(873,115462278439051),(875,83572548182049),(877,122408203798455938494070850),(878,134156593365165),(883,8929066404873044705419),(886,131953878524016),(892,450657930411919904025178538010),(901,8296213649545309759541139105619982),(910,11806208973589243494429),(911,8670987639222433071242),(916,31133418915257762749530129),(917,106115221594145),(926,8633918497494601515146),(927,1121528809910419486),(942,134156190752941),(943,1121521666105032857),(945,450658537199416747288189943862),(947,837749804301860922),(949,864771402066083904),(951,1445717610041311280),(952,65288783422201560281792648),(953,237501021814816),(955,7121253952754528550958),(960,1089975025887764626),(962,2730433392477196206094),(966,10588822942266880737311),(972,8486322025257252274310),(975,34156139337730741036646417),(976,1117025214511390934),(977,1860035030454779974),(978,8855279415932480438384),(980,9150427321111833264248),(985,5903674256201889136668),(997,1117010367815032890),(1000,837768498281513018),(1011,1080969475833340048),(1021,1053937981860438159),(1025,8966171567698360754240),(1027,1058448728715903022),(1033,819717810183266358),(1035,968380033428308121),(1048,1035926881885814886),(1061,103371053621237204633706521),(1069,1504264404458881094),(1071,4169401045560368422944),(1072,125358889902274),(1073,129207985717422),(1074,11142342353119804121105),(1075,3383655),(1076,2629919),(1077,19647258430245742634549270),(1078,132504104575136),(1079,31435871654537908059422734),(1080,1117019159009239136),(1081,1117019161626460249),(1082,19647258394225192691089440),(1083,12987624852550708895776),(1084,279794095989347741577211330592),(1085,2941215),(1086,19647110820264355939172366),(1087,7121280982050149761170),(1088,3449209),(1089,299615645461891771489036132384),(1090,102266796138550),(1092,1026940026482081945),(1093,3383599),(1094,4464634536726706454560),(1096,36574286124865180886564896),(1097,128655411011631),(1098,2892063),(1101,170980568399904),(1102,36573843430029008950460454),(1104,3481959),(1105,4169450593403546238990),(1107,11142297321521979711530),(1109,11806425149669892284448),(1110,1292558934397468686),(1111,1080969471201878075),(1112,15839617219),(1113,12987016787981636935697),(1115,8965991420966902775942),(1116,968374535870169230),(1117,11437526296992653131814),(1118,14508844018487257410519054),(1120,132506923630800),(1121,132506923581642),(1122,19647258394216945615552526),(1123,2941271),(1124,968361891486441614),(1126,963850593868234838),(1127,134706483388570),(1129,3514721),(1130,2892097),(1132,3481935),(1134,2744623),(1135,3449143),(1138,80273610948704),(1140,3383607),(1142,11843201539279130247199),(1143,11142342363015744405542),(1144,2810167),(1145,16926990828142991851642902),(1146,2810143),(1147,26599578080260235488083990),(1148,3088727),(1150,151046518514938761147261861910),(1151,1292563332980850710),(1152,819735405792378934),(1154,3547439),(1157,106114617548960),(1158,1089973926376087722),(1159,1117010367546597430),(1160,3579064714900986707990),(1161,1116998272918749241),(1162,8560329705973458714759),(1163,12684796050),(1165,1876156),(1166,87971601784979),(1167,842261101920067731),(1168,106115422896282),(1171,3579064702805016444960),(1172,102815008735374),(1174,1058448728581857446),(1175,842269348257251467),(1176,1062978718233223343),(1178,19647258394225192422604814),(1180,9150301218122102784120),(1181,3383631),(1183,1121502421899804825),(1185,2730433400723600564246),(1186,102266796073014),(1187,581900129672843494267743715462),(1189,13208413754460270542886),(1190,19647110820264355939139598),(1191,12080865429),(1192,1466517),(1194,14508844000472858901004302),(1195,9150670557827942449320),(1196,1058442681200550027),(1197,1035930179480633371),(1198,869290946692645017),(1199,9150269686871960772624),(1200,3481969),(1201,1085494515534741673),(1205,7084382987553988771984),(1206,1035929631336022183),(1211,12987624852548561412128),(1212,102816753819802),(1214,16624574905800796888285198),(1216,13872496542762679066649),(1219,8053899350),(1220,16710942806),(1225,19647258394225192691040270),(1227,1116976274834137143),(1228,1085496716772778129),(1230,87421509361679),(1231,13208332681418425950255),(1232,16242229475),(1233,118211057238167),(1237,9150310227517561577527),(1238,132506990280848),(1241,19647110820272602343530518),(1242,65289410679054060817121415),(1243,132506923581610),(1245,16710811702),(1246,1116999922856960055),(1247,6862972516324592582815),(1248,123616539322239865447612450),(1249,596758433233301074223644999712),(1250,132506923434153),(1251,118211057508499),(1252,128653599170707),(1254,279794095952431733781381193750),(1255,19647258430258388293386262),(1256,87971601694743),(1259,123616834470152191827386402),(1265,1085497268072218825),(1266,1597594),(1268,1693488158186602552),(1271,74962330125735402235445422),(1273,133605092835482),(1274,87421241942158),(1277,10551929453569168900127),(1279,8929070911221921120426),(1280,106115020226720),(1282,14206428078128464511811598),(1284,720663361889640587),(1285,1094477526070542490),(1288,34154552733070276633559054),(1291,1585320400987095065),(1292,36572404367797585294180384),(1293,19647110851799450076315670),(1298,1657421977235554384),(1299,16926990841650492131688462),(1300,103366643826847),(1301,8670992143371883397274),(1304,10551929453568162258958),(1306,29319698144468883111936022),(1308,1292586425275514912),(1309,29319698112917294823981070),(1311,10551803340134145040406),(1312,968361341327909006),(1313,193521630584864),(1314,1085468127255675049),(1315,3579064711052293357600),(1316,1396214294534086678),(1318,16926990841650492131721238),(1319,29319698112917294823981078),(1320,1657386792527921249),(1322,8966176068551893532811),(1325,1089988771125354635),(1326,102265185525790),(1327,869297543158374545),(1328,29319698004843549425926166),(1329,1950076232918024206),(1330,36574175493948582075834438),(1331,4169450606599229603920),(1333,4169450606599229489222),(1334,15704998003),(1335,1540287703315832914),(1336,10551929453568162258970),(1337,8929066404872709161106),(1338,13208413754460270772294),(1341,1085496718115152066),(1342,1589806406348177440),(1343,184174707867680),(1346,11437373169657520209951),(1347,851282596369686674),(1348,36573843362462369485094944),(1349,98417029406867),(1350,12322934004627232448586),(1351,851278747542053002),(1352,87971601760395),(1355,96718234826095207838384153),(1356,4169297444625050714129),(1357,13577312603837364265008),(1361,4169450606599229603872),(1362,7158129430352400441490),(1363,1020120928945452853645846184016),(1364,72542670448848202592682128),(1366,14362001441),(1368,3579064702805016444957),(1369,111229846392185101606518864),(1372,12323911287394498347078),(1374,132506990485680),(1376,1012735900393173226457181380626),(1379,176478126538784),(1380,3579064702805016510496),(1381,12987052816778589241376),(1383,102815075917974),(1386,16645005491),(1387,106115422830746),(1389,3579028655864109285398),(1390,8412584595705744941216),(1392,5718823967707441127438),(1394,824246703410593939),(1396,133606502006965),(1397,1103488024195801248),(1398,1062955627549466784),(1400,34156139337718097458356256),(1401,463043376060961994285355622414),(1402,235852828254240),(1404,5030631862445675805811126671048840),(1405,1094503917571096746),(1406,869290946491195534),(1407,1058448728715944075),(1408,544988885588344857),(1409,1445681871819456526),(1410,188030850195478),(1411,74960116241692341310070841),(1412,122105197422654854925770786),(1413,115462278439071),(1415,102816485294234),(1416,819754099772031030),(1417,1058449279075737739),(1418,1040428282691068039),(1419,1085463728873529489),(1420,1058449279075868826),(1421,87421443268750),(1422,1085463728604979342),(1423,596758130263976412567315087392),(1426,11677196303),(1427,3579064711052293046286),(1428,869291496448450713),(1429,106114214731921),(1430,106115020095641),(1431,1099010266178748588),(1432,130568453148416927244681254),(1433,26297162157928485549760526),(1434,36574175471422335722389542),(1436,127243907148985244444270679),(1437,869295894964723857),(1438,1040428282691272873),(1439,103366643761299),(1440,297137347494716231541116469282),(1441,869296444452053046),(1442,1616854395612930118),(1443,86871083065377),(1444,1067455927970775194),(1445,1103514961828012178),(1448,1117025214175502509),(1450,1855545175863590960),(1451,118208171499662),(1452,873796744135131270),(1453,118208238706835),(1455,6789163015433742393479),(1456,7158124910807975280774),(1457,4169256927621567135761),(1458,11806208973588706598929),(1460,968376734960574611),(1461,8855274904080005603375),(1462,11031603344631304355874),(1464,31133418919791600020480025),(1466,34154552751084675411476494),(1467,1089988771125084306),(1470,963870386017198219),(1473,1035927976296177703),(1474,8892357570357997478059),(1475,87421510402063),(1478,86871082655759),(1479,1504258906229702670),(1482,8855401009271242760281),(1486,596756014607177867081553363110),(1487,26296202859679909463449614),(1488,1504264404458881038),(1489,1945617167941189646),(1490,100954161410866409458188302),(1491,34155991790804699544371238),(1492,864777994169081871),(1493,131953879081072),(1499,102816283967647),(1500,788217906391597191),(1501,788217906391621767),(1502,8412526042313250930856),(1503,105563720712225),(1506,1035914781552861214),(1507,810742502202261534),(1508,1117025764334076084),(1509,864790096045736000),(1511,7084337941660231131200),(1513,873801694353555615),(1514,7084391984856363483200),(1515,111063292403859),(1516,1035945574924869696),(1520,1117025764266959021),(1521,87421443252359),(1524,128656954572938),(1525,1053940729431351434),(1527,579414578187675272742492520582),(1528,129207784399021),(1529,129207784300717),(1530,842269349196808334),(1531,716157561896435770),(1532,1585329197751664672),(1533,8855301933373747224606),(1534,36574175471427282584936465),(1535,176476985573390),(1536,132506923630768),(1537,788217355763310608),(1538,132504171815088),(1540,968370137823658119),(1543,9187505475537685807239),(1544,968370137823649937),(1545,73146948904731627220058258),(1547,1080981568514555993),(1549,136905507045564),(1550,31133418919791602235080726),(1558,74961887183172657987985472),(1559,55617118610871343442477204),(1560,1058470170803527855),(1566,792729753027223687),(1569,102264246001680),(1570,1035914782559297551),(1572,13577348635934797389872),(1574,8892141388778314014750),(1575,106115422945456),(1576,64684246680382504472526987),(1577,136905036882101),(1580,134156593750204),(1582,1085492868549197969),(1583,31133049948863736691679246),(1585,15975173134247602159645),(1588,117657945710681),(1589,136349643120727),(1590,12322888965331752443921),(1591,5829855740962542395422),(1592,16107307089),(1593,7969714099905612628104),(1594,13208337187767973240879),(1595,36573843430029010091311142),(1596,873790147602374790),(1597,136353804386393),(1601,57128054056024804384047118),(1602,96768768655499),(1603,1116998272919207993),(1604,127004197142558),(1606,842269899086880907),(1609,1080963972637270070),(1611,7121262966551994310710),(1612,1288055334098952214),(1614,1062978719843836079),(1615,58034896418080613427060769),(1616,129205167022126),(1617,132506520658095),(1620,96768768458791),(1621,16241942714),(1622,8892195431967533416464),(1623,864744459064320025),(1625,12322934004627232448526),(1626,86869002559518),(1627,7121294487350735519774),(1628,824246703410593945),(1629,8892389113697733558444),(1633,103366643605651),(1635,34155733468816078933450784),(1636,1117025764669620397),(1638,8412557571359201657000),(1639,1026919682631073959),(1641,13872496542763753201720),(1643,869295894763282465),(1644,7896044216647773003834),(1645,129206710657163),(1647,87971601719435),(1651,436889848939544593),(1652,1504264402646474766),(1653,842260551761551505),(1655,7158178970498392998043),(1656,1612345298024849446),(1657,102816485359770),(1660,1053941280395296874),(1661,846779546028318867),(1662,1026919682631098536),(1667,31131869222130632009891854),(1668,98967590600800),(1669,5387097863744826122273),(1670,6641602578040524382241),(1671,96768164479022),(1672,810742502202146832),(1674,1585329197751205905),(1676,2951812344557387202574),(1677,9150620988537844391975),(1678,1094476967924981783),(1679,4169401035662884593686),(1680,1504242962169978911),(1681,12322888959833321889823),(1683,7158129427602614665262),(1688,86867861430287),(1689,12618009843414642122777),(1690,11806425149670160719904),(1692,26296202859679909463449626),(1694,1771099121151472033814),(1695,1080969473349263407),(1696,869298093920878737),(1698,111613383762090),(1705,123617129618052973334986786),(1707,62871559003796005113151628),(1708,788217906391629969),(1720,13208332681419566800943),(1729,176479200354336),(1730,36574175471427282584993817),(1731,8597218666330316988586),(1732,2398342468351690014751),(1733,6973707025061889966239),(1735,1585333595798167584),(1736,16175112241),(1739,26296534923593984359268377),(1741,819741997224288271),(1743,12886196257),(1745,75263602025642968384438417),(1747,8892357563211104788625),(1749,16926990787607296603275286),(1753,2398346971401226027025),(1755,9150404794861318774800),(1756,792356585258722879859044245536),(1757,15906463915),(1758,13577312604388260847663),(1759,132506923376816),(1760,129758144053387),(1763,11806425149670160793647),(1764,1080969470195408960),(1765,96723215973969593341706272),(1768,4169450602748791087136),(1769,508966138500882464),(1770,788217356233130129),(1771,508963939007463456),(1772,4169401045560099987488),(1773,11806208971939774726173),(1776,36573585103541737923993632),(1780,15369371760),(1782,1053944577185104006),(1783,1581239),(1785,79171347292193),(1787,767579650770084912868771586086),(1788,113643491624268673533354039),(1789,98967590600732),(1791,1080962878159519856),(1792,129205704016046),(1794,1085463728806281351),(1795,105565599457344),(1796,1026919682966642856),(1797,837722860897443871),(1799,133053390389264),(1801,133057081778349),(1803,58337533795946528882434106),(1805,108203325476538537428312111),(1806,124807523311784),(1808,136355146842232),(1809,128655343992862),(1813,128655343878160),(1814,128655344189494),(1815,15704997984),(1816,1080963428250927248),(1817,837756396002205711),(1819,10604380193),(1820,237499880914958),(1821,1058457524204880006),(1822,824246703410520199),(1824,869297544030847121),(1827,7084337941660768075926),(1829,86871619936289),(1830,1085496718316282025),(1832,1080950778497736734),(1833,128655343943704),(1835,128658297012326),(1838,1080990361923018823),(1839,31133418919791602235424800),(1840,133053390503966),(1841,9150422813660022513722),(1843,128655746875456),(1844,869298093786652817),(1847,106114483216529),(1848,8486367031562886520896),(1849,132506923581595),(1851,1080947480969617441),(1854,102264782872600),(1858,34155733468806181718056982),(1859,8855473083357954695207),(1860,1058470170803527819),(1864,1117025764267008173),(1867,12359863518272464486432),(1868,72542633375177580191539238),(1869,1116971880478531599),(1872,968380033428299918),(1873,1504255606821888014),(1875,31131906138136776894832665),(1876,7158160953350030549130),(1879,131948912058401),(1880,5608467799828595482657),(1881,12483190880),(1893,7158178974346951868550),(1895,8855473062466562695215),(1899,58639839069354975732777094),(1901,1121528814205796521),(1904,96768432914478),(1907,8560262142083443318919),(1908,4665484102188652763256395961466894),(1909,8486322025807343861928),(1911,1288047087694561297),(1913,716156463458951214),(1928,1058448728514699406),(1933,1085462078800461854),(1934,9187505471138766872729),(1938,93469629595694),(1939,7084369463005371957271),(1940,1058448727910498350),(1941,15839289450),(1949,8782530966338704686193726175051807),(1955,34154552733070276901994527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576214 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9a0a1c0930f51 0x17c04a808d02a2 0x33ba04ac17f0286 0x5fc11d880f0562) (w 0xabc06a418b812a 0x1bdc2b08aa50512 0x203c03780950316 0xbc1c2838f0276)) (q (w 0x5fc0a1875b0476 0x2565f58a28805f 0x50c04a837d0249 0x24404986a7005e) (w 0x2fa40708bb6812b 0x1a9c0178143012a 0xda04ac0910126 0x340038125116e))) (q (q (w 0x50e017880f01ab 0x22604680890d4d 0x5fe017815900c9 0xda0c5c02f02b1) (w 0xe0c677421d805e 0x214c09286bb0c36 0x203c420813b03d6 0x15fc5f441eb909e)) (q (w 0x33a210fc61b190a 0xa7c5b1820f07c6 0x236410f88530882 0xcdc19981db12c2) (w 0x28c45cf82430c0e 0xb3417187c301fa 0x21043c581250d76 0x62c40f821d03d6)))) (q (q (q (w 0x1bdc17e817f0fe2 0xbc03781430112 0x13a2044c0950eb6 0x6d44be409590f6) (w 0x1b820a1c1b70372 0xe943e880770572 0xae4104417f873a 0x1b820c5cb8d0566)) (q (w 0x6e67198077034e 0x3a6a0f5ce0909f5 0x1bac37986150b32 0x168c03b86d50dde) (w 0x6940f582bb00ca 0x62c0bd8219034e 0x62e0bf891b0372 0x8240f58e411719))) (q (q (w 0x385a0f5c3bf042a 0x38cc03b86e11cd2 0x246c0c581eb02fe 0x2143a4417f82fe) (w 0x7ae34780468317 0x6e410ac59900c9 0x7ae01c81eb0b96 0x5d40a780771c1d)) (q (w 0xda10ccb8d00de 0x257c36a849d163e 0x37bc03b86df0dd6 0x8640bd83b7034a) (w 0x9ac5c68e311d36 0x168c032421983d6 0x18543a98e61043b 0x2143ab875b0df6))))) (q (q (q (q (w 0x87e6988def1b36 0x87a121cc6f0eb5 0x7ac0bd81a70352 0xe20f5c219057e) (w 0x168401c421988b2 0x99616e8038843f 0x164a13bc5830071 0x22dc01c427b8abe)) (q (w 0xa0e2c0803884fb 0xba2143c57b0071 0x157c22f42a78abe 0xade22e80388567) (w 0xe2162c57f0071 0x157c2d442dd8af2 0xba62ba803885c7 0xe2172c2e50071))) (q (q (w 0x157c4d042f393e6 0xbfe52a803885fb 0x304a180c55f0dcd 0x157c5f043038abe) (w 0xc3e2af8cc88617 0x2f22188cc1b0071 0x347401c43138abe 0xd6657d803886a7)) (q (w 0x3a421aec55f13fd 0x157c709435f8abe 0xdae2af89ee86c7 0x296a1a5c55f0695) (w 0x157c3c0437b8abe 0xe66505803886ff 0x2d2a123c2470071 0x157c23f439b8abe)))) (q (q (q (w 0xeee46780388773 0x107a1e7c55f08a9 0x157c53943db8abe 0xde2af803687c7) (w 0x24321f5c50b0071 0x157c5bb43ef8abe 0xfde1fb803887e3 0x32aa1ffc6430071)) (q (w 0xb7c01c44078abe 0x1026401803885bf 0xe2060c55f0181 0x157c232440b898e) (w 0xb662af82d8883f 0xe2213cae90071 0x157c0f5403981de 0x7ae6db86e281df))) (q (q (w 0xa2414a8dbf10a5 0x11660a78c0888ab 0x102a10cc21917d1 0x117611d865f07c6) (w 0x81a22fc5a71201 0x117c00a80d50226 0x3272089c14f08b2 0x168c17e845f8baa)) (q (w 0x5406a840b1632 0x862230c14f08b2 0xc54230845d006e 0x44e0a784590226) (w 0x26449780910bf1 0x1e6204cc14f0226 0x44e0028091047a 0x152210cc8ff02d1)))))) (q (q (q (q (q (w 0x291a1fcc54b07f2 0x60c3aa4459887a 0x654390445d8e66 0x325a230c7010f6a) (w 0x2d0c59d83bf0746 0x6643da44659cde 0x11840bd84650dbe 0x11960cd87b488c3)) (q (w 0x1d02234c1830f69 0x11943d6846908c2 0x22c48044618e42 0xc1c1b44465810e) (w 0x1f3419482f4860f 0x6ac2eb43698fb6 0xf7c2a08abd04c2 0x2b5400f446983aa))) (q (q (w 0x382413089b70bae 0x15040ea81cd03a6 0x150418a801b157a 0xa0423481d507be) (w 0x9dc1d08a8688d3 0x541e983d50dba 0x3cac2e687c884ef 0x26f46cf82f488ff)) (q (w 0x161423f80651616 0x1fe4140801b04ee 0x11a41e983d1101e 0x9de0fa8541062a) (w 0xbf401b853d008d 0xda234c59704ee 0xe8417e8b5106d6 0x11fe13b8469061e)))) (q (q (q (w 0x14ba243c03704ed 0x11fc2ab848709d6 0x11a4187826104b6 0x1ce2187c54104ee) (w 0x1f32234c7f10bfa 0x11fe3e287230336 0x121e0e682311dd5 0x1cba24ac2af09dd)) (q (w 0x126e41187510306 0x31741ef8043016d 0x5403680b7857e 0x38dc24d84ad001a) (w 0x367c6f78461061e 0x1d3405b8e4a8947 0xc3c24d806d0946 0x367c71b8def08c2))) (q (q (w 0x3a251c015001a 0x162007c35b06c2 0x31741ef80b70086 0x126c3a4874d1c96) (w 0xc3c0bd8e37057e 0x1666cf8def08c2 0x1a32007c00f0785 0x2da252c8e50306)) (q (w 0x3c03684a50016 0x11841878059095a 0x38dc24d8def057e 0x3e251817b1b3e) (w 0x64a02cc15b0959 0x32bc3f140b7833e 0x1d3205bc6d1016e 0x172c39141939c96))))) (q (q (q (q (w 0x12b60ca80650947 0x12b42fa8b5b0d19 0x1640c9817b19be 0x3aca256c195016e) (w 0x12b405b84b580ca 0x337c5ad88e4898f 0x12b426384cd8bea 0x12b602c819302f6)) (q (w 0x12b415180651cf9 0x64439644ad816e 0x131e36b86eb0e1a 0xee432a44ad895a) (w 0x1f341ce83bf0b32 0x5ec25a85cb1bde 0x85c02443b9895a 0x253c09781330466))) (q (q (w 0x42c0bd810d0c6a 0x6646fd40499c6e 0x53468541339a22 0x5ec4a7812f0206) (w 0x342c03184b2825f 0x18d40ba81030566 0x4cc5af8217025e 0xf0c1d283a30092)) (q (w 0xee4256817b077e 0x1b82024c10b1c6e 0x1bc2097c7230332 0xda10bc7330332) (w 0xd941ad813306be 0x42c1dc804906c2 0x1fec0ba4049895a 0x52c1808aff07c6)))) (q (q (q (w 0x25741d18d088467 0x3aca159cd411216 0x128c0bd8a5f0306 0x32da1dcc17b14be) (w 0x128e6a0890b12ba 0x367c52f83b914b9 0xee602484ad02f6 0x20943f4819b0e61)) (q (w 0x104c05d83f0896b 0x53c1f182231a32 0x1fac16a801a89b3 0x1bc26c82df0502) (w 0x2f3c3c985451a7e 0x1eb404586e30882 0x1fa428987e085ab 0x166c2d287f10b4e))) (q (q (w 0x1b8c69f844105aa 0x1e4c03785450116 0xdec1cc42d5979e 0x10221bdcbd50b4e) (w 0x18403183e306b2 0x18c030837b17aa 0x1f821acc2d50ed6 0xd643f4821b0176)) (q (w 0x184371837b0f5a 0xb543b5808700c6 0x1f8a030cbcf0f26 0x118c53742d58aa2) (w 0x316338843d018a 0x1e8a1acc047121d 0x290c0fa867d121e 0x19bc20d83d708ae))))))) (q (q (q (q (q (q (w 0x10b456080510cc2 0x11843d7876110b6 0x10f428c82810036 0x19f41ac8bf886f7) (w 0xa04230837b1276 0x1eb46c4878e86b3 0x1b7c14482bf0562 0x1144218843f0046)) (q (w 0x6143dd81f5121e 0x1ebc3b083590f7e 0x6c07a87ab08c2 0x6c40987b50502) (w 0x327c47243598502 0xc02048c0910126 0x24c21043018296 0x51c5878cce86f7))) (q (q (w 0x197c64e81bd09b6 0x7dc27880370476 0x7b62d2830103da 0xb2e16580b3136d) (w 0x2ffc1d882d50fd9 0xaac585841318e2 0x3840b9817b0596 0x2cfc212838f16b2)) (q (w 0xa2432f8301028e 0x51e047806f0476 0xdec0a381c1176d 0x24b411d865f0d46) (w 0xdc0f685a50602 0x185a0a3c13900ca 0x1d9a0f6c1a5123a 0x20e2165c149029a)))) (q (q (q (w 0x364441c42d59946 0x26604c81388603 0x247466f8be3099d 0x5ec686849b0266) (w 0x208c0ea81d103ae 0x104c54682d486f7 0x24ec1a6804110c6 0xbac30984b90cfa)) (q (w 0x6140fa82811062 0x7540e884d703ae 0x75c1bd84c31046 0x37a216ac1d503a2) (w 0xe9a1a6c289052a 0x175c0ea81d705aa 0x1ee216ac4db09ba 0x21041bdc6131bc2))) (q (q (w 0xe3c0fa8281043e 0x13742eb872f0336 0x8245e5882309b6 0x7540eb81d105aa) (w 0xd145e343a78b92 0x169c071861317c6 0x36cc68884af0826 0x1cbc0cd852f0446)) (q (w 0x20d40208c9d0272 0x2c0438784d7074e 0x136c26e85d7071e 0xb541048bcb1046) (w 0x75c0e881d51062 0x376418088748083 0x1043dc8b0703c2 0x1cbc0cd838f1062))))) (q (q (q (q (w 0x7541048bcb1046 0x327409c852f0446 0x7440eb83a7106a 0x13742eb82d509ae) (w 0xdea020c84109b6 0x210402085a50b46 0x175c397819b071e 0x2f2c41184db09ba)) (q (w 0x75c0e882d50412 0xd3443a404183aa 0x166c41887b903c2 0x88c09c80410b2e) (w 0xe9c41a852f193a 0x8245e5872f0336 0x75c2eb838f05aa 0x75426e81d109ae))) (q (q (w 0x8ba020c82309b6 0xf9459a41d1849e 0x241459841d583c2 0x16e20ebc4f9114e) (w 0x293c41242d591f2 0xf7a180c8730ea6 0x10444443458082 0x4e0208012869b)) (q (w 0x2182004c0410011 0x1043af437b8082 0x49e0208126874f 0x2ef21ebc041181d) (w 0x10466643df8082 0x106e0208cfc8813 0x2e12210c0411b4d 0x10462e442d8082)))) (q (q (q (w 0x126e0208f1c88af 0x11120ecc04103b1 0x10426444458082 0x133e0208e088993) (w 0x13fa26bc0411739 0x10430d44d98082 0x137602084ee89b7 0x2b72197c041065d)) (q (w 0x10453d44e18082 0x106020849489d7 0x2a12079c0f101e5 0x3f458244959226) (w 0xa2426e44ef8fe6 0x13d619d83b309e3 0x1fda27ec5cb0309 0x194427a87270336))) (q (q (w 0xf2c1e3846f0cf2 0x1f743f98597101a 0x13f43e385a300ca 0x1fda233c4671002) (w 0x203423384ff891e 0x119e2d187f30b2e 0x10c427b83170dc9 0x10bc21484e300ea)) (q (w 0x2c1433a88d91142 0xf341e483c701fa 0xc5e23387fd0fe6 0x138c21884f71181) (w 0x19d446c88a10852 0x138e1e683c9078e 0x1fdc24781f51019 0xf1c1e584e308de)))))) (q (q (q (q (q (w 0xa0423387fd0fe6 0x140e023880c8a03 0x1f1a282c5cb0a01 0x140417e8505019a) (w 0xbf4066450188ce 0xdd4278826e8a0b 0x24a43a3426f8f8e 0xf241e3806f1a42)) (q (w 0x1a6433483c9085e 0xc74137832101d2 0x13a434d89050c82 0x1e540f083c7079a) (w 0x9be23387fd0a02 0x1f7419d86cb1019 0x361c07582af193a 0x3ae11d8467062a))) (q (q (w 0xc6458285050501 0x10a433286c309d2 0x138c07588c10862 0x9bc1e683c9078e) (w 0x2c12075c4670ffa 0xc6652081a313a2 0x1c1c19c81610fb9 0x1dc3a386e50632)) (q (w 0xf242178d2100de 0x1a6433b86690662 0xf343ca81e109d2 0x58623387fd078e) (w 0x140a075c0eb04de 0x266437243198676 0x10a4217843100ee 0xc643ee83c9078e)))) (q (q (q (w 0x78427486990cd2 0x9bc07585010f2a 0x119c3fe83cd078e 0x9be1628be881d7) (w 0xc5c3a38c8d029e 0xdc35d84db0502 0xc5e07583f5024a 0x49416681610639)) (q (w 0x784274869b0c82 0x1ff407583170f2a 0x3ae1e683c708ce 0x66c1d886630c91) (w 0xf1c1c787270fee 0x58607588050792 0x78450c819b0bfd 0x1ff44068727165e))) (q (q (w 0x5840c281f505d2 0xa540928037059a 0x146407588050fba 0xf341e3899e82c3) (w 0x63e0c787f685d3 0x63c1d980e50c99 0x3960758805052a 0x1ff429485a305b1)) (q (w 0x21e456a81e10bae 0x28a45e982cd02f6 0xf14072874709f6 0x203419d80eb100a) (w 0x2ae49d80aa85b3 0x23bc18d85a31609 0x2ac3a38bb70446 0xf2c1e68571059a))))) (q (q (q (q (w 0x19c444580eb100a 0x219c17487fd0d6a 0x53c0cb81788157 0x1d1a0cbc3c9078e) (w 0xc7c074819701ca 0x23a449d80ab0aca 0xb641c783ad0c92 0x201414a880d0676)) (q (w 0x3f44a140ab81d6 0xf1c0c785990fe6 0x1f743a387950792 0xb244ce827281cb) (w 0x784174869b120a 0x3940a785970ffa 0x20143ee82950156 0x1e540b0880101d6))) (q (q (w 0x37da072c1f50157 0x19046e388a7071e 0x29d434d8651120a 0xa541e683c703c2) (w 0x58619d80eb100a 0x20340b081850ff9 0x2ac3ca87dd01ca 0x39642d87f68157)) (q (w 0xba20b0c3c9078e 0x5843fe86650d86 0x2ac0758805043a 0x172c14040ab8f2a) (w 0x63e05587c702c3 0xf2c1e384ff08dd 0x236407241978fe6 0x20340cb80e58cea)))) (q (q (q (w 0xf241e3818f008e 0x2ae05580eb100a 0x203453a88c7032d 0x20141e683c7008e) (w 0x1f1c2e5828101d6 0x1664406418f8ffa 0x216c33286c314ea 0xf341e483c70fee)) (q (w 0x65e07588050ffa 0x216c21e819b14fd 0xf241e387f70e4e 0x3ac402803d0fba) (w 0xf60c781970156 0x51c3a380e509dd 0x3ac40283c9078e 0xc541f7803d04d6))) (q (q (w 0x8ec01e85a30156 0x2ac2e587c7006e 0x203201ec03d030a 0x11ba055c48f0b36) (w 0x66c1e583c700d6 0xf43d78def0fba 0x1ae01e87af0156 0x1c9c03585a70fe5)) (q (w 0xf63fb803d0f5e 0x197c4a381510379 0x1232035c1f30bba 0x10f4276849f1582) (w 0x19dc35f8eb30696 0x139c34c88670cd2 0x9a416784f907ca 0x1d9c02380b90b4e)))))))) (q (q (q (q (q (q (q (w 0x76c0f9806b0eca 0x137c17e85dd0b96 0x158c32b40ab807a 0x39621e84f90726) (w 0x172c759834b08fe 0x37bc167804704d2 0x2b843a640eb8b4e 0x23c1f289471b3e)) (q (w 0x10f46388811011a 0x104c03782891146 0x169c351827f0a6e 0x3ac11d8c9d1862) (w 0xbf42a285dd0156 0x362055cdef09be 0x115c2ac40d98bca 0x2ac0fd87d681d7))) (q (q (w 0x63e1a785cb006e 0xf8a0cbc2cd0be1 0x23ca0f9c0370476 0xbf20c3c1870672) (w 0x159431b42c98b46 0x62416cc88d0972 0x1a920c4c33f01da 0x5e2174c4d31aa6)) (q (w 0xc6608e83178116 0x11c01b82c906d5 0x3acc23f8dd88593 0x2f8c2868e070b96) (w 0x1bb403b8e070dc2 0x11c09c82c90372 0x172c4948b870596 0x39f20dcc06f02ee)))) (q (q (q (w 0x3044164c34f0c2a 0xa7c14286e103ee 0x381c19483b30512 0x172c6c185a7110a) (w 0xb2218dc04704d2 0x9a418d85a31d42 0x1f342d38885008e 0x5dc0bd89290b96)) (q (w 0x1f5c2658e728593 0x2e1c16581b90592 0x1bc2e580371252 0x300410989568373) (w 0x168c03a86e10562 0x11c03785cb0a76 0xff42424213806e 0x116c058834506f6))) (q (q (w 0x30f414287670422 0x1b420385cb0552 0x84601b84cb17e6 0xd3414284f30909) (w 0x18546eb87030512 0x84425583b91d66 0x1bc29680750dc2 0x132c2d38885080e)) (q (w 0xdc2d1834f09f2 0x84c376804704d2 0x8462e581b90e86 0x13e41dc8dd31d65) (w 0x14dc0238269069e 0x84c37685a30422 0x8462e581b90e86 0x84e2e58e330271))))) (q (q (q (q (w 0x191a108c1b90422 0x2d845924285810a 0x2b2164c06f0c8e 0x25b40fc820d189e) (w 0x4e45c680ad806a 0x7ce037800703e6 0x6b415c80ef0411 0x1bc5c680af0162)) (q (w 0x3c440fe40ef80da 0x3bc09c81fd8d46 0xd341bd840d03e6 0x169c0dc806f090a) (w 0x12ac1e88345095e 0x168c17e8bf100da 0x31120f9c0370422 0x88c1c7887503c2))) (q (q (w 0x4d44a8838d070e 0x6a414482c30176 0x366c07780af0162 0x23040fe8139171a) (w 0xfb420183fd0802 0xee403681f308f2 0x169c5f884af068a 0x6e403785a305fa)) (q (w 0x1b601b83d10422 0xbf20f9c0850b89 0x1a8c5b08c3103ee 0x2c1bd41fd8cbe) (w 0x39c09a80ac8413 0x83413380b10412 0x169c4b681f9039e 0x6e45c682fd0a5a)))) (q (q (q (w 0x1b44e381fd0272 0xcc01b806f0422 0x6b405740298052 0xa62d180288067) (w 0x2b600583ed0689 0x2b401a803b0689 0x6e45c6800b0052 0x1b44e381fd0272)) (q (w 0xa1401b806f0422 0x1b44e381fd0272 0x1bc01b81b90422 0x6f43518b248053) (w 0x14ba036c06f0c8e 0x21412140ad9692 0x11ec241810503e6 0x2ea420d85a30b32))) (q (q (w 0x34c41a2839d073e 0x2b466180af971a 0x132c0a8810717e2 0x54421283b90272) (w 0xa401b8b5900da 0x197c042879680db 0x1b601b806d0e92 0x53c4f281bf07c5)) (q (w 0xa4036811f022e 0x2b624e818880db 0x22143a18e7d1d66 0x46408b81070163) (w 0x172c02382690ece 0x90a036c02900da 0x2ea464381f31b56 0x166418081e11b36)))))) (q (q (q (q (q (w 0x3a46988d9b0b46 0x34c4725813b0242 0x47401b84230272 0x10c4014806d0222) (w 0xdc2578100820b 0xcc2248104820f 0x4e45c68111004e 0x1bc014811d0846)) (q (w 0x1b40058345006e 0x1bec30a875a8067 0x112456d83010eae 0xcc10e80ef0862) (w 0xd141dc8d310b32 0x444013800b01d2 0x4e45c681211b36 0xa4036811d0846))) (q (q (w 0xdc08382370276 0xf8c29489a28067 0xcc0148121000e 0xe1a077c06d006e) (w 0x8dc05785d715aa 0x48400383e30b32 0x2c21181390222 0x4741dc80370066)) (q (w 0xce077802900da 0xcc02380b104d1 0x1b4090811d0222 0x402014c5cb0052) (w 0xa420e8213047a 0x398c16c4033806e 0x12b4442833f1d66 0x43445c80e91cfa)))) (q (q (q (w 0x9a4019814d0372 0xa403785cb008e 0x34c46e885f28067 0x2c641dc81391752) (w 0x14dc29d85d509f6 0x8fc0a9853115ae 0xdc014841d0066 0xce56a84a88053)) (q (w 0x3c445fa8b0f03b1 0xcc490406d8476 0x2be58183b28067 0x3a1c31d819704e9) (w 0xa5422a87570f7e 0x166401980bb015e 0x1492019c5a70b46 0x28c43d840af839a))) (q (q (w 0xaa409c40b18e92 0x41631b8a1681df 0x3452083cdbd0f69 0x2c9a088c1a114fa) (w 0x2eec16541198826 0x33c43bd411f83da 0x1b2090c1b50376 0x28c4538806f0276)) (q (w 0xa6c60b86b68313 0x4120cbc82908d6 0x4163df87150536 0x98a0d0cd8f1051) (w 0x61a0d6c8df0b46 0xbec1aa418781da 0xa431d41b98516 0x6f609c87bf1d0e))))) (q (q (q (q (w 0x1bb20e6c1511755 0x20406c41ed82a2 0x18143398e5d00f6 0xa0440d80fd14e2) (w 0x1d5c09d87830172 0x7b40e687bf0292 0xa0440d40b9807a 0x19f402388530342)) (q (w 0x4ec05c81650c02 0x7b40a4875702a2 0x1d5c0c188288173 0x52405c80d98e6a) (w 0x2e60a886ed030a 0x363a0e6c2891325 0x36451f81ed912a 0x214c3eb88290e6a))) (q (q (w 0xa0440d875701fa 0x1bc58d871483e7 0x61472e8ba51a66 0x2e415b84b30826) (w 0x19c449d82811036 0x214c40d8d8f0cfa 0x1efc140882903e6 0x39dc41441fd808e)) (q (w 0x7f40bd81f3123a 0x87c3df8047062a 0x9f451583ea83e7 0x12cc0f98015000e) (w 0x2fa400680b9056e 0x7ce15b80b9001a 0x5cc06c41fd8dda 0x117c58c40d982f6)))) (q (q (q (w 0xd741c786388413 0x6f40d682230c96 0x2fa43df80d90412 0x7cc00685a305fa) (w 0x36605c859910a6 0x6b656b8dbb0951 0x2d6416680d90fda 0x12cc16d8007002a)) (q (w 0x2e4070800d05c2 0x1b2c42940d983fa 0xe3c2ea8de10a5e 0x368a0decb190476) (w 0x378438a8853074e 0xfbc1c78dff1b2e 0x175a104c7bf06ba 0xb34104837d1b76))) (q (q (w 0x1fb4414819b0966 0x4e467386f30e6a 0x20a43f6819b037a 0x36440d80650e6a) (w 0x12cc3df841317d2 0x3840fe82e105b6 0x5400380d316b2 0x3660f980b9001a)) (q (w 0x104438a84310409 0xa2411085c30936 0x39740ff8e8710ea 0x165c28787bf07e6) (w 0x88c40d81390b36 0x37842d887be837b 0x1140de885303fb 0x33cc11b838f1bfe))))))) (q (q (q (q (q (q (w 0x1c40d838d070e 0x339c37987ed068a 0x35421281391052 0x2e42598413002a) (w 0xcc1128714808b 0x88c6dd838f1602 0x162c1c6838710a6 0x1142d380290b32)) (q (w 0x104c3f68ce70de6 0x12cc1a281ad1052 0x354212813903e6 0xce05c80d9002a) (w 0x214c1ed859b032d 0x1c1c784ab03fa 0xd1422d881b03e6 0x37fc41480b9002a))) (q (q (w 0xe341c38cf3046e 0x116c03287ed01b2 0x5406a80b90066 0x248475787ec8067) (w 0xce06c80b90066 0x368c38a83390209 0x3abc67385bd0de6 0x9ec03287ed1052)) (q (w 0x2e45f48237021e 0x34c16687bf03e6 0x1c006801516b2 0x4e416d80d901c2) (w 0x3b5c25984131036 0x3840038015001a 0x2b52022c0b90712 0x2c6401b40d38b32)))) (q (q (q (w 0x7cc06c80d3008a 0x11605c83870172 0xce02285d30065 0x3ca022c1f30dda) (w 0x21a451840b983c2 0xf411340d38c72 0x36601e86da81ab 0x178a001c03d0005)) (q (w 0xf42f240e1807a 0x43e01e8630820b 0x17620cbc03d0cb1 0xf40f141ad807a) (w 0x78e01e86ac837b 0x82063c03d018d 0xf43854021807a 0x7f601e848083e7))) (q (q (w 0x1142102c03d0869 0xf400e4209807a 0x83601e8f3a803b 0x2920abc03d02ad) (w 0xf406240a5807a 0x316022868a807b 0x21fa02cc0590325 0x134405241939bde)) (q (w 0x6760ce8350814b 0x43a108c49116e1 0xcec34f410f835a 0x2360468b1c8427) (w 0x3752112c1ad0bbd 0x101c0df42278206 0x7b4538423b830a 0x90e21e846c83db))))) (q (q (q (q (w 0x203c09d835103d9 0x165c4f2821d119a 0x2c2c32388e50b46 0x8ec0df83d107a6) (w 0x9220f6c5a51202 0x2c2c0c5423b8e3e 0x92609c83d107a6 0x98e1e881c31185)) (q (w 0x13e40328599101d 0x23946de8a510fbe 0x92413a888b0d52 0x14b429b813903c2) (w 0xf440e182630d16 0x19ec1118901006e 0x6fc1e8823b03da 0x166c40742498386))) (q (q (w 0x7b412488e501c6 0xe0c4f24249837e 0x3f41054263824a 0x2c61f28b8f0162) (w 0x19a405882811199 0x189c31586730c12 0x784323818b04ea 0x2c2c47281391202)) (q (w 0x8ec10f83d30446 0x9240e181bf07a2 0x28e2058c1ed0cf6 0x123c533420b891e) (w 0xa0421e84f9119a 0x230c40785370d16 0x101c6f680471162 0x2c2c47283d10386)))) (q (q (q (w 0x19ec0df83d107a6 0x70e0df815503da 0x6fc0e1865f04c5 0x39741ec40b18162) (w 0x8f46e041c38e2a 0xbdc1fd8b4083db 0x19f41d883b317f2 0x36c381423b8c92)) (q (w 0x1d0a06dc7db1cc6 0x2d6c3d9423d9c16 0x5ec72586d70bea 0x2392124c2a3032a) (w 0xdb45b48bf71412 0x133437542638bea 0x1c340bd872d0322 0x5843b341918492))) (q (q (w 0x6460c880588493 0x37ec5e381831a11 0x5ec1b0816f04cf 0xbf213dccd70322) (w 0x209a142ccbb1c9a 0x2cac13342a388ba 0x1caa133c19104f6 0x38dc0c8826706b6)) (q (w 0x2ca41b08c2e84cf 0x22068c0d10026 0x17c04b84d916be 0xa02004c8171192) (w 0x34412440498092 0x1242fa8a5f1cde 0x232402f810d165a 0x644133881702f6)))))) (q (q (q (q (q (w 0x17e6c584c88093 0x5dc024808b0215 0x367a04bc11d02f6 0x25e04b80d18092) (w 0x1d0a0c8cb170271 0x4e20c0c7230302 0x172c23f42498562 0x381a133c0490502)) (q (w 0x5ca0c0c5cb0302 0x42c0868263033a 0x25c024817b016e 0x85a024c26701a2) (w 0x1c4a04bc17b19be 0x65435e81730212 0xb943998097029e 0x25e01b812502f6))) (q (q (w 0x5ec04b8a8b0325 0x1cca04bc2a3024a 0x25e04b87eb0336 0x694092891d0325) (w 0x2d7c35e40d186da 0xa9c130823319f2 0x24fc34781f5077e 0x69448f8def06ca)) (q (w 0x20640a78816821b 0x436086884f091e 0x4240688acf0fa9 0x1adc40c419b834a) (w 0x5d440b80e900c6 0x247c35e814b0c6a 0x3443ea810d0336 0x27a2068c1a5012e)))) (q (q (q (w 0x6bc427410d8662 0x52e0ac8819091e 0x11cc1f281851085 0x12e433e8671006e) (w 0x37bc3de80fd012e 0x56440c80d10eaa 0x19dc24f40978296 0x61418f88430c7e)) (q (w 0xcfc0928037059a 0x1c4c40c80f1109e 0x5646f787bd012e 0x29241234097835e) (w 0xbd434385850c82 0xb3453040d18972 0x52e24e833f024a 0x4e20cdc2a50271))) (q (q (w 0x4a4191419d8462 0x19f2094c1e11ae2 0x85e50b82f50aba 0x3acc44280ad14b9) (w 0x8c621889c2815b 0x4e2119c2091469 0x1b409c42478312 0x19cc109847080db)) (q (w 0x4e2109c88111be 0xa6409c40ab8156 0x37bc15080ae84c7 0x6244348298815f) (w 0x99e15284868313 0x9d213dc0e11611 0x19f20dac1b7036a 0x3aa068c0d1038a))))) (q (q (q (q (w 0x3f41ac41c58562 0x395c3948e2a8533 0x10fc1058eee8543 0xa8e3c68a308417) (w 0x41626281050d21 0x7320cbc497032d 0xa0416741cd871e 0x1532154c0fd054b)) (q (w 0x1c1211dc43d0476 0x36fc1a242b987b2 0x310c21f84ba8587 0x193c46982d99d66) (w 0x16943ed87ab09ea 0xfa41a242e18b96 0xbde3e4853b05eb 0x298a170c5cb05c2))) (q (q (w 0x78c0d686870102 0x6b609f813d1486 0x28ec20b8499032d 0x2b6c0f1807b0cce) (w 0xa744eb85df035a 0x18e41d98397072a 0xca43918d8300f7 0x1d943e785a50f56)) (q (w 0x1f5c3e6843d0fb6 0x1aa411d419785c2 0x65e2e58196835b 0x110c01084131745) (w 0x1f3c0ad8e33052a 0x61211dc43d0eca 0x65e0c28e07032e 0x6140cb815b0301)))) (q (q (q (w 0x1f6c6c787cc8303 0xb866c78976832f 0xc060c28181006d 0x363a07cc0f902cd) (w 0x34607e848f01a2 0x1f2c03a843f164d 0x16ec04685a70dc2 0x1f6c3e687ab01c6)) (q (w 0xdac29684130b96 0xdc18082fd0a76 0x1b8403a8ea2811b 0x192449d84dd0562) (w 0x2343ed87cd09ea 0x14ec296841306d6 0xdc2e5830105fa 0x63c11d813880eb))) (q (q (w 0x1ea046c7d705fa 0x360c04687ab0652 0x1f3c134843d0e46 0xc0403a87d70eca) (w 0x1ee14f811080eb 0xdc75985cb00e9 0x153412b834080eb 0xd0c1a383ab1892)) (q (w 0x1d4703408d89f2 0x28d2088c21f00eb 0x123c21e86af02be 0x2b1c27a80d082bf) (w 0xb3c3ed87cd091e 0x7439140d18f56 0x13e43e68df90d8e 0x1eac19480d10fae))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c14082cf0222 0x7603a83010fb6 0x256c39a83e502bd 0xaa44e740d182b6) (w 0x2b2a0afc63d0e42 0x4440af418f9926 0x740a0837706e6 0x111c2f5401d80ea)) (q (w 0x2304200832c82bf 0xac426e423b8a76 0xac647e886a84af 0xc6e551851d08b1) (w 0xac448981570e71 0x59414082cf01fa 0x1e2c41f8075003a 0x55e08887c30fb6))) (q (q (w 0x26c0e2c1c50271 0x388429d8157010a 0x1ed204dc15b02aa 0x13d414c87bb093e) (w 0xa0416786050ce6 0xc0403a86010c92 0x38bc07e849e82ab 0xb3c0aa8e571c5a)) (q (w 0xc0430286730502 0xa64152415580ea 0x38b21a0c07502af 0x5540b183410552) (w 0x44400e80750136 0x214c121882c8137 0x26c170882c82ab 0x740b186010cfa)))) (q (q (q (w 0x127c5fc88448683 0x244c1584351891e 0xd041a887cd0f6a 0x181430086730cfa) (w 0xa04167829902c6 0x1d4088801d0602 0x34e4167409b8136 0x38b414082cd0676)) (q (w 0x44404d8e21024a 0x1c9200ec075003a 0xa9204dc7c50282 0x58c3028673093e) (w 0x1fc404d811102ae 0x1f8c03a83010fd2 0x8245274075803a 0x1d4733409b891e))) (q (q (w 0x56c6cf401d803a 0xf459c401d803a 0x1d624786a90d56 0x44648281b50041) (w 0x55e19b829d0765 0x72040c08101f1 0x96426e40f9808e 0x8a104c9b71976)) (q (w 0x14ec4d6425988ae 0xab459683de853b 0xa960d4895d1216 0xac607e85a3059d) (w 0x2b473e82a51885 0x37bc2d182cf0416 0x310a056c7db02b6 0xdc0f3843f05ee))))) (q (q (q (q (w 0x180433e84bb0417 0x172c05681391932 0x38ba056ceb30562 0x2b40c242a5812e) (w 0x6146f78885008e 0xf0c1568e36815b 0x8f43e642b182f6 0x2b40ad83018b96)) (q (w 0xa962e682a4815b 0x8640b483751159 0x6121a0c08502d3 0x25c41340ad815a) (w 0xd564ae8830812f 0x11c05680d10e71 0x5042e58281059e 0xb3a068c1410e5a))) (q (q (w 0x180433e804705c2 0x50614082cf14e2 0x23dc63481a90565 0x236410783e50dd6) (w 0xb3c07e8a710c0e 0x2094414882d0502 0x50602380ad0282 0x1f0c1678c930135)) (q (w 0x1eec3b087b50502 0x172c02380d10282 0x41204dc0ad1bde 0x19f41a840d18376) (w 0x181430088490ce6 0xb3c0428a311a0e 0xaa41bb80470502 0x341a082c5cb06f2)))) (q (q (q (w 0xaa408288251a62 0x172c0ad837706f2 0x5062e582a8820b 0x19cc1a083511a35) (w 0x58c300867d0c0a 0x11c09c8161059e 0x1e416980d082c3 0x5a419184e500fe)) (q (w 0x20944148b8310e2 0x237c36181610b96 0x4140a081630c0a 0x4e415285191bde) (w 0x1e602380ad0136 0xb3c48782991d09 0x1e43da87bf0502 0x26c09c85cb008e))) (q (q (w 0x16203cc2a51bde 0xac450083df06c2 0x2bc71b82ad02f6 0x2b4152809b82b6) (w 0x341c4ad40d180f2 0x2b40ad80d10272 0x11840248aad01fa 0xddc03c815d1bde)) (q (w 0x2b404d40d186f2 0x41605687308137 0x60c08281e10681 0x11840248aad01fa) (w 0x26c09c80d11bde 0x5a2082c2a500f2 0x4e40828b831a62 0x118407e80d10136)))))) (q (q (q (q (q (w 0xa9403c8049155a 0x1e6056815b1bde 0x26e6f782ed05c5 0x34603c80410549) (w 0xad470e84270649 0x14ec10482c30576 0x34470085cb020b 0x31a03cc079054a)) (q (w 0x1fc191832105e2 0x2be2026c04d03c2 0x39c0d481cf089a 0xfc26c89b518e6) (w 0x116c23e83450ece 0xa42ee824308ee 0x1c0c05787c905fa 0x11c3ed87d70c2a))) (q (q (w 0x3a43e680ad0fa6 0x1e43d580fd059e 0xfe03c83531bde 0x181c20989611565) (w 0xb8c01481670192 0x13e43e68def05fa 0x11c3ed80ad0fa6 0x1f2c60e407f80f2)) (q (w 0xfc03f8281059e 0x1f4c3eb87cd03ce 0xfe03c8047015a 0x3415b80dd17d1) (w 0xdc092803905ce 0x31ca01ccdef007e 0x2dac1a281a90086 0x90c316834d08b6)))) (q (q (q (w 0x1f343e4802903ce 0x11c3ed87d709f2 0x1f4c01c813903c2 0x3f416780e9015a) (w 0x37bc3d580ed0e06 0xfe03c835300f2 0x19040b1804d02cd 0xfc68f404d8c16)) (q (w 0xe409c87d70f9a 0x1f340ad823d00f2 0x2cac4ab403980f2 0x14ec1b582af053a) (w 0xd4c01fc04705fa 0x1eac05680ed0e06 0x1fe03c80391bde 0x104c0118431164d))) (q (q (w 0x230c73182af0052 0xbf401f836b0136 0xe201fc0470f9a 0x416b409b8082) (w 0x18643178323045e 0xcf430285df11be 0x3264502824b066a 0x7847198d3d11e6)) (q (w 0x1fc01f809b0272 0x1f4c3b287cf02b6 0x1f6c6f787ab015a 0x146401c8079008e) (w 0x1e43e6815b047a 0x4e40378ca88003 0x190402681670646 0x127c15f86790c16))))) (q (q (q (q (w 0x1f6c3e687d30542 0x4941668039008e 0xdc14082cf01fa 0x1e43d580ad0002) (w 0x1e43e6823d1bde 0xb541ec400182b6 0x1b8201fc33f0073 0xf7a026c7d30436)) (q (w 0xabc1e18a010456 0x297203cc2ed06d6 0x2eec38a407f8002 0xb3a04dc0450d16) (w 0x2cac09c804d0012 0x39f459684c312ba 0x1bb4134835f0c2a 0x1fc02385cb069e))) (q (q (w 0xc3c03c40099d66 0x2617e8009009b 0x17e02f81d3137d 0x1a9a03cc08f15f9) (w 0x2ee416540ad9776 0x47c73e40c782e6 0x3a423885630c8a 0x942063c5cb018e)) (q (w 0x22c2158b6b0826 0x5cc0bb82cb00de 0x5fc16583488193 0x39f41e18b2d0212) (w 0x158c18f86450662 0x3a4238844f0ada 0x31c09c805f0192 0x24ec33889611102)))) (q (q (q (w 0x19f4340867f0c82 0xd2c1058bf90d0e 0x1fc2e586ed04d2 0x242d182cf0b2e) (w 0x2bac62c405f9d66 0x39340268e1d064a 0x10741f8404d861e 0x17a063c00d029a)) (q (w 0x2601b8009009a 0xb3c5e2848f0465 0x1d4c3a1873b0502 0x1360008e511912) (w 0x1d3402680470eb5 0x316202fc0010012 0xb0c0d582bb1c3a 0x17c13b80411976))) (q (q (w 0x25743bb405f8012 0x123c01e84ec8193 0x3465968354807b 0x4b418f80bf0cd9) (w 0x191419f80bf88c6 0x376388814501e2 0x2204090803d01a2 0x17ec320867110ce)) (q (w 0x2fe4343867d0cfe 0x1bca076c48f1bde 0x2ee4018835700f2 0x211404d868b01e2) (w 0x44c05780ed008a 0x146a018c48f1bde 0x71c71d8a91029a 0x3b648e836116be))))))) (q (q (q (q (q (q (w 0x5bc3ae810d1551 0x123c59680ed1062 0x2204090803d01ba 0x17ec320867110ce) (w 0x2fe4343867d0cfe 0xf6018848f1bde 0x37633c86410171 0x1a2c5f181c30e2a)) (q (w 0x39741198c7119be 0x1143eb8783108a 0x123c0188139007a 0x2402f8281059e) (w 0xf608980ac8063 0x1bdc7378b2b05d5 0x247401e81390436 0xf941198c7b165a))) (q (q (w 0x214c21e8281059e 0xc43ed88490f16 0xc6004805f1bde 0x3422056c26b0191) (w 0x2b40c68e6f1656 0xfa056cdef165a 0xf94056870d18d2 0x20b44388281059e)) (q (w 0x240188829104a 0x240c2804700be 0xfe02081048063 0x388a004c0090062) (w 0x337c34540318002 0x106638843d17c6 0xc44e481930249 0x37bc10340098012)))) (q (q (q (w 0x246f7888480bf 0x8cc0fa890e8193 0x1eac14082cf07ca 0x37bc3dd87b50ec2) (w 0x1ed464980c9030a 0x2c42064cdef0012 0xdac1428e1d15da 0x21b429d803f00be)) (q (w 0x37bc000874105da 0x2471680090192 0x2c430e40099bde 0x32600a800b0022) (w 0x243e482a50012 0x33642cc8e6281db 0x158c2d1884a820b 0x22045fe85b5069e))) (q (q (w 0x19f433f833f0ce2 0x414459804704d2 0x172c3eb87030dc2 0x3b403f81a7034a) (w 0x17043e941059d66 0x43638186e10fb6 0x414000804d0eb5 0x47e1f28232809b)) (q (w 0xcfc07880bf1301 0x47c0a287111092 0x19c443388810242 0x19f433f85fb0c82) (w 0xb3c63d84bd0d0e 0x434090c281017f 0x69c63881a51bde 0x43608280ed009a))))) (q (q (q (q (w 0x31c408681210fad 0x37bc02681a5034e 0x614023810501da 0xf9401c404d820a) (w 0x1c3414082cf18f6 0x1d344d5882d034a 0x20a443888250002 0x3b40268047030a)) (q (w 0x172c01f404d820a 0x43a18749020b 0x2974644410d809a 0x824157829c825b) (w 0x31641db89ac8283 0x14ec0a082fd0356 0x4340d3804d028b 0x172c06d415b81da))) (q (q (w 0x50470e8c590b0a 0x69c0d282ed1c9a 0x1340ad818501da 0xc601880db821a) (w 0x52c14080f1059d 0xbb401b8e211ca6 0xc40d280db009a 0x69c0a2403181da)) (q (w 0x36e71780010e9a 0xc406d84fd0f99 0x1c52018c0ed009a 0x70a026c0b909f2) (w 0xab409c40b989f2 0x3b613581f881b7 0x4e2086c26b03fd 0x24c09c414183ee)))) (q (q (q (w 0x51613f81388127 0x9120a5c2ab0271 0x9ac160415b84d6 0x58611c813882bb) (w 0x4e2047c08f0271 0x9ac4b5416384f2 0x5a61358a8e82cf 0x4e20b7c9310271)) (q (w 0x2cf409c417f96c2 0x6365dd81388307 0x4e20ddc3df0271 0x33ec09c41f79806) (w 0x7fe677813883f3 0xdaa105c26b1c61 0x291409c420f84d6 0x8ae1358bee8437))) (q (q (w 0x1a4a104c26b0411 0x256409c423984d6 0x9167238138847b 0x1cf2125cd410271) (w 0x2c5409c425184d6 0x9e66ac813884ef 0x4e20ecc1d90271 0x111409c427f9632)) (q (w 0xa664ae8138850b 0x4e2103c2070271 0x327409c41fb83f6 0x33606681388543) (w 0x4e2154ce050271 0x28409c42ab92c6 0xab61c081388143 0x4e2157c4d70271)))))) (q (q (q (q (q (w 0x9ac06042b189b6 0x8b611681388183 0x972159c40b0271 0x35c09c425d84d6) (w 0x16e02d813881af 0x4e2044c0890271 0x197c09c402f805e 0xad6251813884d7)) (q (w 0x4e2133c2670271 0x24409c41138226 0x1ae03581388123 0x4e20f6c1ed0271) (w 0x62409c40af815e 0x89e11381388313 0x4e202fc05f0271 0xf409c425784ae))) (q (q (w 0x1e603c8138807b 0x4e204dc09b0271 0x12455640d181a2 0x22745a282e88273) (w 0x2d1c15a81e118ea 0x29442a6825500b2 0x5ec5e28e5100ea 0x123c28c874f0e76)) (q (w 0x1d6c3ab84f90272 0x43a6807f0ea6 0x3c01840598062 0x1d0c152804700b2) (w 0xe9409940598002 0x5ec59683c11652 0x33c1d181ba80ff 0x1e412580db18f2)))) (q (q (q (w 0x1d4512407984f2 0x26c0d984f90376 0xa640c68b2d015a 0x44c095891d007a) (w 0x32403c8c711bde 0x1e426380d1015e 0xb8c057813902f6 0xc406480491bde)) (q (w 0x386c345403d80b2 0x337c48e8be30d4e 0x219c0208aa680eb 0x1d4353868b05d6) (w 0x2cb45f18b2b015a 0x1067378cdf123a 0x5cc03ac0e91221 0x1d40bb40798292))) (q (q (w 0x10f403c8eb10116 0x337c09c8e7707ca 0x10463d830902f6 0x4e4024817b1bde) (w 0x1a9a020c0590062 0x1d600b868b0cb6 0x1fc037828918bd 0x1d4084817700ff)) (q (w 0x24740f0813907ca 0x1fc0ba407582f6 0x4e40bd8075029a 0x104638816d098e) (w 0x16401881391bde 0x2f8c33d403d807a 0x1cc2020ccdf123a 0x1cc203ac711032a))))) (q (q (q (q (w 0x1d402086ef0332 0xc40bd803d104a 0xb8c01f403d80b2 0x1246f7853b1e56) (w 0x11c01e85190062 0x27240c9801e807b 0x5ec02c803d0272 0x4096803d8062)) (q (w 0x24745f18766807f 0x4bc39181951cfa 0x5ec06385cb1d66 0xf40c280310092) (w 0x172404b4031807e 0x61401e40318062 0x32c3cf40318062 0x1dc5938413052e))) (q (q (w 0x127425e8687120a 0x1efa01ec461087e 0x1c043d5803d020a 0x69c36f805f034a) (w 0x1d0423087b10012 0x37bc01887b50002 0x402387c28003 0x25140188def0f7a)) (q (w 0x12da000cdef0062 0x13e42dc86c511a6 0x123c140874a8013 0x1d5c52e8e510012) (w 0x16243a9875b0e9a 0xc618a8001003a 0xf6000801d14b9 0xfe3a281e50e99)))) (q (q (q (w 0xa04020cd8f0035 0x13d432788d30e9a 0xc54018803d007e 0x400e875b0e8a) (w 0x76c1448d0e8063 0x1660008e06807f 0x2f8c0d182cb04f1 0x22ac0af8e7d1886)) (q (w 0x13e423f8d830c2a 0x43e687d30fae 0xc42e580590676 0xa4751405f84d2) (w 0x95c32486e11276 0x104c3e687db09ea 0x83c17180491186 0x17c02c831505fa))) (q (q (w 0xa043e5405f8b96 0xc5419487c51106 0x1f8203ac7db0002 0x37241fb811f0502) (w 0x1f143b487e90fc6 0x40c0bf407f8002 0x1b840478ef317c6 0x13e425f815f0e06)) (q (w 0xeca045c7d303ce 0x194432088bb007e 0x37e454486c706de 0xc54140801b091e) (w 0xadc1a4403f8676 0x23c0fb8c710292 0x13e40af803f00de 0x318c39840978676)))))))) (q (q (q (q (q (q (w 0x17c14086cf0d0e 0xcec0458097087a 0x44c064805f00fe 0x2a22045c031062a) (w 0x2c6c63d872d0722 0x17ac375409782fe 0x31ec01c409b98e2 0x25a01cc8110e1a)) (q (w 0x26c01c808f17c6 0x21c4140881107ca 0xcec04587cd104a 0xc5408980c900fe) (w 0x1cd2045c03100be 0x2e433c86510e3a 0x6c08f8c7117c6 0x24c01f83f70502))) (q (q (w 0x1e0c02288450d16 0xcec04587d71052 0xc54089805f00fe 0x42426a403f8062) (w 0xb7c03c8177016e 0x1f8c6e48bd9091e 0x4e4024817b0002 0x2474048817e80f3)) (q (w 0x40cf8235031a 0x3bcc085408b82f6 0xe40c688e50206 0x2094414887107ca) (w 0x4e403c833b0116 0x401f817b0092 0xc418a811300be 0x2c6c09040398192)))) (q (q (q (w 0x1a9c15b834900de 0x214c416843d1272 0xc54018805f0226 0x1bda01fc0390fb6) (w 0xa0405f8be300f6 0x10f400087f1007e 0xc402f8853105a 0xfe01c87db062a)) (q (w 0xadc58d806f0691 0x2d9203cc9390d4e 0x1bdc39c829f1b06 0xfc4cb807917c6) (w 0xc418a811300be 0x10f400087f10fb6 0x11a401c8853105a 0x21e201cc0010072))) (q (q (w 0x78403a88a706ea 0x22ac324888b052a 0x10f414086ce807f 0x22ac32788d3007e) (w 0x70a03ac03900be 0x2f8c422804d11e2 0xf9408f889d18e2 0x1a2c1fb82810036)) (q (w 0x1143c187d70676 0x13618a8e87108a 0xbcc4578de10035 0x1f5c026814d083a) (w 0xcec018800100ea 0xc5401c805f00fe 0x209401f8828809b 0x17c03f833b009a))))) (q (q (q (q (w 0xc32e403f8072 0x19043348ab90d3a 0x20c34d8699168a 0x2e9c253894b00a2) (w 0x37245ec84f903c2 0x1da43f487e30fda 0x22ea001c0010f8a 0xcec0ea404d86de)) (q (w 0x425a4051891e 0x1d40288eae80eb 0xfc02481390006 0x43a028c5190072) (w 0x1f45a2848b0926 0x31d444e80f701fe 0xa541f2869710de 0x20944148b8310e2))) (q (q (w 0xcec02887751042 0xfc02481390006 0xe01c8519062a 0x21243ed837101bd) (w 0x43f88853052a 0xe4001882d08d2 0x32b401140038002 0x123c1198431087e)) (q (w 0x1da43f487e317b2 0x2b2a011c0010f8a 0x26d201cc48f0462 0xd1462c8307122e) (w 0x23940d582a90212 0x1bc2098b1b1186 0x1e840648b8f0852 0xfe140801b07ca)))) (q (q (q (w 0x270c06c84f707b9 0xfc21884371182 0x1bac1f283d90e1a 0x234c01c8821104a) (w 0x193c49d867110ce 0xcec27a82570c92 0x14ec28c80010046 0xc140801b0226)) (q (w 0x8e18a805f0062 0x8c06481c50215 0x8e00080030a76 0x67c11a822d1be5) (w 0x26d41a2403f82f6 0x7642138229061a 0x1e404982a90212 0x1bdc21f811f18d6))) (q (q (w 0x1e2c424803f038a 0x8c3ed87f1105a 0x44c140801b0f42 0x17c01883150002) (w 0xc064853b061e 0x1a644698d8e8047 0x1f8c05d801b1ae2 0xc5400087e90fe2)) (q (w 0xc01182090982 0x14602f8280807f 0x6c01c8d711049 0x193c43388d300a2) (w 0xc5427a833b0c92 0x8c10484c10a76 0x35c2028c03f0006 0xa2400d83710d36)))))) (q (q (q (q (w 0x1f6c42482c30502 0x17c18a803f00a2 0x8c10484c10192 0x103c01a403f8006) (w 0x8ec19680ed0d06 0x115c15e81711182 0x1b8c07482df0586 0x19a433b8c6d093e)) (q (w 0x1fc43f18d710d32 0xc418a80010fd2 0x1304064853b00be 0x5ec00180230412) (w 0x16d2018c03f0272 0x194435f83ad0482 0xa246b8869b10ce 0x31da028c33b0272))) (q (q (w 0x7840288c0109ee 0x4e419d848f00ea 0xeb2028c2090982 0xa243288641009a) (w 0x2e0c6b882c30d36 0xcec02887cd104a 0x82426080c9062a 0xfc09c80030046)) (q (w 0x401f84690062 0x8e5ec82b88007 0x13e445586511661 0xfe140801a8063) (w 0x11fa001c0470005 0x1224052404d8002 0x6c074821680a3 0x168c1228c7b1cfa)))) (q (w 0x9dc0bf82cb044e 0xa7c621808f047a 0x1d0c6c183b30512 0x1f6c3e283290fae) (w 0x40c087c90f9a 0x17e00183150b96 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,129208052826167),(4,36574175471427284732870712),(7,16174530593),(9,98967590600851),(11,5387097863744825712655),(13,14362787926),(14,136352328269855),(15,15704932439),(16,8782530966035846037480816169443342),(17,6937153601551558143637048504352823),(20,14429347855),(23,9150643509286304415790),(24,2454456322406842484918067816349728),(25,131953945895024),(27,1917043),(28,7140004938915411448747889822990368),(30,136351925387379),(31,12214747222),(32,12987471698275460718624),(34,16107331696),(35,2039994),(36,1761313),(38,12482723873),(39,747805852612901954708832616486),(40,33853797202363193859080249),(44,12483190848),(45,74961887160647514367918126),(47,614090803705532941500238118944),(48,58035339139938382456430656),(50,14362878139),(51,9150666050926625734753),(53,8670987630975894478894),(54,1058448727105191982),(56,963870386419859479),(57,4868347812305910135883642096189487),(64,1288059732145463303),(68,1116995521522630702),(70,61146942257474661218891827075759939618),(71,87420906364974),(73,87420772081710),(74,1292589724481404966),(76,118210050646062),(78,14508844018487257410486286),(79,100616522227758),(80,842273746303639598),(85,8670793936604800802862),(88,94018043199622),(89,124807254859944),(90,1916979),(91,12886147105),(93,118210385412143),(94,849263441162063704976221536281),(96,614091105937086966686504869935),(97,129754922918058),(98,131950657454192),(99,1058463570847686771),(100,1925315),(102,1085496717980688430),(103,92919940833326),(105,299607786041985620508739362830),(106,264949393471234821048244518918),(107,8671010148971480932398),(110,103669853607938883508887577),(112,1823976541990764550),(113,1035928528602734689),(114,299616250293804031866558930976),(117,1085497265588928657),(118,1035927981128998959),(119,97318121644078),(121,11437526309087280939033),(124,12886425631),(128,129207046324394),(131,111227890528354850233040943),(133,12886081569),(134,1035927981061619759),(136,1072086299564922611997035716622),(137,8671005642624014049326),(140,7489814991473813487630),(143,2312449739784081361135498239950880),(145,20106906153538239719257918478580187158),(146,1917106),(147,98968060395688),(148,7261870236191087639692204715663382),(152,7969808679346279465096),(155,869298094323687600),(160,127004801294382),(161,247723820377620494),(162,96768433111086),(163,69823362131476081516896302),(165,132503030800430),(170,74962256199084284009766926),(171,11806425149669825126432),(172,1917143),(173,1053936882281431087),(174,7084346956007787855919),(176,102815813951534),(177,97318255845422),(179,7084382987553854324783),(180,851278747340455983),(181,1917111),(182,72544035498885960337907759),(183,1062978718233223214),(190,36572035410387666330664985),(193,1040428282355720238),(194,1892466),(195,2398324453402820730905),(196,4766829272729370187430001906024479),(197,107212987293711),(199,871582329921244422996807303200),(200,1085460979356147758),(203,12987624822859532550176),(205,132503030833198),(206,102815948431406),(208,12987588758330063642656),(214,68457675951880885720854163112413380640),(215,2040042),(218,166029410197518),(220,19442231328228242143259605249863049250),(222,255045873156951779398740230154),(223,873792345753075846),(224,873796743799586950),(227,873791246241448070),(228,1117024663345430617),(229,3813556026193075980536481566605326),(230,57128275416953138807308302),(232,10994750418568285085706),(235,20106906193156853304402915175497547814),(238,7084369466306188484638),(241,14351814606019314769930),(244,15704997916),(245,9150449851753615007760),(246,129758143799342),(247,15704997921),(249,1012721392360838498943123038222),(250,2039922),(252,846779545893888046),(253,1080966727187955758),(254,34155844189812917233008671),(255,7158178970498057330734),(257,2271889873847502041422045460684834),(258,1837530777085706321),(259,100066228879406),(260,1085496717980680239),(261,1080963428250681391),(262,1072086299564922611997169942559),(264,3800466176179932749849),(265,1042382087327481035551121268758),(266,16711688379),(267,2454456317570585903216530626387990),(268,16624574865262352122691598),(269,1085468126920122414),(270,15503728827),(271,1499250),(274,247603725516224686323537100806),(277,579414578187585196351361695791),(279,10994736881380184383498),(284,467997858884264295008499187759),(286,1058442679187234862),(289,7748141471044366229518),(291,708172733762614003680923615263),(292,132503030603822),(296,8633918497493259206703),(297,1116992773347090489),(300,1085496715833114769),(302,579418808837617502599097942063),(305,96722736381093845670412320),(306,102816485367922),(307,8892366574258851520558),(308,136351925076083),(309,129205704024110),(310,2398324453952106733582),(311,1053940729431277682),(317,2028401908288117789427740214116358),(318,7158178972145177116786),(319,1058449279075696686),(320,1761394),(321,124808731189362),(322,842272097036230702),(323,15235440754),(333,8855256894083166822423),(334,132506923171984),(336,1062978719843835950),(337,26296202859673312393682958),(339,819754100241612915),(341,1085494515199189038),(342,7158187983745028677678),(343,72844680538322124657705006),(344,1085466478256726062),(345,581890458266155952502844833838),(353,132506923319472),(354,14161436786),(355,1080943082922696719),(356,7158048349614041513999),(359,14362820694),(364,1585369333080416288),(366,134704335839346),(367,1058451475145834560),(369,1117019165787865203),(370,102816350888050),(378,1085497268072104081),(379,8892389116446512390202),(380,648596970684858415),(382,15436898419),(383,8670811988389457387634),(384,102265185525793),(385,56826413437437135541125235),(388,614090803521047506708350033967),(389,1117021912754921587),(391,16174653495),(392,136905036890226),(393,1117022462577901683),(395,716157013214765191),(396,968361341395017863),(397,34156102475772741496127520),(402,124806650757288),(403,1121499673859096746),(404,9150449853955188408377),(405,2398328957002448101393),(407,3793263735438554786575352534868118),(418,1638594),(421,1117010367815245913),(422,119311441608857),(430,6936818044912748806259),(433,132504104575091),(435,103371643899066700337438802),(436,614076294787898632879999500320),(447,851280397144834163),(460,842273747041992818),(461,1103481976277581939),(467,136903761871001),(474,106115422896298),(476,10604142625),(477,134702725021810),(487,71031291804385585078034547),(491,1121502422503882887),(492,12618117929805699014681),(493,9187428918740993122419),(497,6899902032168378056819),(499,226506979418144),(503,842273197487636595),(504,963881381267652723),(508,61146921975065661993044060364001869858),(511,1099007514245226610),(514,12618036865013211652127),(516,842273747646120104),(522,1945621565987807264),(525,98967590625448),(527,950359589014364275),(528,1085466478256726161),(534,1085473625149415595),(540,436896997509955606),(541,1121523863584678041),(545,581900130225930512271197724686),(553,129207783759947),(555,132505178488977),(560,12214255649),(562,6715330995445109481526),(566,7748069404104479465486),(582,15054083459546891345990),(586,6288161053426657768778425201737759),(591,12618117938603604238358),(594,657601420891267103),(596,134156257861819),(610,194621209395299),(615,98967926169768),(622,16175161520),(624,869298094189404320),(629,132506923507906),(632,16175161393),(634,96722957958226299228446752),(637,103366643761311),(648,1117024664621465768),(649,36574175471421786637598734),(650,16624574905798597462450198),(670,1085496717980688557),(688,86871284777103),(691,1022573837773095336522956595222),(708,9150449851754554531870),(709,9150666030035837517881),(726,614090803521092542702476001312),(751,14315123789751604543522),(756,1504281447962853390),(761,1080950779504091151),(768,3383583),(772,3514655),(773,3547423),(774,14647165183078376472610),(775,217710953578554),(776,107295856132375647535620130),(783,3252579),(786,1360122824748253201),(788,3481903),(796,11806461178467179749408),(802,13872496542762075086873),(803,711649014735487006),(808,3547457),(809,36572404390318332344270870),(819,2951812335760220307470),(820,3514703),(824,3383639),(825,3449175),(829,1035908187906162790),(833,864778550032515136),(837,1080944184179867760),(851,1116972981198831736),(859,61056435924611024069853206),(861,15705006261),(865,3449191),(869,2040035),(870,1859767),(872,105563317084184),(873,115462278439051),(886,131953878524016),(892,450657930411919904025178538010),(927,1121528809910419486),(945,450658537199416747288189943862),(949,864771402066083904),(951,1445717610041311280),(952,65288783422201560281792648),(953,237501021814816),(962,2730433392477196206094),(976,1117025214511390934),(978,8855279415932480438384),(997,1117010367815032890),(1011,1080969475833340048),(1027,1058448728715903022),(1071,4169401045560368422944),(1074,11142342353119804121105),(1075,3383655),(1080,1117019159009239136),(1081,1117019161626460249),(1082,19647258394225192691089440),(1083,12987624852550708895776),(1084,279794095989347741577211330592),(1085,2941215),(1086,19647110820264355939172366),(1088,3449209),(1090,102266796138550),(1093,3383599),(1096,36574286124865180886564896),(1097,128655411011631),(1101,170980568399904),(1102,36573843430029008950460454),(1105,4169450593403546238990),(1107,11142297321521979711530),(1109,11806425149669892284448),(1117,11437526296992653131814),(1118,14508844018487257410519054),(1121,132506923581642),(1122,19647258394216945615552526),(1129,3514721),(1130,2892097),(1132,3481935),(1134,2744623),(1135,3449143),(1138,80273610948704),(1140,3383607),(1142,11843201539279130247199),(1143,11142342363015744405542),(1145,16926990828142991851642902),(1146,2810143),(1152,819735405792378934),(1154,3547439),(1159,1117010367546597430),(1161,1116998272918749241),(1162,8560329705973458714759),(1168,106115422896282),(1171,3579064702805016444960),(1172,102815008735374),(1178,19647258394225192422604814),(1181,3383631),(1190,19647110820264355939139598),(1192,1466517),(1194,14508844000472858901004302),(1200,3481969),(1212,102816753819802),(1219,8053899350),(1220,16710942806),(1225,19647258394225192691040270),(1231,13208332681418425950255),(1238,132506990280848),(1241,19647110820272602343530518),(1242,65289410679054060817121415),(1243,132506923581610),(1245,16710811702),(1246,1116999922856960055),(1248,123616539322239865447612450),(1250,132506923434153),(1254,279794095952431733781381193750),(1265,1085497268072218825),(1274,87421241942158),(1277,10551929453569168900127),(1282,14206428078128464511811598),(1288,34154552733070276633559054),(1293,19647110851799450076315670),(1299,16926990841650492131688462),(1304,10551929453568162258958),(1306,29319698144468883111936022),(1313,193521630584864),(1315,3579064711052293357600),(1318,16926990841650492131721238),(1320,1657386792527921249),(1327,869297543158374545),(1330,36574175493948582075834438),(1333,4169450606599229489222),(1334,15704998003),(1336,10551929453568162258970),(1350,12322934004627232448586),(1355,96718234826095207838384153),(1356,4169297444625050714129),(1357,13577312603837364265008),(1368,3579064702805016444957),(1380,3579064702805016510496),(1381,12987052816778589241376),(1387,106115422830746),(1389,3579028655864109285398),(1394,824246703410593939),(1400,34156139337718097458356256),(1401,463043376060961994285355622414),(1402,235852828254240),(1407,1058448728715944075),(1408,544988885588344857),(1412,122105197422654854925770786),(1413,115462278439071),(1415,102816485294234),(1417,1058449279075737739),(1421,87421443268750),(1431,1099010266178748588),(1432,130568453148416927244681254),(1433,26297162157928485549760526),(1439,103366643761299),(1450,1855545175863590960),(1451,118208171499662),(1452,873796744135131270),(1453,118208238706835),(1462,11031603344631304355874),(1466,34154552751084675411476494),(1470,963870386017198219),(1473,1035927976296177703),(1478,86871082655759),(1482,8855401009271242760281),(1487,26296202859679909463449614),(1488,1504264404458881038),(1492,864777994169081871),(1499,102816283967647),(1503,105563720712225),(1506,1035914781552861214),(1507,810742502202261534),(1513,873801694353555615),(1515,111063292403859),(1516,1035945574924869696),(1521,87421443252359),(1524,128656954572938),(1533,8855301933373747224606),(1538,132504171815088),(1558,74961887183172657987985472),(1570,1035914782559297551),(1572,13577348635934797389872),(1574,8892141388778314014750),(1575,106115422945456),(1576,64684246680382504472526987),(1577,136905036882101),(1580,134156593750204),(1583,31133049948863736691679246),(1589,136349643120727),(1590,12322888965331752443921),(1592,16107307089),(1594,13208337187767973240879),(1597,136353804386393),(1601,57128054056024804384047118),(1603,1116998272919207993),(1609,1080963972637270070),(1612,1288055334098952214),(1616,129205167022126),(1625,12322934004627232448526),(1626,86869002559518),(1628,824246703410593945),(1633,103366643605651),(1635,34155733468816078933450784),(1641,13872496542763753201720),(1645,129206710657163),(1653,842260551761551505),(1657,102816485359770),(1671,96768164479022),(1676,2951812344557387202574),(1677,9150620988537844391975),(1680,1504242962169978911),(1681,12322888959833321889823),(1683,7158129427602614665262),(1688,86867861430287),(1689,12618009843414642122777),(1690,11806425149670160719904),(1692,26296202859679909463449626),(1694,1771099121151472033814),(1695,1080969473349263407),(1698,111613383762090),(1707,62871559003796005113151628),(1729,176479200354336),(1730,36574175471427282584993817),(1735,1585333595798167584),(1739,26296534923593984359268377),(1741,819741997224288271),(1743,12886196257),(1749,16926990787607296603275286),(1756,792356585258722879859044245536),(1757,15906463915),(1759,132506923376816),(1764,1080969470195408960),(1765,96723215973969593341706272),(1768,4169450602748791087136),(1769,508966138500882464),(1772,4169401045560099987488),(1773,11806208971939774726173),(1776,36573585103541737923993632),(1783,1581239),(1788,113643491624268673533354039),(1808,136355146842232),(1814,128655344189494),(1815,15704997984),(1820,237499880914958),(1821,1058457524204880006),(1822,824246703410520199),(1832,1080950778497736734),(1838,1080990361923018823),(1839,31133418919791602235424800),(1843,128655746875456),(1848,8486367031562886520896),(1849,132506923581595),(1859,8855473083357954695207),(1860,1058470170803527819),(1867,12359863518272464486432),(1868,72542633375177580191539238),(1875,31131906138136776894832665),(1876,7158160953350030549130),(1881,12483190880),(1893,7158178974346951868550),(1895,8855473062466562695215),(1899,58639839069354975732777094),(1901,1121528814205796521),(1904,96768432914478),(1907,8560262142083443318919),(1908,4665484102188652763256395961466894),(1933,1085462078800461854),(1938,93469629595694),(1939,7084369463005371957271),(1940,1058448727910498350),(1955,34154552733070276901994527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576214 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c03ac5cb0099 0x1e646a803880bf 0x1e427a407b8036 0x13d42d1807a80f3) (w 0x1f1419483150a76 0xc18a87cd0fb6 0x1d42e5805f0002 0x1ee6c187cc80bf)) (q (w 0x22aa03fc0f10425 0x1f1419487d700f6 0x172c000805f062a 0xb62026c5cb009a) (w 0x13d432788d305ee 0x1342e587db0006 0x2df2026c07500b2 0x1340c240598346))) (q (q (w 0xa542a4404d8006 0x1342cb800280bf 0x13629b83f88007 0x374203ac00314d9) (w 0x217c1c783110a6e 0x40018e6680f7 0x12344e085b88107 0x194433888810766)) (q (w 0x19f433f839705f6 0x65c6f083690d0e 0x1f4c3e5872307ca 0x1f3c3ed83290f9a) (w 0x61404180010eca 0xc5403a82810036 0x7a41c88de08117 0xc5400d80031c5e)))) (q (q (q (w 0x20c001808b1c42 0xc0f780750502 0x3e43a04003808e 0x401e80758b36) (w 0x87c3a0403d8006 0xf40018001003a 0x76001800100ea 0x1f4a01ec0031109)) (q (w 0x172c1a580e50b4a 0xf42d382cf04d2 0x1d675980470dda 0x81a041c2f91635) (w 0x1d410f801d0006 0x24603a82808117 0x1eec08f807b121d 0x1eb43d587611926))) (q (q (w 0x22c03a80030002 0x87a03dc091059e 0x61403d808b80ea 0x22c3df407b80ea) (w 0x1ed203dc00300f6 0x1d4001807b043e 0x118203dc30100eb 0x1d403d8003043e)) (q (w 0x19c759821e80f7 0x118403d817b1c7a 0x42a03dc00300ea 0x169403d80750002) (w 0x1d6001807508c2 0x1ee6918a8d0e99 0x17a03ac04700e9 0x27d4058408b89ee))))) (q (q (q (q (w 0x27c0c8823d1d52 0x740478d0f007a 0x23e53680750492 0x58c75484af02f1) (w 0x230c4db81ed053a 0x7603a801d0a76 0x72048c0e311c9 0x29b4047803d05fa)) (q (w 0xbf41048074803b 0xf200eca6d003a 0x2ac200ec01d0b4a 0x243c71682c30512) (w 0xe443da80750502 0x1eac00087ad0e42 0x87a000c01d0006 0x60238001003a))) (q (q (w 0x2c0718047101d 0x1fe400080030f62 0xc3d885a50002 0xe1b680018002) (w 0x374a00ecd450001 0x1fc43f18d9f1ce2 0x14d429b801d0fda 0x465082fd0542)) (q (w 0x41408064807b 0x219c6e48b54808f 0x13140ed828909ca 0x187c27c8f251dc2) (w 0x1fc43f187e905be 0x1464023860f0fda 0xf400180011942 0x6c0148ba0807b)))) (q (q (q (w 0x29ac35483e51276 0x21f203ac4f914a2 0x7fc00d82890052 0x162c1f181890276) (w 0x32843df80330eae 0x812019c0010752 0x7cc2158cd30b0e 0xa4300893b1102)) (q (w 0x98c00d86490c96 0x1dd439689130312 0x1d43da874d1042 0x1d600083a91b3e) (w 0x1acc40f860b048d 0xa24121854b0052 0x20b40ff84b1087a 0x1d43e1805b0eb6))) (q (q (w 0x14dc29a84130066 0x328417e8d9f0542 0x1d6000803d0752 0x23e19d8d8304c5) (w 0x1d43dd8849104a 0xf41d48d9f0066 0xf9401f40338002 0x62440d403f94ca)) (q (w 0x1efc14087570b16 0x397a03ac0010752 0x104c140801b091e 0xfc21e853702de) (w 0x62400d403f8002 0x1ed43a689130502 0x91a04bc0010752 0x76c00d83e5012a)))))) (q (q (q (q (q (w 0x1d6c0178f250502 0x1d4650803f0f86 0x23c424402f8002 0x1d404b802f0f76) (w 0x183c6cf861f098a 0xcc01e83a90a32 0x7ea017c0030002 0x228a019c0010156)) (q (w 0xa240198825087a 0x3ca40a2841300de 0xa8403585350a6e 0xbc0fd8ca105fa) (w 0xbe017821f0002 0xce00084af07c5 0x401985d5167d 0x328417e82a10a6a))) (q (q (w 0x166c01781f50002 0x854000402f805e 0xf616d80008067 0x201fc2650001) (w 0x8dc0004075873e 0x25611f8000811f 0x204bcca10001 0x54c000409b84fa)) (q (w 0x2960a88000813f 0x2056c14f0001 0xe1400040af8706 0x2fe1c480008173) (w 0x2065c38b0001 0xe3400040d1870e 0x36e001822e81b3 0x206fc19d0001)))) (q (q (q (w 0xe7400040e382c2 0x3e6172800081ef 0x207fc37d0001 0xc3b141038742) (w 0x43e17f8000820b 0x208fc6d30001 0x13ec000412195ae 0x4b662780008257)) (q (w 0x2097c3030001 0x314c00041338616 0x5264bc80008273 0x20a6c4090001) (w 0x2f5c000414f99b6 0x13e001804e82a3 0x20a9c4a90001 0x7e4000415f99e6))) (q (q (w 0x58e1da800082c3 0x20b7c1ff0001 0x8e400041718456 0x5fe675800082ef) (w 0x20c0ced70001 0x94400041898f4a 0x6467448000831b 0x20c9c3990001)) (q (w 0x9fc000419586ba 0x66657f8000832f 0x20cec8070001 0x2f4c00041a5850a) (w 0x30e06180008357 0x20d9c1fb0001 0xa8400041bb8776 0x33606680008387))))) (q (q (q (q (w 0x20e2c8930001 0xf3c00041d59986 0x76e193800083b3 0x20f2cb130001) (w 0x2cc00041e79616 0x28605080008167 0x20f4c2ad0001 0xf8c00041ed855e)) (q (w 0x7ce29e800083df 0x2f20fbcaf30001 0xfbc00040bd8006 0x7ee35d800083f3) (w 0x20ffc3ff0001 0xacc00042059242 0x8261978000840f 0x2032c0650001))) (q (q (w 0x16c00040d781ae 0x83e587800080b7 0x2044c0890001 0x2edc000421584d6) (w 0x72e0e58000844f 0x2001c00303a1 0x297c00041d184ce 0x26604c80008453)) (q (w 0x20a3c1470001 0x874000406180c2 0x1ae0358000843b 0x2115cecb0001) (w 0x1b4000422d9252 0x1b601780368003 0x3fc5f482dd165d 0x38c06f8125015e)))) (q (q (q (w 0xa0206fc02f00da 0xf9c2c540ff80da 0x8be5388d390c02 0x243c27c83e50635) (w 0x1efc3e187bb0f7a 0x123c00442318036 0x1d4c3ad8e510b12 0x2f6452340098eae)) (q (w 0x1adc32984131b92 0x16c05f848f071e 0x2411780fd0276 0x6c09282cd0462) (w 0xe3c09d80be80b7 0x244c07e86530df2 0x1ed43a6882d0fc6 0x6c09282cd00b6))) (q (q (w 0xbc07f806503ea 0x367a02dc0df00da 0x5ac02d804900ca 0x1014424402f805e) (w 0xd9c487848f0eb6 0x25c092405b8036 0x37e04b803680db 0x38c03680af04de)) (q (w 0xbf4066406d812e 0x2cc4db40cd805e 0x1eb453887448167 0x38e328860b0762) (w 0x3640f4814b0165 0xa1c0c840ff8172 0x33c1038e3b029e 0xac409381451a4e))))))) (q (q (q (q (q (q (w 0x33407f803f01f2 0x336036802f03a2 0xb1408f40ff806e 0x3b8406781c700c6) (w 0x3e41588127028a 0x33407f8125007e 0x1b601781d100da 0x64c0f682fd00d5)) (q (w 0x2e2035c097033a 0x5bc0cd814d0166 0x5ac04b821b00d6 0xbe036802f00d7) (w 0x582036c0910d4d 0xb8a009c0130206 0x2048c02f0132 0x24e08982070126))) (q (q (w 0x7ec16281a517d1 0x2b404980ad024a 0xf62048c02f0122 0x43c10340b3817a) (w 0x19c412816b0156 0x284056806b0366 0x70a033c091005e 0x24c0cb82fd0baa)) (q (w 0x19a017c02f015a 0x5e2017c02f035e 0x166c017406b9d52 0x4dc153402f80ce) (w 0xfc0af406786fe 0x2460578124807f 0x2fa011c0230fe1 0x2041124093871e)))) (q (q (q (w 0x1fb431c88528103 0x37c0c240a18f7e 0x12543da40ab805e 0x60c0778560815f) (w 0x83c000802f0026 0x49a000c0ab03de 0xda009c1f9041e 0x601781850002)) (q (w 0x362066c8ed075d 0xcec15140138026 0x25c0488000819f 0x6c069876a8123) (w 0x2e42d1821d071e 0xb2448086470382 0x294048802f0d4e 0x1f8a04bc001013e))) (q (q (w 0x2b2c3da874d01a6 0x6c071868718e2 0x1f9c0ca85a3071e 0x5bc144813b043a) (w 0x22403780d70002 0xbc04881411e4a 0xc92044c037012e 0x66c4db853b0186)) (q (w 0x224155800102de 0x601b802f0122 0x46cf821d005d 0xbc2d2802f030a) (w 0x51a000c02f0b2e 0x4055809903f2 0x16940178185005e 0x14a40a84001805e))))) (q (q (q (q (w 0x4189825f02b6 0xa9c2cc800d01ee 0xbe090820500ca 0xb8c05d802916e9) (w 0x19cc02d80ae8113 0x2048c01b11be 0x88c1c78d9f0112 0x6c01482748113)) (q (w 0x162c32480cd1116 0x1efc74380a10fda 0xe3c6cf80890eae 0xc4a044c2230002) (w 0x34415381511b76 0x1eb2044c02f0112 0x2ea45ec87451666 0x229c62240978036))) (q (q (w 0x6a04cc29504e2 0x78450280fd0176 0x1d143f487ad1752 0x107c0aa40ab8002) (w 0xe3c19d80cb010a 0x222c3248d351156 0x1acc04640af8132 0x366c1068f471326)) (q (w 0x1d843db87bb0f86 0x23614a8519015e 0x1d6c0ee81e103ad 0xa5404687530e82) (w 0x224000802f0156 0xe3c32480a0811b 0x17cc13a80bf1116 0x4017808d1d0e)))) (q (q (q (w 0x14c333408d8112 0x107c06c405380ae 0x1d145d487e30486 0x15e0448001005e) (w 0x28440f08d831049 0x286000833b1156 0x346c49a838f0329 0x21400082950142)) (q (w 0x2be00080570112 0x2e62a68c930f69 0x366c01084f90d66 0x2bc3db87bb0f86) (w 0x15c14a808d036e 0x784018408d8002 0x1d4c3a0875b03ba 0x40178057011a))) (q (q (w 0xc402281ee8063 0xbc6cf80370112 0x9345b6804e8063 0x15e2cc801a809f) (w 0x236502808981fa 0x25a044c0890f59 0x237c191856d0b32 0x7840448c990c0a)) (q (w 0x43a287e90f5a 0x6a044c031005e 0x18ac304859913f6 0x2be0008295114e) (w 0xe5c09e813f0101 0x18244c988bd0666 0x18ac0428f470e62 0x2bc3bd882f0132)))))) (q (q (q (q (q (w 0x88c047841b0402 0x22414a80370062 0x24c49a40818002 0xa540428001015f) (w 0xe3c0ed40c38002 0x2144c480fd118a 0xc404080c303c2 0x2060008089052a)) (q (w 0x19ac4dd8cb30f69 0x1edc3dd8d9b041a 0xa5401880810ec2 0x1ea040c0010112) (w 0xf6c00d84b30826 0x2a5c1a286fb0b32 0x18ac44586690c92 0x88c04788a7178e))) (q (q (w 0x22414a80370062 0x404087410ea6 0x414a80ae80f7 0x234c521874c815f) (w 0x414a88a70c56 0x15ac433899e8187 0x78445588790c92 0x93c5b680028197)) (q (w 0xc0498af08007 0x32c19983370e9a 0x1f400d8bc50186 0x78403d80af0052) (w 0x1cec3a787530e82 0x42e480890102 0x88c2f9808c80f7 0x3a1c3df87570062)))) (q (q (q (w 0x1140f7807b0002 0xbe0178d9f00f6 0xa9c26e800d02b5 0x4841028363085a) (w 0x1ee04280008063 0xc4c17181cd0175 0x26dc29d84dd0446 0xdc040c2fd0002)) (q (w 0x3462044c001010a 0x104c6df84310512 0xd14111841b1db6 0x44db853b1186) (w 0x21401b808d83e6 0xbf400080310112 0x20401482e28113 0x404480310e7e))) (q (q (w 0xbf4017803703e6 0x2240188d9e8113 0x10ea017c001005e 0xc602f871109ee) (w 0x1d462c830502bd 0x9b435980308113 0x4e43f485370222 0x211441780010066)) (q (w 0x3a405380348063 0x27410583ed0076 0x2541de83450162 0x52401e84e10446) (w 0x403282050242 0x2843f4403b80ea 0x3b401888490076 0x2244228001039e))))) (q (q (q (q (w 0x4b2018c75300f6 0xa543f4807b8292 0xc414484dd108a 0x22401b40318002) (w 0x2be05d80008127 0x1e2c42981fd1225 0xecc19d8599107e 0x3f4324801b015e)) (q (w 0x9cc4aa803b1116 0x21401b800103c2 0x2be00081cf01da 0xc14624853702a5) (w 0x1d5c01982050eb6 0x10ec29b808a8067 0x2a5c2c486fb0272 0x1aa401987451422))) (q (q (w 0x784139888b0c92 0x1d32019c7570002 0x162409c85371ba2 0x1945e287450196) (w 0x1d5c01980290036 0xc40008093015e 0xda019c02f006e 0x37243f1408b89ba)) (q (w 0x188405580db00a6 0x1f94148828d0c1a 0x1ec17787ed0ed2 0x72a029c0010512) (w 0x42cc801b01fa 0x2a4208407580ea 0x12c34583ed006a 0x78c25080430262)))) (q (q (q (w 0x61c479871501d2 0x162c067801b068a 0x177c03a851110a6 0xa2c3c18837008a) (w 0xbbc0298295051e 0xc40f081cf01da 0x4144807b1a7e 0xdc2e4808b010a)) (q (w 0xcc1448001005e 0x1ec26e8bfa8063 0x401982890062 0xea018c037005e) (w 0xce01b80650052 0xd609c8537020d 0xd43e184f90171 0x1edc08886b30f7e))) (q (q (w 0xee6cd8000806b 0x401980350f59 0xa5403d87ac8067 0x1efc01d80330512) (w 0xc43dd87410112 0xbc0e780ed006e 0x11d2017c3b90002 0x6a411440318252)) (q (w 0x159443986448067 0xee019871102fa 0x110454c84130885 0x261c01d8ecf0dde) (w 0xbf400088450e62 0x594302888108d6 0xee03285990052 0xa24111806702c5)))))))) (q (q (q (q (q (q (q (w 0xea021c27304ea 0x18a4739804303c2 0x19401481650c0e 0x29409d82fd0002) (w 0xe5c026852e8077 0xa5411180a10666 0x1cc404c88ab1a6a 0x258400088450fd2)) (q (w 0x180432486070c52 0x11d414a8e5c8097 0x864139856d012e 0x40a1804b03c2) (w 0x3f417e8e730076 0x181c31486050ce6 0xbc09d801b14e2 0x1212026c001010a))) (q (q (w 0x36ac38a80e9069a 0x43f6858b030e 0x14c14a80ba80a7 0x12c42cc8d2107c2) (w 0x9d411185350826 0x6d402581e104e6 0x594303862911b2 0x4ec000804d0052)) (q (w 0xbf40178e730076 0xa2465a854c8077 0x13e45988331025a 0x12c2cc875a8097) (w 0x1d5c44589050d52 0xa40528e730086 0x78401782fd00ca 0x10e000803b0ea6)))) (q (q (q (w 0x55c477804f1a69 0x32cc3a6404b852a 0x18ac2c4866900ae 0xa540f082731422) (w 0x1dba026c0010e8a 0xa54477804b0006 0xc57a862a8007 0xcdc199874d1ca2)) (q (w 0x1f400d8bc50196 0x39cc3ab804d0052 0x1d4c0f080430e8a 0x401d873b0e9e) (w 0xe28c802f05fa 0x40201dc2fd1ce5 0x1f0a00ec065003a 0xf5c38087b51b0a))) (q (q (w 0x1b7c09680330662 0x23c13888650512 0x181c314801d0446 0x4ec032802902ca) (w 0x27c05289010002 0xd415381f6803b 0x43df82950f76 0x29400e87ad1b36)) (q (w 0x1eec3a0803b0f7e 0xdc01780010006 0x1d2c01c874c8007 0x193c469853b0b46) (w 0x1d141878f1b09ea 0xc3c39f8589043a 0x760018037043a 0x1d2c3a68e511595))))) (q (q (q (q (w 0x22ac32788d30b46 0x743ab85890eb6 0x4001821d0e8a 0x253200ec0030b2e) (w 0x254298402f89e2 0x278c1a24033883a 0x14c4209842b0862 0x137414482710446)) (q (w 0x28c4303862911b2 0xc00085a30036 0x21401b853b003a 0xa01ac01d0002) (w 0x124c10140398b46 0xb4442985b50b66 0x2e7c4a688ab0aca 0x1924302888101fa))) (q (q (w 0x20b201dca310c02 0x34d404e824d035a 0xec2c5833b052a 0x28c40a186010c92) (w 0x137c01c801b01fa 0xd400e8003043a 0x3724565403b8002 0x28c4300867d0fc6)) (q (w 0xec3f880390036 0xd400e8003043a 0x76000801d010a 0x7401ac5970005) (w 0x6c0c787b4803b 0xa5401086870b46 0x1eb43db87610f7e 0xe600087c3043a)))) (q (q (q (w 0x1f0c00d8d8f0f69 0x137414480210d0e 0x46cd80390b46 0x1eb43db87610e82) (w 0xd40018037043a 0x762d28003803a 0x2fa010c5a70005 0x25404f80330baa)) (q (w 0xd62cd80028067 0x1f8401cc48f01c9 0x1fa43f687f10fc6 0x90c25584428077) (w 0x17a021c085087a 0x19ac3598d2108a6 0x2084408811107ca 0x2140218871104a))) (q (q (w 0xec000829505fa 0x1a1c0d040439bde 0x1361a18dda8097 0x3840268b090419) (w 0x32640b280f5027e 0x6402586510c16 0x214c40d8735018a 0x10c41b87830be6)) (q (w 0x37bc00080330076 0xd4010801d0006 0x166c01c875a8033 0x1d4c00185a70e96) (w 0x1d3400c8757003a 0x9c200cc0370032 0x1f841448d2311ba 0x169c209822309ba)))))) (q (q (q (q (q (w 0x37bc00088c3136e 0x37bc3f482fd006e 0x640018def1752 0x342010c01d0002) (w 0x10c41c789c5029a 0x88c1448d191326 0x26dc73984dd0826 0xd60f980011186)) (q (w 0xe664c88f5093d 0x417e80850069 0x10e0a6815e8077 0x7400c803b0005) (w 0x3132010c0370042 0x13745c682bd0086 0x37bc3a28e73006a 0x7cc00080210006))) (q (q (w 0xdc00c801d05fa 0x37bc61687e28007 0x1946cf80028033 0x7ba001c0030092) (w 0x166c02b401d837e 0x5cc01582f88043 0x21c0b8403582ea 0x314201dc00102ea)) (q (w 0xec0b881a3010e 0x124451a40438002 0x2f643828f271b92 0x2e0a025c46b0fc6) (w 0xec443a864f15ea 0x89c1c78223009f 0x414a8b5903aa 0x89c64180d080a7)))) (q (q (q (w 0x17e6ec8b8280af 0x143c11089350662 0xa540ca8013071e 0x143c2df82208027) (w 0x5a46dd841b0bae 0x107c0f38013011e 0xf414a805703b2 0x1bc05180a700ae)) (q (w 0xa54029817902e6 0x1140bf83450096 0x84000810d003a 0x4e00181d90b2e) (w 0x2b2201ec295009d 0x1c543df8b950672 0x3441c7803d1052 0x88c6dd8139054e))) (q (q (w 0x2f8c0f783f10096 0xc0008013000e 0x2b42cb802108d6 0x6c2009c003006e) (w 0xd417c801d1636 0x106a01ec0010006 0xd140bc8ee70a1e 0x36ec08483a70272)) (q (w 0x7bc04783f10362 0x76401a803d000e 0x11ac01b80030002 0x2b4009844d0042) (w 0x5d2009c59b0006 0x86043817900b2 0x7bc15381d302b5 0x45c0bc404b831a))))) (q (q (q (q (w 0x76400082f9003a 0x1843f6404f8006 0x840bf801c80a7 0xac024810b016e) (w 0xc0bd817302ea 0x2b42cd80130093 0x76401b40138006 0x284202cc003003a)) (q (w 0x1bc05d8c8700be 0x2d6c5ab804f0346 0xc00081c50b46 0x321c2b3889080bf) (w 0x19f401e817f1e4e 0x37243f88acb091e 0x4c00187e30f5a 0x321c6634067801a))) (q (q (w 0x5fc041407598d6 0x1fc386407b801a 0x1d4325882d0f6a 0x19c14a8c6b1b96) (w 0xc03d80450026 0x17c00d40678002 0x4c02c804500ce 0x31ec643812280bf)) (q (w 0x3a408e81090036 0x37243f8806102f2 0x1c3f687e30f5a 0x2544097813480c3) (w 0x940d8834d06fe 0xa40bc817300ae 0xc000811d0632 0x1bc68c4067800e)))) (q (q (q (w 0x2f8c0848c7102f2 0x1d6030829500ea 0x2f8c0748c6b0425 0x189403786eb02f2) (w 0x1924325888b04e2 0x20b448987b51156 0x6c1f8841300ea 0x184000829500ce)) (q (w 0x1c0f782230026 0x19a03ac00300be 0x18400083191a7e 0x186001801300be) (w 0x214c14d82170e29 0x31c41638d1880cf 0x104c0338be31a7e 0x18400d83f10392))) (q (q (w 0x88c03a88290b16 0x17c003800103de 0xc05680030026 0x4c2d2801880bf) (w 0x8ac02b401980be 0xc00080290066 0x1bc0354029806e 0x31c1158057044e)) (q (w 0xdc00180010052 0x114019868a8053 0x401b8029052a 0x4aa00cc01900be) (w 0x34d4138838f0446 0x38e4014c651120a 0x1c2d383f10826 0x34fc08d817900de))))))) (q (q (q (q (q (q (w 0x5e4029831718e2 0xfc2019c0070236 0x1c2d381c90232 0xcc4148c7100de) (w 0x6408d8179062e 0x17c00980030002 0x662d2806c8027 0x4e00180ad0025)) (q (w 0xc00980ad0091 0x5ec65c80b68067 0x4c00180ad0066 0x57c15e84ce8027) (w 0xc5ac822704b2 0x29c12c4033801a 0x714019817902e6 0x3401e80030002))) (q (q (w 0x2714267400d8026 0x14ec4db84570272 0x3402c403384b2 0xc0ec801c801b) (w 0xcc0d88034803b 0x4c00286cb0002 0x232019c003001a 0x5e40ae806f039e)) (q (w 0xcc5f18109135a 0x23c00083f10a52 0x1664006800703de 0xce00180130d96) (w 0x137404081cf02b9 0x5e403780010b46 0x23c08e83190006 0xd6001800703de)))) (q (q (q (w 0x154c22581f11229 0xb8c17a80c102ba 0x23c009800109ba 0x7bc1f885290a56) (w 0x4c0068035000e 0x169c006c0370066 0x106c05489c48067 0x5dc12d81790362)) (q (w 0x2b9408a807b044e 0x400c822b0302 0x59c3b840198b36 0x6c4366852f0412) (w 0x14ec275813309ba 0x5cc009859b0002 0x5e4012802d0006 0x64003811b062e))) (q (q (w 0x4c0018033018e 0x169c063400d801a 0x4e00980030032 0xc2006c00d006d) (w 0x2b4006401987ca 0x1ec05b400d8006 0xac0008013003a 0x340bd817302ea)) (q (w 0xc05680370006 0x13c0d38b5a801b 0x1946f7801d0006 0xa9a009c037001a) (w 0x81409783bd0416 0x1c18c8def01ee 0x3400180130002 0x8141cd8152803b))))) (q (q (q (q (w 0x12c00e8def0a76 0x140068def0002 0x340328013000e 0x362001c003015a) (w 0xc0fa4005837e 0x1ed41088700800f 0x87a006ca271dd2 0xc14040138006)) (q (w 0x960018184803b 0x17cc3df8e870545 0x16b41848cc70eae 0x31ec0c28bbf190e) (w 0xc000801d0036 0x8443f4402b800e 0xb63a287e30e0a 0x34ca017c085005d))) (q (q (w 0x1d045e2875b017a 0xbc018c6fb0e9a 0x6c0388025005a 0x45df802b003a) (w 0xae0038c870006 0x1d143d68ea70fd1 0x87c015402d8e0a 0x64388402b8006)) (q (w 0x19cc46f80010672 0x8443dd40198d86 0x181400c87b50e02 0x6612980011932) (w 0x1c143f480dd0045 0xb40fa8c868047 0x2efc0018001004a 0xbe05a89cc805b)))) (q (q (q (w 0x6400f82cd0019 0x1c400d8001010a 0x2efc0158025003a 0x614018400d805a) (w 0xbc3ab830f0e7e 0x1d0400e801b00e2 0x2efc016800d0df6 0x5ac000802b0006)) (q (w 0x614011400d8056 0x7400d80070fe2 0x663d680010006 0x8e029868302e9) (w 0x1b4200cc0130031 0x234c43b402b833e 0x214a016c8ab0c9e 0x1efc38a8e5d0166))) (q (q (w 0x41848003005a 0x6c0c283090056 0xc0038c87003a 0x3ca015c0010032) (w 0x1c343da882d1706 0xe3c324892711d2 0x2dc1448c591b96 0xc00082c30376)) (q (w 0x9463d801b0032 0x2b40158007003a 0x1a40ad402d801a 0x365c35b838f0256) (w 0xb34056800101e2 0x226c18e402f803e 0x4017871103c2 0x2ca00fc01f059a)))))) (q (q (q (q (q (w 0x1c34416882507ca 0x6c1878003003e 0xb405b802518f6 0xac0038c87003a) (w 0x97200fc00d0032 0x10c22b822d004e 0x4ac0d884650042 0x1f0c580838f0356)) (q (w 0x71400f87010f6a 0x1c0158019015a 0x3400e802d0002 0x1e43ad400d8026) (w 0x4e29d87410e9a 0x3400cc003008d 0x20a414a8954801b 0x1d343f18b831a62))) (q (q (w 0x28c443d899e803f 0x1d5c2f98e5d108a 0x13141998610804f 0x90a015c2a312aa) (w 0x45d48097089e 0x9c07e802a805b 0x17cc3c18e87106e 0x400187570fda)) (q (w 0xcec68d8d3c804f 0x7c01682951366 0x7e00d800101fa 0x9c00f80090e99) (w 0x9428c801d0036 0x144c00d4009800e 0x1eec6cd82951926 0x1ed414087c30f7e)))) (q (q (q (w 0xc00080090f5a 0x1fa2004c007004a 0x16d200fc7f10072 0x34c6fc89b30372) (w 0x10e4424833b091e 0x181444080850286 0x11ca013c0fd1932 0xf9463a88f300a2)) (q (w 0x11b4219802703c2 0x19cc361805b089e 0x40428c990c0a 0x400f801b01fa) (w 0x7400d80fd0a8a 0x9e01280070012 0x9c4898b8311e5 0x7400d800101fa))) (q (q (w 0x4a013c025000e 0x6c01387450b12 0x4e0038009003a 0xa2414980eb0dbd) (w 0x83420a40278002 0x1d84000853b004e 0x1eb43da87c30f6e 0x7400d80130e82)) (q (w 0xc10f8009000e 0xa5464985128013 0x1f0c3df87bb1b36 0x3a62009c7ad0f6a) (w 0x346a013c7ed09f2 0x367c004402b8676 0x14540158a268013 0x7c3f1402b810a))))) (q (q (q (q (w 0xaa00fc0fd0002 0x3f40008125059a 0x2400e801b003e 0x363a00fc007004a) (w 0xae00d80910cfe 0x1064324804d0379 0x1e1439086010516 0x1edc09d816510fa)) (q (w 0x18c02e8d56805b 0xbe5f483450966 0x10fc36f802d0842 0xac227846d0862) (w 0x366c3de87ad001a 0xe407a801307ca 0x1eec00387c30f6a 0xa0400d8001004a))) (q (q (w 0xb340fd8003003e 0x6f2015c009024a 0x594217828b00aa 0x19e430286650222) (w 0x6c1f2805b0122 0x22f420c827a805b 0x4ec01740318f0a 0x10fc36f84210062)) (q (w 0xb4227846d0862 0x77c015834301aa 0x1eb43db8761001a 0xf940098d9b0f7a) (w 0x1ed401c80f501f6 0x943dd80070f86 0x7c140801b0002 0x49416681fb0006)))) (q (q (q (w 0x115c2ad402b8012 0x227436f84f70842 0x243c3e187ad0656 0x1c00987bb07ca) (w 0x400f82810036 0x4940fd8003004a 0x10ba009c02b0012 0x1b0c33484e90a42)) (q (w 0x35413a86270c56 0xac00983470686 0x243de87ad0f6e 0x3d407d83e51b36) (w 0x1c3e187b50072 0x6c00080250f76 0x4e001801f0502 0x18fc469801d0081))) (q (q (w 0x943a981e11176 0x1d040008125059a 0x1d343ad87450012 0x5aa009c0070026) (w 0x266cf80130012 0x4e14a80290ee5 0x1acc4138a9b0bd1 0xa5401480130cd6)) (q (w 0x7ac0748a1a803f 0x1bc03b822d0dbe 0xa5409282cd003e 0x624010868a803f) (w 0x317a014c04517c6 0x19ec082806f087a 0x68c000802102ea 0x6c006817f17c6))))))))) (q (q (q (q (q (w 0xa54056802111ca 0x5fc00e80290046 0x3400081a317c6 0x9a011c0250012) (w 0x1eb43f487f103c2 0x5c04d8056804f 0x3403d80ad0006 0x175429940178002)) (q (w 0x53c20e80950506 0x4a014c19903ca 0x5c084822d00de 0x3400180010052) (w 0x9c6388d3f0012 0x1c00e801b02da 0x1cc01280230002 0x34fc638801d0036))) (q (q (w 0x4e01280010046 0x2f8c0bf80ad0075 0x5e004800d0346 0xa0400d801f00e5) (w 0x240018c71004e 0x4c00b8d3f004a 0x42a009c001000e 0x12009c0130046)) (q (w 0x7405680210136 0x340bf8be30006 0x4244da40058012 0x9840ae8167038e) (w 0xd142eb81ff01ce 0xa40dd82c3007e 0x340018001015a 0x743d0853b0012)))) (q (q (q (w 0x4c002800303ea 0x10fc74b8c6c801b 0x1f8c3f486e30fe2 0x23a468d8322802f) (w 0x249c324890f091e 0x20b200fc01b1b72 0xa2400f87b50ca6 0x5e41c78c0501d2)) (q (w 0x79c03480630256 0xc05682c517d2 0x6c00b80130012 0x940028007003a) (w 0x3409282cd0002 0xc10f80050216 0xe1ea80018032 0x2002c00b0001))) (q (q (w 0x44000400787a6 0x2e00a80008013 0x90a006c3d10001 0x1400387f9094a) (w 0x62c00080090016 0x1400587490d16 0x1fd2008c0010012 0x129456d80fd0502)) (q (w 0x5ac25987b10276 0x1c3fc8215006e 0x2400580050002 0x1a2c3fc843d001a) (w 0x2400080110e92 0x340f3800b000a 0x39cc0ac4005800e 0xc3fa80050966))))) (q (q (w 0xe003800d0002 0x26f2004c0c90001 0x11ac07e8a4d00ca 0xdc0fa8003001e) (w 0x494166816b0f62 0x1400484b30276 0x3400380010e92 0x1c00684b3015a)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h39 h55 h59 h61 h95 h109 h110 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576214 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4093,(R u1 Z12 1),(R u1 Z12 1)⟩,Z970,(R u98 Z1828 98),Z3460⟩,⟨(R u39 Z318 39),(R Z1178 u119 119),(R u123 Z2212 123),Z3761⟩,⟨Z534,(R u82 Z1319 82),Z2673,Z3923⟩,⟨Z780,Z1481,Z2958,Z4008⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4133 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,(R u34 Z1911 34),Z3521⟩,⟨Z378,Z1210,Z2258,Z3800⟩,⟨Z558,(R (R Z1366 u31 31) u59 59),(R u61 Z2717 61),(R Z3944 u78 78)⟩,⟨Z797,(R u126 Z1535 126),(R u127 (R u123 Z3057 123) 127),Z4028⟩⟩,⟨⟨⟨Z184,Z4150,Z184,Z184⟩,Z1070,(R u39 Z2021 39),Z3579⟩,⟨(R u1 Z417 1),Z1229,Z2488,Z3860⟩,⟨Z621,Z1406,(R u126 Z2794 126),Z3964⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1656 u95 95) u128 128),(R u123 Z3106 123),Z4047⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1113 82),(R u34 Z2119 34),Z3670⟩,⟨(R u65 Z452 65),Z1273,Z2604,Z3902⟩,⟨(R Z746 u47 47),Z1437,(R u61 Z2917 61),Z3983⟩,⟨Z935,Z1746,Z3324,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4097,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),(R u98 Z1838 98),Z3465⟩,⟨Z329,Z1182,Z2224,Z3765⟩,⟨Z543,(R u82 Z1328 82),Z2690,Z3927⟩,⟨Z784,(R (R Z1497 u95 95) u125 125),Z2969,Z4012⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4137 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3540⟩,⟨Z388,Z1214,(R (R Z2271 u106 106) u112 112),Z3826⟩,⟨Z564,Z1381,Z2736,(R Z3948 u78 78)⟩,⟨Z820,Z1606,(R u123 Z3068 123),Z4032⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4156,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1075,Z2056,Z3614⟩,⟨(R u1 Z424 1),Z1233,Z2537,Z3866⟩,⟨(R u109 Z657 109),Z1413,(R (R Z2881 u55 55) u64 64),Z3968⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1666 1) 34),(R u63 (R u61 Z3135 61) 63),Z4052⟩⟩,⟨⟨(R u65 Z239 65),Z1126,(R u34 Z2137 34),Z3686⟩,⟨Z512,Z1285,(R (R Z2620 u55 55) u59 59),Z3907⟩,⟨(R (R Z750 u31 31) u47 47),Z1442,(R u61 Z2929 61),Z3987⟩,⟨Z948,(R u39 Z1765 39),Z3333,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4115 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z999 82),Z1850,Z3491⟩,⟨Z340,Z1189,Z2230,Z3774⟩,⟨Z547,(R u82 Z1334 82),Z2695,Z3934⟩,⟨Z788,Z1503,(R u126 Z3004 126),Z4018⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,Z2011,Z3559⟩,⟨Z402,Z1218,(R u109 Z2320 109),Z3831⟩,⟨Z613,Z1394,(R (R Z2750 u119 119) u125 125),(R Z3955 u78 78)⟩,⟨(R (R Z829 u78 78) u112 112),(R (R Z1630 u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z4037⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4162,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),Z2068,Z3619⟩,⟨(R u65 Z437 65),Z1239,(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨(R u109 Z663 109),Z1426,Z2901,Z3974⟩,⟨(R u82 Z909 82),(R u98 (R u65 Z1692 65) 98),(R u126 (R u110 Z3220 110) 126),Z4058⟩⟩,⟨⟨Z303,(R (R Z1153 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3716⟩,⟨Z522,(R u18 Z1290 18),(R u123 Z2635 123),Z3913⟩,⟨(R Z772 u111 111),(R u61 Z1456 61),(R Z2936 u59 59),Z3995⟩,⟨Z953,(R Z1794 u103 103),Z3341,Z4077⟩⟩⟩,⟨⟨⟨⟨Z88,Z4119,Z88,Z88⟩,(R u82 Z1009 82),(R u39 Z1868 39),Z3498⟩,⟨(R Z352 u103 103),Z1197,Z2240,Z3791⟩,⟨Z554,Z1349,Z2700,Z3938⟩,⟨Z792,Z1527,(R u127 (R u123 Z3050 123) 127),Z4023⟩⟩,⟨⟨⟨Z172,Z4146,Z172,Z172⟩,Z1063,(R u39 Z2016 39),Z3574⟩,⟨Z406,Z1225,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3848⟩,⟨Z617,Z1400,(R Z2778 u62 62),(R Z3959 u78 78)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1649,(R (R Z3096 u59 59) u64 64),Z4043⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1103 82),(R u109 Z2102 109),Z3641⟩,⟨(R u65 Z446 65),Z1262,(R u98 (R u82 Z2583 82) 98),Z3897⟩,⟨(R Z695 u46 46),Z1430,(R (R Z2909 u119 119) u128 128),Z3978⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R Z1729 u2 2) 34),Z3317,Z4062⟩⟩,⟨⟨Z314,Z1158,(R u123 Z2204 123),Z3724⟩,⟨Z529,(R u18 Z1302 18),Z2652,(R Z3918 u78 78)⟩,⟨(R (R Z776 u95 95) u111 111),(R u61 Z1467 61),Z2948,Z4004⟩,⟨Z965,(R u34 Z1811 34),Z3428,(R Z4086 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4094,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R u98 Z1829 98),Z3462⟩,⟨(R u39 Z319 39),(R (R Z1179 u95 95) u119 119),(R u123 Z2216 123),Z3762⟩,⟨Z539,(R u82 Z1322 82),Z2679,Z3924⟩,⟨Z781,Z1490,(R Z2963 u125 125),Z4009⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4134 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u34 Z1917 34),Z3536⟩,⟨Z384,Z1211,Z2259,Z3813⟩,⟨Z561,(R (R Z1367 u31 31) u59 59),(R u61 Z2718 61),(R Z3945 u78 78)⟩,⟨Z808,(R u126 Z1539 126),(R u127 (R u123 Z3061 123) 127),Z4029⟩⟩,⟨⟨⟨Z185,Z4153,Z185,Z185⟩,Z1071,Z2025,Z3591⟩,⟨(R u1 Z420 1),Z1230,Z2499,Z3861⟩,⟨Z630,Z1407,(R Z2802 u102 102),Z3965⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1657 u95 95) u128 128),(R u123 Z3107 123),Z4048⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1114 82),(R u34 Z2125 34),Z3680⟩,⟨Z455,Z1274,(R (R Z2615 u55 55) u59 59),Z3903⟩,⟨(R (R Z747 u31 31) u47 47),Z1438,(R u61 Z2918 61),Z3984⟩,⟨Z936,(R u39 Z1751 39),Z3325,(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z985 18),(R u98 Z1839 98),Z3467⟩,⟨Z331,Z1184,Z2226,Z3769⟩,⟨Z544,(R u82 Z1329 82),Z2691,Z3929⟩,⟨Z785,(R Z1498 u125 125),(R Z2990 u62 62),Z4013⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4138 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3542⟩,⟨Z396,Z1215,(R u110 (R u109 Z2307 109) 110),Z3828⟩,⟨Z565,(R u123 Z1382 123),Z2745,(R Z3950 u78 78)⟩,⟨(R (R Z825 u78 78) u112 112),Z1617,Z3071,Z4034⟩⟩,⟨⟨⟨Z194,Z4158,Z194,Z194⟩,(R u18 Z1077 18),(R (R (R Z2059 u102 102) u103 103) u112 112),Z3616⟩,⟨(R u1 Z426 1),Z1234,Z2538,Z3868⟩,⟨Z658,Z1421,(R (R Z2883 u55 55) u64 64),Z3970⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1668 1) 34),(R u63 (R u61 Z3137 61) 63),Z4054⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z1129,Z2170,Z3688⟩,⟨Z513,Z1286,(R u123 Z2622 123),(R Z3909 u112 112)⟩,⟨Z751,Z1444,(R u61 Z2930 61),Z3988⟩,⟨Z949,Z1770,Z3335,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),Z1852,Z3493⟩,⟨Z343,Z1190,Z2231,Z3784⟩,⟨Z548,Z1337,Z2696,Z3935⟩,⟨Z789,Z1508,(R Z3015 u106 106),Z4019⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R u39 Z2013 39),Z3560⟩,⟨Z403,Z1222,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3832⟩,⟨Z614,Z1395,(R Z2751 u125 125),(R Z3956 u78 78)⟩,⟨Z830,(R (R Z1631 u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4039⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4163,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),Z2080,Z3620⟩,⟨(R u65 Z440 65),Z1247,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨(R u109 Z664 109),Z1427,Z2904,Z3975⟩,⟨(R u82 Z910 82),(R u98 (R u65 Z1694 65) 98),(R u126 (R u110 Z3222 110) 126),Z4059⟩⟩,⟨⟨Z308,(R (R Z1154 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3719⟩,⟨Z524,(R u18 Z1293 18),(R u123 Z2640 123),Z3914⟩,⟨(R (R Z773 u95 95) u111 111),(R u61 Z1457 61),(R u123 Z2940 123),Z3996⟩,⟨Z960,(R Z1798 u103 103),Z3399,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),(R Z1877 u45 45),Z3500⟩,⟨Z353,Z1199,Z2241,Z3792⟩,⟨Z555,Z1355,(R u61 Z2705 61),(R Z3940 u78 78)⟩,⟨Z793,Z1528,(R u127 (R u123 Z3051 123) 127),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z174,Z4147,Z174,Z174⟩,Z1064,(R u39 Z2017 39),Z3575⟩,⟨(R u1 Z411 1),Z1226,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3849⟩,⟨Z618,Z1401,(R u126 Z2781 126),Z3961⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1653 u95 95),(R u123 Z3099 123),Z4044⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1107 82),(R u109 Z2103 109),Z3651⟩,⟨(R u65 Z447 65),Z1267,(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨Z724,Z1432,(R (R Z2910 u119 119) u128 128),Z3979⟩,⟨Z917,(R u98 Z1730 98),Z3318,Z4063⟩⟩,⟨⟨(R u39 Z315 39),Z1161,(R u123 Z2206 123),Z3756⟩,⟨Z530,(R u18 Z1306 18),Z2665,Z3919⟩,⟨Z777,(R Z1468 u31 31),(R u123 Z2952 123),Z4005⟩,⟨Z966,(R u34 Z1813 34),Z3439,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4095,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u98 Z1836 98),Z3463⟩,⟨(R u39 Z320 39),(R (R Z1180 u95 95) u119 119),(R Z2218 u111 111),Z3763⟩,⟨Z541,(R u82 Z1323 82),Z2680,Z3925⟩,⟨Z782,(R (R Z1495 u95 95) u125 125),Z2965,Z4010⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4135 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1025,(R u34 Z1918 34),Z3538⟩,⟨Z385,Z1212,Z2269,Z3817⟩,⟨Z562,Z1369,(R u61 Z2720 61),(R Z3946 u78 78)⟩,⟨Z809,(R u126 Z1541 126),(R u127 (R u123 Z3062 123) 127),Z4030⟩⟩,⟨⟨⟨Z186,Z4154,Z186,Z186⟩,Z1072,Z2026,Z3596⟩,⟨(R u1 Z421 1),Z1231,Z2513,Z3863⟩,⟨Z632,Z1411,Z2859,Z3966⟩,⟨(R u18 (R Z900 u2 2) 18),Z1659,Z3112,Z4050⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1115 82),(R u34 Z2131 34),Z3683⟩,⟨(R (R (R Z507 u66 66) u78 78) u106 106),Z1280,(R (R Z2616 u55 55) u59 59),Z3904⟩,⟨(R (R Z748 u31 31) u47 47),Z1439,(R u61 Z2919 61),Z3985⟩,⟨Z938,(R u39 Z1763 39),Z3327,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4099,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),(R u98 Z1840 98),Z3488⟩,⟨Z332,Z1186,Z2228,Z3771⟩,⟨Z545,(R u82 Z1331 82),Z2692,(R Z3931 u112 112)⟩,⟨Z786,(R (R Z1499 u95 95) u125 125),(R u126 Z2992 126),Z4014⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4139 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3543⟩,⟨Z400,Z1216,(R u110 (R u109 Z2309 109) 110),Z3829⟩,⟨Z588,(R u123 Z1383 123),(R (R Z2747 u119 119) u125 125),(R (R Z3952 u78 78) u112 112)⟩,⟨(R (R Z826 u78 78) u112 112),(R (R Z1628 u31 31) u64 64),Z3086,Z4035⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4159,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),(R (R (R Z2061 u102 102) u103 103) u112 112),Z3617⟩,⟨Z429,Z1235,Z2539,Z3869⟩,⟨(R u109 Z659 109),Z1423,(R (R Z2884 u55 55) u64 64),(R Z3972 u112 112)⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1669 1) 34),(R u63 (R u61 Z3139 61) 63),(R Z4056 u112 112)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1135,Z2174,Z3704⟩,⟨Z518,Z1287,Z2624,Z3911⟩,⟨Z752,Z1447,(R u61 Z2931 61),Z3990⟩,⟨Z950,Z1781,Z3337,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1007 82),(R u39 Z1855 39),Z3495⟩,⟨(R Z348 u103 103),Z1191,Z2233,Z3787⟩,⟨Z550,Z1341,Z2697,Z3936⟩,⟨Z790,Z1512,(R u127 (R u123 Z3045 123) 127),Z4020⟩⟩,⟨⟨⟨Z139,Z4144,Z139,Z139⟩,Z1057,(R u39 Z2014 39),Z3561⟩,⟨Z404,Z1223,Z2453,Z3833⟩,⟨Z615,Z1398,(R (R Z2752 u119 119) u125 125),(R Z3957 u78 78)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1643,(R (R Z3094 u59 59) u64 64),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4165,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),(R Z2085 u45 45),Z3632⟩,⟨(R u65 Z441 65),Z1248,(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R Z665 u78 78),Z1428,(R (R Z2906 u119 119) u128 128),Z3976⟩,⟨(R u82 Z912 82),(R u98 (R u65 Z1695 65) 98),(R u126 (R u110 Z3223 110) 126),Z4060⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1155 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3721⟩,⟨Z525,(R u18 Z1297 18),(R Z2643 u119 119),Z3915⟩,⟨(R (R Z774 u95 95) u111 111),(R u61 Z1465 61),(R u123 Z2942 123),(R Z3999 u112 112)⟩,⟨Z961,Z1799,Z3403,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),(R u109 Z1898 109),Z3505⟩,⟨Z356,Z1200,Z2242,Z3794⟩,⟨Z556,(R (R Z1363 u31 31) u59 59),(R u61 Z2708 61),(R Z3942 u78 78)⟩,⟨Z795,(R u126 Z1530 126),(R u127 (R u123 Z3055 123) 127),Z4026⟩⟩,⟨⟨⟨Z175,Z4148,Z175,Z175⟩,Z1065,(R u39 Z2019 39),Z3577⟩,⟨(R u1 Z414 1),Z1227,(R (R Z2460 u47 47) u64 64),Z3854⟩,⟨Z619,Z1403,Z2783,Z3962⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1654 u95 95) u128 128),(R u123 Z3100 123),Z4045⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1108 82),(R u109 Z2109 109),Z3665⟩,⟨(R u65 Z449 65),Z1268,(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨Z726,Z1433,(R Z2911 u128 128),Z3981⟩,⟨Z922,(R u98 Z1737 98),Z3319,Z4065⟩⟩,⟨⟨(R u39 Z316 39),(R Z1176 u95 95),(R u123 Z2210 123),Z3758⟩,⟨Z531,(R u18 Z1308 18),Z2670,Z3921⟩,⟨Z778,Z1478,(R u123 Z2953 123),Z4006⟩,⟨Z967,(R u98 Z1826 98),Z3452,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R u98 Z1837 98),Z3464⟩,⟨Z328,(R (R Z1181 u95 95) u119 119),Z2223,Z3764⟩,⟨Z542,(R u82 Z1325 82),Z2681,Z3926⟩,⟨Z783,(R (R Z1496 u95 95) u125 125),Z2968,Z4011⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4136 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1027,(R u39 Z1959 39),Z3539⟩,⟨Z387,Z1213,(R (R Z2270 u106 106) u112 112),Z3823⟩,⟨Z563,(R u123 Z1371 123),Z2733,(R Z3947 u78 78)⟩,⟨Z811,(R Z1547 u78 78),(R u127 (R u123 Z3063 123) 127),Z4031⟩⟩,⟨⟨⟨Z187,Z4155,Z187,Z187⟩,Z1074,Z2031,Z3613⟩,⟨(R u1 Z423 1),Z1232,Z2525,Z3864⟩,⟨Z656,Z1412,(R (R Z2880 u55 55) u64 64),Z3967⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1663 1) 34),(R Z3123 u128 128),Z4051⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1121 82),(R u34 Z2132 34),Z3684⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),Z1282,(R (R Z2619 u55 55) u59 59),Z3905⟩,⟨(R (R Z749 u31 31) u47 47),Z1440,Z2922,Z3986⟩,⟨Z940,(R u39 Z1764 39),Z3328,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4100,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),(R u98 Z1841 98),Z3489⟩,⟨Z334,Z1187,Z2229,Z3773⟩,⟨Z546,(R u82 Z1332 82),Z2693,Z3933⟩,⟨Z787,Z1500,(R u126 Z2998 126),Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3553⟩,⟨Z401,Z1217,(R u110 (R u109 Z2311 109) 110),Z3830⟩,⟨Z612,(R Z1388 u95 95),(R (R Z2748 u119 119) u125 125),(R Z3954 u78 78)⟩,⟨(R (R Z827 u78 78) u112 112),(R (R Z1629 u31 31) u64 64),Z3091,Z4036⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4160,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),Z2064,Z3618⟩,⟨(R u65 Z434 65),Z1236,(R u34 (R u18 Z2551 18) 34),Z3872⟩,⟨(R u109 Z660 109),Z1425,Z2898,Z3973⟩,⟨(R u82 Z907 82),(R u98 (R u65 Z1689 65) 98),(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4057⟩⟩,⟨⟨Z300,(R (R Z1151 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3706⟩,⟨Z519,Z1288,(R u123 Z2629 123),Z3912⟩,⟨Z755,(R u61 Z1454 61),Z2932,Z3992⟩,⟨Z951,Z1782,Z3339,Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4118,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1008 82),(R u39 Z1856 39),Z3496⟩,⟨(R Z349 u103 103),Z1192,Z2235,Z3789⟩,⟨Z551,Z1344,Z2699,Z3937⟩,⟨Z791,Z1514,(R u127 (R u123 Z3049 123) 127),Z4021⟩⟩,⟨⟨⟨Z141,Z4145,Z141,Z141⟩,Z1058,(R u39 Z2015 39),Z3572⟩,⟨Z405,Z1224,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3847⟩,⟨Z616,Z1399,Z2753,(R Z3958 u78 78)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1646,(R Z3095 u59 59),Z4042⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1094 18),(R Z2089 u45 45),Z3639⟩,⟨(R u65 Z443 65),Z1260,(R u98 (R u82 Z2577 82) 98),(R Z3896 u78 78)⟩,⟨(R Z694 u46 46),Z1429,(R (R Z2907 u119 119) u128 128),Z3977⟩,⟨(R u82 Z914 82),(R u34 Z1723 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4061⟩⟩,⟨⟨(R u39 Z310 39),Z1156,(R u123 Z2199 123),Z3722⟩,⟨Z528,(R u18 Z1299 18),Z2647,Z3916⟩,⟨(R (R Z775 u95 95) u111 111),(R u61 Z1466 61),Z2947,(R Z4000 u112 112)⟩,⟨Z962,(R u34 Z1810 34),Z3422,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),(R (R Z1901 u102 102) u103 103),Z3517⟩,⟨Z363,Z1202,Z2257,Z3799⟩,⟨Z557,(R (R Z1364 u31 31) u59 59),(R u61 Z2709 61),(R Z3943 u78 78)⟩,⟨Z796,(R u126 Z1533 126),(R u127 (R u123 Z3056 123) 127),Z4027⟩⟩,⟨⟨⟨Z176,Z4149,Z176,Z176⟩,Z1069,(R u39 Z2020 39),Z3578⟩,⟨(R u1 Z415 1),Z1228,(R (R Z2461 u46 46) u64 64),Z3858⟩,⟨Z620,Z1404,(R u126 Z2788 126),Z3963⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1655 u95 95) u128 128),(R u123 Z3101 123),Z4046⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1109 82),(R Z2114 u106 106),Z3668⟩,⟨(R u65 Z450 65),Z1271,Z2594,Z3901⟩,⟨Z735,Z1436,Z2912,Z3982⟩,⟨Z924,(R (R (R u98 (R Z1745 u66 66) 98) u102 102) u106 106),Z3321,Z4066⟩⟩,⟨⟨Z317,(R (R Z1177 u95 95) u119 119),Z2211,Z3760⟩,⟨Z532,(R u82 Z1316 82),Z2671,Z3922⟩,⟨Z779,Z1479,(R u123 Z2954 123),Z4007⟩,⟨Z969,(R u98 Z1827 98),Z3458,Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
