import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2573631 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16107651184) (lf 155659) (lf 155659)) (lf 8560118009301034123400) (lf 7583965257) (lf 892989)) (node (node (lf 7674638256168252850312) (lf 136355548954736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 53332287348761) (lf 3506487)) (node (lf 119859250954395) (lf 106115288719541) (lf 15101272225) (lf 3252619)) (node (lf 106113677910161) (lf 11953940565911115726914) (lf 7584194637) (lf 95668115193886))) (node (node (node (lf 11342585993) (lf 15033172035) (lf 11342585993) (lf 11342585993)) (lf 4094042157) (lf 1728595) (lf 3285391)) (node (lf 1237015) (lf 4094074931) (lf 136903762043033) (lf 3162443)) (node (lf 121508719730837) (lf 9150449853405433594008) (lf 2007269) (lf 95667175669776)) (node (lf 319523) (lf 1646665) (lf 13577312604388730732592) (lf 12214255651))) (node (node (node (lf 112711552966797) (lf 15034171488) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899417126) (lf 6241853525) (lf 3326235)) (node (lf 12282224791) (lf 16443154581) (lf 120960977551514) (lf 3490135)) (node (lf 87971601793174) (lf 4362575917) (lf 127008761233574) (lf 95667712540696)) (node (lf 30239724216359) (lf 1486229663507824650) (lf 133605831098546) (lf 117659421818926))) (node (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 48934106488855) (lf 3309863)) (node (lf 6789122479188201341064) (lf 100617260679318) (lf 1008927827197329564) (lf 3424615)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 136904835915945) (lf 95667980976156)) (node (lf 1384489) (lf 14832771277) (lf 1693419988130267192) (lf 12214640694)))) (node (node (node (node (lf 1237129) (lf 117660629778496) (lf 1237129) (lf 1237129)) (lf 102816082665643) (lf 62128917192781) (lf 7315628093)) (node (lf 3422724115) (lf 8855301943827363070096) (lf 53332287332377) (lf 3408193)) (node (lf 51131384569877) (lf 106115288719513) (lf 1594329250314862626) (lf 3473785)) (node (lf 106113677893785) (lf 1745101) (lf 132507057873069) (lf 10603749406))) (node (node (node (lf 92919001391241) (lf 16107044931) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 133605092925651) (lf 3449251)) (node (lf 47830836387863) (lf 4094074901) (lf 136904298930329) (lf 3359055)) (node (lf 8117414157133615939724) (lf 103916399648939) (lf 57731273252903) (lf 9664225296)) (node (lf 434217) (lf 5973352521) (lf 16175145169) (lf 14362001443))) (node (node (node (lf 1171471) (lf 1917146) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 14832804051) (lf 3408159)) (node (lf 1253401) (lf 1396146674501828646) (lf 53332555767837) (lf 3408225)) (node (lf 1318945) (lf 106115557187741) (lf 62129454243881) (lf 10201096216)) (node (lf 10847144907794660253730) (lf 15705260235) (lf 136905641320661) (lf 15369355310))) (node (node (node (lf 82209907429036952849072136) (lf 1982565) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783085) (lf 1540278906820018198) (lf 3326251)) (node (lf 7969822190145161576584) (lf 66524279136309) (lf 1843297) (lf 3178857)) (node (lf 53330676293661) (lf 12953559225) (lf 8855486620552901755048) (lf 10469531676)) (node (lf 3288670217) (lf 14832738445) (lf 16712114393) (lf 131953610063926)))) (node (node (node (node (lf 1368207) (lf 15369502784) (lf 1368207) (lf 1368207)) (lf 102266259734699) (lf 132505178579089) (lf 2040001)) (node (lf 5570224147) (lf 133602945179827) (lf 123709622509781) (lf 3522881)) (node (lf 103914654638235) (lf 136901614297241) (lf 133056612303075) (lf 3219847)) (node (lf 123708011454621) (lf 6912811079) (lf 1080994217999302828) (lf 10604027934))) (node (node (node (lf 2885804043) (lf 123159664394326) (lf 2885804043) (lf 2885804043)) (lf 11879686285) (lf 133055269994707) (lf 3383707)) (node (lf 47832446984211) (lf 12685058227) (lf 9150593986187843141784) (lf 3539279)) (node (lf 17044242358287) (lf 103366643826858) (lf 1612345298024710182) (lf 15369109520)) (node (lf 1417385) (lf 14564270279) (lf 134706483716307) (lf 1916963))) (node (node (node (lf 2080497675) (lf 15033213024) (lf 2080497675) (lf 2080497675)) (lf 96218677297294) (lf 16443449557) (lf 3522847)) (node (lf 84122774184073) (lf 101717107957927) (lf 123709890978005) (lf 3514795)) (node (lf 53328528793629) (lf 106115557073053) (lf 66528037642281) (lf 15369175064)) (node (lf 127005338443943) (lf 7315497035) (lf 1117027414004498612) (lf 16241770542))) (node (node (node (lf 97316510998665) (lf 15705358438) (lf 97316510998665) (lf 97316510998665)) (lf 97318524493969) (lf 118761685926038) (lf 3506479)) (node (lf 17044376608779) (lf 31339772715033) (lf 1585320401323098192) (lf 3309933)) (node (lf 53330676293649) (lf 12953526433) (lf 130307900334251) (lf 10469810204)) (node (lf 12416524455) (lf 183623811153990) (lf 16712016057) (lf 1523779)))) (node (node (node (node (lf 1630375) (lf 16241918016) (lf 1630375) (lf 1630375)) (lf 3288703019) (lf 1080987069898653896) (lf 136355549806784)) (node (lf 99516339658901) (lf 133053122248883) (lf 136904298930391) (lf 3260741)) (node (lf 121508719730843) (lf 136902151184537) (lf 958565) (lf 3383707)) (node (lf 123708011454609) (lf 14430052551) (lf 1657386792527921232) (lf 131951999451166))) (node (node (node (lf 5033517067) (lf 15705227350) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 5973385299) (lf 3178773)) (node (lf 118208171548823) (lf 12416622741) (lf 121510733373595) (lf 3342675)) (node (lf 1288046537603203086) (lf 102816283967642) (lf 127558852821190) (lf 16241524752)) (node (lf 1876141) (lf 15638143177) (lf 134156727894226) (lf 100067235512366))) (node (node (node (lf 10671497359) (lf 131956428636256) (lf 10671497359) (lf 10671497359)) (lf 35737416622121) (lf 16443416725) (lf 3260709)) (node (lf 119307280490633) (lf 828762948696850582) (lf 121510733389981) (lf 3260771)) (node (lf 35736342749201) (lf 1581121) (lf 136905372803303) (lf 16241590296)) (node (lf 12282355879) (lf 14027432139) (lf 66528306077753) (lf 12214362166))) (node (node (node (lf 6493974569610265067656) (lf 16108044400) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849681) (lf 53332287348821) (lf 3326259)) (node (lf 120409073885339) (lf 66524816023605) (lf 15101305049) (lf 3457393)) (node (lf 123705863954589) (lf 614467) (lf 129758144512170) (lf 131951865233436)) (node (lf 15637815465) (lf 1712209) (lf 958573) (lf 1523813))))) (node (node (node (node (node (lf 548875) (lf 1982650) (lf 548875) (lf 548875)) (lf 1400875) (lf 7584096337) (lf 761917)) (node (node (lf 7674638256168252833928) (lf 16644980856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 66526426882121) (lf 3522871)) (node (lf 119859250970779) (lf 101717107974297) (lf 1013430876934635680) (lf 3375481)) (node (lf 123705863954577) (lf 1679561) (lf 7584194605) (lf 100066161770526))) (node (node (node (lf 13490069641) (lf 827459) (lf 13490069641) (lf 13490069641)) (lf 3288702989) (lf 47834460741651) (lf 3293443)) (node (lf 17044108140563) (lf 7852171315) (lf 123709622493337) (lf 3244363)) (node (lf 6936696433977169445004) (lf 9150418326558640242840) (lf 1892455) (lf 100065222246416)) (node (lf 352291) (lf 5436416071) (lf 16175177961) (lf 1523747))) (node (node (node (lf 94568470151309) (lf 1785957) (lf 94568470151309) (lf 94568470151309)) (lf 1360113478899417102) (lf 5973385237) (lf 3391773)) (node (lf 14429708439) (lf 9002857885867424759956) (lf 120410617757850) (lf 3539287)) (node (lf 87971601793166) (lf 4362575901) (lf 1908841) (lf 100065759117336)) (node (lf 56628003282983) (lf 129207314784459) (lf 2007157) (lf 14631157806))) (node (node (node (lf 26940249612303) (lf 1917157) (lf 26940249612303) (lf 26940249612303)) (lf 62126769446957) (lf 1540279456911474758) (lf 3162411)) (node (lf 7969714099905612644488) (lf 1515577) (lf 1008927827197264028) (lf 3457383)) (node (lf 53328528777241) (lf 1441187618913386528) (lf 132506789159081) (lf 100066027552796)) (node (lf 3288670247) (lf 15906513101) (lf 1693419988130136120) (lf 15369420854)))) (node (node (node (node (lf 1368201) (lf 14631305280) (lf 1368201) (lf 1368201)) (lf 129204361732267) (lf 62128917192777) (lf 1711431637323710524)) (node (lf 5570207763) (lf 1466419) (lf 66526963769417) (lf 3440961)) (node (lf 85837127663781805736280084) (lf 136902151184567) (lf 133606435250403) (lf 3506553)) (node (lf 123705863938201) (lf 125358554317000) (lf 130307900154029) (lf 117658348077086))) (node (node (node (lf 110511187435657) (lf 1982531) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 133605361361107) (lf 3482023)) (node (lf 47832447000599) (lf 7852236853) (lf 136903761928345) (lf 3440975)) (node (lf 8117414155484147122316) (lf 103916399648923) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 434221) (lf 7047094345) (lf 16175145137) (lf 1785891))) (node (node (node (lf 25840603766799) (lf 16107913328) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 16443416787) (lf 3440927)) (node (lf 48930482233367) (lf 1396146674501828630) (lf 6510321741) (lf 3440993)) (node (lf 18144022470681) (lf 103916399665309) (lf 66527500755017) (lf 117657945423896)) (node (lf 10847144912192706764834) (lf 1679437) (lf 136905641320629) (lf 126455514972206))) (node (node (node (lf 97316511015053) (lf 1982693) (lf 97316511015053) (lf 97316511015053)) (lf 97318524526737) (lf 118211661586583) (lf 3359023)) (node (lf 7969822190145161560200) (lf 35737953558569) (lf 53332555800657) (lf 3211625)) (node (lf 35736342700049) (lf 12953559217) (lf 9150634525732254580904) (lf 117658213859356)) (node (lf 7046832169) (lf 15906480269) (lf 16712114361) (lf 16241836086)))) (node (node (node (node (lf 1630351) (lf 126456722931776) (lf 1630351) (lf 1630351)) (lf 128654538801323) (lf 123709085524113) (lf 1974497)) (node (lf 3422773267) (lf 133603213615283) (lf 136903762043093) (lf 3547567)) (node (lf 86322065875085) (lf 106115288703129) (lf 827491) (lf 3391869)) (node (lf 106113677861009) (lf 6912925767) (lf 1974385) (lf 15369224222))) (node (node (node (lf 5033287691) (lf 14362124374) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 133055538430163) (lf 3293455)) (node (lf 47832447049751) (lf 12148170901) (lf 9150593986187708924056) (lf 3162451)) (node (lf 1288047087694594070) (lf 103366643826842) (lf 128108608643271) (lf 126453501706256)) (node (lf 1482921) (lf 15638012103) (lf 134706483716275) (lf 16107044899))) (node (node (node (lf 3154239499) (lf 15369764960) (lf 3154239499) (lf 3154239499)) (lf 1450033) (lf 14564368533) (lf 3178789)) (node (lf 101715094462613) (lf 101717107957911) (lf 123709890977997) (lf 3539297)) (node (lf 18144022437905) (lf 864795044787683500) (lf 108807456308923179341512744) (lf 126454038577176)) (node (lf 12282306727) (lf 5167996941) (lf 1117027413064843444) (lf 136351119769646))) (node (node (node (lf 114908697043081) (lf 131956831289446) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849705) (lf 118761685827734) (lf 3522863)) (node (lf 1270030489893355530) (lf 66524279136297) (lf 1585320401323098144) (lf 3285391)) (node (lf 88521357631641) (lf 12953460897) (lf 130307900137643) (lf 15369207836)) (node (lf 15637749927) (lf 183623811153934) (lf 16711884985) (lf 14362820694)))) (node (node (node (node (lf 891803995751956616) (lf 136352327729216) (lf 891803995751956616) (lf 891803995751956616)) (lf 4094009387) (lf 1008921229187940496) (lf 3162371)) (node (lf 117108525703317) (lf 133053390700723) (lf 123709622509721) (lf 3293509)) (node (lf 121506840682645) (lf 136901614182553) (lf 1876195) (lf 83572547584016)) (node (lf 8265006124671624773784) (lf 15503794375) (lf 1657386792527921200) (lf 16241639454))) (node (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 6241820755) (lf 3424537)) (node (lf 12282175639) (lf 16443187381) (lf 120410684874907) (lf 3359063)) (node (lf 88521357615255) (lf 1548349) (lf 127558852821158) (lf 136349106503696)) (node (lf 1876149) (lf 15638012041) (lf 134156727894194) (lf 12483674158))) (node (node (node (lf 11745239183) (lf 16242180192) (lf 11745239183) (lf 11745239183)) (lf 62125695688745) (lf 9003002018649834406036) (lf 3309861)) (node (lf 119309428007061) (lf 101167352135846) (lf 123709890928797) (lf 3309923)) (node (lf 53328528793617) (lf 35738222010417) (lf 132506789404873) (lf 136349643374616)) (node (lf 127005875364007) (lf 14832738507) (lf 66528305946681) (lf 117659958689846))) (node (node (node (lf 7674566190327676371080) (lf 1982698) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 66526426882133) (lf 3359031)) (node (lf 120409073901723) (lf 35737953443865) (lf 15101305041) (lf 3482023)) (node (lf 88521357598865) (lf 680003) (lf 129758144315562) (lf 16241623068)) (node (lf 12416524425) (lf 6510223437) (lf 958557) (lf 1876154))))) (node (node (node (node (node (lf 1161964990027153418) (lf 16644522104) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 25841543503883) (lf 6510223377) (lf 7852630077)) (node (lf 1543675923) (lf 8855301943827497320616) (lf 66526426882073) (lf 3350935)) (node (lf 1286173) (lf 136901614297269) (lf 1859683) (lf 3424633)) (node (lf 123708011454623) (lf 1745097) (lf 13429734148748914294828) (lf 12483543070))) (node (node (node (lf 11342651529) (lf 15435874371) (lf 11342651529) (lf 11342651529)) (lf 7315365933) (lf 1522262859110170642) (lf 3326211)) (node (lf 30238247673875) (lf 4094107701) (lf 136903762026649) (lf 3293515)) (node (lf 8117288054694580748428) (lf 9150449853405433495704) (lf 57731273482311) (lf 12483428368)) (node (lf 417827) (lf 5973286983) (lf 132507057856689) (lf 12885426211))) (node (node (node (lf 112161729937549) (lf 1876186) (lf 112161729937549) (lf 112161729937549)) (lf 1360113478899384334) (lf 7852499029) (lf 3522845)) (node (lf 118209782210711) (lf 1499191) (lf 1810525) (lf 3318163)) (node (lf 87971601760398) (lf 106115557187765) (lf 66528037642343) (lf 12483493912)) (node (lf 56628540203047) (lf 14631403723) (lf 8121131093) (lf 123156980039726))) (node (node (node (lf 44532435656719) (lf 16107044965) (lf 44532435656719) (lf 44532435656719)) (lf 62126769446953) (lf 1540279456911474710) (lf 3244331)) (node (lf 7969822190145161576596) (lf 35737953558581) (lf 995415378645057692) (lf 3506535)) (node (lf 35736342732817) (lf 1441187618644951072) (lf 9150666052579048063176) (lf 12483526684)) (node (lf 3825541159) (lf 14027432077) (lf 1693419987324829752) (lf 126456051843126)))) (node (node (node (node (lf 1630345) (lf 123158187999296) (lf 1630345) (lf 1630345)) (lf 129205167038635) (lf 62128917192721) (lf 2040049)) (node (lf 1812127763) (lf 1378130076700524562) (lf 53332287234073) (lf 3473729)) (node (lf 85837127663781805736280076) (lf 101717107875993) (lf 128658297356515) (lf 3539321)) (node (lf 106113677893777) (lf 1630279) (lf 1080994218402152652) (lf 14631026718))) (node (node (node (lf 110512261177481) (lf 16643981379) (lf 110512261177481) (lf 110512261177481)) (lf 15906218155) (lf 133605361377491) (lf 3514795)) (node (lf 30238650327059) (lf 7852171285) (lf 9150593986187843240136) (lf 3457359)) (node (lf 8117414157133615890572) (lf 103916399583387) (lf 1612345848116297766) (lf 14630912016)) (node (lf 827437) (lf 7047159881) (lf 16174948529) (lf 15033172003))) (node (node (node (lf 2080514063) (lf 1982682) (lf 2080514063) (lf 2080514063)) (lf 96768768688270) (lf 14295916693) (lf 3473695)) (node (lf 84628054252200188107210772) (lf 1396146674501730326) (lf 53332555702301) (lf 3473761)) (node (lf 18144022470673) (lf 103916399599773) (lf 66527500754985) (lf 14630977560)) (node (lf 100617059377319) (lf 5436448843) (lf 134706483601589) (lf 15704899630))) (node (node (node (lf 114908697059469) (lf 16643981413) (lf 114908697059469) (lf 114908697059469)) (lf 132503030849709) (lf 118761685926086) (lf 3440943)) (node (lf 1269787) (lf 35737953558553) (lf 53332555800609) (lf 3309929)) (node (lf 53328528744465) (lf 12953559201) (lf 9150666052578913616040) (lf 14631010332)) (node (lf 7046897705) (lf 8707854109071898132620) (lf 136905641238745) (lf 136351656640566)))) (node (node (node (node (lf 1368215) (lf 15705047104) (lf 1368215) (lf 1368215)) (lf 128655344107691) (lf 132505178546321) (lf 1974465)) (node (lf 5570256915) (lf 133603213631667) (lf 119311441764505) (lf 3178821)) (node (lf 103914386186389) (lf 136901614280857) (lf 860261) (lf 3416479)) (node (lf 123705863905425) (lf 12027736550504451858498) (lf 62129722695729) (lf 126454441230366))) (node (node (node (lf 2885902347) (lf 15369683030) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 133055538446547) (lf 3457297)) (node (lf 10671562903) (lf 16443154611) (lf 121510733439179) (lf 3277139)) (node (lf 1288047087694594062) (lf 103366643761306) (lf 128108608643239) (lf 15704653840)) (node (lf 1876137) (lf 14564335817) (lf 134706483585203) (lf 1982499))) (node (node (node (lf 3154370575) (lf 126458870415456) (lf 3154370575) (lf 3154370575)) (lf 35737416622125) (lf 16443482325) (lf 3195173)) (node (lf 119309428007063) (lf 101717107859607) (lf 123709890977949) (lf 3162467)) (node (lf 35736342749209) (lf 851282596235411612) (lf 108807751456828358694338600) (lf 15704719384)) (node (lf 127005875314855) (lf 7315529805) (lf 2039929) (lf 12483739702))) (node (node (node (lf 114910844559501) (lf 16242229350) (lf 114910844559501) (lf 114910844559501)) (lf 106114751783057) (lf 118211594469526) (lf 3277107)) (node (lf 102815008792731) (lf 66524279136281) (lf 1585320401323032608) (lf 3375473)) (node (lf 88521357631633) (lf 869298094524989600) (lf 129207851638955) (lf 126454307012636)) (node (lf 12416589993) (lf 183623811121166) (lf 136904835801273) (lf 1786042)))) (node (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 3020251149) (lf 1080987069898653840) (lf 3187075)) (node (lf 116560313385109) (lf 1482805) (lf 136903762043081) (lf 3342661)) (node (lf 103914386137229) (lf 7084382990303170461848) (lf 1908965) (lf 85771570872336)) (node (lf 8265006124671624773776) (lf 15503909063) (lf 1657386792527724592) (lf 136350046027806))) (node (node (node (lf 112710479126669) (lf 16242098262) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 7852433491) (lf 3522841)) (node (lf 14429659287) (lf 12685058197) (lf 120960977617098) (lf 3424599)) (node (lf 720663361889681550) (lf 35738221977629) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 125356406571176) (lf 8560262142083443769480) (lf 134156727763122) (lf 105564793733166))) (node (node (node (lf 96217938927759) (lf 136354475212896) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622097) (lf 1761367) (lf 3326245)) (node (lf 119309428072601) (lf 101167352135830) (lf 123709890863261) (lf 3342691)) (node (lf 53330676293663) (lf 35737953509409) (lf 132506789404841) (lf 86871887822876)) (node (lf 15503581351) (lf 15906480331) (lf 66527500640313) (lf 14631223350))) (node (node (node (lf 7674638247921714299016) (lf 16644915320) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 53332287348809) (lf 3424567)) (node (lf 102265185861787) (lf 66524816023593) (lf 15101304993) (lf 3506545)) (node (lf 106113677910169) (lf 811075) (lf 129207784521898) (lf 136349911810076)) (node (lf 15637881001) (lf 7583965261) (lf 958525) (lf 15436562534))))) (node (node (node (node (node (lf 1171593) (lf 12885450816) (lf 1171593) (lf 1171593)) (lf 1342096881098178570) (lf 7583965201) (lf 7852499005)) (node (lf 1812111379) (lf 8855234388183685070992) (lf 66526963769429) (lf 3375425)) (node (lf 51129237069837) (lf 106115288719529) (lf 13060754226330580041762) (lf 3449251)) (node (lf 88521223381137) (lf 1876169) (lf 132507057873101) (lf 105563719991326))) (node (node (node (lf 13490135177) (lf 1916995) (lf 13490135177) (lf 13490135177)) (lf 11879686315) (lf 120410953392339) (lf 3350935)) (node (lf 30238650343447) (lf 3825639445) (lf 123709622395033) (lf 3342667)) (node (lf 8117414157133615939732) (lf 9150449853405299277976) (lf 57731273482279) (lf 105562780467216)) (node (lf 811043) (lf 7047028807) (lf 16175177905) (lf 548899))) (node (node (node (lf 112161730035853) (lf 15436824678) (lf 112161730035853) (lf 112161730035853)) (lf 1360112928808026126) (lf 14564368595) (lf 3359007)) (node (lf 14429905047) (lf 31339772698647) (lf 6510321749) (lf 3375457)) (node (lf 87421510402190) (lf 106115557187757) (lf 62129454243913) (lf 105563317338136)) (node (lf 10846928735012546469922) (lf 15705145547) (lf 8121131061) (lf 11677769774))) (node (node (node (lf 82209907429036952849072140) (lf 16108003440) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446929) (lf 1540279456911376406) (lf 3309867)) (node (lf 7969822186296669536392) (lf 31339772813337) (lf 1008927826794610844) (lf 3539303)) (node (lf 53328528777233) (lf 11806208974138999439392) (lf 9150666052579048063144) (lf 105563585773596)) (node (lf 3825606697) (lf 15906611405) (lf 16712114409) (lf 15704965174)))) (node (node (node (node (lf 1237135) (lf 12885729344) (lf 1237135) (lf 1237135)) (lf 129205167055019) (lf 123709085556881) (lf 2040033)) (node (lf 3422740499) (lf 102816619602099) (lf 66526963769369) (lf 3506497)) (node (lf 88521223397525) (lf 136901614297257) (lf 133056343867619) (lf 3187075)) (node (lf 123705863938193) (lf 5839069255) (lf 1080994218402152620) (lf 123155906297886))) (node (node (node (lf 1812062219) (lf 14631485526) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 119861130461395) (lf 3547567)) (node (lf 47830836371475) (lf 12416622771) (lf 9150593986187843240088) (lf 3490127)) (node (lf 1302559) (lf 102816351084699) (lf 1612345848116068390) (lf 123154966773776)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 1085497268139327664) (lf 15435874339))) (node (node (node (lf 3154255887) (lf 16644784248) (lf 3154255887) (lf 3154255887)) (lf 96768768655502) (lf 14832836821) (lf 3490079)) (node (lf 84628054252200188107210760) (lf 1396146124410372118) (lf 6510321693) (lf 3490145)) (node (lf 35736342749213) (lf 106115557138589) (lf 66528037642313) (lf 123155503644696)) (node (lf 11745435815) (lf 6241755211) (lf 1117027414004498644) (lf 131953073193006))) (node (node (node (lf 114910844559503) (lf 16644874360) (lf 114910844559503) (lf 114910844559503)) (lf 106114751783081) (lf 972895731106496662) (lf 3457327)) (node (lf 17044376608787) (lf 66524816023607) (lf 53332287299617) (lf 3342697)) (node (lf 53330676293657) (lf 12953526449) (lf 130307900334283) (lf 123155772080156)) (node (lf 11879653543) (lf 5436399631) (lf 16712016089) (lf 12886425664)))) (node (node (node (node (lf 1630359) (lf 131954281152576) (lf 1630359) (lf 1630359)) (lf 1417261) (lf 132506252353681) (lf 1843393)) (node (lf 10182981059645553156114) (lf 102266796671155) (lf 123709622509769) (lf 3227973)) (node (lf 103914386186381) (lf 106115288604825) (lf 893029) (lf 3506557)) (node (lf 123708011454617) (lf 127008023060679) (lf 62129722499121) (lf 15704768542))) (node (node (node (lf 5033385995) (lf 126458199326806) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 1744981) (lf 3490065)) (node (lf 100615985504407) (lf 12685090997) (lf 121510733439131) (lf 3293523)) (node (lf 1288047087694561294) (lf 846779546229620890) (lf 128108608413863) (lf 131951059927056)) (node (lf 1482925) (lf 15638077641) (lf 133605898215603) (lf 16643981347))) (node (node (node (lf 9961448981879765196810) (lf 15705309280) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 62125695688749) (lf 14832803989) (lf 3227941)) (node (lf 101715094446217) (lf 100617327796375) (lf 121510733455517) (lf 3228003)) (node (lf 53328528793625) (lf 864795044384964764) (lf 108807751488355205353373736) (lf 131951596797976)) (node (lf 15503532199) (lf 5436448781) (lf 66528306077785) (lf 105565330604086))) (node (node (node (lf 114910844690577) (lf 136354877866086) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607919) (lf 1777753) (lf 3309875)) (node (lf 120407194837147) (lf 35737953542169) (lf 1585320401054597152) (lf 3441009)) (node (lf 106113677910173) (lf 581699) (lf 129758144512202) (lf 15704752156)) (node (lf 11879653513) (lf 183623408467982) (lf 1121530463204868280) (lf 15033909344)))) (node (node (node (node (lf 10268844169) (lf 1785923) (lf 10268844169) (lf 10268844169)) (lf 7315234859) (lf 1080987069898621072) (lf 3227907)) (node (lf 116560313417877) (lf 3825639475) (lf 119311441666201) (lf 3227975)) (node (lf 121506572181645) (lf 9150449853405433594024) (lf 1941733) (lf 86871082516496)) (node (lf 8265006124671490523280) (lf 126458200129735) (lf 1657386792259289136) (lf 11677319203))) (node (node (node (lf 112711552868493) (lf 136353804124246) (lf 112711552868493) (lf 112711552868493)) (lf 26941189316623) (lf 5704933397) (lf 3244315)) (node (lf 118209782161559) (lf 16443220149) (lf 120960977617050) (lf 3473751)) (node (lf 720663361889681550) (lf 4362575925) (lf 127558852591782) (lf 86871619387416)) (node (lf 1368103) (lf 1663051) (lf 1099011914909499570) (lf 11677491246))) (node (node (node (lf 11745353871) (lf 15435874405) (lf 11745353871) (lf 11745353871)) (lf 62126769446959) (lf 48934106587159) (lf 3162407)) (node (lf 119309428007049) (lf 101167352037526) (lf 1008927827197329612) (lf 3359079)) (node (lf 18143888220177) (lf 1441187618913452080) (lf 136904835915977) (lf 10469269532)) (node (lf 15503646887) (lf 13758980237) (lf 1693419988130267224) (lf 123157516910646))) (node (node (node (lf 7674638256168252850316) (lf 16242311280) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 66526963769431) (lf 3473719)) (node (lf 119857371906203) (lf 66524816023577) (lf 15101272273) (lf 3539313)) (node (lf 123705863954585) (lf 696397) (lf 1941613) (lf 10603487262)) (node (lf 15637749897) (lf 6510223433) (lf 893021) (lf 1917114))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f12442c42d08d9 0x1ef2443c72f04c2 0x1c9a444c26104ce 0x2226444872104be) (w 0xe2a445c40307e1 0x22242cf488d876a 0x22460258242911f 0x191a449c7190dbd)) (q (w 0x225634386478e32 0x1c1c33648978266 0x217244dc6e11133 0x1a1a44ec8550a8a) (w 0x18bc348489f8e32 0x1b84383864a8d23 0xd94316868e9143 0x3b419948a38c9e))) (q (q (w 0x229e3838704914b 0x1c1c37b48a98d16 0xed425948ab8e0a 0x22be2858538915b) (w 0x19aa458c49f0715 0x1c1c36548b38e32 0x13dc45bc705116b 0x177a45dc5e31173)) (q (w 0x191c36348bd8a8a 0x1c0a460c137117f 0x1c6436348c38e32 0x231e4498702918b) (w 0x19aa464c62b0dc5 0x230c33d48cb913e 0x233e16485e1119b 0x2232468c1f30ad9)))) (q (q (q (w 0x1c6437a48d387b2 0x235e317865091ab 0x94231bc6d10c6d 0x71412048d9841e) (w 0x237645986f491b7 0xd9246fc2950661 0x1bec32648e184be 0x83c3c248e38cde)) (q (w 0x11ca473c78111cb 0x151444748e9817a 0x5740ac872e911f 0x23b60ee853e91d7) (w 0xb22477c1830289 0xaec2e948f185de 0x1b7e46a86de91e7 0x179447ac8ab0b35))) (q (q (w 0x23e6471813491ef 0xd8409a833b1149 0x18c431586870c9a 0x4da318c66b0cde) (w 0xa5a335c157014e 0xdc40a248a5855e 0x23f60c2814491f7 0x4da47fc1db0a75)) (q (w 0x512480c363112a 0x1b4436749038172 0x13d4483c68f120b 0x242e37d86ac9213) (w 0x19c4486c6d10d5d 0x2446314867c921f 0x1a22489c8bf09e9 0x1a7248ac7130e2a))))) (q (q (q (q (w 0x245e32e83810c4e 0x19ba458c4951161 0x1a34122866f8c56 0x246e38c867a9233) (w 0x1a1a48ec8a90bc5 0x2486166891f9236 0xb34491c62d0d01 0x1c1c35e49258c9e)) (q (w 0x119c494c64b124f 0x24b638c86ba9257 0x2444325492f8e06 0x167c31786fe9263) (w 0x18be31786729267 0x249c3554935848a 0x24e61fa8467126f 0x20243ed82ef107d))) (q (q (w 0x24f60ed82e09277 0x1f7c3ed847f0fd9 0x250649686c6927f 0x193a389c7150e25) (w 0x227c35d462d8c5a 0x2034177885c8c9f 0x9a40de489f8fbe 0xa3431086749287)) (q (w 0x20d40de46218cb2 0x251634a83808cb3 0x189e0d786270cb9 0xa9e1c082a70d3a) (w 0x146c32ec5210b75 0x91445986c6928f 0x252e48383629293 0x92a4a6c0fb028d)))) (q (q (q (w 0x83c2bd494f841e 0x254e285857892a3 0x1aa24aac91906c5 0x256636389578e32) (w 0x142c2e0495b87ea 0x257e370852e92bb 0xfd44b0c90b0c99 0x18a6314895e92c7)) (q (w 0x257e0e8855d0a7d 0x19f24b2c8c90d7d 0x48404f467d9132 0x4da22bc2bd08ae) (w 0x258e3c0889992c6 0x1aaa4b3c92b026d 0x24e43c549698e0e 0x25ae0ed853e9273))) (q (q (w 0x25b63cd82950f09 0x184c40d8545102d 0xd0c3b0496f8c1e 0x25ce1a1877692e3) (w 0x4da4bac5450a5d 0x226449c49779146 0x24e6159809e9133 0x25e628d85210b71)) (q (w 0x25ee12288e3026d 0x25f61a2828f0661 0x167c4bfc62b0df1 0x1f0423f87d29303) (w 0x26162ad83bc9307 0x261e11482370af5 0xc8619281b30641 0xc960d881b70645)))))) (q (q (q (q (q (w 0x130a4c4c25d06c9 0x26361df898b8842 0x2e44c7c1730281 0x264e213846e9323) (w 0x26560d881b7063d 0x265e3ee81c5108d 0xcc2237c8b108dd 0x266e10189998516)) (q (w 0x17924cec1fd0779 0xadc199499f8e06 0x19f412349a1855e 0x194c387861a9347) (w 0x1cb24d2c1af000a 0x178a4d3c0fb00b2 0x114c04f49a9891e 0x21f417788149357))) (q (q (w 0x90c4658362935b 0x187430d8004935f 0xb3446685e48c37 0x85611382148c3b) (w 0xd82466c44909cd 0xbbc3ad49b18676 0xbbc3de49b385da 0x3ec25f49b58f72)) (q (w 0x26a617a89a8936f 0x143a4dcc1c50a61 0x18ac33f450f8a36 0xbd40be874e9377) (w 0x26f642e82c5113e 0x17924dfc2ef06c9 0x235435449c18a8a 0x1a324e1c59f11ab)))) (q (q (q (w 0xd94315c6f90c56 0x271617787868df3 0xd844e3c91f0595 0x8a4117824c9393) (w 0x27360f7824c9397 0x1e24ddc9bb0dc5 0x9c403e49cf84fe 0x237646e824293a3)) (q (w 0x1aca4e9c1c50591 0x275634a86b38e1e 0x1d3a350c70f0d41 0x150c2f249d78156) (w 0x1f3c12e873693b3 0x206a4edc23d04be 0x540a349dd85ea 0x278621684c293bf))) (q (q (w 0xe2a4f1c7070dc1 0x6423a49e589a6 0xe2a4f4c01513cf 0xec423849eb889e) (w 0x230e46186a893db 0xa224f7c3db097d 0x125c1c549f1836e 0x19f412049f38922)) (q (w 0x27de280814093eb 0xe2a4fcc1b1064d 0x13444f249fb8892 0x27fe27e814093fb) (w 0xb32500c28b0671 0x1782501c52f1376 0x23742ce4a058b86 0x19ce499867291bb))))) (q (q (q (q (w 0x16ea499c2bf0ba5 0xa541704a078a0a 0x282e14a83389413 0x143248bc917035d) (w 0xb41c5450d8a36 0x252c279402d836a 0x13841c484e2941b 0x138e20684f689c3)) (q (w 0x11c2507c6d10df9 0x22c44744a11885a 0x285622a85b89427 0x1f2a50bc42b097e) (w 0x12fa50cc50b0726 0x4cc4b880ed09aa 0x286e345864b06c2 0x11d250ec48109e5))) (q (q (w 0x247c1b249ed93da 0x26d4510c2cb143f 0x288e3dc87bd0fa6 0xa8c310c621035d) (w 0x4cc4948464944b 0x4cc45f84f2944f 0x278425e80ed098a 0x27bc2614a29885a)) (q (w 0x28ae054813293df 0x14fa516c2950b81 0x12f2517c3b7075e 0x24c409b4a31878e) (w 0xd0c1b04a338596 0x247648e8360946b 0xce251bc0fb0665 0x28e607d84c30aea)))) (q (q (q (w 0x13da51dc95909e1 0x28fe2338a3d9282 0x14c42958549038d 0x129c251838a838f) (w 0xad415f83308947 0x290e45f84f69483 0x1342028a45826a 0x22e645c85e4948f)) (q (w 0x24aa524c545091e 0x292e51580a90902 0x29361c584270789 0x293e041800700fd) (w 0x5124e6c9cd04a1 0x283c3674a5182f6 0x294e14a85ba941f 0x29562a3840b0b31))) (q (q (w 0x50a52bc4030b39 0x100c27a4a5981ee 0x1f0a52ec6c714b7 0x15b252fc7d1085a) (w 0x17342e481bd0b12 0x298e4ac83f094c3 0x248c3604a6589ee 0x24c649882ca9247)) (q (w 0x22d635e88b509e5 0x299e2328929026d 0x1662534ca430265 0x24ac0994a6b8806) (w 0x14ea536c0b31257 0xffc27b4a6f8aba 0x29ce202872094e3 0x1d0253ac1510ec1))))))) (q (q (q (q (q (q (w 0xc3416f4a7782ae 0x1a741c04a7983a6 0x29ee00f80e08d3b 0x3b407c8a750265) (w 0x135c53a84f294fb 0x75c5374a75898a 0x14ea53fc1bd0b22 0x2a0e29c8a818032)) (q (w 0x173453f81b114c2 0x29861c4850b0b72 0x15a2542c5050af9 0x22940d985f70c1a) (w 0x231c2f24a87852e 0x19ea544c5450a56 0xb2c27988c5918a 0x1ee43de89b502ba))) (q (q (w 0x2ac0b78a3e9517 0x2a3e30787c4951b 0x2a462cc86df0a55 0x1b02549c5450806) (w 0x22ac2cc4a958da2 0x1f3c2a288bd1157 0x1a4451a4a978f96 0x26d43b08a998da6)) (q (w 0x5f40b984f30f7a 0x1a0a54dc1410292 0x5c23846838d26 0x2a343a04a9d88da) (w 0x2a6654c84f2953f 0x1ef42fb816905c6 0x16440d886110ad2 0x2a8630687610f92)))) (q (q (q (w 0x1f143e783931525 0x182c2ec83609527 0x1a3c37287170a56 0x13cc1c986cf0da2) (w 0x18543de897102d2 0x1f143b0857f1526 0x1f143e58aa10fa6 0x1c5e05987808bb3)) (q (w 0x1ee454382cb01f6 0x1c6417183110cf6 0x5a42b48a5d0bee 0x1f3c2c887bd0362) (w 0x1d843e4860d0c22 0x260c24087410516 0x16f43e085050bb2 0x11543e28a9d0b72))) (q (q (w 0x131426b84d1089e 0x1f0c1c484c3097a 0x1f3c2018a968bb3 0x25c40ae891c8cf7) (w 0xa5c07d80f90f02 0x1eea543c7bd136a 0x18545438a93852a 0x17243e989830cf6)) (q (w 0x19ee2bf85c30b9a 0x1c1c059814f1435 0x3e438287810ec2 0x26d414b85e101f6) (w 0x151454987bd0f72 0x1f1430986170f9e 0x2a743e987c10cf6 0x170c2e684510b92))))) (q (q (q (q (w 0x15bc2dc85c1142e 0x17663e587c30bb2 0x19ee2cc8a0f09e1 0x51a382c0b51535) (w 0x6040a24a1b802e 0x2a5e19782109527 0x192c53a8a7d097d 0x1af438c87070d8e)) (q (w 0x29d605984670d76 0x2ac0b188b508cd 0x135c38287610e82 0x1e0407d84bf098a) (w 0x176245ac7b914ea 0x1ef22ecc7c914c2 0x1fc3904a618c22 0x124031814904a6))) (q (q (w 0x29d600b82de80c7 0x5416e4a9b8032 0x1f0a551c2db1543 0xe2c1f383dd097a) (w 0xfd22ecc7c90bb2 0x1aac27b859d00c6 0x1c6438386c70dea 0x100c23186bb0d7a)) (q (w 0x1af6059813280c7 0x1a4c3728651038e 0x13d436786d30da2 0x1e043b084cf02a2) (w 0x14243dd80fb01f2 0x1a6c36286db0cc2 0x18c23e84790702 0x1e7c3df84030726)))) (q (q (q (w 0x1f2c210857f0f8e 0xf8c1e5842d0f82 0x3b42c387cf07d6 0xe2c1f383dd0982) (w 0x1f242ec87c30856 0x71e30780638f8a 0x1a52328c1950e81 0x1a561c086d50e1e)) (q (w 0x14ac20085c50a12 0x1c0c3728599117a 0x1b0438c86d10dea 0xe4c2a284630d76) (w 0x1b6c2848a908803 0x1a6c39086c5080e 0x140c1c08741032a 0x11dc241847b090a))) (q (q (w 0x297c3e083930802 0x1efc1e583e707c6 0x10842bf87c70f3e 0x1f3c2a280630bb2) (w 0x71e3e581c70fa6 0x10061c5842b0f85 0x184c2ec81c70f92 0x1514295406380c6)) (q (w 0x1b060ca8720838f 0xb7a52fc3bf07e1 0x249c2324aa583ea 0x162c0de4aa78d96) (w 0x2aa622585cb0716 0x1302555c2110af9 0xf9c2c5857d152e 0x142c215838b07ba)))))) (q (q (q (q (q (w 0x1a5e34b8380952f 0x2ab62b081d70a75 0x1f0c54b85bb1552 0x18c28585d90f92) (w 0x6c42b68a829553 0x14e44688540955f 0x6cc2b68a8091a3 0x10ac54b85bb0ba6)) (q (w 0x1f2455488d10f86 0x2a5e031850b0bb2 0x6f414983c51555 0x16ec2858a830aba) (w 0x161c1c5842b0896 0x17643e48a970b12 0x1e02031c0630a16 0x28243dc45d994ee))) (q (q (w 0x1e0451480a1014e 0x11dc4f487bb01f6 0x12843a08163153a 0x12f426c8761153a) (w 0xe2c3e189ef0786 0x126454e4a298f92 0x1ea514ca290f8a 0x5444894a77803e)) (q (w 0x3ec3c080b314fa 0x13643b084030f76 0x27bc1e184bd098a 0x1f3c3e4838b0f86) (w 0x28a454787b90f82 0xf0c26984bc952f 0x15a2555c7c31553 0x2ec16e4ab183e6)))) (q (q (q (w 0x292c3a08ab38622 0xa5407d878102a2 0x27bc07687c10f76 0x1d841c987c90716) (w 0x1f0c1e184bd09b2 0x28a43e087c90716 0x28a65478a970f96 0x292e233894109e1)) (q (w 0xe4434dc69b0701 0x141432d852b0d8a 0x171c0f385b9035e 0x17942cf85c30b8a) (w 0x1c2c37286fd117a 0x13c42c186cf0da2 0xe4620185450cf6 0x1f0c547c3c30979))) (q (q (w 0x2a7423b8391098a 0x1f1c3cf87bf0f8a 0x1f241c583cb0f96 0x2a5e51487d30f9e) (w 0x16e42e082b50ba5 0xe2c5558a96956b 0x260c1c84a978f92 0x12f426284d30f8a)) (q (w 0x1efc54b87c30786 0xf2c3e587c70f3e 0x1f4c3e787c90716 0x5841b043919452) (w 0x22dc2ef4a2985fe 0x28244da8360952f 0x5442794aab8d1e 0x2ae64ac84f4956f))))) (q (q (q (q (w 0x1b445554abb87e6 0x13cc05e86cf0f76 0x2a744f484770966 0xd0c262860d0fa6) (w 0x1f1426c876102d2 0x18543de84bd09a6 0x1f241c587c30786 0x27541c04aab8722)) (q (w 0x152c042843f084a 0x14ac085846308ce 0x1c6437286450d76 0x1b4c36386d10d26) (w 0x260c27983930d9e 0xd0c0b48aab0f82 0x18543b087c50f7a 0x3b426284d909a6))) (q (q (w 0x1f1c3df89ef097a 0xf0c2bb85050796 0xe443e1860d0fa6 0x1f2c03187c90716) (w 0xe464ad84f6810b 0x222a322c4931539 0x1eea35dc7190d52 0x15ec26186cf865e)) (q (w 0x11dc2528a9e92b7 0x13140a484f493ab 0x1e0407d84bf0282 0xb8c16580a10166) (w 0xa543dc89d50bee 0x1b9429585430f76 0x1bec36886c70cfe 0x1aa435686af0e32)))) (q (q (q (w 0xefc1c984031116 0xa2c2dc850512b6 0x19143e085c90b7a 0x18443e287cf0f7a) (w 0x18c3e1860f0c1a 0x222a322c0850f96 0x2cc16546ad9476 0x1eec14a87b912b7)) (q (w 0x230c45e49d58516 0x26c22d48c39116 0x28ee2488a9c88b7 0x1f3a54fc3c50aed) (w 0x2a72555c7cb038e 0x22a41b04abd88a2 0x27543c04abf8bca 0xa5407d867f136a))) (q (q (w 0x2aac37187bb0df6 0x185c26884bf0726 0x14142de87cb0c26 0xa5445a46e38b72) (w 0x22d63e183930f76 0x16f437187c51306 0x1f2c32287d3010a 0x140a4eac7c10f86)) (q (w 0x1b061fc84070d82 0x26d42828a2d0f75 0x1c0c37285e11556 0x1aa435787190da2) (w 0x1f2c3e7854507e2 0xbfc4b8891c8d5f 0x1d040a4818f090a 0x101c36085030e42)))))))) (q (q (q (q (q (q (q (w 0x1f3c3de86af07f2 0x1f2c1c986130c2e 0x16bc1fc8a648d5f 0x6c4117815d0ad6) (w 0x28e407c83570f02 0x17042ba87bb0662 0x21403187c9116a 0xe4c1df86450fa6)) (q (w 0x1f0c30a87bd0f96 0x1f144c188c30f9e 0x12fc1df83930d5e 0x170c2e68455097a) (w 0x19143e9808513aa 0x1abe3e087c30f96 0x222c360c9690dc1 0x1f12368c7cf1556))) (q (q (w 0x11442de86e3116a 0x1f2c3e086af08ee 0x1f0c32287d3010a 0x1e040ab8a688d5f) (w 0xe3423a80a10186 0x1d041df80ed0da2 0x113c45884bd097e 0x1f2454e840308ee)) (q (w 0x1f1432287d30712 0x2143e186af1476 0x1b863e785b90a0a 0x1e0405385fb1515) (w 0xa5407d87b9150e 0x12fc3a087bb0526 0x2a7423b844f1162 0x185414583890f92)))) (q (q (q (w 0x19143e985bd0dc2 0x1f0c3578a3b0f8a 0x2143578abd010a 0x19161a48332810b) (w 0x100c35646af81ea 0x12fc1df84c50726 0xe4c44546ad8986 0xcbc55782108dc3)) (q (w 0x11542e483c5097e 0x1b8e2e085b90712 0x22d619482290421 0x1b8e3e486130dc5) (w 0x1f24371860f1569 0x2144a9850b0aee 0x150c2ef46e380c6 0x230e3e98a831306))) (q (q (w 0xf142e086cf142d 0x142c2bb89530712 0x230a367c08500c6 0x1aa438c8703073a) (w 0x1f24468838d1116 0x179c54146a98f9e 0x1aa62dc85c30d52 0x1b3c354860d1569)) (q (w 0xefc3e486e30f8a 0x18c042850b0aee 0x1aa60268134810b 0xd92367c38d07e9) (w 0x14842e746e385da 0x174629085d08b9f 0x174a38cc52111e5 0x14742b345d38a42))))) (q (q (q (q (w 0x159628e85648acf 0x15b22b4c51d0ad1 0x147c2c8456d8a3a 0x163628f858c8b23) (w 0x15aa2c7c51f0b1d 0x185c4b7456b8a3a 0x23ce22a89329187 0xe522a9c5150aa5)) (q (w 0xde41e0439586ee 0x81e0d182068783 0x155a2aac5150aa9 0x69414645578a2a) (w 0x161628b8584851b 0x72a212c37b0849 0x6840e441cb8342 0x141e0d385068393))) (q (q (w 0x29e2284c1a70a11 0x146451249338176 0x25a62408a8c8a33 0x12311c6230009) (w 0x187c00246258c4a 0x187e32981ae800b 0x6ba329c655035d 0x196c0d746558cae)) (q (w 0xe0634c8380835f 0x18ea321c7150c85 0x1bec31a463b8e0e 0x18f6349863c8c6b) (w 0x197a32bc70f0da9 0x1c3c331465b8e1e 0x194e38886528cbf 0x1a7a331c7010dad)))) (q (q (q (w 0x1c0400246938e02 0x19563808654800b 0x1b6234bc7010d2d 0x1bcc1c046998de6) (w 0x18ce36286328703 0x1ada34fc6c50d49 0x1b1431146a58d8a 0x1a6e362869a8c47)) (q (w 0x19a2320c6850c81 0x1a1433c46698d0a 0x189634286248cf3 0x1422283c37d0a0d) (w 0x144c283450986fa 0x142628985088a0f 0x23ca288c51b0a21 0x69428c45138a42))) (q (q (w 0x1a160ad8a468a33 0x14aa35bc51f14fd 0x100404246c592ca 0x11ec34d44018f92) (w 0x103c44746d58906 0x1b6c28446d787f2 0x1d040ca80428db3 0x11dc24283ed0a06)) (q (w 0x3e410684630dae 0x278c3dd8a950dee 0x1f3c3e98aab0dca 0x1f2c30b86130c1e) (w 0x14142bd84d30982 0x15dc50c83c30aee 0x1f0c21683c30f82 0x1004042842100c6)))))) (q (q (q (q (q (w 0xe2c21583c48087 0x1b5e0ef82968803 0x2344379c39d085d 0xe241e186130c1e) (w 0x15dc04287c90802 0x10e02180630a16 0xd92200c01105c1 0x153448b46fb85fe)) (q (w 0x8a410947018a96 0xd8a383c3390666 0x18ac2ce470f8d22 0x188c33b471186c6) (w 0x10e02187cc8e2b 0x124233893707ed 0x112450a48f38142 0x16ec22585c092cb))) (q (q (w 0x27564b0813492df 0xd043134a1587ee 0x22244b883629433 0x28e60ef82de944b) (w 0x1792523c5c314a5 0xfca53cc3651152 0x13420389d593aa 0x281e1458a0694ff)) (q (w 0x28d43b080f90f75 0x289e0548a26950f 0xfc2546c39d08e9 0x8b42c84aaf871a) (w 0x11ca561c57d1583 0x24543054ac58142 0x2b1e0558464922b 0x299a564c69b0dd9)))) (q (q (q (w 0x2b2e24280a902a6 0x16162c2869b0de1 0x194e32986eb0aa5 0x1302375c0590289) (w 0x13456546f181f6 0x65c0c287410f02 0x2b360bf89029597 0x245e2c18581122d)) (q (w 0x1302567c0a10281 0x12f2568c3bf01da 0x167a569c421077e 0x1d0256ac3650c56) (w 0x62c3de88890df6 0x1bee0c781490322 0x11d256bc09d0259 0x1f240de4ad98026))) (q (q (w 0x2b760f6855295b7 0xd8256fc0b908e1 0x1a9436d4ae182de 0x23a61ce88e88d4b) (w 0x15da571c50b1569 0x2fc2394ae58a16 0xfc4019862495cf 0x2442124ae987ea)) (q (w 0x1ae2575c46308ce 0x119c048842515d2 0x156c457409188c6 0xe841c04aed80c6) (w 0x2bac21086b5010a 0x1f443df87c708c6 0xe2c21580848703 0xe6c45746b58f92))))) (q (q (q (q (w 0x177c56e85e295df 0x161c1e1857695bb 0xfc401983c095e3 0xf7c03d4af387ea) (w 0x30c05e85d895eb 0x2bde0638a8c8bb3 0x1bba57cc42d1539 0xf0c35a4afb8c4e)) (q (w 0x2bb42ad8ae515fb 0xe6c0314aff915e 0x2c0e25a8b0195ca 0x2c161b0890709e5) (w 0x1f2457183850109 0x22bc1dc846c960f 0x802584c085072e 0x2ba43534b0b8052))) (q (q (w 0x2c361df83f295d3 0x3ec0a384c10092 0x2840598781161f 0x3ec53e87809623) (w 0x2c442328421097e 0x1b1c46b8957125a 0xe6c35a4a7d8da6 0x2bfe57f8b010786)) (q (w 0x18c11683830b21 0x2c062858ae50afa 0x17ec232892f0bbd 0x29f43c084f10166) (w 0x4400a87b9028e 0x22bc2a0854303be 0xf0c25d86b50736 0x2c1c21087bb1602)))) (q (q (q (w 0x142c4c187c10fa6 0x1f4457f87cf0806 0x2bfe1cd854094fb 0x444ef4b1183be) (w 0x12ec35a839b0a82 0x2c02589c50b0786 0x12d45818ae515da 0x29f63e88a7d160e)) (q (w 0x1f32553caa709e5 0xe142e94a7d94fa 0x14342ba8a41010a 0x2bb614a8a2d0b7a) (w 0x5445768a6d0f71 0x3e407d87610f02 0xe4c25f84bd01da 0x1f4453e87bb0f96))) (q (q (w 0x2a8a576c7c11306 0x10f445e4b038e32 0x24b4453809108c6 0x13c436386cb12ae) (w 0xcca58ac3930806 0x16f4273851301f2 0x21414a8383070a 0x13a4289c7cd0f76)) (q (w 0x50c4798140962f 0x5d45398a6491e7 0x2a2a479c8f30292 0x1e0419c80b30516) (w 0x185455a88f30aea 0x139c07c84c3077e 0x1eec0428383070a 0xe4c27487c90f9a))))))) (q (q (q (q (q (q (w 0x2c543e78b170f72 0x1f4c3e087cb098a 0x29f457687bf0f3e 0x174a479c9830fa2) (w 0x15d42dd8a73857e 0xa5426083330672 0x1e042678ab69517 0x2ade07c80fb0ec2)) (q (w 0xd7c0a482530101 0x26d42f185fd06c2 0x1c0c36186910f7a 0x1c840118615125a) (w 0x1f3c02483f9080a 0x1b841fb83f10d6a 0x130454583bf0786 0x242c3e8842b0fa6))) (q (q (w 0x1eec55b87cd0d7e 0x108423189270d96 0x29f43e5839311e6 0x502576c9830f82) (w 0x1ef40ae87810182 0x1d0258bc1490c2a 0x5740b787810e0a 0x13cc58b86150f7a)) (q (w 0x1f3c49386cb098a 0x2bb426284b7162a 0xe4c479842108c6 0x1e7c3df8a7d0f96) (w 0x1f0c4c187c10fa6 0x2b941ed8a9e8e0b 0x28423a48f38a16 0x11ca53ec38d1307)))) (q (q (q (w 0xac414c4aed873a 0x2c5e19c8335162b 0x2ada58cc39908e5 0x28409986470d8e) (w 0x11dc04283b108ea 0x1d840a880ed15f2 0x12fc07d878101f2 0x1f443dd87cd085a)) (q (w 0x244c0994ab78e0a 0x1a0c14582ca9637 0x18545008a22963b 0x2842ec85af04a6) (w 0x11b423a83b50772 0x27842ba856f0732 0xe1455a84e701f2 0x144c3e680850706))) (q (q (w 0x280621684e90f92 0x1d04511c2f51491 0x11b423a849f0bb2 0x27841df86d1071a) (w 0x2ad4273850501f2 0x2c241c183850f96 0x144c3dc87cd010a 0x10b427487d30f92)) (q (w 0x1f4450087cf0806 0x1f0c3828ab70f76 0xe242188aa88a27 0x144c30987c48bb3) (w 0x1c1621084628da3 0x28a2500ca250f79 0x2802512c76112e2 0x1c843b087bd02ca))))) (q (q (q (q (w 0x280451286509403 0x22bc3e546518f7a 0x1f2c45787cc9453 0x104c1db83af111e) (w 0x164255bc04307f2 0x1bec3284b09841a 0x2c0425a8ae28ca3 0x1a4451246fb8f92)) (q (w 0x129c2f287410e1a 0x18ac4474b1f88ee 0x223e1fc84131402 0x2c861dc83b70a05) (w 0x1c0c25f892d0e09 0xbfc58f85e501f2 0x2c7e23b84a70e82 0x1bd4260895714bd))) (q (q (w 0xfe44478ab701f2 0xe4c2a28b1f0a06 0x1f4c5908aef0f96 0x1f3c02187bb0f82) (w 0x1f443e686d10f7a 0x223e28987c50f86 0x26d452fc0bb01d1 0x1640404ab785c6)) (q (w 0xd7c0a782530f02 0x1d040158ab7146a 0x13e40218a251402 0x13544b8876109f6) (w 0x2c242bb49718f7a 0x2ad425a8a018afa 0x1a1c4498aab0a0a 0x1bec3e5839312e2)))) (q (q (q (w 0x1f043e987c9111e 0xe0c3dd87cd0f86 0x1f143e88043070a 0x223e36887cf0a26) (w 0x25c61a3820d0669 0x144c3e28617111d 0x2c4c38b82cc911f 0x6fc54587b9136a)) (q (w 0x2b8c2858aff0976 0xe143e987c91602 0x26d62c085988e2f 0x118c36a8a2587fa) (w 0x142455a86db0842 0xe4c2a28aab0a0a 0x1f1c3e487170f96 0x1eec3e687c10f7e))) (q (q (w 0x1f4402183850f86 0x1a1c449892d1236 0x223c328868d12fe 0x144c3e286d10f9e) (w 0x171445e47178fa6 0x1b6c51286d50702 0xe4c2a28aab0a12 0x25fc38b86fb0f96)) (q (w 0x1a344968893114e 0x1f1c32886870d16 0x1f0c3e087d30f7e 0x1f4402183850f9a) (w 0x1b443e785130f8a 0x2c1c3e54651911e 0x2b2c4b184210726 0x1c84054804d080e)))))) (q (q (q (q (q (w 0x65c0cc87810e82 0x223c0a48651030a 0x1f443e686d10f9e 0x144c3e287d30f82) (w 0x125c57c87c2832f 0x1f140cb87d10086 0xefc26041978a26 0x144e1e384c08333)) (q (w 0xe2a328c29505b5 0x2b02368c4d909ae 0x1bee2bb857d07ce 0x251238bc0c308e5) (w 0x1c8657986a18d42 0x11f41c987c9879e 0x110622084030dc2 0x16723e9cac90aa9))) (q (q (w 0x3c0a1488f91aa 0x18343e749638282 0x2aae02481429517 0xe2a55bc0190a71) (w 0x842560c49d0926 0x2b2e2bb857d0b16 0x2c1e263847909e1 0x2c2625584a50715)) (q (w 0x223622783e11119 0x16741d681eb0fa5 0x2a451f47d38b32 0x18943534b1382ae) (w 0x2c860268976963f 0x3a2591c9630f01 0x2a0a592c31b0052 0xecc2364b278a16)))) (q (q (q (w 0x834198446d810a 0x11b6216846c9653 0x2bf62af8afd1601 0x12f2595c0a70265) (w 0x28e2596c3e707ba 0xf841c54b2f8176 0x2cce14a83329663 0x10b424e80850f99)) (q (w 0x2cd63e887c3032e 0x15da59bc40315e5 0x1afc464852b0a0a 0x2b943e5839308c6) (w 0x18c35a84210786 0xee43e687c3010a 0x1f043e884770a86 0x3ec3564063966a))) (q (q (w 0x12ac3a08b130f02 0x1a82042c477010a 0xf3c2ff8af314aa 0x1b2c37084f1160e) (w 0x1afc493890b12fe 0x1eec042842108c6 0x1f143df87c70806 0x1f2c1c987c308ee)) (q (w 0x1f440cb8063164e 0x16f2031cb350f82 0x2a2a042c5cb0526 0x242031c19700c6) (w 0x18c3e646a1960e 0x1414464852a80c7 0x1ad607b89628d5b 0x5a40ae87610f02))))) (q (q (q (q (w 0x2cd60a486110f7a 0x28a2591c0f91645 0x1a5a514c38d0726 0x2bcc1c086a308fa) (w 0x2ce63df87c71452 0x28a459c84eb0701 0x118c2118ae89673 0x255c496838115e6)) (q (w 0x13c433d86c70b02 0x100c3e6879f0f7e 0x5c40ae805695d3 0x241436d84f50c66) (w 0x289454886fd0a12 0xfd401987210b02 0x100c3df87c70dc2 0xe4c574847908fa))) (q (q (w 0x18ce34a850880af 0x278c37a852b144a 0x298234ac6ab12ae 0x11f423c869500ae) (w 0x2bf43e5839315d2 0x150c3df87c70b26 0x1f343e1846d0f82 0x241422086a080af)) (q (w 0x1bd437e8957125a 0x1f2c2ff83930b32 0x1f3c57e840300ae 0x150c23687c10c1a) (w 0x1f0c3cf87bf0f8e 0x2c7c1e040578f9a 0x118c019837f0846 0x24b444583f50122)))) (q (q (q (w 0x100c27886c712ae 0x8344c383348067 0xc6c3de8adb150e 0x2cd430882e3062a) (w 0xec03c437f8bee 0x130c2d886fa8847 0x1ef41ad8a870982 0x170c3058611166a)) (q (w 0x25fc389859d06fe 0x1b4c36686c90d22 0x3e40a1437f8b26 0x5a40ae87610f02) (w 0xdfc27a44418292 0xefc02485810882 0x1f1c44583f50e42 0x1ef423c847d0806))) (q (q (w 0xcc24087410c22 0x1f043df879f1452 0x1f0c3e687bb15f2 0x1f4403187c500ae) (w 0x2c8c3b0437f832e 0x13d40a4816902ba 0x1ef41bf890b0d9a 0x1f0c3dd84030c22)) (q (w 0x65c54581970f8a 0x295458087ca86ff 0x25fc4458721077e 0x1f343df87c71216) (w 0x1ee2220c4030b26 0x189c17182e50ca2 0x14c41318361037e 0x1f4c28487bd0a92))))))))) (q (q (q (q (q (q (q (q (w 0x1b6c30885990b3a 0x1a7434d89e30dea 0x11f427686ab12ae 0x1a3435f83811672) (w 0x1efc3e384030882 0x180c3dd85d50f3e 0x28a426584c70bfe 0x1f0c1bf8af90f82)) (q (w 0x1f1403180570f9a 0x65c54587d1032e 0x18e14a8aa280af 0xdfe28486570c3d) (w 0x15e0cb860f00ad 0x2b1a0cbc22d0421 0x283c2ce43818902 0x11b649684628883))) (q (q (w 0x13b62d483b711a1 0x4da34ac8b709e5 0xf6c4f546a18166 0x1d062e485b88d93) (w 0x1e7e1c183890959 0x27ea256c3b90959 0x283c27b47bb87b6 0x11fc27b47bd8b32)) (q (w 0x14e41dc88d08f8f 0x1f3654b84f68f97 0x138c3e7ca0f0b3d 0xd3c09147d3881a) (w 0x27ee0538a32916f 0x1106206844109c5 0x14aa514c0b70289 0x7e42b64a558a12)))) (q (q (q (w 0x171448b4a618772 0xf7c0224a878b8e 0x2a5e28588d09517 0x81a563c0c3028d) (w 0x1ee256dc61f0cbe 0x2ba6129825f049e 0x2bf62a2853f0fc9 0x1b344bf859f0a86)) (q (w 0x1f7c3f6893f09ee 0x5d426787629603 0x1f5258fc4050e46 0xa9a591c33b066a) (w 0x79c11183d70886 0x512085c10d0216 0x1e0c3a18059016a 0x5c40ae816f0e46))) (q (q (w 0x2c8c1b1410d8292 0x1f5407d87dc8447 0xf5e1018242854f 0x1ac2221c49b08e5) (w 0x1d8c58783430e1e 0x5040a4817909fa 0x101c15387d50fba 0x184c3eb87e913b6)) (q (w 0x1c3e39187b90c2e 0x1a4431783d70445 0x1fa430a87d68447 0x1fa2587c26104ba) (w 0x2c0630886151602 0x2c8e26284c10fb9 0x1b4c1f984f5077e 0x2c043eb82230d62))))) (q (q (q (q (w 0xa9c3ef81410292 0x1f7c2028b0f08ba 0x4c3dc87230e1e 0x3c02f80590022) (w 0x133c54c470f8092 0x2cd617f87ec9533 0x1a443f48a350c1a 0x13cc50686d304be)) (q (w 0x1d8c3eb8343099e 0x5ec0ba81810e86 0x4c4fb84729673 0x1c3c3ed82a7001e) (w 0x1b4c59184f493ef 0x2bf2111c10d0446 0x1fa4259859f0772 0x184430a817d0fda))) (q (q (w 0x2bf411187d695fb 0x255c4bf83f3077e 0x52427b86c70d9a 0x11dc00880490282) (w 0x3c23a8473088e 0x1014009870f0fb6 0x1c8c58789f70fbe 0xe42111c2a700b2)) (q (w 0x11c423a8477071a 0x27de10783388e1f 0x88e111805f0f71 0x93a57ec50b0af9) (w 0x123c59c4b2384ea 0x1ee43f4860d0fda 0x524111824f15d2 0x5ec3a181810fae)))) (q (q (q (w 0x101427a4ae984a6 0x153c2a889169673 0x1ee45878b008a9f 0x30c00a8017049e) (w 0x1f7c3f48723081a 0x185c30a818106e6 0xa9c0a18149028e 0x18042204b018446)) (q (w 0x2c043eb826706c6 0x52427186d30d22 0x2d43a184810286 0xa9c0a380c30fb6) (w 0x1acc21244e38446 0x10fc04580970c72 0x33423285e3055a 0x1b2c31e892d114e))) (q (q (w 0x120427b86d30d8e 0x18343f682ff080a 0x67c08284e30fd2 0x50c0a480a100c2) (w 0x30c3ed8b010fae 0xa9c0a380b50e86 0xd9a045c4e90446 0x1fb4348834305fe)) (q (w 0x1fa4279860d0da6 0x1f5c0a48403163e 0x2d43a184811602 0x5406187db15d2) (w 0x1c8c0ba8763028e 0x88c15381430116 0xab61a18362812f 0x545748b010fae)))))) (q (q (q (q (q (w 0x22c39181750ec6 0x25c27b86d30d22 0x52405a87430902 0x51c06187db0286) (w 0x153a045c223054e 0x17942ce85c50b8e 0x1a34453897f0bc6 0x99c1b384070d16)) (q (w 0x1d8c1a1848505fe 0x5e43f687e90e46 0x1f7c30786130306 0x2d43ed87430116) (w 0x1f843d087d90186 0xa9c0a18149028e 0x22e58087d70446 0x25e24782ff1609))) (q (q (w 0xd82111c8cb0485 0x187a153c2f9067e 0xe2a1b3c25504b2 0x6ba21fc4dd09b6) (w 0x130a271c25504b2 0xac419c463981f6 0x184c3f44ae9866a 0x2c1607c83349603)) (q (w 0x2c3e22884470b71 0x28fa58fc05b049d 0x9e41264b3b8262 0x2cfe1078334967b) (w 0x10ba5a0c50b161d 0x113c4f24b43888e 0x93c10a825093cb 0x259e0548966842b)))) (q (q (q (w 0x1e0a5a2c279049d 0x5e40a14b478116 0x13142794b4981ea 0x267e496899e9697) (w 0xf125a6c2930661 0x15f45a7c57907ba 0x2d4e4ac83f296a3 0x12be25783850961)) (q (w 0xd3c258c7e30379 0x151453c4b5586a2 0x231c2974a7984be 0x229c45e48c78bca) (w 0x13c433d86cb0bf2 0x142c561467b8a8a 0xee41c54ac395ca 0x2d062858b411506))) (q (q (w 0x2d5e14985cb0b75 0x92a5acc1d10495 0x12c25adc24d0022 0xa325aec313062e) (w 0x1662151c2a30cee 0x24341fe83f107a2 0x2d7e44986f50dca 0x1fdc5b0c29510b5)) (q (w 0x227c250874e96c7 0xcec1b14b6585da 0x2da60b3875c96cf 0x14b25b5c57f0b39) (w 0x5423946df8dbe 0x150c0df861c96db 0x9125b7c5390a82 0xf6420d46738ce6))))) (q (q (q (q (w 0x2dce158835696e3 0x24841b24b75845e 0x13042248b309243 0xad414b4b318986) (w 0x17025bbc5c10b72 0xad42e04b79885a 0x26925bdc42d0b72 0xa5c2e04b7d8436)) (q (w 0xb7a5bfc42d16f6 0xccc3f94b8183b6 0xbb44904b838676 0x2e160b7874c9243) (w 0x1f7a5c3c0c30289 0xd1414c4b6596ca 0x15da5c4c3350672 0xe2a0cbc57d032e))) (q (q (w 0x197c30f4b8b872e 0x2e3e12f8920971b 0x902371c25f0dc5 0xecc2394b919196) (w 0x246c1644b938772 0x1bec2604b958d0e 0x2e6611b8590972f 0x2e6e00880130a81)) (q (w 0x51a5cec0170a81 0x30416f4b9f8182 0x2e8e22484309743 0x15f25d2c1c510a9) (w 0x1c7a1eec57907ba 0xfd25d3c04f00aa 0x101c2cf4ba98726 0x1ef620187bc9757)))) (q (q (q (w 0x1cba5d2cba50fbd 0x2d4c27b4bad880e 0x2cc4804b538806 0x2ec60598464975f) (w 0x1c9a5d9c03d0105 0x2ed6406878702b6 0x2ede1e184d30981 0x5024e9c9d300ad)) (q (w 0x133c2794bb981ea 0x2ef605389769777 0x28ca5dfc5890af1 0x100c1f94bc18166) (w 0x15f425d83c49787 0xcd25e2c32f07ba 0x2e661ee85791732 0x1e1a314c6290d55))) (q (q (w 0x2f145cc4bc780aa 0x222a5e2c5bb0b72 0x15e41df857f111e 0x199a447c4030afa) (w 0x9d440c4bc98c46 0x21ac0de4bcb8e72 0x250e1378942979b 0x2f3e13782691799)) (q (w 0xce25e8c7fb0379 0x17c0a24bd381f6 0x2d6a5ebc0b517ab 0x1e4c0de8bd98412) (w 0x2f761c9879497b7 0x6f25efc7930379 0x25bc38c4be19022 0x17c4e54be38b76))))))) (q (q (q (q (q (q (w 0x2f9e309880c97cb 0x2b7e56f80dd0289 0xc7a5f4c6950bc5 0x2fae0f882af05a2) (w 0x20225f6c50b0a81 0x14ea5f7c8130726 0xadc1984bf18a16 0x7d40f8824a97e7)) (q (w 0x2fde0bd86ea97eb 0xf1a5fcc449085d 0x38a5fdc4c313de 0x82c10a4bfd804e) (w 0xe4c2364bff84a2 0x300602f814688db 0x300e10489cb0669 0x9225f9c2af17e5))) (q (q (w 0x942602c1f503e2 0x5fc0a24c0783b2 0x2b7e05b8ade9813 0x2002605c40309ed) (w 0x106a606c4030c2a 0x123c39e4c0f8712 0x123c3a64c118efa 0x101c5244c13909e)) (q (w 0x305e5c9856a982b 0x305260cc2af05c1 0x4447d4c1582da 0x306e4ab83f291f7) (w 0x300260ec1f1049d 0x308607d8c1f8186 0xcd2611c1d905c1 0x2edc4f94c2581f6)))) (q (q (q (w 0x30a6267876c984f 0x1f92615c393147d 0xf940234c2d8726 0x382617c0790102) (w 0x2d401280e91356 0x2d461078b509357 0x2062618c0150289 0xe142724c338b7a)) (q (w 0x30a44204c358706 0x30e60ee824e986f 0x2f7c61dc1cf163d 0x16c1264c3d8412) (w 0x16c1244c3d987a 0x310613881cf187f 0xe2a621cb9506bd 0x93a622c40f0826))) (q (q (w 0x2f6a623c00f002a 0x312611981b1036e 0x107a607c385181d 0x166a20ec41d0706) (w 0x312e12f841f8a8a 0x313613e828117bd 0x313e231893707e1 0xe2a628c62f0d85)) (q (w 0x3e425f4c53882a 0x7f41dc856c98ab 0xec445745f58bea 0x158429d4c578772) (w 0x316e0fe82de98b3 0xf141c486f31569 0x317e285879318bb 0x16e42e6896d052d))))) (q (q (q (q (w 0x317c1e1838b0856 0x317e28587930736 0x31861e18a170715 0xe6c62e850b0f26) (w 0x142c3c98c5f065e 0xe2c1e1842e98bb 0x17044b7839d0736 0x3176285879318ba)) (q (w 0x15b262fc90f0489 0x1adc54181b1177e 0x15e421585b90b9a 0x31741ee839b0716) (w 0x31763c6850b0f26 0x2ad262dcc5b0a75 0x842631c50b085e 0x1adc2d28293049e))) (q (q (w 0x15f4572822d1586 0x142c4b783891736 0xe74541853718c6 0x14de62e850b0f26) (w 0x10ac2dc85cd0d6d 0x120c34b45a58712 0x2bcc23186a308f6 0x166437a8957125a)) (q (w 0x108403e871f080e 0x1e642b68ab503f2 0xf2c57883eb07c6 0x2e6c00685a50716) (w 0x1e4c3c58a830a86 0x1e741c687910f12 0x15f4572822d0afe 0xe7429b850b18ba)))) (q (q (q (w 0x158454045378736 0x142c572822d17be 0xf0c3c645a58a6e 0x1e4c1c583dd0b4a) (w 0x142c29b85cb0b92 0x1ade30685908b4b 0x1e122d2c39b0b49 0xb7a540c50b16ae)) (q (w 0x2a0c2dd82970be2 0x8345e24c5d8a16 0x15645408bdf18ba 0x6400b8a830ac2) (w 0x14de29b850b0b4a 0xe2a2d2c60d1731 0x2b0a540c5870ab6 0x2a06540856d0706))) (q (q (w 0x2d5c5e2c1dd0421 0x16ec1498bc498bb 0x2f142e68a80978b 0x8b42b98bdf18ba) (w 0x142c2a081f30f26 0x1e32540c537115e 0x2b9410883330976 0x173455a82bf1502)) (q (w 0x31745e282b50f26 0x142c29b8541036e 0x112c21748e591ca 0x17b41c583c316da) (w 0x16ec4b785d30abe 0x2a0457287930dae 0x7cc4728bdf041a 0x14dc457850b0a82)))))) (q (q (q (q (q (w 0x17b636b85408897 0x8342f6844b0b81 0x15040f988e517be 0x112e29b88af0a16) (w 0x6dc0ed8c49052d 0x142c29b85ec8daf 0xba41798b8c8bdb 0x9141648031040e)) (q (w 0x1bfc31786830482 0x1f438f82610b36 0x17b414a87831736 0x16ec14586d70f02) (w 0xe141db83bb0ba6 0x1e443bf879d0ada 0x15040f981bf0a86 0x1e642bf8537115e))) (q (q (w 0x8e41198217036e 0x112c2bc83dd0b22 0x10ac3c645ed8a16 0x157c1c585c90b72) (w 0x112c1ee8537115e 0x168c2f687930a16 0x112c2bc8537115e 0xedc2b6444b8a16)) (q (w 0x11fc242874e8a6f 0x1d6c240885c8bdb 0x123c3a546d78bda 0xe4c29747819062) (w 0x1b5c3c0883e91cb 0x215c24087549503 0x1e74247878e978b 0x1e1c39f86110c2e)))) (q (q (q (w 0x9405e80e89893 0x318e225879a98bb 0x31960fc81f3049d 0x30da595c14b1655) (w 0x1672633c4c5097e 0x1b1c37a84f10bfe 0x17fc2784c6992ae 0x81c33486a698d7)) (q (w 0x90c01c8c6d8782 0x160c63586d30c5e 0x81a635c59d0b02 0x1a9c34b8669035a) (w 0xe426583c10d46 0x24141218b0709e2 0x31ac37f86fd0c5e 0xfcc1fa8379071e))) (q (q (w 0x5020d6c40318d2 0x5c43c74697801e 0x290237ec8eb0e3e 0x100c3f448eb841e) (w 0x2c1e1ef81289483 0x12c2634c0550271 0x3aa635c27b04fe 0x15409b4c6f8132)) (q (w 0x31ce02a813498e3 0x31d6584831518dd 0x2ac224bc49713c9 0xc245ae49e58a3a) (w 0x2d7637e8bb49563 0x2fda2f6c5ed0f01 0x31c6114781816a 0x2d961ac8b64976b))))) (q (q (q (q (w 0x2c4a55ac9791569 0x3c56c4b138902 0x26ae0d989aa97ef 0x245a611c1bb18e9) (w 0x14542a749178a2e 0x2a1e28b8a868a9f 0x25a380c5150e01 0x13c1fa409782de)) (q (w 0x16ea63ac393080a 0x12fa63bc96f0ba6 0x101438e4c79898a 0xc1c18081bc98f7) (w 0x31fe28f8a9e98fb 0x1d9a640c393189d 0x2bfc2b64c8382c6 0x185c3c74c858a76))) (q (q (w 0x32261df8bc2990f 0x15e2645c0b70281 0x2bec2aa4c8d8422 0x2bee0ec8ba08aab) (w 0x1642647c05d11dd 0x220a648c57907ba 0x21f2649c8750a8a 0x6f264ac8710a8a)) (q (w 0x25fc5b54c9790de 0x1a5634a85e496d7 0x11a64cc20b0495 0x84c4be4c9b87d6) (w 0x2fc16e497d836e 0x327e14a8be2993b 0x27ca650c88d097d 0x146c63e4ca389ba)))) (q (q (q (w 0x329628d81bc98fb 0x1ce2653c28f0379 0x15142f04ca9880e 0x32b61078b5a9957) (w 0x16e2657c37316b5 0x3bc3124cb1885a 0x241452d4cb381e2 0x32de07c84c0996b)) (q (w 0x32e61c98a9508d1 0xce419a834d194d 0x32f602d82509977 0xb7265fcaa10ca1) (w 0x330600a81d3194e 0x11c423a83b113d5 0x330e2a18baa93d7 0x11a2662c9051815))) (q (q (w 0x3c16f4cc78726 0x8bc1254cc98022 0x324411985789997 0x333e130871e999b) (w 0x31e2668c1db05b5 0x7546534c798842 0x14b2669c2dd05be 0x9bc5ac4cd58a8a)) (q (w 0x33661c9853099af 0x1e2a048c3930121 0x11dc624847f18ba 0xdb43ce84030cf6) (w 0xd643ca83690c22 0x133c1a3834517be 0x1e641a4875d0f1e 0x112c3cb4c498c2a)))))))) (q (q (q (q (q (q (q (w 0x31266248c5d8f36 0x177a66dc20f19ad 0x153e48b854f0906 0xbd424280ab0c39) (w 0x2fcc5fa8ca48c3b 0xc141878ca499bb 0x7f400b8cd299bf 0x33860ea853b0a82)) (q (w 0xd7a671c34312a9 0x1d440de4ce59232 0x33a643181bc99cf 0x232e12188cb06bd) (w 0xc2c1838ca518ed 0x33b60e7824a99d7 0x155a677c89b0489 0x29c3a545579592))) (q (q (w 0x7145014ac98166 0x59c0b1871a9407 0x116022812c99e3 0x1d143c280a90fe5) (w 0x1d0c05487da99e7 0x29c3a94cf59592 0x55c3974cf7838a 0x214c0de4cf982a6)) (q (w 0x33f648886aa99f7 0x25ea430c8610379 0x243c1f94cff838a 0x71443b490f8486) (w 0x27ac25f4d018fda 0x2212681c42d13de 0x22121d9c3b30772 0x2a72682c3af076a)))) (q (q (q (w 0x12fc4f083b30d92 0x1544604d07885a 0x1541fb4d0994b6 0xb32686c3931a17) (w 0x27d41644d0f8166 0x300c0f78cfa93eb 0xcd4158824d04a2 0x7146214d118672)) (q (w 0x344e40687df113e 0x97c0e28b9106bd 0x14b42e18a069a2b 0x24444f185e111e2) (w 0xa2c4784a07914e 0x1be637c8baa9a2f 0x294a68cc42d1061 0x25da68dcc9f0bd6))) (q (q (w 0x2164406825f02aa 0x203268ec60d0c22 0x2a240aa88590c2a 0x347442e8a8112ce) (w 0x23643e280550726 0x54418878f0e9e 0x31c06080bb001e 0x346c28282e30142)) (q (w 0x1fdc42d885700c6 0x347610688de9513 0x347e1b4830119d6 0x53c4188a81144d) (w 0x1dbc3c78421085a 0x3e407d874f0b7a 0x268418182bb01da 0x1541c98a149a43))))) (q (q (q (q (w 0x1dbc3c78831029e 0xd3407680fb1426 0xcc419c83bf0786 0x33ec2c4820d0af6) (w 0x214c30c8d21064e 0x640ec87c503a6 0x347c4068a8905c2 0x215c5b1884100c6)) (q (w 0x261a544c7f710b6 0x83419883390976 0x2a242f58cdf0b7a 0x1fdc5b180631a36) (w 0x2a2642b885b1082 0x265425d85eb0b79 0xcc419c8369130e 0x225435e4b63841a))) (q (q (w 0x1e3c0a78a3519bf 0x3b407c80fb0ede 0x1f1419d8d149a43 0xce44fb83330406) (w 0x203457c88311a42 0x183430885f310b2 0x215c42d88410fee 0x34561718a890fbe)) (q (w 0x1cbc12e804f19c9 0x7f436885af082a 0x714406861903ea 0xda467d83570982) (w 0x15d42b887c50676 0xce44fb83331342 0x2d8c17187df10a6 0x1fdc42088571512)))) (q (q (q (w 0x1c625b1c85b17c6 0x10b457c85bd08a2 0x26ee4dd852c99cb 0x83c3e281c51a1e) (w 0xda442c83310a8a 0x20c4690880d0c2a 0x2d8c07d878f19ca 0x345442e8be30a0a)) (q (w 0x215c42d88410fee 0x2d8e1718a890fbe 0x15143e283931405 0x18541b7885916b6) (w 0x34843c7880d0166 0x21043fb832f01f6 0x33961718a890fbe 0x1f143a781c50c39))) (q (q (w 0x33ec1078545062e 0xda44b8833510b2 0x1f7c42b87f70c2a 0x1543c74d159512) (w 0x97439787811a47 0x19fc3378241048e 0x83c3e281c50592 0x1f7c42b87f70406)) (q (w 0x2d8c14582e31512 0x2a161df8a849a4b 0x1e3c1c98d0d0a62 0x19fc3c0890b1192) (w 0x71412e82c90e5e 0x2fd419d87c51a26 0xc8418f8d25066a 0x215c6728d15101a)))))) (q (q (q (q (q (w 0xa2c1718a890fbe 0x216c3fb8b630526 0xe3400d4bf590ba 0xc8429880bd01be) (w 0x21642dc86150a0a 0x17942f185450b86 0x19fc48d88c90e06 0x23643e289d3038a)) (q (w 0x2be45fb89e908ee 0x21745fa8831085a 0x215c42d88410fee 0xa2c1718a890fbe) (w 0x80c120432196c6 0x19fc19d866f066a 0x71412f82c91886 0x446658cdc93a7))) (q (q (w 0x83c68883351732 0x20c469089d30f8a 0x17cc42c880d15f2 0xa2c190860d0c22) (w 0x21043fb82e316c6 0x2a243ef885710b6 0x1bf41298bae8643 0x17c19d824b0f1e)) (q (w 0xcd4024801100b6 0x337c1b145f39a22 0x1e3c1298343029e 0x3e407d8b5b0ede) (w 0x23622f9c5f301da 0x274e2168bf713d2 0x17ce10785f31062 0xd84343864718e5)))) (q (q (q (w 0x1e3c1a18b63829e 0x3b407c80fb0ede 0x15bc12985ae975f 0x186402a815512ee) (w 0x2b043a7878f156a 0x2f4061888d089e 0x341c25f89ef0142 0x2d945d789e11a06)) (q (w 0x1f14429842d15f2 0x2ebe3ef880d0be6 0x914350835d0599 0x1ac431788d70d06) (w 0x71405980551a1a 0x2a5436b846697eb 0xb3442c86810c1a 0x2d43a782ed171e))) (q (q (w 0x97449a46d78142 0x1641fb872f0d62 0x52436b81470092 0xe4c5fa878f12c6) (w 0x1f140e284c3077e 0x20c43ef880d0be6 0x216c42b8a89175e 0xd8a49ac7f71082)) (q (w 0x21643438b8f84be 0x2cc099860d0c8e 0x1e3c44f8343029e 0x3e407d8d210ede) (w 0x2fd640687df01da 0x192c665c927198d 0x2cc49a8421026e 0x2ebc4188bf500aa))))) (q (q (q (q (w 0x1f7c40685f30f8a 0x215c3fb885b1512 0x32e43404ce59082 0x10840e2835d1a1e) (w 0x17cc3e28bf5126a 0x20c43ef80b3101a 0x216c42b8a89175e 0xd7667287f71082)) (q (w 0xd741228ccb0cd9 0x7143c780b300aa 0x20c45fa89350842 0x20342f987c5175e) (w 0x2a2442d88570fbe 0x338a1aec7f71082 0x5cc0a3876f0092 0x24d64b18149016a))) (q (q (w 0x1d3c65cc0ab1241 0x24d64b18149126a 0x1641c986d7028d 0x52449a825d0e5e) (w 0x20c45fa835d12c6 0x17cc3e281c5175e 0x216c42087f7101a 0xd7654487df10ae)) (q (w 0x1f1444381c513e9 0xcd41458203041e 0xdb44de81810666 0x21043fb80fb12c6) (w 0x184454487df10ae 0x17ce1ae861510b2 0x177c55a86d51a31 0xf542fc8a170db6)))) (q (q (q (w 0x167c2cd85050a12 0x229c4f186f50a5a 0x154122866d1166 0x216c42088511042) (w 0x217430a88590a8a 0x17cc3c7835d0c22 0x1b5e54487df038a 0x1b541978b791061)) (q (w 0x17e436d85790bbe 0x141428483d50afe 0x1bd4296859f0b36 0x19b445988a713c6) (w 0x21043fb88511042 0x21642a2885710b6 0xf56308885d0c2a 0xf5449ac0550489))) (q (q (w 0x17cc3c7835d0dae 0xf5654487df038a 0xfac36bc3c30af5 0xedc2b249bd808e) (w 0x1e404180110402 0xcb41a38cfb137a 0x64c00f8375068a 0x249459549bd81f2)) (q (w 0x26f43a780a705ea 0x217407680f90ede 0x80c2828b98937b 0x19bc46482470a5a) (w 0xb24056851893eb 0x27aa5d7c5e1059a 0x27bc05988310142 0xd42db8139097e))))))) (q (q (q (q (q (w 0x80c10383391732 0x14b4373862f048e 0x187c36e865f0a12 0x19fc5d782e90c4e) (w 0x1544fa87090c9a 0x95c443825b137a 0x8f40e283d504a6 0x148c3d6885110a6)) (q (w 0x215c42d88410fee 0x15141908a890fbe 0x184442e861510b2 0xc862f9878f06ba) (w 0x83c198836b16b5 0xa4c4a18b5a87ab 0xc843e2820f07aa 0x216c3fb885306ba))) (q (q (w 0x5541b0432190ae 0x169c666435d85da 0xdc466443d58af2 0x17ce0608963028e) (w 0x30416e88fb05c1 0x1f1666082de8f5b 0x25ea428c3eb0b21 0x11442e7488780aa)) (q (w 0x974025897688a3 0x276c44488168b9f 0x26f60fa828491f7 0x1fc03d81f70509) (w 0x1d4c0aa879483ef 0xcc4168824a93b7 0x2a2614a85bc93eb 0x1b8e17689c70dc5)))) (q (q (q (w 0x1fa4e3c1b713f1 0x93a4fcc2390466 0x12c09a4baf839e 0x20ec625880897eb) (w 0x2a8a665c6130c2e 0xa543f94ce397c6 0x15fc2bb883899cb 0x295a688c3bf0a0a)) (q (w 0x344e12088b30dea 0x16ec2f582db037e 0x183c418850519ca 0x2024306883b04be) (w 0x20e2672cd110c22 0xefc28282030afa 0x1f6c0e28d129a2b 0x20c46888d1519ca))) (q (q (w 0x183441d825f0c1e 0x20ea672c6111012 0x14944454d138806 0x243437a8d130b3e) (w 0x97c12086711166 0x1844418883b1012 0x1f6c0e2860f0c1a 0x24ec30088ca9a33)) (q (w 0xfbc41886171012 0x14bc2cd859f0806 0x19b445989e30dea 0x15143ed81c50482) (w 0xa2c46748cb907e 0xa741748c770b8e 0x232c12d82570c4e 0x7143d488330a8a))))) (q (q (q (q (w 0x23c2465c83f0fb6 0x233e145870d0d06 0xa742e38c770bc2 0x141428486dd0c4e) (w 0x20fc3d48833107a 0xa9a690c6151012 0x1b74313833f122a 0x2ae41f849158a12)) (q (w 0x15fc68885af07f2 0x1e043c5815d122a 0x184c41887a91066 0x18ca48ac6151012) (w 0x2454243854b0996 0x20cc40e85d71502 0x150c3098831107e 0x233c2f145258a4a))) (q (q (w 0x189c14e85c718ee 0x149441e85090dba 0x1f6c49d81c51a42 0x20fc28287a91066) (w 0x338a292c6151012 0x20f43f985d7852a 0x9743958525119f 0x2024282825904aa)) (q (w 0xdfa292c2530c2a 0x32b43f9437f8b8e 0x149455cc7c1122b 0x149641d883904a6) (w 0x2b82671c4c70d35 0x83c3f94d1185fe 0x1414690c91507aa 0x23c1664d259072)))) (q (q (q (w 0x310c343828d1236 0x345c5c14d2786be 0x1dac38680f90d06 0x349c2fe83430bc2) (w 0x1fcc3ed86dd0cf2 0xbf44678509105e 0x14140d481c30a9a 0x20ec30a8809107e)) (q (w 0x6a669287c10a4a 0x349c145829d18ed 0xcfc50c454d9886 0x71433c854d1433) (w 0x14243ed893b0dba 0x1ea441988cf107a 0x20ec30a88090a0a 0x6a469287c10a4a))) (q (q (w 0xea42c086328353 0x17842cf859b0b8a 0x1a2c34688a712fe 0x22a41af452586be) (w 0xf545ad45c58bca 0x2f5c3c548a9841e 0x5bc3a5814902ba 0x345e07a89629887)) (w 0x24ec292c5250b89 0x1414419881d119e 0x6a42a28359107e 0x5c5907e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652362),(22,954875282531164297),(25,279803768724218871047908769826),(33,1094498417932353582),(34,544755279439118145865691332752),(43,1425454),(49,133603213639863),(66,1121529911972421813),(69,12215115830),(72,6937411059528200792906619123417122),(75,4464548965583463874585),(133,212523165492200682788326650029407069528578917757329434),(134,819708462857895969),(203,1058470170803519662),(204,120960977158219),(212,9150548892459759067222),(214,34155733468828173024485390),(215,14905419600110310195234),(227,13208413754460270772294),(228,1324114368627277863),(229,1324114369164148775),(251,4868293345967603203088656224075916),(259,163830185680906),(266,1053944579131490446),(273,1445681871819456526),(326,168228769128466),(337,222109200965650),(339,1441218405574549536),(342,1441187618107949085),(400,15033229408),(402,1116994424628682904),(430,11806208974138932191257),(435,117269494144196338226946082),(447,36574323031870172085682210),(448,12618009843415447429145),(456,3579064711052024610830),(458,1468229559387750471),(473,1094502817254269129),(480,181424519471114),(490,129207784317098),(491,1360181098931675150),(494,129207784546474),(512,100617260548239),(526,131956429430928),(527,13577348635934797389872),(529,53199119357155448965939336),(530,185823102918674),(543,1026944424931295389),(544,34156139337730741036646417),(545,1013428126947156118),(549,1094503917570736158),(552,136355885498585),(555,14832607381),(557,73752592536779443454320793),(566,1860043276859138130),(567,68916704763853643288092822),(587,8412728729038447386839),(593,1026944424662892697),(598,9150634522432981614804),(599,1117015867454570648),(600,819754099772031030),(624,123160135155868),(625,122105197422654854925770786),(630,74961998039302230899302598),(643,23757373539),(644,2900067),(646,15705358563),(647,16242229475),(648,16242262243),(649,1053963273782263962),(652,526949196901974034),(658,20106865606053820186030050642573590576),(667,1117024664621293736),(678,50848001478061903552685775473288282150),(679,511804786775567017320404041085301027045410),(681,13282160193960348811304),(682,2434149150677748454006948261855266),(683,2434166482744992868098160277864488),(690,1117024664621465800),(691,1117024664621465768),(692,1080992019110232232),(693,1117020816129196200),(694,1117024664621220008),(706,277331515718236839119298248748),(710,131957302051020),(711,131957302050988),(712,131957301805228),(722,9187537018877153460378),(738,614082940817373181841452269616),(743,19647110815760756311769105),(744,136355885498548),(745,136355885252788),(747,1117026313418793143),(748,8929282601297611768013),(758,1008923974476701785),(761,106115154305178),(762,131957033476281),(781,1751936541212688394),(782,4464580488031405129753),(783,14315123789751604543522),(784,30225064181457168097361938),(785,1823994135250616330),(786,1842008533760098314),(787,15089887040847405711394),(788,1508763056686546982),(789,3023169),(790,3514655),(791,3547439),(792,750248187656341085507639566350),(793,3689794717289609232450),(794,3481873),(795,3514641),(796,986403780672577695),(797,3449113),(798,3547417),(800,3350811),(801,3416349),(802,869297544366366874),(803,3383583),(807,2810177),(808,1094477526137757862),(809,2271889873848535090615370251567138),(810,14647165183078376472610),(811,3187043),(812,963869287847886934),(813,3186983),(814,133606032556210),(815,3186987),(817,3252579),(820,3350827),(821,10551974489564368805902),(823,3481903),(825,34155991687194967395319822),(828,3350835),(829,36574175471427285001371728),(830,2548015),(833,3547447),(834,436897544447148049),(840,3547457),(841,3252551),(842,36573843403009611417452576),(843,87971601793167),(844,3285347),(845,14942313105852063088706),(846,15052993570294320398402),(847,3318091),(848,10551929453568162258958),(850,2908499),(852,1288047087694594065),(854,1914154643182379078),(855,869297544366383261),(857,3187027),(858,120407261962397),(859,136905104130220),(861,1860048775021150278),(862,10551929453568162258970),(864,2941263),(866,1544791853705740358),(868,1026942225639629000),(871,183631797157902),(872,1026942225773822109),(874,122408203798455938494070850),(875,1062978719374221482),(876,3309667),(879,1661885444017373222),(880,12322934004627232448586),(881,279794095952431733781381193750),(885,87971601760401),(888,990912328102273183),(889,1040451374918820039),(892,34155991619645371098333201),(893,1080993118353596618),(894,1008893187613794337),(896,2454431560583041301546289728946210),(898,1540347076943732806),(899,1053945129088696474),(903,64987511112390551940628494),(904,34156139261156903793066016),(905,3416445),(906,1382641371768307722),(907,118761685827743),(908,136355885252793),(912,826974172487537723501651214402),(928,1121529913046376658),(960,10671562897),(975,1117015867454570701),(982,106115154460831),(989,1026942225236975816),(990,4169450606599229603872),(994,8412557571909225906326),(995,12987052816778589241376),(996,6774572423738139717027079979057218),(997,74962256293719262833090758),(998,36574286156395326617550880),(999,1589832797848731696),(1001,34155991763778151360233489),(1064,131957301543053),(1072,1035926881885814886),(1090,1094495120471548102),(1091,1771099121151472033814),(1092,864786795631353905),(1093,1504264404458881094),(1094,125359158403281),(1095,71032730596354846301405232),(1096,11142049619144025038865),(1097,3383655),(1098,2629919),(1099,1445673074652561430),(1100,529886092631004818937351421966),(1101,2941231),(1102,9150621011627119288416),(1103,9150593972441799458873),(1104,2941215),(1105,1292568830941724704),(1106,102266998014131),(1107,3449209),(1108,129207784399023),(1109,1697919189174255696),(1110,9150593986187708997784),(1111,1094503917638443206),(1112,1026940026482163865),(1113,3383599),(1114,103915862737067),(1115,58337349238422802915295372),(1116,36573843403007411857326112),(1117,36574286124865180886564896),(1118,13872496542763753201752),(1119,2892063),(1120,1589788262728384526),(1121,123702105399360),(1122,2892087),(1123,36573843430029008950460454),(1124,3481959),(1125,556743163279709805887500253869557588287530),(1126,1008927826727501980),(1127,1117016966764617814),(1128,74962256293719262832951494),(1129,1026940026280878283),(1130,3023183),(1131,3547423),(1132,1058448728514674830),(1133,11142297321521979711530),(1134,34156139261147557071765518),(1135,1094478076094898346),(1136,11806425149669892284448),(1137,2482463),(1138,1612345848116207654),(1139,1058439931279818782),(1140,127008090284185),(1141,1103511113872875695),(1142,127558852591791),(1143,1013397337400287374),(1144,11437526296992653131814),(1145,8966180598543021744346),(1146,1697919189174255664),(1147,36574175493949131160223792),(1148,1364608281359892494),(1149,8855301942176215605295),(1150,1013416029701980302),(1151,1044962122311065775),(1152,19647258394216945615552526),(1153,968361891486441614),(1154,3514721),(1155,2892097),(1156,1445708812874547232),(1157,3481935),(1158,3514703),(1159,2951812344557387202574),(1160,3449143),(1161,1292586425543950368),(1162,1058463571988832342),(1163,279807395206457740615961870370),(1164,1445681871819423758),(1165,3383607),(1166,36574286084320138514333728),(1167,2629943),(1168,19647073926779507122053142),(1169,2810167),(1170,1292563883072208918),(1171,3449175),(1172,2810143),(1173,26599578080260235488083990),(1174,3383639),(1175,3088727),(1176,1292563883072307222),(1177,12282306713),(1178,1360113478899384351),(1179,2810191),(1180,116560246309013),(1181,9150548936445525671993),(1182,1040432131183337622),(1183,9150593984536427307062),(1184,2892119),(1185,1026926829993599151),(1186,14315123807345938333762),(1187,16309330098),(1188,1589797059895279630),(1189,1589806406616612896),(1190,986391133402873998),(1191,1058448728581857446),(1192,1062978718233223343),(1193,1094504467595583658),(1194,19647258394225192422604814),(1195,3383631),(1196,2892111),(1197,11437373169657520209951),(1198,1094503917571162290),(1199,1085494517078286505),(1200,2744607),(1201,10738720922),(1202,133605831188693),(1203,26599578080260235488075790),(1204,29319661219450040407744537),(1205,1044962120432017583),(1206,100617327722526),(1207,133605831123122),(1208,1058452027854921882),(1209,128653329965117),(1210,13208413754460270542886),(1211,19647110820264355939139598),(1212,16309330130),(1213,14508844000472858901004302),(1214,8633945524040772264110),(1215,3481969),(1216,1914091971019407408),(1217,118211594469399),(1218,72846304000435343800713352),(1219,129206173802669),(1220,11806208971939372072977),(1221,120410080493651),(1222,120406858686539),(1223,716158662750707862),(1224,968361341596418201),(1225,8080646800016091431062),(1226,1116998273120780461),(1227,1035947773276839975),(1228,103366643761203),(1229,103366642786347),(1230,65289669010057027776749704),(1231,1544801199621603384),(1232,102816753819802),(1233,1400645325454360590),(1234,247607957051759260403119570954),(1235,842260551895736336),(1236,13872496542762679066649),(1237,6789163015433742418073),(1238,1117021363333701687),(1239,19647258394225192691040270),(1240,1441255788969918496),(1241,1116976274834137143),(1242,1657386792259289165),(1243,990912328639144095),(1244,13208332681418425950255),(1245,1400676665629884454),(1246,8855301948225745174700),(1247,11806461178466844147744),(1248,13872496541113814548536),(1249,1508768004556062768),(1250,7084261359569871495198),(1251,1116998273120706712),(1252,19647258430258388293386262),(1253,103915594293390),(1254,96218677321870),(1255,58336906516558436010918024),(1256,62870599741574576577020040),(1257,8966176086146227331247),(1258,2951812335760220307470),(1259,8264825944947636494359),(1260,1693481561116835896),(1261,8486213926217247629345),(1262,9150449786876590481433),(1263,91819892490382),(1264,1094495120404332698),(1265,3449191),(1266,1080992019110232231),(1267,118211594215574),(1268,14430126247),(1269,8412710711340798935190),(1270,118211594494102),(1271,120410617782426),(1272,8855301946026721869968),(1273,1026944424662982860),(1274,56826413437437686773571754),(1275,1058448728716075162),(1276,8744693534779314937998),(1277,16926990841650492131713038),(1278,1026944424931451080),(1279,1013431422864801942),(1280,8855495625551522644155),(1281,31435871654542306642878486),(1282,1693488158186733624),(1283,8539496118570289373311757392994342),(1284,1094477526070509718),(1285,1094477526070542490),(1286,29319845722916825407553568),(1287,3023201),(1288,1094495120471548054),(1289,1026938926232289433),(1290,2730433392477196206094),(1291,1094498968963555482),(1292,15089887047995372142626),(1293,109412078534798),(1294,12986944727638752886809),(1295,1400655221998616608),(1296,19647110851799450076315670),(1297,299615645461932312131952443417),(1298,202317723664461),(1299,26599578134303431016529945),(1300,824246703410585742),(1301,10551929440923711389721),(1302,1094498968359362743),(1303,127007620407462),(1304,1053963273782313164),(1305,16926990841650492131688462),(1306,1441187618644819997),(1307,986391685037965471),(1308,127005942538390),(1309,123709488275666),(1310,1544788004408262688),(1311,29319698144468883111936022),(1312,1080963972637270070),(1313,1292586425275514912),(1314,29319698112917294823981070),(1315,1094498966815826037),(1316,299615645461932312132019552281),(1317,29319845722928921377816598),(1318,8412683687543608795336),(1319,936845490254913676),(1320,716156463458951310),(1321,1099011914909311159),(1322,1612483287136919622),(1323,1657386792527863856),(1324,986376289995956366),(1325,1585329197751697440),(1326,1855545175393927200),(1327,7969822202790015082632),(1328,1117024664621359281),(1329,194069171617862),(1330,3579064711052293357600),(1331,26599578134303431016497166),(1332,29319698112917294823981078),(1333,1657386792527921249),(1334,26599578080272879938953242),(1335,1085494518957285542),(1336,1585320401054539808),(1337,136355885252797),(1338,109413756493990),(1339,7674566194725924225164),(1340,299615645461891771489036132384),(1341,6789122479188201341073),(1342,118211593429015),(1343,4169297444625050714129),(1344,1117015867252736089),(1345,15571149026),(1346,129204025581643),(1347,299616854756740847033538379810),(1348,1099011913835569335),(1349,111611974123661),(1350,127008023134358),(1351,1058466873409683661),(1352,34156139369264188121284678),(1353,869282149324431502),(1354,3514711),(1355,614091710584585833374241325254),(1356,3579064702804747878429),(1357,13356171447),(1358,14497276114),(1359,1062978719844090060),(1360,101167352135847),(1361,12349530290),(1362,824256049930616982),(1363,29319845722928921511723030),(1364,1058469622188753101),(1365,87971601793039),(1366,136904701657257),(1367,183631797157962),(1368,869296444452053046),(1369,136901480038553),(1370,1117026313418997970),(1371,127558852821159),(1372,1058463571988103214),(1373,3579082725450802528270),(1374,134704604553426),(1375,36573843362462369485094944),(1376,1121521666105204940),(1377,8966198612941531087050),(1378,118761685827607),(1379,118208171557006),(1380,963853886832238615),(1381,8670987640872774353070),(1382,1013428124329910414),(1383,87971601793047),(1384,120960976511003),(1385,120960976576587),(1386,34155991687204313848217632),(1387,544757697290793403921059741836),(1388,118211594076303),(1389,30225064149931420949954570),(1390,931039717331005828323848421448),(1391,64987511270063823201181838),(1392,11806353092076122865689),(1393,74962366992199753001500882),(1394,1094504467595583690),(1395,972895730301067417),(1396,102816485294234),(1397,12619095211475735314502),(1398,127008090284182),(1399,1094503917638443209),(1400,1085496717980950733),(1401,1504383700329660486),(1402,62871706699349633019265160),(1403,127008023134391),(1404,133605361385687),(1405,101167352111263),(1406,1094503917571096746),(1407,127008761258150),(1408,123707272855606),(1409,1117027411990864050),(1410,986391685037899933),(1411,66498484158208914712928410),(1412,1121521666105114777),(1413,70124486732194071539032209),(1414,183632065593358),(1415,133605831155925),(1416,127008761258167),(1417,3579060207452397232153),(1418,133053592027315),(1419,1089973926376063130),(1420,118761685852310),(1421,29319845686869884500394006),(1422,1950157048700657686),(1423,96768768655505),(1424,19647110820264355939139601),(1425,869290946491195534),(1426,75263602025646816876478609),(1427,133606435258599),(1428,1058449279075893421),(1429,10551785325185745502233),(1430,130306826453197),(1431,127005942538393),(1432,8412701700842472407194),(1433,1094478076094898330),(1434,9150404751430072582169),(1435,12323911291243929894982),(1436,1585320401322639377),(1437,1967611635298214628990811881299983),(1438,1085463728873414798),(1439,1058449279075868826),(1440,8966176092744169758924),(1441,119861331804371),(1442,1085463728604979342),(1443,12214255646),(1444,1013412731167154318),(1445,1585388571379564576),(1446,1094478076094881962),(1447,1058470171877400746),(1448,1058470171877269679),(1449,4169401058205691543566),(1450,7121294492848293650486),(1451,1121529913046163637),(1452,1040428282691272873),(1453,11812593834),(1454,1008911880251637793),(1455,1616854395612930118),(1456,1008909133150576736),(1457,19647258430253988971782170),(1458,67707852753721205614714937),(1459,1441255788969852960),(1460,5829873742162616893457),(1461,1914160141344309296),(1462,118761685827751),(1463,571996609764109550677930729494),(1464,1008921229120831632),(1465,864795044317855900),(1466,864795044317896860),(1467,1094498968359354550),(1468,1094498968963571890),(1469,1094498968963571893),(1470,2028404386888390116774549011972106),(1471,8966135553749580988598),(1472,1040432681274695830),(1473,963868187127627837),(1474,981868288160571425),(1475,118208238706830),(1476,8929093429220057890970),(1477,8523422700980582056135),(1478,11031603344631304355874),(1479,11806425149670160719904),(1480,1445681871819456550),(1481,128107534688406),(1482,1445686270402904102),(1483,8855495625552529277082),(1484,8855495625550381531290),(1485,15503999119),(1486,127008760971415),(1487,100615985512590),(1488,101167352037535),(1489,133055739773139),(1490,8486511180284925698087),(1491,86871082655759),(1492,1504258906229702670),(1493,1657386792259026961),(1494,1008885488952279121),(1495,96768768680078),(1496,12617969311018801094687),(1497,62871706577752443885592712),(1498,118209782366383),(1499,1058469622188712090),(1500,842261101920100502),(1501,1585320401054203933),(1502,160949132097932079029763121166),(1503,1085496717980573866),(1504,26296202859679909463449614),(1505,1504264404458881038),(1506,1053965468308283479),(1507,864777994169081871),(1508,1346612574749343754),(1509,1089968428347293712),(1510,133052987965608),(1511,1089977224776786095),(1512,102266662387880),(1513,986391134678106271),(1514,96218006151318),(1515,96218006151321),(1516,102816149790893),(1517,56523923687580202316316702),(1518,1035914781552861214),(1519,810742502202261534),(1520,864790096045736000),(1521,1117026313418776754),(1522,103915594293407),(1523,132504036835392),(1524,36574286124867380446691360),(1525,1116998273120755879),(1526,1094503917571063974),(1527,1035945574924869696),(1528,1094503917638443174),(1529,102816753819818),(1530,10551749296938616569873),(1531,14430126223),(1532,121510666354899),(1533,128657559011482),(1534,7969898751338826875028),(1535,837765749569536142),(1536,96217939001494),(1537,842269349196808334),(1538,833262149740863630),(1539,100617059385486),(1540,1013397337601654926),(1541,1585329197751664672),(1542,106115355123793),(1543,123159598211216),(1544,9150287705671201398812),(1545,1117012564556652633),(1546,36574175471427282584936465),(1547,9150634525731381903510),(1548,833266548525547670),(1549,227054520451086),(1550,833262699832221838),(1551,118209245339802),(1552,986406528444915871),(1553,75263159357832243644145800),(1554,986391685037899935),(1555,71032804631087402815512730),(1556,119857237205085),(1557,31133418919791602235080726),(1558,1035927975692394550),(1559,53199082463666751791022216),(1560,91819959640206),(1561,1098993770685677632),(1562,121510666248348),(1563,123159933321309),(1564,127005405601934),(1565,96768768680081),(1566,56523923687580201645121566),(1567,792729753094504593),(1568,96218677321873),(1569,7895994646814563770401),(1570,1026944424327389329),(1571,11812593815),(1572,8265010643666361106462),(1573,111225640025577860217970735),(1574,8892141388778314014750),(1575,3247018815225808371782),(1576,2810159),(1577,8892357580805304320145),(1578,990912328639144093),(1579,1094503917571219657),(1580,1121523315976249510),(1581,8523413676186255278230),(1582,15503441950),(1583,1508732266602610702),(1584,601709891897330404602477609114),(1585,129208119705630),(1586,128104850071694),(1587,1008921775722152029),(1588,1288055334031802390),(1589,7121262966551994310710),(1590,342314806319341578),(1591,65288783476248604570755208),(1592,1288055334098952214),(1593,1288055334098952218),(1594,12322888965331752443921),(1595,1117026313418735794),(1596,120406858768467),(1597,702640713217220636),(1598,1022423230701822124),(1599,1058471821681836236),(1600,3800425643785635627082),(1601,7084252339176946802713),(1602,9150666051479267508390),(1603,106113476067358),(1604,1504313883556061198),(1605,824246703410593945),(1606,8707921672960638042284),(1607,1013406134097330321),(1608,1080993118353195178),(1609,1117025763930808425),(1610,1117021365884297321),(1611,1116991675178483832),(1612,1058442681200779430),(1613,130303671894157),(1614,968375087236792473),(1615,9150679559526753444023),(1616,8412701705241055862938),(1617,8412728729038313152669),(1618,124806650757288),(1619,8412557571359201657000),(1620,133050571563089),(1621,13872496542763753201720),(1622,129205167063215),(1623,106114617524385),(1624,1099011914909573335),(1625,15089733908563597959195),(1626,1932106369059225632),(1627,990912328102273181),(1628,26296534901072137126412313),(1629,68915671624569631903293594),(1630,96218677297297),(1631,1094477526137757874),(1632,8412557571909225906343),(1633,1657452763560673297),(1634,1932106369059192864),(1635,1540287703248683030),(1636,12349530255),(1637,911191878887144663699973390383),(1638,1080993118353236138),(1639,5829819707764255350814),(1640,1040432681274720431),(1641,69823878640316744065187990),(1642,13208413754460270772262),(1643,1040437628540108969),(1644,1612345298024849446),(1645,8671010152272834715817),(1646,8375664084311025746090),(1647,11843201538727830872090),(1648,69823878815958778800079017),(1649,122407429021696242095816770),(1650,616567589703331354363032068143),(1651,810742502202212376),(1652,128654941454504),(1653,73449364818067722708861100),(1654,96768768688297),(1655,1616818657659502606),(1656,684626314707345437),(1657,963872585443115031),(1658,963870386016215063),(1659,69518842685763405895426071),(1660,1008885483583037465),(1661,1008905284121591904),(1662,2744631),(1663,255032272593907155633241767950),(1664,9150620988537844391975),(1665,8966144560948835467414),(1666,1094495120404390089),(1667,8966167083895043580058),(1668,34155733486820580227538966),(1669,1504242962169978911),(1670,12322888959833321889823),(1671,11437373169657520111647),(1672,11806461196059701379097),(1673,1080981564823355473),(1674,963824751854837803),(1675,102815075917981),(1676,5050849884656005345968981088264234),(1677,1094498966815842487),(1678,8966176069101918019757),(1679,73450914380600910689001650),(1680,1058470171608735830),(1681,1008893184392421391),(1682,117659489034326),(1683,757638951301082986626691760166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573631,get4 s2573631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180447ac8f50bc1 0x6a42a28d298bfa 0x5122e2c5c5107e 0x2dc695c2df0022) (w 0x1714467893a9a5b 0x2ae22e2c3590a0a 0x1714697c25304be 0x26d22e2c1a91072)) (q (w 0x122c31949b58812 0x2f0a319c5e5090e 0x81c37a803112ae 0x32442bf82170b32) (w 0x232c1018d150af2 0x19a469087c1119e 0x20f428486dd1a26 0x171440486171062))) (q (q (w 0x15142c988390a0a 0x20f20d4c83f0352 0x34b22e2c5c314a6 0xb8c54088cb82fa) (w 0x20fc2a285e1117a 0x345c3b54d158c2e 0x5240ae81690f16 0x34c63f983651a5b)) (q (w 0x34ce19980fb085d 0x90469ac031040d 0x167429382450b06 0x1b743348d130b3e) (w 0x1fcc45487c10a12 0x1a1c34688b312fe 0x20ec30788310a0a 0x149e41c81a90c1a)))) (q (q (q (w 0x80c31382171921 0x1f6c68c82e505d6 0x339428486dd00c6 0xb8c3d48833107a) (w 0x1fcc45487c11a62 0x20c430888090a4e 0x20e40d4860d0c1e 0x34843e045278a0a)) (q (w 0x202441d852704be 0x141441c860d0c22 0x131c34e41a98352 0x80c64845278996) (w 0x24ec2f04ce5842e 0x14ec642854319c2 0x80c1068241037e 0x20dc28288350af2))) (q (q (w 0x184c307883f0352 0x1a2c45386871166 0xd042a1852499c3 0x7040df837f0a76) (w 0x1f6c49d828b0592 0x170c41e85c50b76 0x20dc3d48833103a 0x183c41f83590352)) (q (w 0x20e43f988a90f82 0x1496309883b0a0a 0x14ec68cc019115d 0x166c41e85431a6f) (w 0x25fc2928ce10afe 0x20dc343868d1236 0x22a43e083590352 0x20ec28288390fe6))))) (q (q (q (q (w 0x2ec6694ce18c26 0xbe43a58627042e 0xb8c17e893b05fe 0x20dc3d488351066) (w 0x6a428386dd06b2 0x912669c60f107e 0x178269ac2411a6a 0x19b445389110a4a)) (q (w 0x154464281bf1a6a 0xcfc1a0862703c2 0x1f046708cd306be 0x1ea441987f31152) (w 0x19a441c88370a0a 0x20ec0d485070dba 0x1496307883f0c26 0x338a2a8c48b14e1))) (q (q (w 0x150c5414a718996 0x17e4670c59b19a7 0x6fc62c865899c7 0x160c2bc8d35041a) (w 0x20e441b85050afe 0x6a428386dd0cd2 0x29c269cc60d1076 0x34e4305859d0816)) (q (w 0x18345ab883b19c6 0x20dc2828833103a 0x22cc0d485070db6 0x25fc34487130d0e) (w 0x338e41e87c10d1a 0x349c1c581bf15fd 0x16e43ed893b0856 0x20d42e185c70b8a)))) (q (q (q (w 0xd640d488370a0a 0x154a2e2c83f107a 0x17842a6848b0382 0x175c3ed893b0bc6) (w 0x18642c98af10b8a 0x20f44178ce3107e 0xd642828d250f82 0x1ba436e86791072)) (q (w 0x20c40d485070cae 0x1a2c45387f30a4a 0x3e459987da8a9b 0x34d441e882f0382) (w 0xd043e0876b0c4e 0xcec690833f0686 0x20cc34388b30a9a 0x19a441c85050f52))) (q (q (w 0x1fcc0d485070dba 0x1f6c597874a8a9b 0xd0431382eb05f6 0x34c41718363067e) (w 0x153469687a91066 0x20dc29288310fe6 0x14960d485070dba 0x20ec454825f0f81)) (q (w 0x171655c88388a9b 0x24742f0848b0aa5 0x9541b3837f05f2 0x1ea441985c504b2) (w 0x6a428386570dd2 0x164c34588a704a6 0x20c4696860d107e 0x20e4292854d0c26)))))) (q (q (q (q (q (w 0x1f022e2c7f30a0a 0x171448a833f06ce 0x195c41c87a91066 0x149412981a90a0e) (w 0xa9c1b38ab88b8b 0x1834418883f1a5a 0x17143f9854d0c26 0x20e428287a91066)) (q (w 0x94c0d485070cae 0x1e043c545258a4a 0x5740b7874b0e56 0x10242d0454d82e2) (w 0x319464245a18c66 0x160431945c58a76 0xba431345818b42 0x29d42a045a185e6))) (q (q (w 0x90c02a878a8dd3 0x2e6c00b874b828e 0x31dc648832f0406 0x150464281b30362) (w 0x1f0430881a9106e 0x202430a85051152 0x23c1464a758a4a 0x34d416482cd0356)) (q (w 0x175c3ed8a75037e 0x1844459891b107a 0x141c36e86790cd2 0x20e445487c10352) (w 0x149440485050fe6 0x1c0c66985808357 0x20cc40e81ab0dea 0x20c40d488370a0a)))) (q (q (q (w 0x20fc30a883b0c2e 0x6ae29288090c22 0x6fc2d08ce50481 0x20f42eb8a750fb6) (w 0x20fc3d488331166 0x141c36e81ab0c22 0x20e445487c10352 0x202430a85050fe6)) (q (w 0x160c2d045818a4a 0x1ba42a187db0b36 0x14143d488330a76 0x185441d81a9106e) (w 0x19e61718611107e 0x1ba61208ce51a69 0x160c2cd8543156d 0x20f42eb87db0b42))) (q (q (w 0x1b742c086f50cf2 0x20cc3f985070356 0x6a441b85050f52 0x184441f86151076) (w 0x2cda0d5c5251012 0x1784384897f136a 0x150429d838d0a86 0x31dc14582c9037e)) (q (w 0x95c313837f053a 0x1f0434f87db04b6 0x22a436d86dd0bae 0x1fcc41c8507107a) (w 0x20dc28287a91066 0x20ec30b88310352 0x2024308883f0c2a 0x255c48d81ab0a4a))))) (q (q (q (q (w 0x1f6c12b85a086ff 0x22a42eb86dd0f82 0x1fcc41c8507107a 0x1ea4419837f0a0f) (w 0x185441d81a90a0a 0x14944048611107e 0x26d4319437f8356 0x1414419881d19a6)) (q (w 0x185c41881a9106e 0x184441f86151076 0x1c0c37a85251012 0x20cc283437f86fe) (w 0x20ec0d485050f52 0x2024308883f0c2a 0x6a60d5837f0a4a 0x20e20d5c0491911))) (q (q (w 0x4c632437f9a42 0x23fc0ed8541190a 0x20f468d80628a0f 0x3e441745258fe6) (w 0x17fc52d45818b4a 0x1a3c4bf890514ae 0x34b41b185a58d1a 0x18ce30788310fe6)) (q (w 0x71432c8aad106d 0x83441e824116ae 0x1f0445985810406 0x344c2ce45818fb6) (w 0x164c2c086f50c02 0x1dac3f9860f1062 0x160641c86330686 0x17942cf83a9150d)))) (q (q (q (w 0x20dc54185430bc2 0x80c12081c50382 0x1ea440e857f0af2 0x1a2c45387db0f82) (w 0x20da319c68d12fe 0x18cc665859b19a6 0x18ce3e0868d12fe 0x150c2a28a83106d)) (q (w 0x18cc1af8d290cf3 0x18142cd46339166 0xd7c33c86058bc2 0x18cc34386f50e06) (w 0x160441f893b0c32 0x20242c988390a4a 0x3374031452586fe 0x20f446f8b5b045e))) (q (q (w 0x1f0441c87f3041e 0x16742ff84f48b03 0x1a3c482868d12fe 0x19e607c876a8c67) (w 0xd8c19d8343066a 0x310c41784030c66 0x166a34fc20f1062 0x25fc454c5e10bf2)) (q (w 0xd7c345868d114e 0x142c41b85451a52 0x183c41f893b107a 0x149440487f30d3e) (w 0x20e429287c10b02 0xd0c33c8b828b03 0x15362a685a48cf3 0x6fc2f082e30ca1))))))) (q (q (q (q (q (q (w 0x1514665852d0bf2 0x1534418860f107e 0x1a2c34688a712fe 0x142c41b87f30352) (w 0xb8c031454d907a 0x19e42a6835f0b4b 0x20f441787f3052a 0x2d9c612454d9126)) (q (w 0x154696878b0c66 0x20fc30788310806 0x90412285450406 0x142c41b81c50a5a) (w 0x1f6c41e882f0fe6 0x149440481a90a9a 0x20e42c088931166 0x149c1d28af28a9b))) (q (q (w 0x207427b84f50996 0xd921d2c6a71066 0x142c41e45818b4a 0x1a7e41c85250b4b) (w 0x100c2ce860909e9 0x183c4188d2d06c6 0xd942c0893a91ff 0x18c49d45819012)) (q (w 0x18041af8a7585c6 0x23fc41f85450b36 0x1fcc34f88370a1e 0x1b1c34385251012) (w 0x2452292c54d0dea 0x34bc292454d84a6 0x50a292c8391012 0xefc445469f80ba)))) (q (q (q (w 0x20e42d2837e91ff 0xcc414986588b4b 0x92c1b5826f04d2 0x1bd4449852d037e) (w 0x1fcc10784030b3e 0x20dc286850f0a8a 0x20c40d4837f0b4a 0x1494308883f0c2e)) (q (w 0x245a1bfc8390a9a 0xeec040454d890e 0x14e4468818109da 0x12402a838d0f16) (w 0x164c41a8bc31116 0x13b630b88310c22 0xcbc101862f0e95 0x167c63b8c910dfe))) (q (q (w 0x6cc0d88b9b002e 0x14ec64285410a86 0xdfc3e086110b26 0x185c41884030a16) (w 0x2a4c39545a58a4a 0x5402a804f0f16 0xefc101890f1736 0xdfc3e085770af2)) (q (w 0x149430b88310806 0x223c34983948e97 0x15b410186650742 0x2a0c12086e903e6) (w 0x15fc2ce86ff0c5e 0x164c2d281bf0e96 0x1fcc291837f0f82 0x20c4201850b0c22))))) (q (q (q (q (w 0x22621cac5250c2e 0x1e2c2f68ac900aa 0xdd40a381490326 0x31dc64888b5065e) (w 0x7f41c68b9b002e 0x32142a081b30362 0x175c3ed883f0a76 0x185c41884030c22)) (q (w 0x164c1ca82610e56 0x149441e87f30a16 0x177a2d2c37f0f82 0x229c14e83a10a9a) (w 0x64355865911a2 0xefc10684ed03ae 0x16542fc85770af2 0x1ea441a881d0afe))) (q (q (w 0x184441f86171062 0x164c3f9883d0a16 0x1536130872b04b6 0x2b0c4ab83bf09d9) (w 0x15b453583830dea 0x153468c854303e6 0xe54130872b0b4a 0x18442c9883d0a16)) (q (w 0x1f0429286171062 0x168434e44ed86fe 0x19ec2f084870916 0x166412b85ff0bf2) (w 0x1bd438189b50b3e 0x344c0e2852d1126 0x20cc40e88cf0fb6 0x20c42c981a90f52)))) (q (q (q (w 0x15141bf87c10c2e 0x1494308883f106e 0xb8c32887da8a9b 0x14b42f081bf038a) (w 0x1bd437b8893114e 0x6a42fc84030b3e 0x1fcc28788370a8a 0xa5468f86508b2b)) (q (w 0x16960df81c50fb6 0x20dc2a285950b35 0x54468a878a8b2b 0xd242d0876b0fb6) (w 0x122c17183750d3a 0x19ec2f08149090e 0x165c2ff85f909ea 0x20c43d48833103a))) (q (q (w 0x184441f85450c2e 0x165412b8a6b0fe6 0x241437a8703136a 0x169429686e51126) (w 0x15142a6850f0fe6 0x20c40d484ed106e 0x1494308883f0c2e 0xe52245c37f0f82)) (q (w 0x20f441c848b04a6 0x169436f8594872b 0xe5441b854d0a8a 0x122c129883d0fe6) (w 0x185c41881a91072 0x1f042928611107e 0x12ec4fb437f86fe 0x15ec14988eb0b7a)))))) (q (q (q (q (q (w 0x9cc2d3826d0cb2 0x20ec4178b5b041e 0xe563f9820f06fe 0x3ec5cf448b907a) (w 0x1540e2878b0fb6 0x80c12182410092 0xfbc31283a489db 0x914298808f0062)) (q (w 0x71447882cd0482 0x1ea440e87db1276 0x1f04306883f0352 0x18544048d2d0916) (w 0xdfc41d86131062 0x3ec639878a8353 0x6a414a833901da 0x224c482882f09da))) (q (q (w 0x191c459891b12ae 0x34b42c086870d1e 0x183428588370fe6 0x185440486131062) (w 0x122c3e0837f1076 0x22cc0d48836874b 0x1a1c44989571236 0x24ec698868f120a)) (q (w 0x18341d287f30bae 0x184c41886151012 0x286a0d4c37f1076 0x6fc3c5854101f6) (w 0x90c120804900aa 0x168c69b43ef8406 0x6a441783ef0af2 0x24ec69886871166)))) (q (q (q (w 0x18341d287f30bae 0x185440486131062 0x122c3e0837f1076 0x93a0d4c839107a) (w 0xfbe66483a583b2 0x182a1cac3951071 0x1a742c286270b8e 0x13d427983fb090e)) (q (w 0x24142a886890e26 0x2abc1de448b8d1e 0x13ac2a18415004e 0xf0c1c584771502) (w 0x10ac48e85e1077e 0x3e462a82f90982 0x133c293876b0c4e 0x154424584c50bf6))) (q (q (w 0x1a3c4ab88a7120a 0x1cac41a86870d16 0x96412a882f04ba 0x34b40d483950f82) (w 0x1854404860d107e 0x20cc3d486131062 0x20e41bf883b103a 0x29d41b043958fe6)) (q (w 0x1fcc696860d072a 0x185440486131062 0x29ba1cac37f1076 0x6fc0e288370a16) (w 0x121c38085528917 0x13cc2a885e107f6 0x246c482870309ea 0x196424588f10d02))))) (q (q (q (q (w 0xa4c19a87db041a 0x19e407c828b052a 0x1bbc2fe8603105e 0x24543e082590c4e) (w 0x1ea4419881d1072 0x34b4129860d107e 0xcec30988310fe6 0x6a41ad8341067e)) (q (w 0x20241ca83430ed6 0x20f41bf883b0c2a 0x3d40bb89628353 0xdfe0e88c5886b7) (w 0x2eaa1cac5870dad 0x25bc217448b84ce 0x191c52e44eb8b82 0x14960df824889db))) (q (q (w 0x1aa22a6c1bf11e1 0xd8c34385538c8e 0x161665a868e8b03 0x1aa22cac4031491) (w 0x165e27a86d311ae 0x1e2a056c0ad0c35 0x238c12145a199ea 0x89c119857a8b47)) (q (w 0x16962088c528467 0xb6a2d3cc471701 0x1d8a2f6c2b1056e 0x1c54146467985de) (w 0xd8430385e28d13 0x1b5e34386938e06 0x26fa36fc6a10fad 0x230427b46e984ba)))) (q (q (q (w 0xce411483568ddf 0x18fc07947018666 0x238c123463f800a 0x190435c4715826e) (w 0x25604a842501e6 0x3ce1bb837b08d1 0x8fc320c24f00ad 0x8fe1298049037e)) (q (w 0x1a260d280930d11 0x1cae05989310d79 0x138a3a5c58b0af5 0x142c3bb47a985ca) (w 0x1f6e1c989b88f83 0x32f2418c5410ee9 0xffc51f4833841e 0x1d2a1c7c38f08fa))) (q (q (w 0x11fc39d4835841a 0x1f1a447cb3909e6 0x223c267877d18f6 0x10142018736911f) (w 0x233e2b0853e9133 0x238e17680ab1391 0x824475c26b0499 0x245e02a8246922b)) (q (w 0x1d0a49dc0550f05 0x1d1a4dac9b3166a 0x1cfa4dfc9b313ba 0x277622e8cf50156) (w 0x93a52ec0a918e1 0x2062537c271039a 0x2bfa53ac815115e 0xa040de4a9383ae)))))))) (q (q (q (q (q (q (q (w 0x25e44354aad84fa 0x2ade0278738955f 0x2ae639d82ef0e45 0x205a52bc25f14ad) (w 0x13c3934b358806 0x295c5078a5a966f 0x116622c809e941f 0x100c3e7c7cf14b5)) (q (w 0x2d9e1a187789673 0x2e0e52d890711c1 0x2e7e26684c90d39 0x310e123867d11e1) (w 0x2ea2629ccef0a5d 0x28d262cc1c518be 0x255c63a4c5f912a 0xd45e48206997b))) (q (q (w 0x332e17182de9793 0x338e1228365037e 0x339630185fb1239 0x1e2677c03b0251) (w 0x23845b34d138052 0x133c3bd4d1586c2 0x347e19d823a9a33 0x382690c03d0249)) (q (w 0x226c1234d258132 0x1ea63d483609137 0x349e18182911939 0x2d2a694c09901c9) (w 0x540744b4b920a 0x268e4d182ce9a5b 0xec10685890475 0x34c61f4807a9a5f)))) (q (q (q (w 0x34de0b481710e39 0x23c269cc393038d 0x24b4048499b9336 0x17ec2f14d3b92ae) (w 0x23960e288e49a7b 0x34fe177847f0bc9 0xd9a6a0c2930665 0x16409e4d438cae)) (q (w 0xd2c5ef413d816a 0x19e43be4d45869a 0x12c41778c968cf3 0x352604d80ea9a8f) (w 0x2f7a6a5c3930ff9 0x118a6a6c3150636 0x1bd44968d3b0876 0x100c2a280330b3e))) (q (q (w 0xb3a019c39308fe 0x1d9a69dc3310516 0x89c0de4d4f82a2 0x354e1a487769aa3) (w 0x1ff44008cab1009 0x5440ad871c9aab 0x356600a80e29aaf 0x91409a8ccf0f31)) (q (w 0xa1a667c62f11ae 0x1c7a6adc1b3036e 0x1e125b4cd5716d2 0x147c0de4d5780aa) (w 0xf6401584189abb 0x296a03fc07f00f2 0x15fc46e4d5f899e 0x5343b748dd8406))))) (q (q (q (q (w 0x200413087249ac3 0x1d5c0b788169ac7 0x5740ab87469acb 0x5740b7873e9acf) (w 0x1c6c13d8ce69ad3 0x1cf26b5c15b02ae 0x1d726b6c15702a2 0x35b66b6873f02c6)) (q (w 0x35be52e84031485 0x259c6b8c39310e5 0x20126b9c0551ade 0x1cc40de4d75891e) (w 0x1cf40b6871c8e63 0x276429c4cf199e2 0x2bf41168ae49aef 0x35d66ba87449af3))) (q (q (w 0x235c3c28a5d0e89 0x133c3bc4d7b8da6 0x56c0b6873e9afb 0x1c7c0ab871a9aff) (w 0x13c3964d7f9afe 0x360413082449b03 0x32126c1c84b0e5a 0x58c3b94d8585a2)) (q (w 0x13da6c3c1bd19ce 0x3246bd4d89981a 0x9ec1ba4d7b9b12 0x2f326c5c18d1b13) (w 0x55c3c24d8d869e 0x22643774d7b9af6 0x35bc43f4d8f974e 0x35ea6c8c48102ae)))) (q (q (q (w 0xe4c4b34d7b8902 0x12040ab8d729b27 0x365628585d69ae7 0x35ca6cbc3471a39) (w 0x21e26b9c6151b2a 0x12040ab8d731ade 0x3c5044d6f8c2a 0x35ec3088d6e9ae7)) (q (w 0x35ee02a8d929adf 0x35be6b786151b21 0x130426185b70df5 0x279e4f382de9b23) (w 0x2c3c55a4d93818e 0x1c6655e87189b33 0xec5d388990e1d 0x12cc3688453025a))) (q (q (w 0x340c23a80fd0732 0x16f465282d31422 0x25e427487190b72 0x10b46c94453885a) (w 0x114a38ccd6f0352 0xc2c180837106d2 0x32438c86150fe6 0x6a2229cd6f02ae)) (q (w 0xc1c6c947199ade 0x1fd42298719085a 0x1c661a88d8a88a7 0x12ca4bcc4031001) (w 0xc046754d8b8712 0xa546cb806319d7 0x31c0ef8a089b27 0x184463b850d1b2f)))))) (q (q (q (q (q (w 0xa546c9897d0352 0x114e6b7823d08a6 0x1ce24bec40310fd 0x1545a94d93880a) (w 0x367622988029b37 0x1bbe02a84030ddd 0x17d429e4d9f9076 0xccc168839d15da)) (q (w 0x17d628e85388a7b 0x3b44b885110a79 0x13dc36988d7026a 0x2f3402a887f0806) (w 0x31c51c830106d2 0x114c6ce86150352 0x367a29ec1571ade 0x35bc0ab80a1018e))) (q (q (w 0x12ec5004d9f8c2a 0xe0c43d8da192e2 0x11cc22384b30866 0x279c1478bcd0032) (w 0x3242748aa305be 0x20d450040c98a1e 0x21fc6cd83bf10f6 0x18440648301179a)) (q (w 0x35bc0ab8d9f0352 0x14f4229850f1b3a 0xa3c5e640c98c2a 0xd240c683748867) (w 0x2806377887e8a7b 0x6c450080a10f89 0x32430a8307036a 0x32622981571b3a)))) (q (q (q (w 0x1f1636384051835 0x114c500c6111105 0x12ca064c0c9091e 0x114e23884750762) (w 0x1ff44008c150e49 0x6340934c15900a 0x306e6c28be2831b 0x1e626b7c0c90f09)) (q (w 0x18c3cd4d858806 0x36760648d6f1b37 0x327a62ec0c918b9 0x1e6c6cfcd1d0a1a) (w 0xc1c5ef834718ba 0x3246ce83010616 0x31763a280c99ade 0x31726b7c35506e9))) (q (q (w 0x35746464d9d965e 0xd3c1a88d5d994a 0x39422689389b47 0x39605f8c9d08e2) (w 0xb7c0df8d631269 0x363c36980a10c5e 0x2fc4f3493589ee 0x201401987fc9ac7)) (q (w 0x6a43d187f11002 0x89c1ea85b71ac6 0x368c1ba8253050e 0x24cc0c4823d1546) (w 0x36743088c5d0c2a 0x2da444c89348067 0xb7a019c0330c2a 0x6a405f84730032))))) (q (q (q (q (w 0xcc23b880508fe 0xce401861118ba 0x24d655182911ab9 0x357611e87191266) (w 0x6cc0d8827f1add 0x261c664807e9adf 0x24d413d8375046a 0x8f430a8d5d1ade)) (q (w 0xcc62e819309d2 0xce3c287ff1006 0x32401983090e89 0x324308875a8067) (w 0xcc0318a0080ff 0x1d6203fc07f0612 0x1d5249ac03300c6 0x1fc2ea80331b2a))) (q (q (w 0x261e06487590192 0x1d6249ac0c91269 0x339c1a389871b3e 0xcc49a8301060e) (w 0x24d6064807f0baa 0x261e0ea81f90a75 0x280649a8309165d 0x6f247cc8f90485)) (q (w 0x32f43634c5d8ee6 0x1ce426784f3197b 0x339e23f877b10ea 0xa1a6aec30900c5) (w 0xdd26b7c3d5041a 0x6a26c7c3490312 0xf746d08ce71ac6 0xa3c6c78bcd041a)))) (q (q (q (w 0x18541848aa31ade 0x357443d884d0a1e 0xcc03f89351402 0xd1c6c4407f847a) (w 0xa3c0c98bcd1403 0x35744998aa300fe 0x1fe49a83090066 0x1fc6ae815b0e71)) (q (w 0x2a8a673c033126a 0xcc0a48a010866 0x1fc6ae8ce71266 0x1fe01989350612) (w 0x10ce01a808d0c7d 0x32439f83091b35 0x1de2019c07f0066 0x20e203fc71d081a))) (q (q (w 0x12043f940c9978a 0x304695463f8e8a 0x2a8e0198177126b 0x6b251cc0c51471) (w 0x1c944008261009e 0x13a451c81a91502 0x28e630880330c2a 0x1ff420684cf0cf5)) (q (w 0x1c943b28801100a 0x28e45518611178b 0x28e63088d750c2a 0x2e8249ac1811269) (w 0xf8c4fc4aa383be 0x1baa2c6c58f0b1a 0x24d451c458f8182 0x232e01988cb0066))))))) (q (q (q (q (q (q (w 0x1d1249ac50b1835 0x3dc3fa49f9982a 0x5dc06081411473 0x2a045e24ba18066) (w 0xdc44654bc589d2 0xc2c49a87fe982b 0x24d630a88cb060e 0x40460dc42d17ed)) (q (w 0x2f140628141028a 0x2e8460a89350c2a 0x232c18583090066 0x4040c0858e8203) (w 0x326a080c8030066 0x8e4428430b8472 0x116616084588473 0x341a428c23d11f5))) (q (q (w 0xb144ee48cb8a3a 0x24d613e8d2e91f7 0x15524eecd6b1acd 0x5642e745558a2a) (w 0x2e8628585b88b9f 0x24d20bbc17714b1 0x5a454c4935869a 0x2f162028ba89533)) (q (w 0x144a2f9c5f30065 0x2fec21884490712 0x144e07d884c8863 0x3ec4b145f38be6) (w 0x40264dc84d182b 0x1eb22f9c0330be6 0x40401985f3052a 0x40620f884a8067)))) (q (q (q (w 0xef22f9c22d0379 0x89c10947ad871a 0x185c019885a99cf 0x34ae07c86449a0f) (w 0x3654697c32110a9 0xcc68388570fee 0x325a683c6110c2e 0x2f326aec347068a)) (q (w 0x2c126b1c347068a 0xd3c1ba4b058692 0x35be2038ba89ad7 0x33aa079c0f31039) (w 0x12143aa4d89868e 0x7344a74d959072 0x36760ed8c849b37 0x1fce3f9847f0fed))) (q (q (w 0x36861a3820f1921 0x2da43978d610f1d 0x35860a5876e96d3 0x1dba6d1c38d1589) (w 0x27cc54e4da59822 0x12f26d3c42d1552 0x4044274da9885a 0x325c23f8cfa8203)) (q (w 0x29bc5e84dab8cb2 0x36be2018a3e9b5b 0x2a426d8c7f31009 0x341c02b4db38afe) (w 0x36d613f83749a0f 0xdcc6dbccad10f5 0x83c66683749b73 0x143c6dc887b1b42))))) (q (q (q (q (w 0x6f26d0c6151a0e 0xdbc6db4db98412 0x33aa6d0cd071b42 0xa5403183691b3e) (w 0xa3c4a14ceb9b42 0x367e0ed82db0b4e 0xda463e820913e9 0x141c28d8d9f06de)) (q (w 0x27d6683861519d6 0xa445e84ceb9006 0xb6a6cfc26f04d2 0x27d46758d9f03b2) (w 0x33ae68383ef1a0e 0x27e26cfc4031751 0xdbc0ec824f00b6 0x185417189f51a0e))) (q (q (w 0x22e24fccceb0612 0x16dc2a18af71502 0xb846bf889912d6 0x311c02d805f0026) (w 0x93c18482e30c2e 0x92c63e820b0a22 0x27e46ce836f03b6 0x185467583071a0e)) (q (w 0x27d43fb89f5100a 0x35a43c345118c2e 0x5b439348b99ace 0x1fbc0b7874493eb) (w 0x31f6662868e93f3 0x26ba528c05d14a1 0xccc662c2030676 0x2dac2bd4ceb8672)))) (q (q (q (w 0x2e465c8836296d7 0x130421084c5154d 0x27d43a34aa78986 0x11fc23881a893eb) (w 0x353c3c34d0788ee 0x11b623686c69a9f 0x353c0b4815d0eb9 0x204c0ae87949a9f)) (q (w 0x322e0b98c8a9b43 0x92a6ddc47f1079 0xef26dec273039a 0x1d9a016c563005a) (w 0x131425e4563899e 0x113c54e4dbf8842 0x5c40b7871a9b83 0x37164b284de9b87))) (q (q (w 0x34dc3b381670e4d 0x9440fa8db89a6f 0x642394dc7849e 0x372e1e18aca9b93) (w 0xd7a6e6c5450915 0x1a4437a87030c0a 0x38a6e7c6e71126 0x97c48c4dd1889a)) (q (w 0x17d43e54dd391c2 0x1f2e12f859a8beb 0x1bea2d0c8fb0b41 0x1eee4b28ab50f76) (w 0x1baa47dc1650e35 0x30c0a04dd58186 0xe242158a309baf 0x5840b5871c9bb3)))))) (q (q (q (q (q (w 0x23ee47d873c9bb7 0x1ec0408231008d 0x2e2e5c588849bbb 0x30226efc2670e49) (w 0x27f46ec4de1816a 0x3a415c809e9bc7 0x376c47d4de581c6 0x376e4df87d691f7)) (q (w 0x2f1c4098cff0fad 0x3c2394cff8f0e 0x53c38e4de78026 0xbb45904de982b2) (w 0x1d143928267014e 0x6440c5818f0fde 0x33e43c741918292 0x2052590cd7f0e9e))) (q (q (w 0x202a67cc85702ba 0x5c439a4deb82ba 0x37ae6f5878c9bdb 0x1db26f7ccf90f2d) (w 0x1e1a6f8c78d029e 0x52e3b387470296 0x202a6f9c1550e79 0x5bc3aa4b85970a)) (q (w 0x5d46ef4df5902a 0x37de17a8b6e9bbf 0x142c1f3896509c9 0x29c44b4df991e6) (w 0x146c63f435d86ba 0xe0c1c284de98ff 0x37b66f688569bf7 0x1cba3e2c7c509e9)))) (q (q (q (w 0x370e6e1874f02d6 0x37126fecdeb1081 0x23ce479850b07ce 0x32722cbc4050b2d) (w 0x29c6844dc58622 0x379c53b4dff82ae 0x37ce0a78df29c03 0x284a701c4031095)) (q (w 0x14745414e058732 0x37d442b4e078a36 0x1dbc0a7878e9beb 0x4ca6a7cd4f101a) (w 0x31c58c4e09924a 0x382e0b2872c9633 0x2032706c25f06bd 0x2bfa4facdc313ea))) (q (q (w 0x142c1cb8dc396da 0x38460e387949c1f 0x384e14b88a518dd 0x359270ac9b506c9) (w 0x359627984f10806 0x2c0e52982951605 0x385e39f81610eb9 0x30c0a2805911f5)) (q (w 0x52c6f98e169c33 0x28ee2248a3a8297 0x23e26e4cdc91411 0x269c0a04df38406) (w 0x1e343a68acd0172 0x269e0a7816102ca 0x17840ca82ff0e99 0x107c24585f90e5a))))) (q (q (q (q (w 0x1a2c34688a712fe 0x97c2a28149171e 0x1f74072874c959b 0x11dc17182ef05fe) (w 0x107c2fc85df0bc2 0x1a2c34688a712fe 0x97c56689a7171e 0xf9c1ed89510086)) (q (w 0x211c42584e50a8a 0x21246fc86131476 0x213c3b6880b0686 0x185c2708c350fea) (w 0xbb43f4404389c2 0x71439140e58eae 0x183c02144e58e66 0xa4c6dc404389c2))) (q (q (w 0x2c7a270c3350666 0xec10949a783ba 0x264607a89909477 0x233a566c39d11d9) (w 0x7742a048cf83a2 0x29da61ac39d163f 0x3d45634a7780b6 0x37e607a8c1e9b73)) (q (w 0x370270bc3171b1d 0x94c5ad4dc18892 0x2a742db8b509c37 0x2a7270ec20f0662) (w 0x4645cc83390b6e 0x184c63f89f31c3a 0x2124107804309ba 0xf9c1ed89508233)))) (q (q (q (w 0x38766e084de98ff 0x10fa503c2ef140d 0x18c258ccca31632 0x310e1238c430516) (w 0x12cc0e98d271949 0x20d40638dc91412 0x370426f8b0307b6 0x2a2241ac8491bf6)) (q (w 0x1aa2581c44908aa 0x7143f44d2782b2 0xbb45c14dc990e6 0x18040804e1f82de) (w 0x281c34586f706be 0x211c0e2825f0a8a 0x184c70787c31096 0x10c651843f0232))) (q (q (w 0xbbc3fa88451092 0x40642787dd1016 0x26446dc84b31bcd 0x15462141199b82) (w 0x71408c878d1bd6 0x31fc2bd87c30406 0x370426f83e707b6 0x37ec4798841108e)) (q (w 0x10c40582ef0202 0x213c3ee87f51092 0x15444d852c8203 0x15ec3e18203038a) (w 0x137c1f383db18fe 0x211c6e085450a0a 0x23cc42587bb0f1a 0x185c30a835b1bf6))))))))) (q (q (q (q (q (q (q (q (w 0x2124021884f0202 0x4063ee87f5108a 0x18044aa41198c1e 0x1e346f58055141e) (w 0x97c70f874d1322 0x183442543e79016 0x1f0c0e283e70967 0x38743fa84c518fe)) (q (w 0x4644798841108e 0x4043ee88490086 0x46430881008233 0x4664228b188203) (w 0x18bc0df86651a69 0x1b4c2c186510caa 0x283c17182fb05ee 0x12cc12f8b8314b6))) (q (q (w 0x20d46e2874d170a 0x1eac42184c51016 0x31fc3e18841052a 0x2c0c021811909be) (w 0xcc42487f50202 0x210426f8c7f0f86 0x1fd40808b030232 0x48a019c0431092)) (q (w 0x2494638404381a6 0x13413389768203 0x2e456c81448233 0x101c027867285f7) (w 0xf9e40b872710a2 0x12ce3ae81650e3d 0x1d5226fce1b06c9 0x1e723d5c8711492)))) (q (q (q (w 0x1e0a3ddc85d02ba 0x2e3a3e1c7df02ba 0x37a42594835912a 0xb5c00782508967) (w 0x226e0078c069087 0x15a479c1f51799 0x16843c14925849a 0x1b1423145a199ea)) (q (w 0x2c0e0a987268d8b 0x4da58cc92908d1 0x301e46b8b85809a 0x21fa621cda307e9) (w 0x123434e4da394b6 0x225409a44898912 0x36e66c984f4891b 0xfd26e0c0550f35))) (q (q (w 0xf6420c4dc580aa 0x37a64b08bc28833 0x23ca65dc0f91975 0x168c09b4227844e) (w 0x23ce36384f68b47 0x23401a81e516f9 0x4dc09a82450486 0x2df615288d70c5e)) (q (w 0x90c04680350c49 0x191c4598c71026a 0xc345854deb80aa 0x220a0eac1d50aba) (w 0x7b42aa4b0b8c1a 0xd945be83628aab 0x21c0994b7d8d22 0x338a043c0a3019a))))) (q (q (q (q (w 0x1ce2051c6910c5e 0x5bc3ac81710f02 0x200a671c15d0f36 0x37ee671881906b6) (w 0xd3c08b89cf1799 0xccc40149cf86a2 0x386e30a887e9c1f 0x1dec0b180b50eb1)) (q (w 0x9fc5e64dfb9bf6 0x34c04c80790e32 0xc4c5e640d181a2 0x9ec13f80eb1c3b) (w 0x1ec03c812d111a 0xb0a710c86b01a2 0x213407c829b08a2 0x2f341898c2301d6))) (q (q (w 0xf401d89cf04fe 0x387214dc77b0226 0xa6c1ba82c3862e 0x244e78e210076) (w 0x1d6440c800f0176 0x200a14dc77b0e72 0xec228c2c30a7a 0x20f402a81ac939f)) (q (w 0x2f3463784771162 0x9fc03887d110fe 0x273c12982750506 0x21ac01d803d0586) (w 0x344a4e7c77b0f36 0xd441a78bcd04fe 0x1dec4e780d10246 0x2f3404c88b681a3)))) (q (q (q (w 0x1ae228806b04fe 0xec1a880430e31 0x1dec14d80d100d6 0x56c0a887590e72) (w 0x5246fd879b02ae 0x383a021cce31032 0xd4438c83090532 0x385c401406b836e)) (q (w 0x1ac04c8bcd04fe 0x48c0148d8c81a3 0x1ac16180d101c2 0x48e6da8bcc81a3) (w 0xa6e1618099023a 0xa40388d6b1799 0xb0c068829b01c2 0x54439c877b00d6))) (q (q (w 0x5240a0879b02b6 0x1ae0218ce31032 0x44c1ba807101c1 0x1b444264071822e) (w 0x2f341a7812d01a3 0x21ac07080290056 0x264091429b8586 0xb0c038829b022a)) (q (w 0xe4c0e288c680e3 0x14fc23f88751926 0x4c00887d1107a 0x20c29b805b1bce) (w 0xb8c06b80db00f2 0x20a06bc88310fe 0x342091c0e3111a 0x35c09681230056)))))) (q (q (q (q (q (w 0x185430883090fd6 0x9ec01d83510e32 0x1dec43580710362 0x5240ad81510e72) (w 0x1ac0218ce31032 0x34607a8a3880e3 0x1dec0b380590e71 0x1c43cd814501a2)) (q (w 0x1ae021814900d6 0x5b43cd86eb0e71 0x10c035875902ae 0x1d409640438292) (w 0x1c630b885a80d7 0x135442640d78086 0x216c0b281678ef6 0x1ce406b88190086))) (q (q (w 0x53c0b3429b8f02 0x10c42d829b0f36 0x21fa0b3c0d71032 0x1764426429b8c26) (w 0xb0e24d84a310f6 0x59c0a483098a06 0x1146021885b10d6 0x176654f80f91005)) (q (w 0x143c29f81fd0a6d 0x38c00a80170bb2 0x176604d801f01d6 0x1f4419c805507ad) (w 0x7c446c88b3162a 0x2f341a98687061a 0x3ac17182b706be 0xcec11a806d00e6)))) (q (q (q (w 0x26c40c8127024a 0x8e411b812c87af 0xf5c2ec88b78b22 0x53c3bd887b0136) (w 0x103c62287810f36 0x20640a4845109fe 0x59c309860f01ae 0xf5e021885b10d6)) (q (w 0x26c45b85d910f5 0x1e043cd814f0ef6 0x52427f840f188a 0x35c40c86130c1e) (w 0x21ac0b3804310b6 0x21ac0b381490612 0x20a184c04310b6 0xf406cc12501b2))) (q (q (w 0x3072207c5030946 0x3ac15b8bcd00da 0x49409380730076 0x103c27f8c450136) (w 0x1a7c3cd814f0ef6 0x94c12f80570612 0x21ac309887f07ae 0x2064021885b0292)) (q (w 0x258a039c16701ae 0x5643cd81258292 0x35c40c80730e72 0x5943cd877b01a2) (w 0x2064039873902b2 0x1645a4407381ae 0x1ce40aa879b1006 0x1d640b0877b02d6))))) (q (q (q (q (w 0x216c06b881900e6 0x83c4e640438086 0x238206bc05700e7 0x100c1c8416798fa) (w 0xe461a18b8e8613 0x5021ebc4b50df5 0x2444687440f82fa 0x98444844518c96)) (q (w 0xd840f18a188bb3 0x5e45dc41e386ca 0x2a2415d8dc68d3f 0x10c619784309123) (w 0x226a45bc60d1035 0xb7a218c8d90862 0x23541f9489b83b2 0x1f1620287c4939f))) (q (q (w 0x4e251cc30305b9 0xfe41f84bb99632 0x308e6288468983b 0x51a628c24500ad) (w 0xc540de4c6f988e 0x5042d04c7d8636 0x1d1c05587d69927 0x344e4da8dda99c7)) (q (w 0x1ac26b5c15514b9 0x25843544c07980e 0x3b44ea4d8d87e6 0x2b4c1fb4db5877e) (w 0x1934493890b08d2 0x376e35080b30c96 0x37ee2bb83d9153d 0x2482707c4c509e9)))) (q (q (q (w 0xd7270ec0a702aa 0x97c56a435d82aa 0x388610784de95ab 0x23aa2b3c1f90acd) (w 0x55451548eb8416 0x348626e8d209c47 0x4d2028c0510159 0x104404140ad9146)) (q (w 0x1545be4411807a 0x1a1c3d489009147 0xa123d4c1370c8e 0x2d6a712c1b3036e) (w 0x88a713c20904d2 0x88e12f88e100aa 0x7e402486cf0a7d 0x1b3e0e88b5904a2))) (q (q (w 0x4d2714c40d09e9 0x2414714405180a2 0x7ae0f586529c57 0xcc22a6c28b0a99) (w 0x1a6433a46538426 0x14b4047828d0a12 0x19d60e282c9059a 0x1a7234cc1c71025)) (q (w 0x3632716c47908fa 0x27043f24d8d809a 0x10b414c49c18fda 0x38c61c984669c5f) (w 0x26925c3c05f170d 0x3340f482210552 0x21e0678365010e 0x21fa067c6110a21))))))) (q (q (q (q (q (q (w 0xd820f4c1d91412 0x3c0f44087810e 0xaa62108a268443 0xb5411088d910f1) (w 0x225c1b0422183d2 0x76411082da85ab 0x19420f4c1e91086 0x83c43c4221802a)) (q (w 0x37c440541e983d2 0x1ddc0a788148a23 0x201417787ee9087 0x206c0a7877c912f) (w 0x1e6c02186a0934b 0x359c4064df18fd6 0x38ce12f82409acf 0x119c23484390849))) (q (q (w 0x18ae3158a569c6b 0x1672246c48d06c5 0xf6457a49cf939e 0x2bd6307888294af) (w 0x39a315c62b171d 0x256427b4e37804e 0x296c5be86d292b3 0x2ef271cc05504be)) (q (w 0x287c4784bbd85da 0x241427a4a1f85de 0xbb40aa89fa9c77 0x38fe05586e29c7b) (w 0x33ac19880ed1be5 0xcec41a81349be7 0x97c6758df301da 0x33ae45f8132906b)))) (q (q (q (w 0x1aa6f9c5451405 0xe41e0406b80ee 0x342c1fe82230d4e 0x31c402b40779bd6) (w 0x12c48c89888447 0x15402b43fd84ba 0x255c03b8dc48d4f 0x1de12f83650d0e)) (q (w 0xb72720c20f00ad 0x1902721c303051e 0x20a320c25304be 0x2c643504e458326) (w 0x23342614e478166 0x9b40de48cd8982 0x21540ab87529c93 0x5546b34e4b8f2a))) (q (q (w 0x359e45c874f0f1e 0x21fc3ac84810ddd 0x18340d488b912da 0x2ec05082950c22) (w 0x22e65b080c1018e 0xa5445c843100ad 0x31c1698cc905ae 0xb4e3078295109a)) (q (w 0xb5e40b8b6706c5 0x10c663889611a15 0x216245cc0550f29 0x10624b0c899175a) (w 0x83c2bc4419876e 0x2d8620383f48af3 0xeae2cd83ab0aa9 0x6f2726c04d0e45))))) (q (q (q (q (w 0x119a727c1f11342 0x394e2408e518156 0x282272ac2d305bd 0x35ca72bc019002e) (w 0x329432e4d738022 0xa5450582291c9e 0xb8459982b703e2 0x38da32ec29505ba)) (q (w 0x2d6a727c3111612 0x24146dc4e59865a 0x11fc45e4db98d1e 0x397602a88349cb7) (w 0x13ca5cacb9511c1 0x395416d4e5f88fe 0x1c161c987049cab 0x13d26edc3931bb5))) (q (q (w 0xc3c72a4e6187f6 0x5545134e6383a6 0x6a46ca80c10f2e 0x14342108d97127a) (w 0x21f43aa8a531512 0xc1418182bb102a 0x194c0768cbf0602 0xc060db887b1666)) (q (w 0x21ec18082b700c5 0x20e46ca84648603 0x39961968706944f 0xb8c5b18d891029) (w 0x3ec3bb879700c6 0x3b402b833b01f2 0x212443d8e651416 0x3626031887a96c7)))) (q (q (q (w 0x3014124822f19d1 0xcb46c48d7303b2 0x9265b1830110f6 0x24b45448421144d) (w 0xd8448e86870b86 0x21f43aa81551b2a 0xc343cb8bb5102a 0x3041718307061e)) (q (w 0x284104822119d2 0x2d8c124865d1416 0x886180887b0676 0x35cc0aa82a91121) (w 0x30441c8d950f2e 0x28245da887d0eaa 0x734187830d102a 0x82465f8ce9060e))) (q (q (w 0x3b446f830110c6 0x92643d82211666 0x1a1c07c8a350eed 0x388c0aa86471092) (w 0x1d5417180ed102a 0x31c05d8839019e 0x21ec59980c10f2e 0x245c02a86308553)) (q (w 0x1ddc07c88488603 0x1541238631029e 0x80c59980cf102a 0xaa450481bf05c6) (w 0x884124805711be 0x3ec424424990f6 0x2ccc12487970553 0x21ec031887b0442)))))) (q (q (q (q (q (w 0x92628f85f28443 0xfda183c04d0e75 0x8843ff432d95a2 0x9fc18b83748443) (w 0x1e1c0a687268be7 0x33a2259c4b30ece 0x54442b489184de 0x3e448bc7970eee)) (q (w 0x21240a48333182a 0x1e5a5b1c6170ffe 0x58c0a887551356 0x32940a4877710ae) (w 0xd1c1a4836918ee 0x185c3088b63068a 0x29624d5c7ff10f6 0x9c44d346978d2e))) (q (q (w 0x183c63b87070a1a 0x1e5c67c81590e6a 0xd2c1a68ce90d2e 0x1ffc0a4887b01f2) (w 0x1a5e4d588151092 0x1e5c3aa87810e69 0x1ddc0a7816102ca 0x1a5e4d588150d2e)) (q (w 0x17ca5b1c20d177d 0xa040ea45f38326 0x2efe0c78d2083ab 0x2ef2602c3831c09) (w 0x5641fe4bbd82aa 0x165e0ad859687fb 0x7aa65fc1491c31 0xe1401641eb8a2a)))) (q (q (q (w 0x78e0d081e2805b 0x932690c15d1c71 0xe1c6024d89841e 0x4660ac8118870f) (w 0x393a016c4150059 0x1a5c1994c058176 0x3e44214d958ffe 0x212451b87971b2a)) (q (w 0x1a5e3ff89ab0d2e 0x1232421c49b15f1 0x1432246c04b04ba 0x10b45bc8475073a) (w 0x1af409981a90142 0x2be24d5c69710f6 0x269c39a4d958942 0x21e412f826700ae))) (q (q (w 0x331a702c2530c1a 0x143443885c10842 0x36540d480b31c0a 0xd8c1b082ef10fa) (w 0x192c32389270d0e 0xd0c1ae87551356 0x21ec40a87770fce 0x3e407686970442)) (q (w 0x1844702c8490ffe 0x38e630b88569c33 0xc4c0de4e4f88fe 0x393c43e4e65862e) (w 0x38e65dd8e389c9f 0x1b1c3bb8e191c9e 0x3b434b89ab0c8e 0x1ffc702884901f2))))) (q (q (q (q (w 0x1ffc4d387069c33 0x399e02a85a29c9f 0xd84177860d10f9 0x39ae1c98e469cd3) (w 0x3864736c7070ffd 0x39be11e82210fce 0x99c3438e6910f1 0x39a609b89010c8e)) (q (w 0x1a24738c6470d79 0xbbc51a89c90d0e 0x2d5c1a5887d0eee 0x209c059887b053a) (w 0x1347344e738676 0xccc19d80b30d2e 0x1ffc11087e71c32 0xbac0e44e69902a))) (q (q (w 0x188c4e482cf0cc2 0x1af401780ef0d12 0xd8c34386471236 0x1ddc72782531202) (w 0x2cc34b829d0696 0xccc19d88270f62 0x1ffc11087e71c32 0x39a439a88151cde)) (q (w 0x9c472741c98a46 0x8a443181c9037a 0x1f9c70c83390666 0x39bc02b87ff0442) (w 0x2eba0e4ce690e6a 0x317a14ec05b04e2 0x3c443e86bd05de 0xd2c7398b570eee)))) (q (q (q (w 0x724286829d19d2 0x21ec40a8e690e6a 0xce419982290d2e 0x1ffc11087e71c32) (w 0x30ea0e4ce6f00ae 0x134723429d9122 0xa7439a46618726 0x21c42e084210cc2)) (q (w 0x6f434b887b0a1a 0xccc114834510c6 0x8843f38e190672 0x72473780570ffe) (w 0x1ec6308887c853b 0x215c5dd8c5f88fe 0x4dc32386c70c2e 0xa740e8824f0092))) (q (q (w 0xd143bb81bd1122 0xce411481c90c8a 0x218c73780570666 0x1ffc34b8e190166) (w 0x93a0e4c2210fce 0x2fdc57c8acd14c2 0x10b430a861103ba 0x21ec4248b790a1a)) (q (w 0x1b1c71c429d9cda 0x2be44d584770c8e 0xa7407680f90eee 0x21243f387ff0d2e) (w 0x21ec11081c90352 0x26fc5f48856853b 0x22c456089f310fa 0x131422a8b8b08ee)))))))) (q (q (q (q (q (q (q (w 0xa7470289ef097e 0x14344a387e70d2e 0x10b42de85c316f2 0x8840e481a91092) (w 0x308438341c990f6 0x21240e4879701f6 0x2d4600429d8ffe 0x1ffc42480fb1357)) (q (w 0x1e5c07d8707159b 0x2e2e3ff88490392 0x7243cb80fb17f5 0x1f4a600c7ff1092) (w 0x32449089690a52 0x1d5440a873510e2 0x3241768a988fa7 0x215c3aa88150eee))) (q (q (w 0x184430781bd0696 0x5c114850d119e 0x1ffc07d805f028e 0x1f4a064c7971092) (w 0x94c13888791132 0x2843088c470c1a 0x1ffc07d805f028e 0x150442b87971092)) (q (w 0x17c0a38015002e 0x84c0648b57037a 0x1f9c14e81a91716 0x28dc11486970442) (w 0x7243cb80fb0672 0x21ec4a387ff1092 0x6145a487008fa7 0x50c0648b570fa6)))) (q (q (q (w 0x251c5c5821300be 0x28dc11487e710f6 0x7243cb80fb0672 0x88414e87ff1092) (w 0xd843278a268193 0x1d5440a887d0156 0x3ec383464f937e 0x1ffc42481c90f2e)) (q (w 0xd144488c6e8e0f 0x1c1c566864f00be 0x6a40648c010842 0xce419d8229053a) (w 0x7243cb80fb146e 0x8843ff88490fce 0x3dc4c740c98d2e 0x22434d82a28393))) (q (q (w 0xa7623f8be88453 0x4da151c10f013d 0x27143c1464f9bd2 0x1c1e4838e5e8d2f) (w 0x1a223e9c0b3198d 0x1af44ad833d005e 0x235c34183610d42 0x8fc68748918d22)) (q (w 0x241e2168a8c9133 0x2fa2087c10f01cd 0xefc60e498f85ea 0x88414a87fe937f) (w 0x1e545ee89748443 0x27163c5879d0f32 0x18a61c986291751 0x14aa218c3930861))))) (q (q (q (q (w 0x2992513c8931a96 0x27e43fb4a8d8902 0x35b46b0874e93f3 0x2d262c88a9e959b) (w 0x1f72126cccd0499 0x20125c5c74d014e 0x15a600c74505fe 0x82c5ad4c1d922a)) (q (w 0x2a960f78aa49843 0x2e9c02b820904a1 0x15460e4c6f8092 0x31be0248c6f183b) (w 0x206a663c29f0d11 0x1a5c3ce47bb8f76 0x225e44b87d49ac3 0x1fa440b82ef1101))) (q (q (w 0x1e54655879c9bd3 0x2e9c42888f89c0b 0xfcc5e18bac9c33 0x1a3c2ff8e2a975b) (w 0x38ae13383630e22 0x7346cd81f50ca1 0x366e05381008ca3 0x26c634389b10661)) (q (w 0x165271cc0550f31 0xd0c3b2459585ea 0x39a608181269c9f 0x118a724c2731c91) (w 0xbbc4e44e6d8726 0x13045d184c29393 0x15dc124857c9747 0xfd436089748493)))) (q (q (q (w 0x39ce23f88b69cdf 0x39d6167892308d1 0x1e5273bc6c709e9 0x1f5273cc7e50166) (w 0x352c3624e7b8fb6 0x2ac3a946c58ffa 0x39b423287e51cfb 0x20340b2872e9cff)) (q (w 0x16e269bcd370ede 0x3a464943d787ae 0x5d42d04c938142 0x46c27a80e712c2) (w 0x28416e8c930292 0x108425b85b708d2 0x61c31f411b898a 0x52427a84f312c2))) (q (q (w 0x28740b787d6896f 0x384c3a24c939ca6 0x12046b24c939926 0x12dc6498a5f0e8a) (w 0x1b1c54a811b0b7a 0x14142958a270dca 0x183c19084e707ae 0xe0c30684c50c22)) (q (w 0xeec1dc8543070a 0x6a43ff8d4b0ffa 0x157c3fa88030766 0xc864c584688237) (w 0x1ff208dc5e70235 0x1ffc282850b0a56 0x6a424e888487af 0x200c1c688af1a96)))))) (q (q (q (q (q (w 0x72225bc7ff0fea 0x5743c2898b816a 0x255c36384f513f2 0x20043f7840307ea) (w 0x1e12513c7f70fea 0x1fd40a4815d14b2 0xd8c300859c94bf 0x1bec2828531047e)) (q (w 0x224c4bf888b077e 0x1b1c366869112ae 0x100c52f8a5b0da6 0x1ffc26288010fde) (w 0x2bbc3fe4a5f8092 0x1fdc2738a2714be 0x131440186110c1e 0xe141c187ff0c1a))) (q (q (w 0x118a08dc11b096e 0x1f52513c4f11282 0x1e043a282ed15f6 0xe4471580570e4a) (w 0x297e40086110fde 0x160e2c182570b39 0x1a443b2840314bd 0x297e4008a5b0da6)) (q (w 0x28d4577c6110fdd 0x1a443b28a5f1927 0x297e4008a5b0da6 0x297e52f8e4f15dd) (w 0x3c607880ef0c45 0x187c07880511635 0x1f52028c2e5035e 0x98c02b805107de)))) (q (q (q (w 0x34841b0825304ca 0x18443f78e4f06c6 0x1a4446b8a5f0f0a 0x100c3fc8a5b0da6) (w 0x1fc43d187f71002 0x5a457740518eca 0x1fec368876500a2 0x1fd430684c50fee)) (q (w 0xc643a240518236 0x46e06981c881e3 0xe346a588850351 0x6a424e82638fea) (w 0x1b1c4ab8ba907ea 0x200c024840314b6 0x29621f7c5231002 0x1b4c34883651bbe))) (q (q (w 0x5de0bb87ef14b6 0x1b1c25b83bf0d75 0x1ff452d855f1586 0x1364368817707de) (w 0x1ffc3fa84c51006 0x1fdc3fd860d1002 0x324a0bbc05105c6 0x1d9452d86d30d22)) (q (w 0x2004262817707df 0x14417187f70c1a 0x3c607887ee82ef 0x38a35dc16902c6) (w 0x1c94015811b016a 0x1fbc4fc81710956 0x1aec3b286d10c22 0x1fec3fa81770292))))) (q (q (q (q (w 0x3c208dc0510fee 0x2872078c15d02ae 0x5de0d48cf31182 0x12744018af90fe9) (w 0x1e1407884c502ee 0x1b443fb80510236 0x5de3a287f50ff6 0x1b44401849d15f1)) (q (w 0x21a255c7f50ff6 0x235c31e8a2b005e 0x18fc50e86d30d22 0x5dc25581a919e6) (w 0x1fc43d187f90e8a 0x1fdc3c280f105c6 0x14408d86110fde 0x24c3104177898a))) (q (q (w 0xd94165833f04ca 0x4cc348868306c2 0x2cc52d86d311ae 0x1e8c3fc84ab0352) (w 0x1fdc3c280f105c6 0x200408d86110fde 0xc443ea84c50c1a 0xc5418d8bd1042e)) (q (w 0x3c41f7805102ee 0x144171811b0f0a 0x183440084c50fee 0x6e45e840518c1e) (w 0x2002049c1bb036a 0x46e20180f18c1a 0x1b142a384c70e41 0xde435186630a12)))) (q (q (q (w 0x100c3708a2715e6 0x1afc485860d1002 0x1fe43fe8d4b1cda 0xf0c25e84210796) (w 0x5de3fa80510ffe 0x1fdc0bb85ef164d 0x12840d488030952 0x1ffc0498b0908ee)) (q (w 0x1b845698e6c82ef 0xcfc59387fc867f 0x302c3638957125a 0x1ffc3fa80511006) (w 0x183440085ef08ee 0x183c30887f713f2 0x55c6bd417782ee 0x36a41e18ac08797))) (q (q (w 0x14440181770352 0x5de04987ff0fea 0x94416d8e7b00ad 0xfc435589e30bd6) (w 0x2be40d483bd07f2 0x98c2ba8505077e 0x2400b800f02ee 0x24c1e1838b002a)) (q (w 0x142c3fe85bd0b92 0x179c3fa87ff1006 0x3a21f7c8030b7a 0x38dc151c0270546) (w 0x1aac4938e530e8a 0xb743fb87d50dc2 0x2be40d4860f0bd6 0x1ff402884bf077e))))))) (q (q (w 0x172c0bb850b04c6 0x200c2de85c90716 0x24c3fa87ff0786 0x2a32078c0f107de) (w 0x100c1f7c74513f2 0x229440087f70622 0x17dc30686110c1e 0x200c0bb8af90352)) (q (w 0x1fda254c7f5077e 0x183430788011116 0x1b9448684ab877e 0x16cc254854307ae) (w 0x200c285826301e2 0x78c7ff02ee 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231652362),(22,72845750544066088493457553),(25,133605495619799),(33,1982497),(34,544755279439118145865691332752),(40,16711917754),(43,1425454),(49,133603213639863),(53,66498631664601462463430801),(56,16241926240),(57,1058448728514699406),(59,2292085616767813063742908835037215),(63,8855139796093801996316),(66,1121529911972421813),(67,239478555724302879372056982676053456799775627191435274),(69,12215115830),(72,6937411059528200792906619123417122),(73,1876154),(74,378348000310943754),(75,4464548965583463874585),(81,1072111387911702669827462397966),(86,19647110820264355939172366),(100,1917106),(103,1581239),(104,10671595675),(107,1058448728111824942),(108,36558171682005433899783182154179158156),(114,8855256894083166642233),(120,1121521115879530682),(121,188030850195478),(128,16926990828142991851642902),(133,212523165492200682788326650029407069528578917757329434),(134,819708462857895969),(135,534845713499545293796850974856),(140,4169256925422543880209),(141,136901680701521),(145,37887480728195765903539943364824760456),(146,10671570977),(158,720663361889706129),(165,864778000343957537),(179,34155733468816078933450784),(187,16711884986),(198,66498041368780108440174737),(200,68008940267284170283606047),(203,1058470170803519662),(204,120960977158219),(212,1753174),(213,1504313885569458273),(214,34155733468828173024485390),(215,14905419600110310195234),(227,13208413754460270772294),(228,986375740105891990),(229,1324114369164148775),(234,8892371075658583056529),(241,123624471422198707850108960),(244,1080966727188471920),(245,277330306866150144393750085666),(251,4868293345967603203088656224075916),(259,163830185680906),(266,1053944579131490446),(272,16309371063),(273,1288125153087315990),(275,1089972826730274987),(276,289708195437664667597495754773),(281,129206173704365),(284,16108069005),(287,3288653839),(292,1058470170803470504),(294,8855495625549576224910),(305,1094501167785263175),(326,168228769128466),(333,16242188400),(334,36574286124867380379582496),(337,4381525421720729460996559997157525),(339,1441218405574549536),(340,128655411110043),(342,1441187618107949085),(353,1089996469250498713),(361,1121499123834839191),(362,19647258430245742634549270),(363,96722920871102612439957536),(381,968389379344294041),(384,3793251322183958780422254418460703),(387,1116971880478400527),(388,4169401058205423108110),(389,15906078861),(400,103371238160766872184209430),(402,1116994424628682904),(406,12323415953557223071758),(415,6937411094894114180685871199223895),(429,106115422740637),(430,2398346975798534291481),(435,117269494144196338226946082),(447,1121523315976298665),(448,12618009843415447429145),(451,14430052505),(455,436896997509955606),(456,11806425149669288181789),(458,1085496717511073962),(466,100617126535310),(469,500915584819737903047902408737638804979746),(473,1094502817254269129),(480,181424519471114),(485,31133418919791600020480025),(490,129207784317098),(491,13208963256292542840902),(494,129207784546474),(499,72542633375177580191539238),(503,4543735176413718620165407859359814),(510,2398328957002448101393),(512,100617260548239),(519,869282149592932502),(520,72845344589573134576918664),(524,1080992018707652811),(526,131956429430928),(527,13577348635934797389872),(529,53199119357155448965939336),(530,185823102918674),(536,31133049921837739807072278),(537,2435163891207214686231),(543,1026944424931295389),(544,34156139337730741036646417),(545,1013428126947156118),(549,1094503917570736158),(552,10588822942266880737311),(553,74961665925842512922214550),(555,14832607381),(556,16442949781),(557,73752592536779443454320793),(566,1589827299216908370),(567,68916704763853643288092822),(580,123314123386405014953541657),(581,1657386792259166225),(582,19647258389713345988214801),(587,8412728729038447386839),(593,1026944424662892697),(596,75264635327065362850537542),(597,1504339178364026950),(598,9150634522432981614804),(599,1117015867454570648),(600,819754099772031030),(601,864778000343892001),(603,1121523864054480967),(623,11806704430571753766944),(624,73450656103665879947215002),(625,122105197422654854925770786),(626,8486322008206566809616),(629,1094498968896454834),(630,1292595221972615200),(643,9150666051479267631279),(644,2900067),(646,15705358563),(647,16242229475),(648,981890282487513121),(649,133053457621147),(652,526949196901974034),(658,792729753094307879),(659,15052993577442286829634),(667,1117024664621293736),(670,7121285486749087408273),(678,11437787561850562945079),(679,511804786775567017320404041085301027045410),(680,1585333595798052896),(681,1860004240370647057),(682,297137347494716231541116469282),(683,2434166482744992868098160277864488),(689,864776896872423488),(690,1117024664621465800),(691,1117024664621465777),(692,1080992019110232232),(693,1117020816129196200),(694,1117024664621220008),(700,1062978719843836079),(704,19647258394216945615585297),(705,1657386790648406061),(706,1445717609303212064),(710,8855504637145870639246),(711,100616052662417),(712,131957301805228),(714,36574175471427282517884953),(715,436899743470403601),(720,963870386419859479),(721,14508844018487257410486286),(722,1085492868750647441),(723,1040432681274704047),(738,74962256293718159898493070),(743,2398328957001978265617),(744,136355885498548),(745,136355885252788),(747,1117026313418793143),(748,11142342353119804121105),(758,103916131229862),(761,869298093518168209),(762,9150666051479267909830),(770,931042135182631542382517485616),(781,1751936541212688394),(782,4464580488031405129753),(783,14315123789751604543522),(784,30225064181457168097361938),(785,1823994135250616330),(786,1842008533760098314),(787,15089887040847405711394),(788,3837386685927330725902),(789,34156139337718097458356256),(790,3514655),(791,3547439),(792,750248187656341085507639566350),(793,11843318655411108053024),(794,3481873),(795,3514641),(796,986403780672577695),(797,3449113),(798,3547417),(800,747675611052908593),(801,3416349),(802,869297544366366874),(803,3383583),(807,34155733405747540530479118),(808,8966176068551893704873),(809,8633923006042299809964),(810,14647165183078376472610),(811,3187043),(812,963869287847886934),(813,3186983),(814,1094477526070411414),(815,3186987),(816,31133049957870934872547345),(820,3350827),(821,10551974489564368805902),(823,3481903),(825,34155991687194967395319822),(826,886458763716739079472035561519),(828,9150404801458388541468),(829,36574175471427285001371728),(830,2548015),(833,3547447),(834,436897544447148049),(836,297266166131548170),(840,3547457),(841,1020159310901253465836785958944),(842,36573843403009611417452576),(843,7084369466306188484638),(844,886434588447054839993682411584),(845,14942313105852063088706),(846,15052993570294320398402),(847,1013412731167154326),(848,10551929453568162258958),(850,2908499),(851,11677196303),(852,1288047087694594065),(854,1914154643182379078),(855,869297544366383261),(857,3187027),(858,120407261962397),(859,136905104130220),(862,10551929453568162258970),(864,2941263),(866,69520097285064840721391698),(868,1026942225639629000),(871,12323465468970580385872),(872,1026942225773822109),(874,122408203798455938494070850),(875,124523823951255790925840416),(876,3309667),(879,708159737625585710627062800398),(880,12322934004627232448586),(881,279794095952431733781381193750),(884,96718529974000387191210001),(885,87971601760401),(887,34155733468806181718056982),(888,990912328102273183),(889,1040451374918820039),(892,34155991619645371098333201),(893,1080993118353596618),(894,1008893187613794337),(896,7084391996402779259034),(898,1540347077950373975),(899,11843354684208932642848),(903,64987511112390551940628494),(904,34156139261156903793066016),(905,3416445),(906,14206428078128464511811598),(907,118761685827743),(908,869295894763380881),(912,826974172487537723501651214402),(917,26296202859679909463449626),(920,810742502202146832),(928,1121529913046376658),(933,1058458625931321514),(960,10671562897),(975,1117015867454570701),(980,549912921612689062071761653171611609776142),(981,4746653345616207920511946324377632),(982,8560262142083443261511),(984,15705055352),(989,9150593972440189042721),(990,4169450606599229603872),(992,1094501718279028764),(993,8264961087019841667105),(994,3579082722149448949774),(995,12987052816778589241376),(996,6774572423738139717027079979057218),(997,13577312604388730609711),(998,36574286156395326617550880),(999,34155991763780352531103776),(1001,12618036865013211652127),(1005,13208332681419566800943),(1017,1008923976758403161),(1048,8338820125312871612444),(1049,1058448728514674833),(1050,463043376060961994285355622414),(1057,1094498419207757977),(1064,1080969473349263407),(1072,1035926881885814886),(1090,1094495120471548102),(1091,1771099121151472033814),(1092,864786795631353905),(1093,1504264404458881094),(1094,125359158403281),(1095,106394622413788640529014816),(1096,8782498779897683302339773729071133),(1097,3383655),(1098,2629919),(1099,1116998273187889209),(1100,93694961005834405492809743),(1101,101167352111254),(1102,9150621011627119288416),(1103,9150593972441799458873),(1104,2941215),(1105,8782530966338704686193726175051807),(1106,102266998014131),(1107,3449209),(1108,113652604392411076950949936),(1109,1697919189174255696),(1110,9150593986187708997784),(1111,1094503917638443206),(1112,1026940026482163865),(1113,3383599),(1114,103915862737067),(1115,132504037032000),(1116,1035914782559297551),(1117,36574286124865180886564896),(1118,13872496542763753201752),(1119,2892063),(1121,123702105399360),(1122,2892087),(1123,36573843430029008950460454),(1124,3481959),(1125,1094502817254269082),(1126,8265127745504016564378),(1127,1121523314097250473),(1128,74962256293719262832951494),(1129,1026940026280878283),(1130,3023183),(1131,3547423),(1132,1058448728514674830),(1133,11142297321521979711530),(1134,71635164107590728847581198),(1135,1094478076094898346),(1136,11806425149669892284448),(1137,26296534923593984359268377),(1138,13208337187767973240879),(1139,1058439931279818782),(1140,127008090284185),(1141,1058442131310518414),(1142,127558852591791),(1143,1013397337400287374),(1144,11437526296992653131814),(1145,1855536378696826912),(1146,36574286196933771651383344),(1147,36574175493949131160223792),(1148,14508844018487257410519054),(1149,702645114417717281),(1150,1013416029701980302),(1151,1504313883556061254),(1152,19647258394216945615552526),(1153,968361891486441614),(1154,3514721),(1155,1094501717742641302),(1156,1445708812874547232),(1157,3481935),(1158,3514703),(1159,2951812344557387202574),(1160,3449143),(1161,1292586425543950368),(1162,842269349196734606),(1163,1053965468711485473),(1164,1445681871819423758),(1165,3383607),(1166,36574286084320138514333728),(1167,2629943),(1168,19647073926779507122053142),(1169,2810167),(1170,96768432914478),(1171,3449175),(1172,2810143),(1173,26599578080260235488083990),(1174,3383639),(1175,3088727),(1176,1292563883072307222),(1177,12282306713),(1178,8892389092256384262289),(1179,2810191),(1180,116560246309013),(1181,819741997224288271),(1182,1040432131183337622),(1183,9150593984536427307062),(1184,2892119),(1185,1026926829993599151),(1186,14315123807345938333762),(1187,16309330098),(1188,1589797059895279630),(1189,1589806406616612896),(1190,986391133402873998),(1191,1058448728581857446),(1192,1062978718233223343),(1193,1094504467595583658),(1194,19647258394225192422604814),(1195,3383631),(1196,1508759207389298720),(1197,11437373169657520209951),(1198,1094503917571162290),(1199,1085494517078286505),(1200,131956428898385),(1201,10738720922),(1202,133605831188693),(1203,26599578080260235488075790),(1204,29319661219450040407744537),(1205,1044962120432017583),(1206,100617327722526),(1207,133605831123122),(1208,1058452027854921882),(1209,128653329965117),(1210,13208413754460270542886),(1211,19647110820264355939139598),(1212,131953878376529),(1213,14508844000472858901004302),(1214,133057013882961),(1215,3481969),(1216,1914091971019407408),(1217,118211594469399),(1218,72846304000435343800713352),(1219,1040455771018895529),(1220,11806208971939372072977),(1221,120407194837145),(1222,120406858686539),(1223,299616551934913580619228512281),(1224,968376734893449369),(1225,8080646800016091431062),(1226,1116998273120780461),(1227,1035947773276839975),(1228,103366643761203),(1229,767579650770084912868771586086),(1230,65289669010057027776749704),(1231,1544801199621603384),(1232,102816753819802),(1233,16624574905800796888285198),(1234,9150449837458353037343),(1235,127005405601937),(1236,13872496542762679066649),(1237,96217939001497),(1238,1117021363333701687),(1239,19647258394225192691040270),(1240,124526259304324568889884704),(1241,1116976274834137143),(1242,1116992773347090489),(1243,990912328639144095),(1244,13208332681418425950255),(1245,1400676665629884454),(1246,8855301948225745174700),(1247,183632469254214),(1248,931005871429744064899861381174),(1249,1508768004556062768),(1250,886440030384621484789832400926),(1251,1116998273120706712),(1252,36572404390318332344270870),(1253,103915594293390),(1254,96218677321870),(1255,4169450593403546238990),(1256,62870599741574576577020040),(1257,8966176086146227331247),(1258,2951812335760220307470),(1259,8264825944947636494359),(1260,1693481561116835896),(1261,8486213926217247629345),(1262,54408192786748712834834463),(1263,91819892490382),(1264,1094495120404332698),(1265,3449191),(1266,1080992019110232231),(1267,968389380955103382),(1268,14430126247),(1269,8412710711340798935190),(1270,118211594494102),(1271,120410617782426),(1272,8855301946026721869968),(1273,1026944424662982860),(1274,1008911879848984609),(1275,1058448728716075162),(1277,16926990841650492131713038),(1278,1026944424931451080),(1279,1013431422864801942),(1280,7121285486748886106257),(1281,31435871654542306642878486),(1282,1693488158186733624),(1283,1042418959786412277015595376678),(1284,1094477526070509718),(1285,1094477526070542490),(1286,29319845722916825407553568),(1287,34156139337732941200875552),(1288,1094495120471548054),(1289,1026938926232289433),(1290,2730433392477196206094),(1291,1094498968963555482),(1292,15089887047995372142626),(1293,109412078534798),(1295,36572404367797585294180384),(1296,19647110851799450076315670),(1297,299615645461932312131952443417),(1298,202317723664461),(1300,824246703410585742),(1302,1094498968359362743),(1303,127007620407462),(1304,1053963273782313164),(1305,16926990841650492131688462),(1306,1441187618644819997),(1307,986391685037965471),(1308,824258249557745814),(1309,8633859946850014077069),(1310,1544788004408262688),(1311,29319698144468883111936022),(1312,1080963972637270070),(1313,1292586425275514912),(1314,29319698112917294823981070),(1315,1094498966815826037),(1316,299615645461932312132019552281),(1317,29319845722928921377816598),(1318,8412683687543608795336),(1319,936845490254913676),(1320,788217356233130129),(1321,1099011914909311159),(1322,1612483287136919622),(1323,7564079388915934544008),(1325,1585329197751697440),(1326,10551929449170115747865),(1328,1117024664621359281),(1329,194069171617862),(1330,3579064711052293357600),(1331,26599578134303431016497166),(1332,29319698112917294823981078),(1333,1657386792527921249),(1334,26599578080272879938953242),(1335,824254950418817166),(1336,14942313113000029519938),(1337,136355885252797),(1338,1044962120432091200),(1339,7674633752569162375308),(1340,299615645461891771489036132384),(1341,6789122479188201341073),(1342,118211593429015),(1343,4169297444625050714129),(1344,1117015867252736089),(1345,15571149026),(1346,129204025581643),(1347,299616854756740847033538379810),(1348,1099011913835569335),(1349,111611974123661),(1351,1058466873409683661),(1352,34156139369264188121284678),(1353,127008761258153),(1354,3514711),(1355,614091710584585833374241325254),(1356,436897546729095197),(1357,13356171447),(1358,14497276114),(1359,1062978719844090060),(1360,101167352135847),(1361,127005942538399),(1362,100617193595030),(1363,542278793642921171429886263318),(1364,1058469622188753101),(1365,87971601793039),(1366,1085492866602901649),(1367,1876178),(1368,869296444452053046),(1369,136901480038553),(1370,1117026313418997970),(1371,133050571022351),(1372,9150404794861318774800),(1373,3579082725450802528270),(1374,134704604553426),(1375,36573843362462369485094944),(1376,1121521666105204940),(1377,8966198612941531087050),(1378,118761685827607),(1379,118208171557006),(1380,963853886832238615),(1381,8670987640872774353070),(1382,8264852999535111446559),(1383,87971601793047),(1384,120960976511003),(1386,34155991687204313848209440),(1387,544757697290793403921059741836),(1388,118211594076303),(1389,30225064149931420949954570),(1390,931039717331005828323848421448),(1391,64987511270063823201181838),(1392,11806353092076122865689),(1393,74962366992199753001500882),(1394,1094504467595583690),(1395,972895730301067417),(1396,102816485294234),(1397,12619095211475735314502),(1398,127008090284182),(1400,1085496717980950733),(1402,16242188408),(1403,127008023134391),(1404,133605361385687),(1405,101167352111263),(1406,1094503917571096746),(1407,127008761258150),(1408,123707272855606),(1409,7084198277837396107289),(1410,986394433816969373),(1411,66498484158208914712928410),(1412,1121521666105114777),(1413,16242319480),(1414,183632065593358),(1415,133605831155925),(1416,127008761258167),(1417,3579060207452397232153),(1418,133053592027315),(1419,1089973926376063130),(1420,1292580927314640918),(1421,29319845686869884500394006),(1422,1950157048700657686),(1423,127008761233583),(1424,1008893188151312417),(1425,869290946491195534),(1426,75263602025646816876478609),(1427,133606435258599),(1428,1058449279075893421),(1429,10551785325185745502233),(1430,130306826453197),(1431,127005942538393),(1432,8412701700842472407194),(1433,1094478076094898330),(1434,1080969470195408960),(1435,864770297587687439),(1436,4169432588352093552672),(1437,1967611635298214628990811881299983),(1438,1085463728873414798),(1439,1058449279075868826),(1440,8966176092744169758924),(1441,119861331804371),(1442,1085463728604979342),(1443,12214255646),(1444,8855495625552462184620),(1445,1932165742687092768),(1446,1094478076094881962),(1447,1058470171877400746),(1448,1058470171877269679),(1449,4169401058205691543566),(1450,7121294492848293650486),(1451,1121529913046163637),(1452,1040428282691272873),(1453,11812593834),(1454,1008911880251637793),(1455,1616854395612930118),(1456,1504264402646474766),(1457,1085496717980688557),(1458,67707852753721205614714937),(1459,1080949679992610877),(1460,1008893188419747873),(1461,128457039213589584102948912),(1462,118761685827751),(1463,571996609764109550677930729494),(1464,1008921229120831632),(1465,864795044317855900),(1466,864795044317896860),(1467,1094498968359354550),(1468,1094498968963571890),(1469,1094498968963571893),(1470,71946493676246668789299004826024402958),(1471,8966135553749580988598),(1472,1040432681274695830),(1473,34155733486830477442932768),(1474,1288047087694561297),(1475,118209245347999),(1476,8929093429220057890970),(1477,981884784525697047),(1478,11031603344631304355874),(1479,11806425149670160719904),(1480,19647258394225192691089440),(1481,128107534688406),(1482,279794095989347741577211330592),(1483,8855495625552529277082),(1484,8855495625550381531290),(1485,15503999119),(1486,127008760971415),(1487,123314123386407213708361757),(1488,1099011915513651410),(1489,1089991520709853338),(1490,8486511180284925698087),(1491,86871082655759),(1492,1504258906229702670),(1493,1657386792259026961),(1494,12323433926726932578318),(1495,96768768680078),(1496,12617969311018801094687),(1497,62871706577752443885592712),(1498,118209782366383),(1499,1058469622188712090),(1500,26297162157915291007500302),(1501,1585320401054203933),(1502,2398324453952106733582),(1503,8301958157414907936913),(1504,26296202859679909463449614),(1505,1504264404458881038),(1506,12322888965331752198158),(1507,864777994169081871),(1508,2435168399755047034898),(1509,1089968428347293712),(1510,133052987965608),(1511,1089977224776786095),(1512,102266662387880),(1513,986391134678106271),(1514,96218006151318),(1515,96218006151321),(1516,102816149790893),(1517,56523923687580202316316702),(1518,1035914781552861214),(1519,810742502202261534),(1520,864790096045736000),(1521,1117026313418776754),(1522,103915594293407),(1523,132504036835392),(1524,36574286124867380446691360),(1525,1116998273120755879),(1526,1094503917571063974),(1527,1035945574924869696),(1528,1094503917638443174),(1529,102816753819818),(1530,10551749296938616569873),(1531,14430126223),(1532,121510666354899),(1533,128657559011482),(1534,7969898751338826875028),(1535,837765749569536142),(1536,1116994972370346041),(1537,842269349196808334),(1538,75264044905153114865344660),(1539,1508723469435715601),(1540,1013397337601654926),(1541,1585329197751664672),(1542,106115355123793),(1543,123159598211216),(1544,9150287705671201398812),(1545,1117012564556652633),(1546,120409073909919),(1547,9150634525731381903510),(1548,833266548525547670),(1549,133605361377423),(1550,6899861486027030126607),(1551,118209245339802),(1552,129204428857517),(1553,1364638521352568854),(1554,986391685037899935),(1555,71032804631087402815512730),(1556,119857237205085),(1557,31133418919791602235080726),(1558,1035927975692394550),(1559,53199082463666751791022216),(1560,91819959640206),(1561,1098993770685677632),(1562,127008761372847),(1563,123159933321309),(1564,127005405601934),(1565,96768768680081),(1566,56523923687580201645121566),(1567,792729753094504593),(1568,96218677321873),(1569,12323397936960361390094),(1570,1026944424327389329),(1571,11812593815),(1572,8265010643666361106462),(1573,111225640025577860217970735),(1574,8892141388778314014750),(1575,3247018815225808371782),(1576,1360182748199043086),(1577,31435871654537908059422734),(1578,990912328639144093),(1579,1094503917571219657),(1580,31133049948863736691679246),(1581,8523413676186255278230),(1582,810742502202245148),(1583,1053948422187065431),(1584,601709891897330404602477609114),(1585,129208119705630),(1586,128104850071694),(1587,1008921775722152029),(1588,1288055334031802390),(1589,7121262966551994310710),(1590,342314806319341578),(1591,6899861497572975960079),(1592,1288055334098952214),(1593,1288055334098952218),(1594,12322888965331752443921),(1595,1117026313418735794),(1596,120406858768467),(1597,702640713217220636),(1598,1121521663957368985),(1599,1058467422225785007),(1600,3800425643785635627082),(1601,7084252339176946802713),(1602,9150666051479267508390),(1603,106113476067358),(1604,1504313883556061198),(1605,824246153520562329),(1606,8707921672960638042284),(1607,1013406134097330321),(1608,1080993118353195178),(1610,1117021365884297321),(1611,1116991675178483832),(1612,1058442681200779430),(1613,133053457629343),(1614,968375087236792473),(1615,9150679559526753444023),(1616,8412701705241055862938),(1617,8412728729038313152669),(1618,124806650757288),(1619,8412557571359201657000),(1620,133050571563089),(1621,13872496542763753201720),(1622,129205167063215),(1623,106114617524385),(1624,1099011914909573335),(1625,15089733908563597959195),(1626,1932106369059225632),(1627,990912328102273181),(1628,26296534901072137126412313),(1629,68916852234211894783967389),(1630,13023865240132715405329),(1631,7932816109807967150113),(1632,8412557571909225906343),(1633,1657452763560673297),(1634,57128054056024804384047118),(1635,297268914910617610),(1636,12349530255),(1637,100616455241785),(1638,1080993118353236138),(1639,8782877617357913024862267493269518),(1640,1040432681274720431),(1641,15503999081),(1642,13208413754460270772262),(1643,1040437628540108969),(1644,1612345298024849446),(1645,8671010152272834715817),(1646,8375664084311025746090),(1647,11843201538727830872090),(1648,13577844094016550699056),(1649,7084369463005371957271),(1650,4464530948985931104288),(1651,128654740144299),(1652,128654941454504),(1653,1589788262728417302),(1654,96768768688297),(1655,66497856833787026402918545),(1656,702645114417979425),(1657,963872585443115031),(1658,963870386016215063),(1659,69518842685763405895426071),(1660,1053965470992179231),(1661,1008905284121591904),(1662,2744631),(1663,4665429632826924035383116312084502),(1664,9150620988537844391975),(1665,8966144560948835467414),(1666,1094495120404390089),(1667,945838393240854617),(1668,34155733486820580227538966),(1669,1504242962169978911),(1670,12322888959833321889823),(1671,11437373169657520111647),(1672,11806461196059701379097),(1673,1116998272919207993),(1674,96722920708922994317451296),(1675,102815075917981),(1676,133051376738397),(1677,1094498966815842487),(1678,8966176069101918019757),(1679,8707655931444491026493),(1680,2292159902540341457798651953037343),(1681,1008893184392421391),(1682,55617266144289887205113992),(1683,1288065229636452369),(1684,65288783476248604570755222),(1685,986394433817034909),(1686,7969822193993922060424),(1687,15436873824),(1688,66800826302568819349110920),(1689,64685353719232801715667103),(1690,11143175519600959127590),(1691,1008911880117420065),(1692,13208413754460270772311),(1693,93698687838172068329078806),(1694,1693419986586632248),(1695,113643491624268673533354039),(1696,1094478076094881946),(1697,107295856132375647535620130),(1698,6973711525362110013470),(1699,74960116241692341310070841),(1700,65289853400915678606860424),(1701,126456320155719),(1702,9187311809207024689182),(1703,1008911880251736097),(1704,1026919682966642856),(1705,1053948428361883676),(1706,113648177709826069249294392),(1707,102265184968719),(1708,7969745628951496261768),(1709,1080963428250927248),(1710,9150454359204419666040),(1711,1585329197751205917),(1712,9150449851754554531870),(1713,1089977225380847784),(1715,1008911880251703329),(1716,711652310518341665),(1717,10551929459066727030809),(1718,711654513232846881),(1719,12322934004626560786446),(1720,1080990361923018823),(1721,133603213631631),(1722,1116994972370608217),(1723,113647550457459571793002552),(1724,1094503917571096749),(1725,31133086873872682381991961),(1726,1080949679992873053),(1727,711652313672720417),(1728,119856431489039),(1729,11142914404287569584166),(1730,1080950778497736734),(1731,54408008319310178454085665),(1732,1058448728581857422),(1733,9150593986187239162008),(1734,2951812335760220307473),(1735,7121285486749087408281),(1736,73451099037210425460940954),(1737,133050571432017),(1738,1121529912576630937),(1739,1094501717473976503),(1740,1117026313419038930),(1741,16926990828142991851642905),(1742,74962256293718160435437736),(1743,12322934004627232448526),(1744,8486367051903113371681),(1745,12987597830949253644320),(1746,9150593952648576835612),(1747,8966176091094701007063),(1748,1094495670428688586),(1749,74961665921321318558793817),(1750,56221802931155386057760910),(1751,34155733468828174500757526),(1752,1117015867253014617),(1753,71633024244758429632692294),(1754,7490076195850933231630),(1755,133053457760431),(1756,11843899645602703310880),(1757,1089988765688799321),(1758,1085468127255675049),(1759,120410079993939),(1760,133051510546447),(1761,8523413694331284431046),(1762,1504246260704862239),(1763,68915671633582329186009230),(1764,8855473083357954695207),(1765,8670987648569557074094),(1766,13577348635934461534225),(1767,108505556931442743001415728),(1768,65289853522512868277403784),(1769,34154552733070276633559054),(1770,118208238706833),(1771,118208238706842),(1772,1094503367077224661),(1773,544759809774612344493396189198),(1774,62871669612204502599975048),(1776,123705729687694),(1777,73450877644759643230740680),(1778,65289816399338940839149704),(1779,14497276047),(1780,9150666030035837517881),(1781,1022662087549966119252370128927),(1782,1053965467771215905),(1783,1053965470993203233),(1784,10552627581337849225230),(1785,299615645461810701747874029590),(1786,1053965470993154081),(1787,571996609764109550677863374870),(1788,968376735967207581),(1789,1062978719844090065),(1790,1008926176184614945),(1791,34155733486824979280683033),(1792,65289927295978364233457804),(1793,131956025860177),(1794,931005871429635980159749652510),(1795,1892581),(1796,16926990787607296603275286),(1797,981863887966314525),(1798,11806425149670160793647),(1799,1585388571379499040),(1800,886434587192676242981432901662),(1802,96723215973969593341706272),(1803,7121285482350571135129),(1804,4868253721609369236536256702439450),(1805,16241926256),(1806,2398324453952576544793),(1807,34155733486830477375823897),(1808,96722736381154319414001696),(1809,10551929459065653248025),(1810,1080969475833340078),(1811,106115422871725),(1812,12987016787981905428497),(1813,34155733432787282182799377),(1814,123314123386405015691821122),(1815,8080642294215360282803),(1816,1540287703315832854),(1817,11142342363015744405542),(1818,12619095210924838141970),(1820,1080950779504091151),(1821,1932097572630560800),(1822,2398324455051618361358),(1823,279800745413397015364444094489),(1824,129205167022126),(1825,842273747780182166),(1826,62871263855890825760309384),(1827,26297162157928485549760526),(1828,1085492866602901679),(1829,8486511167094544711713),(1830,819734300642762767),(1831,102265050898493),(1832,12617969311017995788313),(1833,12618009843414642122777),(1834,1121499123901980838),(1835,133604018970807),(1836,851283145722814619),(1837,113643491678320666228826199),(1838,56523849616816649693036575),(1839,12987052816778924843040),(1840,1585320401323008032),(1841,136901748514985),(1842,1026926830329102489),(1843,1771099123350495289366),(1844,544759510679549847462653173908),(1845,31133049957870934872547342),(1846,1540287703315832914),(1847,36574175471417937675730958),(1848,15237402448290388369434),(1849,8892195387988746362944),(1850,26297162157928486757777430),(1851,1855536378965262368),(1852,8486322015906839584791),(1854,8486186877130685997079),(1855,103371643899063401802555474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbe3fb83bf07dd 0x301405d83110545 0x352c2af84b68547 0x1fd40bb8af90352) (w 0x100c1f744b79006 0xfbe30788010fee 0x33c15184b70c1a 0x16e45bb838b0b96)) (q (w 0x6a404980f10e82 0xf0c401817715f2 0x1fd402884bf0ffe 0x183430883ee81e3) (w 0x12dc0bb8af90352 0x200c078842b0716 0x1fd43ff80930786 0x4c66183bc8547))) (q (q (w 0x26ac20e87251112 0x9c4008781028e 0x14bc2a184a887df 0xb743fe81bf0b6a) (w 0x1f541888b2f05be 0x2841f787850166 0x249c4f186f508d2 0x183c25586ab12ae)) (q (w 0x2be40d4860d0c22 0x12dc25d842102ee 0x200c078842b0716 0x1fd43ff80930786) (w 0x33f468740f18546 0x118c0b18a3c8547 0x12f407b84210eca 0x1fd458987850982)))) (q (q (q (w 0x6a43fb811b0902 0x1443fa817715f2 0x183c3a280f11006 0x2b0c58f8aca8237) (w 0xfbe28588af0ab2 0xe34078826384c6 0x200c3ff81770236 0x5dc1c682628237)) (q (w 0x98e07888030ffe 0x2f442e582b30b75 0xdfc006801701ce 0x35e41f7819718fa) (w 0x24c3ff88030a16 0xfbe078811b02ee 0x15dc20ec22d0d6d 0x5dc57c839f0706))) (q (q (w 0x1fd440180f10ffe 0x2cc5dc44a987de 0x17da255c7851aae 0x200c5e885690b96) (w 0x17c00d44b782ee 0x274439244c7816a 0x3a22acc049009a 0x15645dc80a1021e)) (q (w 0x94263878501fa 0x2bc41f584b7039e 0x107463e838307c6 0x12a42bb8197045a) (w 0x5dc57c81a90126 0x98c08d88030ffe 0x12f421084c101da 0xfbc3fa805101e2))))) (q (q (q (q (w 0x12436083f4821f 0x150c632840307ae 0x200430785f70fee 0x6c4306831b0422) (w 0x98c08d81771006 0x1c841bc888a8423 0x1b945af8479121a 0x100c1eb86c50742)) (q (w 0x1fdc2a185691002 0x1fe430785f70c1a 0x98c0bb8af90352 0x16c428283ef0842) (w 0x1fd402880f1097a 0x5ec03c422d9006 0x1240278725003e 0x12ac373862f048e))) (q (q (w 0x8ac02b87db038a 0x31f46a887d50416 0x84411683150622 0x80c08785050b62) (w 0x5dc57c81a90126 0x98c08d88030ffe 0x12f421084c101da 0x1ff43fa805101e2)) (q (w 0x5ec071410f87de 0xde43904211803e 0x13d41d0c3f1079e 0x34dc23e8479080a) (w 0x844392860f0fee 0x2cc3c280f7013e 0x241423184690142 0x6a43fc890d152a)))) (q (q (q (w 0x1304131817715f2 0x3c425e842b0842 0xc543fa880300a2 0x46c18887d50632) (w 0x15c1198b5a8423 0x1f5410886e50fb6 0x8b418a831117a2 0x1ffc0bb8af90352)) (q (w 0x14141f787fd0236 0x84640187f501e2 0x150c2bd84031b65 0x200430785f70fee) (w 0x16c4108860d0636 0x5dc3ff88030a0a 0x3c425e82630236 0xfbc3fe87f500a2))) (q (q (w 0x3c43ff810f0afa 0x3c654a8e3080a3 0x39e2087cc5910e5 0x46e23284630726) (w 0x149a0bbc46d1815 0x84627984f707fe 0x8b61b18deb0d0d 0x98e39f82ff0f39)) (q (w 0xb8c16e8c9d018a 0x42e1d4810a87af 0x11dc23f8af90351 0x9ac1388bde87c7) (w 0x1e141ffcc3d07df 0x185c62485f2883b 0x359c1a48d6c88db 0xd2c1ff44a98f1e)))))) (q (q (q (q (q (w 0xffe25486170296 0x213220ec1b30839 0xfbc07c83310526 0x1e5c4738cad167e) (w 0xffe1ff84a9847a 0xffc0a58d6d190d 0xdd41898bda87ff 0xd141a38bde8957)) (q (w 0x11b613a846d0956 0x8f43cb88e716b5 0x12de30987988957 0x239c19882930f35) (w 0x131e1f7823d0f2e 0x29da2acc1dd04a1 0x10ac4a88c450472 0x1e6c2de878d0976))) (q (q (w 0xafc3cb89f70f26 0x9e41f784c70562 0xffc2368d4f0956 0x351425442b18292) (w 0x108a15fc2b1083a 0x2ea21f7c05b003e 0x280a1ffc5451386 0x316220ec3930166)) (q (w 0xfd2236c04f04c2 0x743d644a98d62 0x122c0348b610a86 0x101c4bf86351216) (w 0xae4071401d84ce 0x12460e406981d2 0x131e14580c88957 0x213a2afc4851af5)))) (q (q (q (w 0x1c8a2b4c8471a72 0x1cb22d8c7d702b2 0x2fba2d9c80b02b2 0x38422e5c38d152e) (w 0x17ae3cc879d17ba 0x18fe3cc814f0ef1 0x198e33c814f1ac1 0x1cfa35bc25f0b39)) (q (w 0x1d9a35dc79d090a 0xbd417f8763019e 0x8d411588de8d83 0x18ce3198364846b) (w 0x1cea390c9e10065 0x1cf23d6c85d02e2 0xa4c06446c18d82 0x79429647fb90f6))) (q (q (w 0x180c3d441e583da 0x41c03348c194e2 0x103431b89051c52 0x18de62d8c84820f) (w 0x270e214849508e1 0x142c1cb8c571b85 0x1d3c0b48746872f 0x5843b749d18e7a)) (q (w 0x2fbc2858b9a82c3 0x2b3c23449f99836 0x130c4f084211012 0x13d40a48d3701ee) (w 0x1aac4ab89270d8e 0x131402489f907ea 0x27e64068727080a 0x34dc3a3800f0391))))) (q (q (q (q (w 0x27e41df87c502da 0x203426280490e4e 0x27e60618d028f8b 0x27e23e2c0590f89) (w 0x3c4ff49f99022 0x197402847c58f8a 0x11b41ff87d71036 0x1c9c40b8851080e)) (q (w 0x184c739880c93ff 0xfdc35589271cda 0x15044098bef13fe 0x3c008801300b2) (w 0xefc210805f00ae 0x1243e284c1097e 0x31d45f347c59012 0x1f5c3ed86e5121a))) (q (q (w 0x204c4ff87271ae6 0x17c02b800f00b2 0x141428587ef0092 0x1f1660d88090f8a) (w 0x202c3e280fb0fdd 0x11dc44288088f8b 0x19344858a451752 0x397c45b49ff826a)) (q (w 0x14245bc4bd098a 0x11fc3eb881b1412 0x22dc2108e6d1c8e 0x16c02b8d0d077e) (w 0x27fc59a84050e4e 0x191c493890b0d8e 0x12409a864b0c9a 0x20243e28787001e)))) (q (q (q (w 0x202c60d8bef1026 0x22de008801317da 0x1f5c4ffca090fdd 0x13ca513ce47143b) (w 0x235c363813708be 0x13141fb86b112ae 0x108426184bf077e 0x25664ac8ba89457)) (q (w 0x22dc0768a2b144d 0x1f143c3800f0092 0x202c60d8bef1012 0x22de008801317da) (w 0x1fbc46b8d730dbd 0x130c1df83f70d62 0x1b7e60d88090092 0x12f450484d501f9))) (q (q (w 0x285453683bf0fae 0x289c21086df01da 0x1e1c008800f0092 0x28f64068c1b1012) (w 0x25142a1865714a9 0xf341d489fd077a 0xefc5d484bd07f2 0x193450a89e31216)) (q (w 0x1b7c09b80ed0c96 0x124210845f0872 0x1c403880f1022 0x203440988090f0e) (w 0x2fbc45b8a3d08ee 0x2fb43e2880b1836 0x2fbc51380110026 0x1f143c3800f0092))))))) (q (q (q (q (q (q (w 0x2fb44058c1b1012 0x37921d4c0110026 0x13544fe814b094e 0x10e60a4881109a2) (w 0x17e436d86d51179 0x14ac51285990a12 0x255c45389e30dea 0x206c40b8ba90d56)) (q (w 0x183c30988c307f2 0x117e403880f0a06 0x235c485832d0271 0xcb623386c30d7e) (w 0x11dc19680b31439 0x1e1c5f7843908be 0x5245f688131012 0x39d401b8cc6865b))) (q (q (w 0x71421081391a1e 0x3e43eb84c30166 0xfdc1df87ef1ae6 0x1afc46b86831216) (w 0x202440380490d86 0xb8c15144399836 0x11dc27780e91752 0x1f5c05981c508ce)) (q (w 0x2fbc02b843913fe 0x2d746a78d6700b6 0xea40a4832d101a 0x1e1c4058c1b1012) (w 0x4c5f688130f8a 0x1240078011000e 0x1f5c050865c8547 0x3502196c6a1026e)))) (q (q (q (w 0xd145a643a9868a 0x15dc46e857c8873 0x13be2d8878288bf 0x12fc07c89b71a9d) (w 0x2dc41f084bc8b33 0x106e682842d0836 0x1af402483a50fad 0x13dc36988d7148a)) (q (w 0x2e121d2c81b08fe 0x93c0ed87d70166 0x11fc27b86d311ae 0x1f5c009896a8b63) (w 0x235c2d880490d42 0xfe423f84f70da6 0x206c23f89588b63 0x16c402686579026))) (q (q (w 0x16b41fc878716ba 0x206c309880d0b52 0x1fba2d8c7270c1a 0xfc421083bf0c72) (w 0x11745f78e6d1016 0x1b1c49689571026 0x11fc1fc86df89ee 0x184c406860d1036)) (q (w 0x5b45eb87468f8b 0x22de393880d0292 0x1f163e2805f1871 0x184c2d685b1116e) (w 0x1f162d687c48b63 0x1f140a48c470289 0x1f162d885ad00ba 0x2fac15d84471865))))) (q (q (q (q (w 0x38400d80e3037a 0x311c02d83ef073e 0x20444d3801f1876 0x5246a78d670136) (w 0x184c306845d0b5a 0x20442d885a5082a 0x2cec32b43ef8f8a 0xfbc1d289a717de)) (q (w 0x11fc2d887c50f0e 0x20342d683f908ba 0xe96306881b0c26 0x93c405842713d1) (w 0xe9440485ad00b6 0x20621f7c8110b4a 0xfbc20ac80b0836 0xe961d288090c26))) (q (q (w 0x1fbc40c842b0b31 0x106e00f8d5887df 0x353c40584d707dd 0x258c07b880a87df) (w 0x58c3c087468b33 0x16941f785990ece 0x524309880d1022 0x72407a87f487df)) (q (w 0x5b43a380b512c6 0xfbc3938b5d1a6e 0x726309880d0292 0x1c5c1f7ca7517dd) (w 0x1b1c4ab83f5071a 0x1d1c456848f09ee 0x303c068896302e6 0x206c40683f9166e)))) (q (q (q (w 0x16a4306861300ae 0x20622ccc1c9074a 0x3b446b87ef065a 0x13dc342832d8da6) (w 0x105440445ad88fe 0x184c40683f90b5a 0x12c0e4860d1036 0x16b61d280570e4e)) (q (w 0xfd41c6841507dd 0x13d43638957166e 0x16b43c385990ac6 0x184c40685a907f2) (w 0xfbe0e483a500ae 0x1b7c40a8b271031 0x27e220ac80908fe 0x1fbc405881901f6))) (q (q (w 0x105640d84150b33 0x1d1c323848f11e5 0x1c3c05e80a118e2 0x16b640d880b084e) (w 0x11fc27b832d1489 0x1e1c5e385ad1012 0x7241f785a5082a 0x203440d83a500ae)) (q (w 0x2044309860d0b52 0x30ec0de41c987f2 0xcb66c489150ff6 0x2df21d2c2bd0251) (w 0x1e6c39c83ef8096 0x9741f744159056 0x16a622380e287df 0x39522d6c3430ee9)))))) (q (q (q (q (q (w 0x11fc23145b18be2 0x16ce2d9878c8be3 0x20dc43b87c710a9 0x886110884c8caf) (w 0x1b7e3ad81550f39 0x8e654582390aed 0x347a387c40d1c55 0x1c5e1b2836104a6)) (q (w 0x16a23e2c3031a49 0xa5427545a9889a 0x1e4c0a78772906f 0x151435648119022) (w 0xb8c03186628d5b 0x2f62331cd4f0c1e 0xd94727805704a6 0x1dea45bc3611a2a))) (q (q (w 0x1d9472a8aa1052a 0x97c2018632917b 0x2dcc59f48dd80ae 0x10b43bd48f393ee) (w 0x100c3bc49598eda 0x27fe623805693f3 0x28760ee8bed0ef5 0x180c513c601141d)) (q (w 0x1c3c3bb8a1d00ae 0x1de43b78d370e3a 0xe3c4604a3d8ece 0x1d7402a80b31a12) (w 0x18cc176873d0f02 0x1dbc3b4875f0ee2 0x97c45e87630c1e 0x18443b3860d0ef2)))) (q (q (q (w 0x5bc3c089d09183 0x28743bb4a559a9e 0x28f452a88c100ae 0x1834307876f13f2) (w 0x25643b586110ece 0xfc43e484f4943b 0x1afc496890b0d8e 0x11f423c80b308d2)) (q (w 0x29543c081770eba 0x1cf421087690ee2 0x1de4201839312d2 0x1d8c30887670c1a) (w 0x1dac307876f117a 0x16dc21a417792b2 0x83c07d83d50662 0x1d743bb8b3f195a))) (q (q (w 0x11b4330833b00ae 0x5dc69b871d0e1e 0x1d9c307876f0806 0x22f43b287630c22) (w 0x1de44ac876b0842 0x5de50e87750c1a 0x1de430784030edd 0x15c46083d58c1a)) (q (w 0x1dbc52a87771066 0x25643b587650c1e 0x18443b381770032 0x24e415e8d32886b) (w 0x39c0ce844d013e 0x1fc4b4873d01d2 0xe3400b800d086a 0x183c3b7860d02ee))))) (q (q (q (q (w 0x22f43b186110ece 0x1fe4ac876b0eca 0x6b20bbca551a6d 0x51c13380570092) (w 0x1e0407d871d1356 0x119439e875d0142 0x1b1c49683811762 0x11dc5a183d509ee)) (q (w 0x10844ac876b00fe 0x1d943b1860d0ef2 0x1dbc3b38177117a 0x1dd203fc60f0c22) (w 0x2fdc29f876b1752 0x19020cec0490022 0x2ac1b282cd037e 0x124c39e876b05da))) (q (q (w 0x1d8c3068779094a 0x1dbc3b38177117a 0x139a1eac60f0c22 0x1f6c19f805718fe) (w 0x1cf43718056867f 0x11d425089d30142 0xa2c3ba833f0352 0x16e42de8ba10a0a)) (q (w 0xf543b6877b0eee 0x255c4968893033a 0x1b4c36386910d06 0x11dc2f785e909ee) (w 0x1d943b1860d0ef2 0x1dbc3b38177117a 0x67603f860f0c22 0x139c63f86a70eb9)))) (q (q (q (w 0x1b841df84bd0c72 0x1de4307876f1752 0xcfe3bb876d0c1a 0x1dd445785e71741) (w 0xcfe3bd8777067e 0x3b41eac6bd0eb9 0x30a421acc67136e 0x17fc548444d898a)) (q (w 0x1dd432083931672 0x2e84282854313ca 0xe142e487410bee 0x18443b7876702ee) (w 0x1de43bb877b0c1e 0x1fc54e876b0c1a 0x13d426284348bcf 0x1ac44ab88d70d8e))) (q (q (w 0x1d8c3b685e7067e 0x1d9c0bb8765117a 0x1dac30786110ede 0xcfe03f819d153a) (w 0x235c363844d09e9 0x183c3b786b112ae 0x2e6c3e0877a886b 0xcfc0248ba90eea)) (q (w 0x67454e876b086a 0x5dc3b288bd0ec6 0x183c308876f0ece 0x2143bd419d80fe) (w 0x1fc07385e7013e 0xbb439e800d002e 0x4c00c86410c66 0x18343bc8177033a)))))))) (q (q (q (q (q (q (q (w 0x1d8c307876f0eca 0x1fe3088767117a 0x12841cf8bf10ef5 0x1cf403f85ef0762) (w 0x19043bb863305da 0x5dc0ce80130032 0x183c3b7860d0ef2 0x18443b388bd0ec6)) (q (w 0x1de4307876f0806 0x10b4633407f8c1a 0x97c49240859852 0x161445b419d84a6) (w 0x1de4307876f067f 0xb8c30887670c1a 0x17c48a439f80fe 0x1844307839f1a6e))) (q (q (w 0x7c402f8dc6873f 0xec603f877318ba 0x2fcc157820f0191 0x1fc1cf83b1086b) (w 0x10d621a807e873f 0x7d461d81190e39 0x1de43b1831d014e 0xb8c30887670c1a)) (q (w 0x317218ec73d00fe 0x1dbc187833f867e 0x1d9c30687790c1e 0x113603f82e30c22) (w 0x113418e831b067d 0x1d9c30687790ede 0x353c21a807f05c6 0xe7c3ae86110c1e)))) (q (q (q (w 0x1dbc0bb8b828637 0x1d9c03f82e30c1e 0x1de418d80570c22 0x1d9a18dc7650c1a) (w 0x183c3b7861102ee 0x30a43788764863b 0xc6c262860f0ede 0x191c2558134867f)) (q (w 0xc3c0de88b70d0e 0x1d9c3068773060a 0x3b403f82e30c22 0xcfc07e875d063a) (w 0x183c3b78c290982 0x1daa1cfc31b098a 0xd846d486871ce2 0xe7c3b186030ef6))) (q (q (w 0x18443b3833f0eba 0x1304076807f05c6 0x1314307876f1852 0x1d7219fc31d0636) (w 0x191c3b286f10d52 0x1c7413383650d0e 0x1304076831d067e 0x1dbc18d84c51852)) (q (w 0x1d9c30687790c1e 0xc6e03f82e30c22 0x24546e381f118b9 0x12402a8057086a) (w 0x1dcc53f89d50e3a 0xefc03f860d0ef2 0x1dbc201831b0eba 0xcfe30687790c1e))))) (q (q (q (q (w 0x28416982cb0ec5 0x1c0414581ab028e 0x246c4ab876d01f6 0x1de4307876f0d0e) (w 0x1fc17186110c1a 0xec402b41ab8636 0x18340d58d15116e 0x1fc17186110ece)) (q (w 0x3ec3b641ab867e 0x1fc19f81ab1342 0xb4e0bb876e8357 0x26841d8805f1805) (w 0x1fc18e81ab01da 0x1de4307876f11ba 0xb8c30887670c1a 0x2f0a19fc31d00fe))) (q (q (w 0x22dc343895718de 0x1dbc18782d118ba 0x1d9c30687790c1e 0x1c0418d83bf05c6) (w 0xc740d580ed1342 0xcfc3ae861100fe 0x27e404284f485a3 0x24144ad81a90532)) (q (w 0x1834343868f1236 0xa2c171860f0ede 0x6ac07689a10e02 0x1d74308807f063a) (w 0x2161688763067e 0x94c02b8cad0eed 0xc7404283651a2a 0xb8c30887670c1a)))) (q (q (q (w 0x27c203fc76500fe 0x2a740d440858366 0x93c2d5853a8357 0x353a168c1dd1736) (w 0x13a414e81490282 0xe8c0f185268637 0x1084145846311e2 0x1da43b88c670666)) (q (w 0x1fc3be876f08fe 0x3b407d83d483c7 0x235c341892d03c6 0x1c34381833b0d22) (w 0xa742f1891d1176 0x5dc2eb87630cf2 0x1dbc23f86150ece 0x1db403f877d0c26))) (q (q (w 0xe3441841e38eca 0x118c69f81bf0a52 0x246c49688a711e2 0x18543b386870d16) (w 0x1df4309876f08fe 0xe9c0f5431d80fe 0x23c42318d3f0a52 0x1b2c341892d114e)) (q (w 0x181c27986d30d8e 0xc741b083650682 0x1d942eb87630cf2 0x16ec2dc828b0842) (w 0x11fc0f185c30b8e 0x164c03f877d0ebe 0x18543b3876f02ee 0x366454e41e38c26)))))) (q (q (q (q (q (w 0xcfe216876c863b 0x6a403f839f863a 0x18c3b241e383c6 0xe8e03f82e30cf2) (w 0x27e42a18ad500ad 0x1fc0ef853b0a0e 0xd643b781770ef2 0x32ac52387648763)) (q (w 0x1fc3be83b10eea 0x1a2c45381e30ef2 0xd643b7817706c2 0x236442443b18746) (w 0x32c43b08de707ab 0x6fc0e284770352 0x281c2f28d3f0b86 0x1df42a28cab0eca))) (q (q (w 0x1a2c45381e30ef2 0xd643b7817706c2 0x1fc1d887630746 0x11fc47481a88763) (w 0x27e427b84771b4a 0x1a3c48283b10eea 0x1df43b7817706c2 0xe8c1ac81e300fe)) (q (w 0xe7400a85408763 0x545ce443595da 0x1784543859a889b 0x3214320854303c2) (w 0x1df43b4875f0a76 0x229c5cd877900fe 0x12ae346897f0d16 0x6fc0ef8d0f0ec5)))) (q (q (q (w 0x1cf4604875d0956 0x10d43b584850906 0x78c03f877d08ee 0x1a1c48d844d1736) (w 0x1df400c8d76886b 0x276429d448380fe 0x1a2c45384350906 0x1d8221ac07f0efa)) (q (w 0xd7c320825f03ba 0x78c3bc8b9b086a 0x30ba1d8c3b10746 0x67438e80790456) (w 0xd7c0a4825304ce 0x175c3b1419d86c2 0x6743458a070eca 0xe8c0df80110016))) (q (q (w 0x1dd40f187790a8a 0x120e03f877d0762 0x1d84255c253129d 0x17e43b18675083e) (w 0x32ac3bb85d70b8e 0x224c453897f0eca 0x1a1c345868d1236 0x1df40f187790a8a)) (q (w 0x16c3b0452780fe 0x1904133825f0e3a 0x1dd4241852706be 0xe8c0f187790762) (w 0x1fc2eb8e4e8747 0x7742e243b18746 0x23643bb44839736 0x107c1298cac8a4f))))) (q (q (q (q (w 0x1df437b86010eee 0x1d72294c77900fe 0x17c145876b12b6 0x11dc29385bb1bce) (w 0x32ac2f281bf0b86 0x14a44538911140e 0x393c24187750a8a 0x1df41d887630cf2)) (q (w 0xe8c0f1877900fe 0x1bdc300841e8763 0x175c3b181c5140e 0x15c12f83a31c9e) (w 0x78c3bc85450762 0x18da1d1c07f0efa 0x7f4642441f83be 0x2fac5f145278a76))) (q (q (w 0xb042dd45298a4e 0x1cf4073809f1272 0x2bb42a1876b0c3a 0x23442fa8539070a) (w 0x1dcc0df800b0032 0x107c29487630efa 0xd641d18775089a 0x1c7229cc07f03c6)) (q (w 0x23842458149185e 0x1c34384869112fe 0x3a40a488e08917 0x12143b7873d086a) (w 0x122c2f28d3f08ee 0x150c0d881f90ed6 0x14ec642800d073a 0x19e429485390a82)))) (q (q (q (w 0x2e6c226841f0ec6 0xec402b83a30eea 0x1de403f877d06b2 0x31846c843a383c6) (w 0x32443b68297065e 0x32140d981b118ee 0x33c3b980190736 0x78c03f83a30ece)) (q (w 0x52405986ee8763 0x1cf40a38de50eba 0x1dac30e84bb08fe 0x6fc5618ab5085e) (w 0x15041c183851726 0x1ddc1d888d10bea 0x1de43be87730a86 0x185c3b7844d1736))) (q (q (w 0x1fc0f184830ec2 0xe8c3b380cf0ec6 0x23643b043b19506 0x14bc3bb8765038a) (w 0x6a220fc6bf1192 0x35b4524439f873e 0x27e405e86c10e7a 0x10d63bc807f0efa)) (q (w 0x11fc1c9841f08cd 0x107e03f877d0a8a 0x107c0d480c30869 0x6e3bc801b0142) (w 0x17ec2ff88ab1cb5 0x1de43ba85450cf6 0x107e03f877d08fe 0x100c1cf86170ede))))))) (q (q (q (q (q (q (w 0x78c3bc807f0762 0xe8c3b386170ede 0x150420f839e8763 0xec4006800b0806) (w 0xe8c3b386170ede 0x78e03f81e30ef2 0xe7e004833f08e9 0x7fe1dd81ff0ad9)) (q (w 0x34e21cfc00d073d 0x1c33c86411b9e 0x1dd42a286170ece 0x3400581ff0a7e) (w 0x1fc3be86130ef2 0xec650487648747 0x1dac0f185050746 0xe8e004800b073e))) (q (q (w 0x100c0ff853f083d 0x1dac005800d0b26 0xb7c33c43bb80fe 0xec221ac07f05c6) (w 0x1d92245c00b0012 0x34f472f452991b2 0x1b9444989050e06 0x1d8c29487610fb6)) (q (w 0x1c291850d0916 0x1fc3be876b08fe 0x18543b3843502ee 0xe8c3b783bb0ef2) (w 0x240f18505073e 0x1f043ba439f8016 0x1a821cfc1e3073e 0x235c34183651132)))) (q (q (q (w 0x11dc33d43a38d22 0x36a42628af90777 0x10d63b6807f0efa 0x714360838d118d) (w 0x1d8423b88b10036 0x274c57c8c1b13d2 0x1d8c1cf877d0ee6 0x1fc2748619019e)) (q (w 0x10b40f1850b0eea 0x1d943b684350786 0x1fc3be87750a8a 0x78c285841f0352) (w 0x6e3bb85930806 0x10b44428aa913e5 0x1dcc1c683930352 0x107e0f1850b0eea))) (q (q (w 0x19e43b0825f1b9d 0x185c3b38d7300b6 0x141420f81c70a8a 0x1db43be850b0eea) (w 0x6c3b787650eee 0x67221ac07f03c6 0x1fc3be8cab0bfa 0xb8c0318678833b)) (q (w 0x99c21a871c8917 0x1c0c2458dcf033a 0x71c37388930d22 0x142c3ba8545083e) (w 0x1d9c3b287770eda 0x1df400d876f0c2e 0xe7c0f1850500fe 0x67614a87648037))))) (q (q (q (q (w 0x4d410186471361 0x3ec3ae80550602 0x1d9432e80ed0eda 0x1d840ce82dd05c6) (w 0x5dc1d881bf03b2 0x18543b386130ede 0x1d820cec01b0ef2 0x142c46c87750796)) (q (w 0x36943ae87650eee 0x2ec060876b0e7a 0x6740638015001e 0x184c3b781e300fe) (w 0xb4a0cec01b0ef2 0x1de430a87670c26 0x180c48e42d38036 0x184c3b7877d17d2))) (q (q (w 0x1d9c03f819d0cf2 0x170c00d87790c2a 0x11fc0d543018b7a 0x1df418081ab88ee) (w 0x1de403f86130ede 0x1b0c5d843b18036 0x1d743b583a3083f 0x1d8c3b680fb085a)) (q (w 0x1d9c03f819d0cf2 0x108400d87790c2a 0x11fc19f81a8886b 0xec43b28435067f) (w 0x1de4309876f0efa 0x122e169807f0036 0x184c3b7833f0ef9 0xcfe00d877900fe)))) (q (q (q (w 0x1a3c48285fb09e5 0xccc19d8361123a 0x19e4309876f0efa 0x18543b3807f033a) (w 0xcfc3b2801b0ef2 0xb4c1d8848b05a6 0x1a442fe8360867f 0xc6c27983b18da6)) (q (w 0x1d9c0ce867918ce 0x16dc68382d30c2a 0x184c3b781e3067e 0x1fc3be801b0ef2) (w 0x13cc1d88be88637 0x30dc07d87648917 0x3b4395875d0916 0x67433c87630636))) (q (q (w 0xa2c16986150ece 0x78c19f85b71a0e 0x6c3bc86130ede 0x20218dc07f0efa) (w 0xfe463d819b155a 0x2994458829301f6 0xe7428683c30eca 0x319c25e83bf17ee)) (q (w 0xe7c3b984c5186e 0x1dbc68382d30c2a 0x1df400d87790c26 0x11d41c6847100fe) (w 0xcfc2db831b0352 0x16dc683848b03c6 0x78c3be82d3067e 0x67433c86130ede)))))) (q (q (q (q (q (w 0x1de430a876700fe 0x1b5c24541e38036 0xa2c16581771236 0x1d8c309876f0efa) (w 0x1d9c03f819d0cf2 0x28400d87790c2a 0x1a44349417783c6 0xc0218dc6c3125a)) (q (w 0xcec7278333086a 0x6c3bc86150ece 0x11943b5430182ee 0x184c61b831b085a) (w 0x16f421081e30142 0x1df4180891d0b86 0x1d9c03f819d0cf2 0x5dc00d87790c2a))) (q (q (w 0xd84347890509e6 0x19e4309876f0602 0x18543b3807f033a 0x6a20bbc01b0ef2) (w 0x5dc23f8c11017a 0x184c3b781e305a6 0x1fc3be801b0ef2 0x2e4207401b8ef6)) (q (w 0x124c2148a9c80ff 0x676309880082ef 0x250c12684390a1d 0x78e1078d8904ee) (w 0x1ec2126c8d51755 0x187442e42d3891e 0x27ea180c7df0e9e 0x32b219fc2f50516)))) (q (q (q (w 0x1ce21cfc20f199a 0x20cc0a783430b02 0x3e43cd877b03ba 0x3b4287884d184a) (w 0x2daa21ac20f066a 0x1aa46c6864d077e 0x1e6c3bd814d1952 0x3b44268c2501f2)) (q (w 0x9d45e5820f066a 0x336c6b18cad04a6 0xe7c287887f06b2 0x124e0c28962829b) (w 0x124c2628e2910b5 0x19c41df89050982 0x2adc1308243121e 0x185443f87391952))) (q (q (w 0x213402180fb0fa2 0x124c1018b888927 0x604067884d01f6 0x6040a044939936) (w 0x220c24786ee8a53 0x1844021885b10fe 0x1fac05386170c2a 0x80c7334539819e)) (q (w 0x1f4229dc0cf162e 0x14e6249879b0a72 0x19c22a0c47f1775 0x9842ec88f9020e) (w 0x80c70d81078096 0x62439c877b162e 0x10c3cd80cf0326 0x14ec0508a7a8b03))))) (q (q (q (q (w 0xdd41298615050e 0x185c42d80430b02 0x1e6c3e885390eb2 0x6dc0d98b150926) (w 0x33c14c82b3055e 0x54530853e8a73 0x7c07080eb002e 0x2cac17a89308a77)) (q (w 0x14ec3ac8581814e 0xa1c66688830a1e 0x1fac30a861106e6 0x6cc249879b0516) (w 0xa6415982af036e 0x21ec19780ed019e 0x14e442680f90ef6 0x2fd445f8e2886e7))) (q (q (w 0x16043ac81930e72 0x216c43f8883099e 0xdd430b86150c22 0x3e43bd804306e6) (w 0xabc29c80ed109a 0x124c3cd8b150532 0x33c3f587d10516 0x216c6af887e8533)) (q (w 0x1b1c30b86150086 0x3e442643738c8e 0x124e14c83490666 0xdce24983730ef5) (w 0xdcc3e8804318e5 0x38424a809e86e7 0x20f4050849381d2 0x10c0978df1026e)))) (q (q (q (w 0xa4617804909da 0x80c26781070e72 0xd141b6836906d6 0x21fc3bd83471ac6) (w 0x1914199833910b6 0x3b430b86150086 0xa6406787d106e6 0x3ec05a840e820f)) (q (w 0x41e083879b109a 0xda613089491c51 0x111420584090451 0x26a427984f7019a) (w 0x27ec03882f5091e 0x1b1c308888305ea 0x192c32388a70c76 0x21a441580a7026e))) (q (q (w 0x1c63ac80cf0fd6 0xb2c12b80890a31 0x18f43418243019a 0x133c3698be90c5e) (w 0x358c10181e11776 0x3ec51b877b0672 0x216c247884d0d5e 0x1fac44182f50c2e)) (q (w 0x1e6c3ac8299019e 0x18443e8810700e2 0x144c0a0408990fe 0x11042fc88ba83c3) (w 0x60439c8261081a 0x220c17a848f03c2 0x28430b885b0c22 0x1fac038879b0112))))))))) (q (q (q (q (q (q (q (q (w 0x21fc0838759019e 0x2ada038c0430fa2 0x213407d81430302 0x370403887d10092) (w 0x200c30a87d100e2 0x2262fe809680e3 0x123c083cce517d2 0x20643ac816f05fe)) (q (w 0x29c63841e180e2 0x1f445138b8e8453 0xa66038881902de 0xa641b5c60d10fd) (w 0x71408042998d22 0x1b4c3068da286e7 0x20643ac816f0532 0xa660f0888300e2))) (q (q (w 0x180c204c5ff0c55 0x1f44038881902de 0x784441829906d6 0x87463641e18eb2) (w 0xfcc033803907a6 0x22cc4ab86350486 0x9744c486870d1a 0x19e3e880711032)) (q (w 0x2adc03382ff15e9 0x5ac3e881e110b6 0x1c440c87590e72 0x19c654829a80cf) (w 0x216a033c1e110b6 0xa660f0821d8c26 0xe340768c271589 0x31c403b8135107a)))) (q (q (q (w 0x20ac3da80551ad6 0x1a1c323884d10d6 0x1f4414c887f11c2 0x1d640f0885b0086) (w 0x200a03bc0711032 0x60c02c814301f6 0x213403380770f36 0x216a033c1e110b6)) (q (w 0xbfc44181e10c1e 0x1c440c875900ce 0x97c14d406790f6 0x1de03888190fa2) (w 0x12344d7808d1791 0x160c35b86011202 0x105437f8ca90096 0x21a441587b50e72))) (q (q (w 0x10c03888190fa2 0x4bc03b861310fe 0x1804116869c83c3 0x1adc2cf83a707a2) (w 0x1ac437f8dc507e6 0x311421b80551146 0x7840ca850307f2 0x1f44434882b0f6a)) (q (w 0xb0c02180711032 0x184c43f886b00ce 0x2d40a0407780ee 0x1e6c0bf80fb045b) (w 0x200c426806700ee 0x1ce455b801c80ef 0x13ec03382c30f02 0xe44346886b13fa))))) (q (q (q (q (w 0x1f4403b84d50ef6 0x1c440c861310fe 0x1e6a00ec84d0086 0x38a0f0c01d03c2) (w 0x397463889390142 0x743cd81e10056 0x1dec1c886870c8e 0x13f44fe84d109aa)) (q (w 0x184c401887f00ee 0x21ac42680430586 0x19c03888190fa2 0x1ed42678d20803b) (w 0x7442d88691056 0x1de3e880711032 0x1ac426281991785 0x3e402a88a31a42))) (q (q (w 0x213403b877b1006 0x216c434882b0f6a 0x206412f801d0086 0x3aa03bc7d100e2) (w 0x61c06c4199823e 0xec0168bcc81b3 0x204041838b0026 0x61c435801f0822)) (q (w 0x22c40748069044e 0x13045d18449030e 0x7443584c3119a 0x13ca016c067003e) (w 0x1b1c30583610bb6 0x133c1a187130d0e 0x4d43bd86490c8e 0x15fc01680ed01f2)))) (q (q (q (w 0x10c42d857d0aee 0x1540388819003a 0x21ec2878af10fa2 0x200c03b887f109a) (w 0xe4c237883c805b 0x3b425d8a15071a 0x154033804310d6 0x143c57888750fa2)) (q (w 0x1dc43f884d10f6 0x21ac5094187877e 0x293454e41e180ce 0x21ac45881e10732) (w 0x24dc73641e180ce 0xe4c23f8a2b1a1a 0x78441e422780aa 0xb41df8187044e))) (q (q (w 0x1f4400e804310b6 0x21ec2878af110ea 0xb603b887f109a 0x61e1c9847f08cd) (w 0x249c0c380bd1079 0xb40508c710c96 0x10c42d806710ea 0x1782016c7d1003a)) (q (w 0x17f4150825503d6 0xbbc519836106ca 0x148c02a80770f6a 0x1a1c32588a7005a) (w 0x31c432386c70aa2 0x74021885b0fa2 0x1faa0f0c0711032 0x19c05081e10176)))))) (q (q (q (q (q (w 0x14d46658a34844f 0x24d45b185af0ef6 0x390c5e6858904fa 0x1fac34381d51006) (w 0x1f4463881e10c8e 0x19c03888190086 0xb403b887f10f6 0x284c6dd41e1844e)) (q (w 0x14cc16f82e31532 0x16bc3bd8535072a 0x9f449a8b63041a 0x200c7218bcd0b12) (w 0x1c440c886b03aa 0x2134033801d10b6 0x339424541d590f6 0x11dc576429985de))) (q (q (w 0x74021885b0532 0x2cc41e80711032 0x21fc11381d50fd6 0xb601681e100ee) (w 0x3b44ab8b0d1745 0x11fc27b8a450d8e 0x10c42d8427107a 0x16941fc884d003a)) (q (w 0x21fc016805510d6 0x2aea0eac7d100ee 0x130c25f83bf098a 0x191c2678e7683c3) (w 0x3b407c81350ef6 0x15440181d503c2 0x216c3e8802d07f2 0xb6426801d0086)))) (q (q (q (w 0xefc3638e0f0979 0x3b409a89d50c8e 0xb458541d583c2 0x26ba016c07710fe) (w 0x180c480848d0866 0xfbc36984f5099e 0x1ce43da804b04ba 0x7442d8043005a)) (q (w 0x21a43e880711032 0x7442d8d931056 0x1e04033402d805a 0x345a025c02d0f36) (w 0xd0c401877b02e6 0x1e6c03380711032 0x262c4264077805a 0xb6016879b00ce))) (q (q (w 0x1ce412e8db906c5 0x206402187d10096 0x1dec267807700e2 0x7600e885b005a) (w 0x7b41d685dd0aad 0x1bd4304859c805b 0x19e1b188188097 0x1c600a800f11b1)) (q (w 0xb3203bc01d10f6 0x133c27a41ed85ea 0x94c13b8066844f 0xa662428e5080cf) (w 0xb72033c0670039 0x11841fa429b8622 0xd8c02584f48543 0x25f2025c6870d8e))))) (q (q (q (q (w 0x9c45e642c384f2 0x24f2188c01d04d6 0x32b4401436b855e 0x721d3c01d10f6) (w 0xb0c6c943ad9b6e 0x17fc71d42c3803a 0x21fc1b187110d1e 0x7403082791796)) (q (w 0xcec1d382530086 0x6cc1a2828887a3 0x32244a843d3845e 0x1c44025857f12ae) (w 0x9bc03988190092 0x742c983d3179a 0xcec129887b0086 0xe9c16183d1045e))) (q (q (w 0xd2c68c84f487a3 0x9cc3478bcd120a 0xb0c1e8887f00ce 0x8bc19d8043003a) (w 0x154c0254067874e 0x1ce443f8819080a 0x21ac1888e49179e 0x3b41d382530086)) (q (w 0x19c612879b167e 0x213400e887b041e 0xb0e26785968097 0xb3c0df88330e72) (w 0x2cc35e864b1222 0x10c025828f0fd6 0x1e6c198828b01da 0x3e43bd820f184a)))) (q (q (q (w 0x7443d8067167e 0x3b4161404b909a 0x1dec1078c250f36 0x21ec0338b3f01f2) (w 0x39a161c84d003a 0x287c3ac88830942 0x20cc0df800b1c3a 0x10c00e87391796)) (q (w 0x1fac03b825310f6 0xc441478bf30566 0x12c41e82c30e72 0xcc4612828b0f36) (w 0x21ec00e820f00ce 0x12e40183a7109a 0x7bc29f4067843a 0x53443d407783f2))) (q (q (w 0x774419414d803a 0x1b3c144421d803a 0x1a1c4ab821d1952 0x10d419d822f06c6) (w 0x7443d839f041e 0x206443f82530086 0xeb40338803029a 0x184c1cf40439006)) (q (w 0x216c00e887b1006 0x76021850f0096 0x3922021c24d16c1 0x12e66885a70522) (w 0x1d443ac8da70e99 0x11242de40678eaa 0x60c6ea414d88aa 0x9365f6801c843b))))))) (q (q (q (q (q (q (w 0x3752147ca6309e1 0x1ad43a642b38292 0x35a41ac89d10292 0x2de400e42c38e9e) (w 0xe9e5a08af88623 0x5244ee832306e9 0x34ac3a24323819e 0x10b455e42b5856a)) (q (w 0x184415a85d10ba6 0x1d1215ac2c30e8e 0x1d6421685bd0526 0x315445243ad856a) (w 0x223460d808087a3 0x10b42de8a9d07a2 0xdd40fd87590ea2 0xeb4308832304fe))) (q (q (w 0x5246ea873f019e 0xad43a782c30e8e 0xad41a48744856b 0x2c8215ac2c30e8e) (w 0xad60a482b50d6a 0x35b4191cdd519e1 0xad63a78149056a 0x1e7439d815b10b9)) (q (w 0x21544b0846c875b 0xf463ef872f10b2 0x192c10189111a75 0xf4e0e281370e2a) (w 0x215442c85450601 0x35c2180c85d174a 0x2ac3f443ef8dde 0x275c3ef43f58eae)))) (q (q (q (w 0x3c607886808817 0x70468781e70489 0x1934337864b1222 0x1cdc027810e83cf) (w 0x29c033410f8fd2 0x342a208c5a1081f 0x1056485837706f2 0x2f02213cad9028d)) (q (w 0x170400e443380aa 0x11062108c22886b 0x10d621085050869 0xece01983b313f9) (w 0x35ba207c40f1591 0x101c2364445809a 0x250c6768d5c8893 0x446c4887c88ab))) (q (q (w 0x340c42744618496 0x4dc35080a1107e 0x1a1c6208647060e 0x94c1178363192e) (w 0x1e7419d886f08c2 0x282c57483350fda 0x1cec6208c9688c3 0x11844d28159069a)) (q (w 0x1e7419a8ae91036 0xcd4574886f08aa 0x2f944e68c9688ab 0x2ba419a845500be) (w 0x118610784559106 0x172c4ae85050d31 0x104c6f1842b12de 0x11b640d8817188a))))) (q (q (q (q (w 0x3aa237c60f1a9d 0x122e0ff856d03fa 0x28450481df17dd 0x2ec423184650fae) (w 0x31140d4850308ee 0x524210842b085a 0xfc42e58dd8891b 0x13b61fc8c450826)) (q (w 0x8fc2ed854f0b39 0x119c16782e905e6 0x1f5c059895b0272 0x1bd4236828b052a) (w 0x1a0c453892713c6 0x1ac4355895711ae 0x12fc1df80ed09da 0x10dc21585cb097a))) (q (q (w 0x140c1fc8c450826 0xba640b88070f4a 0x134c4fe802b1bb9 0x1ab440942f389f6) (w 0x123457285770d7e 0x1ec55483c30616 0x129c27f84a30b96 0x7c42181a905d2)) (q (w 0x205428882a305e6 0x26940a788170fde 0x52c25988110292 0xba62378d4f0036) (w 0x25fc70285f91895 0xd7c345868d114e 0xac4331805704be 0x1e5c22587950f0a)))) (q (q (q (w 0x11bc3ce87990966 0x6c17487870686 0x21c2158cd4f0c26 0xb0c3a342e98726) (w 0x1ccc0ac881285e7 0x8c41178ad68617 0x1c7c0aa871a8463 0x5ac0ac873e8827)) (q (w 0x6844d1416b8826 0x21e20d2c1a3034a 0x15a44174413992a 0x112e34c8816886f) (w 0x11b640081c70ff9 0x11be57185cd1741 0x2e12246c26d1931 0x72269c4051226))) (q (q (w 0x10b400e44ed92a6 0xa46148801c885b 0x72149c2930039 0x16ec00e44fd8b9a) (w 0x14462dc801c8a1f 0x72289c5bd0039 0x142c00e45198b7e 0x14ce2db801c8a17)) (q (w 0x72214c4290039 0x16d400e442b8856 0xa5614a801c8a6b 0x7229cc5c90039) (w 0x28b400e453b93c2 0x154e50b801c8a9f 0x722abcab50039 0x2b8c00e45699412)))))) (q (q (q (q (q (w 0x1606457801c8afb 0x722c1c9650039 0x221400e458595ca 0x18e031801c8b6b) (w 0x722dbca970039 0x2dfc00e45b9961e 0x16f65bd801c8b77 0x722dfcac30039)) (q (w 0x2d0400e45c196ae 0x17265f1801c8b8b 0x722e6cc9f0039 0x2c9c00e45d198ee) (w 0x176e57c801c8bb3 0x722eeccb10039 0x237c00e45e794a6 0x17d6544801c8bd3))) (q (q (w 0x722ffcb770039 0x347400e460793a6 0x182e508801c8c13 0x72315c8cb0039) (w 0x340c00e46339a0a 0x18de68d801c8c6b 0x72275c4eb0039 0x2e8400e463995fa)) (q (w 0x198e6d3801c8c8b 0x7233acd910039 0xcc00e45d78bae 0x19e66cb801c8067) (w 0x72349cda90039 0x281c00e44e189c2 0x1a9e505801c8d33 0x72356cbf10039)))) (q (q (q (w 0x197400e46af9666 0x1ade6ca801c8cbb 0x72360cd730039 0x395c00e46cf928e) (w 0x1b86390801c8daf 0x721f1c3e30039 0x172c00e4235846a 0x1946328801c8b97)) (q (w 0x721cbc3970039 0x10e400e43a98752 0x1c06483801c8873 0x72151c2a30039) (w 0x270c00e47099086 0xc7618e801c8e27 0x720bbc1770039 0x306c00e4721906e))) (q (q (w 0x12e025801c8e73 0x720a6c14d0039 0xecc00e43a7874e 0xac6158801c8767) (w 0x314200ec46f0039 0x2ae4393446f9112 0x1d4629983308e83 0x83c506833b16a2)) (q (w 0x21246c482531016 0x11dc0ee81491a5e 0x17c06181450a02 0x2db460f80fb13d2) (w 0x2db42808c370032 0x307c07d8df90032 0x1d6602f80c3028a 0xf523afc5ab14c1))))) (q (q (q (q (w 0x17c60f80fb0eb2 0x1d661548c1e87ab 0xf543ac820f195d 0xf5602f80c3028a) (w 0x16723acc42d17f5 0x100c53243ab8756 0x1ddc0a887968ec3 0x1dce30b87d68ed7)) (q (w 0x344a3bdc3831b15 0x2d1a0c2c18502fe 0x1204521477d82ae 0x56c5a3479b94ba) (w 0x2d409f47b18fbe 0x1f7c0a88782827f 0x1ed63b186170116 0x1ed43eb814f168d))) (q (q (w 0x66428147b58ec6 0x24ec0d641998946 0xa0c13a87e90f72 0x2d40d487c30fae) (w 0x3ac07084771162 0x1f7c12981490fc6 0x4fc3e187d68507 0xa0c04c811318d6)) (q (w 0x1ec040803d0332 0x4fe3da81490fc6 0xdd43eb813d0f85 0x1ed40a4811d0226) (w 0xdd408b8ca08507 0x1f0c22387d70fba 0x3841da80b50716 0x5243f1828301d6)))) (q (q (q (w 0xed603a87b507ca 0xed42518d491889 0x1ed40a487e307ca 0x311427f8d48876b) (w 0x1f261a78c6a8f83 0x1f5c3e8c0b50f85 0x384446806b0f92 0x1ed40a487e301d6)) (q (w 0x1f5c3c087c28f93 0x1f043e4809918d6 0x1f8c09f83b500f2 0x1f7209fc7b50292) (w 0x3a420c84ad0d26 0x2d54008800f0402 0x1f0c3eb83750f6a 0xdd430881210292))) (q (q (w 0x169402c87c30fae 0x1f0409f806f0136 0x1be3f181490f6a 0x1bc1dac00f01c1) (w 0xed2037c13f0292 0x4fa1dac13f0292 0x2edc3f34419801e 0x1f5c3e184a30fba)) (q (w 0xa0a256c7e318d6 0x1f8c041803d0332 0xed403787b50292 0x1f7407c87d480df) (w 0x1bc3da8099095a 0xed402c841901d2 0x4b2037c149027e 0xc5c6358b550246)))))))) (q (q (q (q (q (w 0x1ed40a487e30626 0x26f2091c0db01aa 0x4fe03c807b0b4a 0x4b40fa82b70961) (w 0x311426e89950106 0x1ed40a487e30c1e 0x8bc03541998712 0x1e403d813f111a)) (q (w 0x6643e18a5100b2 0x1ed40a487e30712 0x1f5c03780db01aa 0x128c37587c2827f) (w 0x3540a487e3027e 0x1f7a06ac7d700de 0x35401e84a3021a 0x3563da87e30fae))) (q (q (w 0x354558803b0245 0x4f206ac06f0f6a 0x52405a80e30226 0x140a086c7b501aa) (w 0x44e04d811f188a 0x140c091c4d50fb9 0x5243f187b5188a 0x1f9449d83fe827f)) (q (w 0x190429f81a90f72 0x5c00a80bd188e 0x140c1fc806d00ea 0x4fc1c284db0916) (w 0x1fb43f4811301c6 0x4343e1860f0c26 0x1f8c01d8ab10fae 0x35403787b50292)))) (q (q (q (w 0x1d6007807880db 0x4b415b84b103ea 0x52430784db132a 0x1b41ac87d10f6a) (w 0x1d2069c06f01a6 0x1d60a4831318d6 0x3c03d8c450fa1 0x1f8c03a87d701a6)) (q (w 0x1d6036806f0292 0x1ec62281450f85 0x38c04d806d0fc6 0x1ed406a814900ea) (w 0xc7c0fa808281a7 0x1643e1860f188a 0x1bc3f1835901a6 0x38c04d806900da))) (q (q (w 0x1ed406a814900ea 0x3e44b887e680db 0x1bc55887dd0faa 0x7c3da806d0fae) (w 0x1be15b831e80db 0x1b439186170f61 0x1d404584ee80eb 0x5543b9406d80da)) (q (w 0x1b43a1808b0f06 0x1d43be87de80eb 0x21a036c06d0e86 0x1a4a03ac7d71a26) (w 0x2b441f940d38786 0x1b43918e4d0d52 0x18b426a808b0f06 0x18041b140d5921a))))) (q (q (w 0x3541df868f139e 0x1f5403687dd196e 0x101c3c1804d00c2 0x22c30b87d704ce) (w 0x32da030c6130fd2 0x48c03040d58786 0x436285839e80c3 0x344c73f892f1381)) (q (w 0x140c23b84a70b8a 0x10ac0d48c450716 0x31541e18421085a 0x48c3f387dd196e) (w 0x1fa40308723031e 0x1f5430b86130c1e 0x70c33940618fc6 0x89c25b0a92))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1787965338231652362),(13,1277980),(14,9150643533481265217717),(22,277330306792439746886575341625),(25,14832845015),(33,4169432573505733533710),(34,544755279439118145865691332752),(37,8892371100398601560239),(40,2039994),(43,1425454),(48,123707273224246),(49,12550865079),(51,123709487775768),(52,7969808679346279465096),(53,66498631664601462463430801),(54,12214255649),(55,9150449855604658192552),(56,129205167054999),(57,1058448728514699406),(58,131654728311047647039731663673276369076508685232656145234966790154),(59,127006882013353),(63,968380033428308121),(66,1080969475833340048),(67,239478555724302879372056982676053456799775627191435274),(68,4464639040326602334233),(69,12215115830),(72,6937411059528200792906619123417122),(73,1876154),(74,378348000310943754),(75,4464548965583463874585),(81,1072111387911702669827462397966),(86,19647110820264355939172366),(100,1917106),(103,1581239),(104,10671595675),(105,1058466873409724621),(106,8670960626971792859293),(107,1058448728111824942),(108,4462667441651053929332178511077516),(114,8855256894083166642233),(120,1400676114867347478),(121,188030850195478),(128,16926990828142991851642902),(131,36573585108045337282740249),(133,25942769225122153660669548427196984680334556897306),(134,1080993118688862383),(135,4868347812305910135883642096189487),(137,4169428075403597389838),(140,4169256925422543880209),(141,103371643899066700337438802),(146,10671570977),(158,720663361889706129),(165,864778000343957537),(166,14832804018),(176,8264843959344669401113),(179,34155733468816078933450784),(181,711652313672458273),(187,16711868629),(194,9150598470542459920441),(195,12618117938603604238358),(198,66498041368780108440174737),(200,68008940267284170283606047),(203,1058470170803519662),(206,15101018224),(210,247723820377620494),(212,1753174),(213,115456841883737),(214,34155733468828173024485390),(215,14905419600110310195234),(227,13208413754460270772294),(228,132505178472512),(229,1324114369164148775),(234,66196436693305051794628622),(240,66196436950019579624816654),(241,71032878431560200871075982),(242,1612345298024603689),(243,86743637538542289527496718),(244,1080966727188471920),(245,277330306866150144393750085666),(246,11437526291493953937430),(251,4868293345967603203088656224075916),(255,136355549880457),(259,163830185680906),(264,123323420558933362301485088),(266,1053944579131490446),(270,123709487833233),(272,15705260215),(273,1288125153087315990),(275,1585320400517333021),(276,10551785333982039891993),(278,87971601793177),(280,544757696995631995089851752600),(281,129206173704365),(282,102816619536525),(284,8855495625549374685325),(287,3288653839),(292,1058470170803470504),(294,129208120033446),(305,9150296712868308394014),(326,168228769128466),(327,3579082729849252036678),(328,12282405043),(329,12550840499),(330,12550856883),(332,12618117929805699014681),(333,1121496924475826326),(334,36574286124867380379582496),(336,12322825909438941159438),(337,129205502337088),(339,1441218405574549536),(340,128655411110043),(342,1441187618107949085),(344,105563720744993),(345,118208171483169),(346,8265127751547974066200),(351,6899870500373311791134),(353,1008889883777048600),(360,132506655146159),(361,1053948422187065369),(362,19647258430245742634549270),(363,96722920871102612439957536),(372,128658296201287),(377,1008911879848075288),(381,968389379344294041),(384,5030631862445970836595770831593519),(387,1116971880478400527),(388,4169401058205423108110),(389,8486367044206531452959),(392,124259512541362),(397,103669853562903437662158880),(398,136354610208978),(400,103371238160766872184209430),(401,64985666478548018057191457),(402,1116994424628682904),(406,8412557567510642303118),(415,54103894787536067051593742),(429,106115422740637),(430,2398346975798534291481),(435,117269494144196338226946082),(436,279803768724034196522601160718),(437,8523229028602338467990),(441,31131906138136776894832662),(447,1121523315976298665),(448,12618009843415447429145),(451,14430052505),(455,436896997509955606),(456,11806425149669288181789),(458,1085496717511073962),(459,129208120172745),(463,1080993118353318063),(464,100948995705517228201410630),(465,130869429999517199419834399),(466,66497598520821549844570252),(467,8671010171516436013260),(468,106115422920858),(469,61146921975065661993044060364001869858),(470,9150593953747551846433),(472,1589834994254544928),(473,1049464072604197079),(477,65588690335122859691311184),(480,181424519471114),(485,31133418919791600020480025),(488,594280740356571452454466150447),(489,3813556026193075980536481566605326),(490,118210050777247),(491,74961333740315296645193758),(494,129207784546474),(497,120404644208729),(499,72542633375177580191539238),(503,39881505067943283270760265088156033046),(506,8855256894083166822423),(510,2398328957002448101393),(511,36574175471421786637598734),(512,100617260548239),(516,34155733491334077338738720),(517,8264961083723387428887),(519,1013393482733314071),(520,68008792679818029053501463),(521,1117024664688574569),(522,233650717581343),(525,7969745628951496261777),(526,31435871731103500308176927),(527,15938383244286520385567),(529,53199119357155448965939336),(530,185823102918674),(531,968389379277144214),(532,14430150867),(533,14698586323),(534,14698602707),(536,31133049921837739807072278),(537,26296202859679910470090783),(538,11946188883),(539,108208011476517646498668642),(540,106115422920874),(543,1026944424931295389),(544,1364706691409035286),(545,1013428126947156118),(546,12322934004626560901137),(548,4169428079252425007121),(549,886437612163876186140134916160),(550,15503999127),(552,10588822942266880737311),(553,74961665925842512922214550),(554,9150427329908933083256),(555,14832607381),(556,16442949781),(557,73752592536779443454320793),(559,581900130225930512271197724686),(560,9150643509288452178040),(566,108207716328594868718551110),(567,91280983714334314741415950),(577,1117024664487215279),(580,123314123386405014953541657),(582,1085496714558021798),(585,532369834121964319396653613192),(587,8412728729038447386839),(593,1026944424662892697),(596,237499880882190),(597,1058448728514674737),(599,1117015867454570648),(601,864778000343892001),(603,123705662242846),(611,1916979),(617,3579082699059637698577),(623,11806704430571753766944),(624,8412562077157583814810),(625,122105197422654854925770786),(626,8486322008206566809616),(629,124259445424306),(630,129758144553130),(638,16443416757),(643,9150666051479267631279),(644,2900067),(645,15772475619),(646,15705358563),(647,16376414386),(648,16376414418),(649,16376283314),(652,134155586912434),(658,792729753094307879),(659,9150666051479267647654),(660,869282149592907921),(665,15235440819),(666,16443400371),(667,1117024664621293736),(668,16712114389),(669,120410953302170),(670,7121285486749087408273),(672,12987052816778588848157),(678,11437787561850562945079),(679,124258908332215),(680,1585333595798052896),(681,124259512524954),(682,297137347494716231541116469282),(683,136354610184402),(684,127005338452110),(687,36573806464460724954718233),(689,864776896872423488),(690,1117024664621465800),(691,1117024664621465777),(692,102816619479190),(693,1117020816129196200),(694,1117024664621220008),(700,1062978719843836079),(702,9150643533481265234130),(704,129208187412678),(705,15168413909),(706,129758144553162),(710,8855504637145870639246),(711,100616052662417),(712,131957301805228),(714,36574175471427282517884953),(715,436899743470403601),(716,118210386190400),(720,963870386419859479),(721,14508844018487257410486286),(722,1085492868750647441),(723,1040432681274704047),(724,7859263322892843270280),(726,1035913683047817277),(728,1121524412870746278),(729,981890282487414817),(730,120411020517574),(731,74962256311735310744092870),(732,15168381141),(733,1017933926738903222),(734,124259512541365),(735,1080993118689001674),(736,136904365793461),(738,1058472921327673548),(740,136354609963186),(741,5030631863957275829208229773631552),(742,1117016964952694967),(743,2398328957001978265617),(744,136354609922226),(745,136355885252788),(747,136354609979575),(748,15772483815),(749,14698610903),(750,134155586986199),(755,134155586724023),(756,103366643867818),(757,886440030384621453999480692766),(758,103916131229862),(760,12618117935304398225478),(761,869298093518168209),(762,134154512982199),(767,124258908324022),(770,931042135182631542382517485616),(771,1058466323385245871),(772,1058449279075934381),(773,120411020517526),(781,1751936541212688394),(782,4464580488031405129753),(783,14315123789751604543522),(784,30225064181457168097361938),(785,1823994135250616330),(786,1842008533760098314),(787,15089887040847405711394),(788,3837386685927330725902),(789,128107803238554),(790,3514655),(791,3547439),(792,750248187656341085507639566350),(793,120410953359561),(794,1026941125993382038),(795,124257364811959),(796,129208120066218),(797,3449113),(798,3547417),(799,8855148809891133005857),(801,3416349),(802,134156191064274),(803,3383583),(807,34155733405747540530479118),(808,1058448729051619497),(809,8633923006042299809964),(810,14647165183078376472610),(811,871584749544235018415329902624),(812,963869287847886934),(813,3186983),(814,102816619380886),(815,3186987),(816,31133049957870934872547345),(817,1058471271858921687),(820,3350827),(821,10551974489564368805902),(823,3481903),(825,34155991687194967395319822),(826,8855495621703097540762),(828,127008022945975),(829,36574175471427285001371728),(830,2548015),(833,3547447),(834,436897544447148049),(836,297266166131548170),(840,3547457),(841,120960977658058),(842,36573843403009611417452576),(843,7084369466306188484638),(844,127243907094936548807204902),(845,14942313105852063088706),(846,15052993570294320398402),(847,1013412731167154326),(848,10551929453568162258958),(850,2908499),(851,102816619511962),(852,1288047087694594065),(854,129208187412646),(855,103366643867802),(857,3187027),(858,120407261962397),(859,136903896260761),(861,9150296712869919252510),(862,10551929453568162258970),(864,12550856847),(866,69520097285064840721391698),(868,1026942225639629000),(871,1876146),(872,1026942225773822109),(874,122408203798455938494070850),(875,13356196023),(876,3309667),(879,9150296712871999447073),(880,121510464929946),(881,279794095952431733781381193750),(884,96718529974000387191210001),(887,34155733468806181718056982),(888,990912328102273183),(889,1040451374918820039),(892,34155991619645371098333201),(893,1080993118353596618),(894,1008893187613794337),(896,127008291610774),(898,1540347077950373975),(899,11843354684208932642848),(900,123709756727449),(903,4169401045560368300049),(904,34156139261156903793066016),(905,118211795427478),(906,14206428078128464511811598),(907,792352958149339777467081490464),(908,869295894763380881),(912,1017933376915988663),(917,26296202859679909463449626),(920,810742502202146832),(924,14698602639),(928,9150449851753615007760),(933,1058458625931321514),(936,1022433126507831466),(940,128657559052442),(943,136355079987377),(944,4169401058205691854880),(949,1053929184693067809),(957,1117015867454496920),(960,10671562897),(973,29319661219437393809235993),(975,1117015867454570701),(980,549912921612689062071761653171611609776142),(981,4746653345616207920511946324377632),(982,9150593946049359388705),(989,9150593972440189042721),(990,4169450606599229603872),(994,55315034689386229911437448),(995,12987052816778589241376),(997,13577312604388730609711),(998,36574286156395326617550880),(999,34155991763780352531103776),(1001,12618036865013211652127),(1005,13208332681419566800943),(1017,1008923976758403161),(1021,15705006261),(1049,1058448728514674833),(1050,463043376060961994285355622414),(1064,1080969473349263407),(1072,1035926881885814886),(1091,1771099121151472033814),(1092,864786795631353905),(1093,1504264404458881094),(1094,125359158403281),(1095,106394622413788640529014816),(1096,8782498779897683302339773729071133),(1097,3383655),(1098,2629919),(1099,1116998273187889209),(1101,101167352111254),(1102,9150621011627119288416),(1103,9150593972441799458873),(1104,2941215),(1105,8782530966338704686193726175051807),(1106,102266998014131),(1107,3449209),(1108,113652604392411076950949936),(1110,9150593986187708997784),(1112,1026940026482163865),(1113,3383599),(1114,103915862737067),(1116,1035914782559297551),(1121,123702105399360),(1122,2892087),(1124,3481959),(1127,1121523314097250473),(1129,1026940026280878283),(1131,3547423),(1132,1058448728514674830),(1133,11142297321521979711530),(1136,11806425149669892284448),(1137,26296534923593984359268377),(1138,13208337187767973240879),(1139,1058439931279818782),(1141,1058442131310518414),(1142,127558852591791),(1143,1013397337400287374),(1144,11437526296992653131814),(1145,71031476294353117611524250),(1146,36574286196933771651383344),(1147,36574175493949131160223792),(1148,14508844018487257410519054),(1149,702645114417717281),(1150,1013416029701980302),(1151,1504313883556061254),(1152,19647258394216945615552526),(1153,968361891486441614),(1154,3514721),(1156,1445708812874547232),(1157,3481935),(1158,3514703),(1159,2951812344557387202574),(1160,3449143),(1163,1053965468711485473),(1164,1445681871819423758),(1165,3383607),(1166,36574286084320138514333728),(1167,2629943),(1168,19647073926779507122053142),(1169,2810167),(1170,96768432914478),(1171,3449175),(1172,2810143),(1173,26599578080260235488083990),(1174,3383639),(1177,12282306713),(1180,116560246309013),(1181,819741997224288271),(1183,9150593984536427307062),(1184,2892119),(1185,1026926829993599151),(1186,14315123807345938333762),(1189,1589806406616612896),(1190,986391133402873998),(1192,1062978718233223343),(1194,19647258394225192422604814),(1195,3383631),(1199,1085494517078286505),(1200,131956428898385),(1201,10738720922),(1203,26599578080260235488075790),(1205,1044962120432017583),(1206,100617327722526),(1208,1058452027854921882),(1209,128653329965117),(1210,13208413754460270542886),(1211,19647110820264355939139598),(1212,131953878376529),(1213,14508844000472858901004302),(1215,3481969),(1216,1914091971019407408),(1217,118211594469399),(1218,72846304000435343800713352),(1219,1040455771018895529),(1222,120406858686539),(1223,299616551934913580619228512281),(1224,968376734893449369),(1225,8080646800016091431062),(1226,1116998273120780461),(1227,1035947773276839975),(1228,103366643761203),(1229,767579650770084912868771586086),(1230,65289669010057027776749704),(1231,1544801199621603384),(1235,127005405601937),(1236,13872496542762679066649),(1237,96217939001497),(1238,1117021363333701687),(1239,19647258394225192691040270),(1241,1116976274834137143),(1242,1116992773347090489),(1243,990912328639144095),(1244,13208332681418425950255),(1245,1400676665629884454),(1246,8855301948225745174700),(1247,183632469254214),(1250,886440030384621484789832400926),(1251,1116998273120706712),(1252,36572404390318332344270870),(1253,103915594293390),(1261,8486213926217247629345),(1263,91819892490382),(1265,3449191),(1267,968389380955103382),(1268,14430126247),(1269,8412710711340798935190),(1270,118211594494102),(1271,120410617782426),(1273,1026944424662982860),(1274,1008911879848984609),(1275,1058448728716075162),(1278,1026944424931451080),(1279,11812397102),(1280,7121285486748886106257),(1281,31435871654542306642878486),(1282,1693488158186733624),(1287,34156139337732941200875552),(1289,1026938926232289433),(1290,2730433392477196206094),(1292,15089887047995372142626),(1293,109412078534798),(1295,36572404367797585294180384),(1296,19647110851799450076315670),(1297,299615645461932312131952443417),(1298,202317723664461),(1300,824246703410585742),(1303,127007620407462),(1304,1053963273782313164),(1305,16926990841650492131688462),(1306,1441187618644819997),(1307,986391685037965471),(1308,824258249557745814),(1309,8633859946850014077069),(1311,29319698144468883111936022),(1312,1080963972637270070),(1314,29319698112917294823981070),(1317,29319845722928921377816598),(1319,936845490254913676),(1323,7564079388915934544008),(1325,1585329197751697440),(1326,10551929449170115747865),(1328,1117024664621359281),(1330,3579064711052293357600),(1331,26599578134303431016497166),(1332,29319698112917294823981078),(1333,1657386792527921249),(1334,26599578080272879938953242),(1335,824254950418817166),(1336,14942313113000029519938),(1337,136355885252797),(1340,299615645461891771489036132384),(1341,6789122479188201341073),(1342,118211593429015),(1343,4169297444625050714129),(1344,1117015867252736089),(1345,15571149026),(1346,129204025581643),(1349,111611974123661),(1351,1058466873409683661),(1353,127008761258153),(1354,3514711),(1356,436897546729095197),(1357,13356171447),(1358,14497276114),(1359,1062978719844090060),(1361,127005942538399),(1362,100617193595030),(1363,542278793642921171429886263318),(1364,1058469622188753101),(1365,87971601793039),(1366,1085492866602901649),(1367,1876178),(1369,136901480038553),(1375,36573843362462369485094944),(1376,1121521666105204940),(1379,118208171557006),(1381,8670987640872774353070),(1382,8264852999535111446559),(1387,544757697290793403921059741836),(1388,118211594076303),(1389,30225064149931420949954570),(1390,931039717331005828323848421448),(1391,64987511270063823201181838),(1392,11806353092076122865689),(1395,972895730301067417),(1396,102816485294234),(1397,12619095211475735314502),(1398,127008090284182),(1400,1085496717980950733),(1403,127008023134391),(1405,101167352111263),(1407,127008761258150),(1408,123707272855606),(1409,7084198277837396107289),(1410,986394433816969373),(1411,66498484158208914712928410),(1412,1121521666105114777),(1416,127008761258167),(1417,3579060207452397232153),(1420,1292580927314640918),(1421,29319845686869884500394006),(1422,1950157048700657686),(1424,1008893188151312417),(1425,869290946491195534),(1426,75263602025646816876478609),(1428,1058449279075893421),(1429,10551785325185745502233),(1430,130306826453197),(1432,8412701700842472407194),(1434,1080969470195408960),(1436,4169432588352093552672),(1437,1967611635298214628990811881299983),(1438,1085463728873414798),(1439,1058449279075868826),(1442,1085463728604979342),(1444,8855495625552462184620),(1445,1932165742687092768),(1447,1058470171877400746),(1448,1058470171877269679),(1449,4169401058205691543566),(1452,1040428282691272873),(1453,11812593834),(1454,1008911880251637793),(1457,1085496717980688557),(1458,67707852753721205614714937),(1459,1080949679992610877),(1460,1008893188419747873),(1462,118761685827751),(1463,571996609764109550677930729494),(1466,864795044317896860),(1470,71946493676246668789299004826024402958),(1472,1040432681274695830),(1475,118209245347999),(1477,981884784525697047),(1478,11031603344631304355874),(1479,11806425149670160719904),(1480,19647258394225192691089440),(1482,279794095989347741577211330592),(1483,8855495625552529277082),(1484,8855495625550381531290),(1485,15503999119),(1487,123314123386407213708361757),(1490,8486511180284925698087),(1491,86871082655759),(1492,1504258906229702670),(1493,1657386792259026961),(1494,12323433926726932578318),(1495,96768768680078),(1496,12617969311018801094687),(1497,62871706577752443885592712),(1498,118209782366383),(1499,1058469622188712090),(1501,1585320401054203933),(1502,2398324453952106733582),(1503,8301958157414907936913),(1504,26296202859679909463449614),(1505,1504264404458881038),(1506,12322888965331752198158),(1507,864777994169081871),(1512,102266662387880),(1513,986391134678106271),(1514,96218006151318),(1515,96218006151321),(1516,102816149790893),(1517,56523923687580202316316702),(1518,1035914781552861214),(1519,810742502202261534),(1520,864790096045736000),(1524,36574286124867380446691360),(1527,1035945574924869696),(1529,102816753819818),(1531,14430126223),(1532,121510666354899),(1533,128657559011482),(1534,7969898751338826875028),(1535,837765749569536142),(1536,1116994972370346041),(1537,842269349196808334),(1539,1508723469435715601),(1540,1013397337601654926),(1541,1585329197751664672),(1542,106115355123793),(1545,1117012564556652633),(1546,120409073909919),(1547,9150634525731381903510),(1548,833266548525547670),(1551,118209245339802),(1552,129204428857517),(1554,986391685037899935),(1557,31133418919791602235080726),(1558,1035927975692394550),(1559,53199082463666751791022216),(1560,91819959640206),(1562,127008761372847),(1563,123159933321309),(1565,96768768680081),(1567,792729753094504593),(1568,96218677321873),(1569,12323397936960361390094),(1570,1026944424327389329),(1572,8265010643666361106462),(1573,111225640025577860217970735),(1574,8892141388778314014750),(1575,3247018815225808371782),(1577,31435871654537908059422734),(1578,990912328639144093),(1580,31133049948863736691679246),(1582,810742502202245148),(1583,1053948422187065431),(1585,129208119705630),(1586,128104850071694),(1588,1288055334031802390),(1589,7121262966551994310710),(1592,1288055334098952214),(1594,12322888965331752443921),(1596,120406858768467),(1598,1121521663957368985),(1600,3800425643785635627082),(1601,7084252339176946802713),(1602,9150666051479267508390),(1605,824246153520562329),(1606,8707921672960638042284),(1607,1013406134097330321),(1608,1080993118353195178),(1617,8412728729038313152669),(1618,124806650757288),(1619,8412557571359201657000),(1622,129205167063215),(1625,15089733908563597959195),(1626,1932106369059225632),(1627,990912328102273181),(1628,26296534901072137126412313),(1629,68916852234211894783967389),(1630,13023865240132715405329),(1631,7932816109807967150113),(1632,8412557571909225906343),(1634,57128054056024804384047118),(1636,12349530255),(1638,1080993118353236138),(1639,8782877617357913024862267493269518),(1641,15503999081),(1642,13208413754460270772262),(1643,1040437628540108969),(1644,1612345298024849446),(1646,8375664084311025746090),(1647,11843201538727830872090),(1648,13577844094016550699056),(1649,7084369463005371957271),(1650,4464530948985931104288),(1651,128654740144299),(1652,128654941454504),(1653,1589788262728417302),(1655,66497856833787026402918545),(1656,702645114417979425),(1657,963872585443115031),(1658,963870386016215063),(1659,69518842685763405895426071),(1660,1053965470992179231),(1661,1008905284121591904),(1663,4665429632826924035383116312084502),(1664,9150620988537844391975),(1667,945838393240854617),(1668,34155733486820580227538966),(1669,1504242962169978911),(1670,12322888959833321889823),(1671,11437373169657520111647),(1672,11806461196059701379097),(1673,1116998272919207993),(1674,96722920708922994317451296),(1675,102815075917981),(1681,1008893184392421391),(1683,1288065229636452369),(1684,65288783476248604570755222),(1685,986394433817034909),(1686,7969822193993922060424),(1687,15436873824),(1688,66800826302568819349110920),(1690,11143175519600959127590),(1691,1008911880117420065),(1695,113643491624268673533354039),(1697,107295856132375647535620130),(1699,74960116241692341310070841),(1701,126456320155719),(1702,9187311809207024689182),(1703,1008911880251736097),(1704,1026919682966642856),(1705,1053948428361883676),(1706,113648177709826069249294392),(1707,102265184968719),(1709,1080963428250927248),(1712,9150449851754554531870),(1715,1008911880251703329),(1718,711654513232846881),(1720,1080990361923018823),(1722,1116994972370608217),(1725,31133086873872682381991961),(1726,1080949679992873053),(1727,711652313672720417),(1728,119856431489039),(1729,11142914404287569584166),(1730,1080950778497736734),(1731,54408008319310178454085665),(1735,7121285486749087408281),(1741,16926990828142991851642905),(1742,74962256293718160435437736),(1743,12322934004627232448526),(1744,8486367051903113371681),(1749,74961665921321318558793817),(1750,56221802931155386057760910),(1751,34155733468828174500757526),(1752,1117015867253014617),(1754,7490076195850933231630),(1758,1085468127255675049),(1759,120410079993939),(1764,8855473083357954695207),(1765,8670987648569557074094),(1766,13577348635934461534225),(1767,108505556931442743001415728),(1768,65289853522512868277403784),(1769,34154552733070276633559054),(1770,118208238706833),(1771,118208238706842),(1773,544759809774612344493396189198),(1776,123705729687694),(1778,65289816399338940839149704),(1779,14497276047),(1780,9150666030035837517881),(1782,1053965467771215905),(1783,1053965470993203233),(1785,299615645461810701747874029590),(1786,1053965470993154081),(1787,571996609764109550677863374870),(1789,1062978719844090065),(1790,1008926176184614945),(1791,34155733486824979280683033),(1792,65289927295978364233457804),(1793,131956025860177),(1794,931005871429635980159749652510),(1795,1892581),(1796,16926990787607296603275286),(1797,981863887966314525),(1798,11806425149670160793647),(1802,96723215973969593341706272),(1803,7121285482350571135129),(1804,4868253721609369236536256702439450),(1807,34155733486830477375823897),(1808,96722736381154319414001696),(1809,10551929459065653248025),(1810,1080969475833340078),(1811,106115422871725),(1814,123314123386405015691821122),(1815,8080642294215360282803),(1817,11142342363015744405542),(1818,12619095210924838141970),(1820,1080950779504091151),(1822,2398324455051618361358),(1823,279800745413397015364444094489),(1824,129205167022126),(1826,62871263855890825760309384),(1827,26297162157928485549760526),(1828,1085492866602901679),(1829,8486511167094544711713),(1830,819734300642762767),(1831,102265050898493),(1833,12618009843414642122777),(1834,1121499123901980838),(1836,851283145722814619),(1837,113643491678320666228826199),(1839,12987052816778924843040),(1840,1585320401323008032),(1841,136901748514985),(1842,1026926830329102489),(1844,544759510679549847462653173908),(1845,31133049957870934872547342),(1846,1540287703315832914),(1847,36574175471417937675730958),(1850,26297162157928486757777430),(1852,8486322015906839584791),(1854,8486186877130685997079),(1855,103371643899063401802555474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c92091c7ad1035 0x4fe3f787f702e2 0x66613e803b0105 0x20320b0c16f02c1) (w 0x58617981611906 0x22220e1cd6d0f1d 0x205212dc23d0f02 0x15c428742838546)) (q (w 0x170c2ee42b7865e 0x2ab403e43b58a0a 0x100c20287e90e46 0x12642ab44198fc6) (w 0x2eea245c5b9085a 0x1d8c076878319d6 0x1b462a84bf136e 0x11dc21684750142))) (q (q (w 0x16ec2da848b0fbe 0x27bc56085da895b 0x66a258c7e3085a 0x393403d807d18d6) (w 0x2840248475001a 0x1e0c0368133026a 0x13cc36380fb0c8e 0xfa42ed86b708ee)) (q (w 0x3b407c84e707c2 0x10b403685570962 0x131427485bb0b7a 0x176c24587df0b06) (w 0xf7c20c8a648337 0x122c469838b0fbe 0xe6400684770b72 0xefc1c687390bb6)))) (q (q (q (w 0x16f40cd8693095a 0x1f9a0cdc7e300da 0x28c21f4c6930786 0x1b1c5dd44198a16) (w 0x1c43dc8c710c8e 0x1b405084190a1a 0x31543b184770336 0x1f7c21689b70f06)) (q (w 0x176c3f183e913e6 0x1ee449d8a148833 0x11d41c68a3111b2 0x26dc3c183e90832) (w 0x3b434983bf00da 0x10b44f48739097e 0x20cc28643e98faa 0x24ec1ce8e4d0f72))) (q (q (w 0x1e0c036838d0612 0x1e0c4f48b1b1306 0x1b8407687d501f6 0x13140cd842d0d92) (w 0xfa424b87df0806 0x66e03684770fc6 0x1f9c2e2867b0fc9 0x125c3ef8403098a)) (q (w 0x1f8c1f4838308ee 0x1fa40cd849d0fda 0xbc30a80748337 0x2843a18133026e) (w 0xf6c31a8ac11162 0x1f643d087e10972 0x1b4c31e88d70d22 0x1f8c24b87df09e6))))) (q (q (q (q (w 0xfa4262847700da 0x1d60cd808b0f06 0x1c8c49d8b450f71 0x165c09a873913d2) (w 0x1e0c03a86e101da 0x235c216819b0116 0x125c3ef84f30da6 0x131423b806d0fc6)) (q (w 0x39b203ac5db07d2 0x1bb456e419b8876 0xfa64628e5e87b7 0x1562012c02501c1) (w 0xbbc1b0441980be 0x12b61ea80568877 0x1cc2258c7070875 0x94c12e85af082e))) (q (q (w 0x14740dc81b50376 0x105e12f88670a3e 0x351a10fc21f040d 0x6e40da81bb0c1e) (w 0x136e26a8c548973 0x21842a28dcf11c9 0x105c30988670bb2 0x183c2bc886f00ae)) (q (w 0x218c32c87e30972 0x211404985dd0bce 0x147c28e85210a36 0x6e40dd81b517c2) (w 0x1e4c050894c882f 0xe4c02480551cea 0x218412f8c59038a 0x10843f180570806)))) (q (q (q (w 0x15e42ec86590516 0x17743678aaf0bce 0x1474290851b0126 0x6ec0da8be10a3e) (w 0x219c20b88530372 0x118a25cc863108a 0x21bc6d588f11246 0x15c30681c50726)) (q (w 0x1f8c2ee85790cb2 0x24c2f3884510c6 0x1b3c557828b0842 0x146c25c8e0710c2) (w 0x6d45f0851f0a42 0x24e20b81b90376 0xefc2018c8110c1 0x15dc32c8dab1c0e))) (q (q (w 0x211443184211c5e 0x146c30886cf155e 0x13a404980cf0a3e 0x219c0dd81b9036a) (w 0x214a0dac0930c2a 0x24e04981b50c2e 0x19a0dac0a1191d 0x6e65ae816b1606)) (q (w 0x1fba0ddc15d102d 0x151433944179c9e 0x1e140ab87448973 0x139e25a8bf889bb) (w 0xe3423584690351 0x1fd2235c4210142 0x2b0454e44ef8692 0x1364019451b8126)))))) (q (q (q (q (q (w 0x147e3fd87fe8a3b 0x22c21c5c0930715 0x24c50945218126 0x15c604989f28ab3) (w 0x15f2251c0930945 0x24c0de45778126 0x15e60498ac0837b 0x1b422bec0931119)) (q (w 0x24c58445838126 0x16de04985b68b2f 0x250a2dcc0931661 0x24c2e245e78126) (w 0x19060498c448b8b 0x329a32cc0930d91 0x24c66046738126 0x1b3e04989ea8d93))) (q (q (w 0x198a31ac0930c69 0x24c27046638126 0x1b460498aac89c3 0x328a370c09313f9) (w 0x24c21f46eb8126 0x1bb60498c7c887f 0x32ea2d2c0930b49 0x24c6a847078126)) (q (w 0x1dce0498e648e63 0x172a3bec0931c91 0x24c0f145cb8126 0xcb6049832c83c7) (w 0xe9a1d9c0930765 0x24c00e43a78126 0x12e049804a803b 0x7b2049c093092d)))) (q (q (q (w 0x170c28841ed8156 0x1e5c4738438892f 0x9a45ef8785047a 0xafc37e479384de) (w 0xc143648e54857f 0x2cc07946c9836e 0x2bc41d346fd903a 0x1eb640f83a78a16)) (q (w 0x143a3d8caff0715 0x150c2e186ad0a9a 0x1a0c3818d3f0bc6 0x11fc23186c3125a) (w 0x201c416882105de 0xddc30a860d0c26 0x2074413850b06f6 0x207a2a6c8270f5a))) (q (q (w 0x1ca23d6c4770bb6 0x16bc14786d1080a 0x155c2ba856f15d2 0x135c315853b0c66) (w 0x315407c84c50b06 0x1fc4216837906ee 0x1eb454c8769103e 0x208430a88070c1a)) (q (w 0x10b418e428f8c26 0xa3c286881f09af 0x12ac3df453b8c1a 0x6fc0e287f106be) (w 0xdf41bb85310bfa 0x232438185e3104e 0x1b0c35f892d0d22 0x14ec40e847f08c6))))) (q (q (q (q (w 0x201c416882105de 0xddc30a860d0c26 0x12ae2a6882506f6 0x6fc02488d90fe1) (w 0x242c46483f70a62 0xdf41bc83770d7e 0x1536028882c8a77 0x26e22b7c5431409)) (q (w 0x23c2315c37d06ee 0x183c41046339332 0x1eb6403878902ba 0x1a323dac88b1041) (w 0x183c3da4415882a 0xddc31586e5121a 0x12ac41487bf06f2 0x2e6c22681468f6b))) (q (q (w 0x2094285881f01f6 0x100c48747b58f6a 0xde45cc820300aa 0x10541c847b99052) (w 0x20843dc80f90ed2 0x12ac414825f0c1e 0x1e2440387ad0a16 0x1ed440f87bf104e)) (q (w 0x86c56d4415904e 0xd941b182e505d6 0x1a4431788db0f5a 0x1054412862b0dce) (w 0xc3d388230f6a 0x12ac414880704be 0x266a20ac7bf104e 0x1a0c70688db0676)))) (q (q (q (w 0x71c37386910c5e 0x97c1be8377038a 0x1ed617784ab1052 0x187c2a182ab11e9) (w 0x208c0df81c10d5a 0x70625588290f4e 0x18cc33f897f19c1 0x142c255882904be)) (q (w 0x1ed441284ed0afe 0x15fc32f81c10f7e 0x80c10d84ed040e 0x12ac414825f0006) (w 0x209c3da882505de 0x1782001c33b0f7e 0xa2c28785c319a6 0x2444453850b0592))) (q (q (w 0x1ab42a186048383 0x229c37a81c1037e 0x12ac414866d1166 0xb2c06587488c0b) (w 0x143c235828b01d2 0x17942e184770c8a 0x229c48889270bc2 0x1ca2065c1490a16)) (q (w 0x167c1fc80650102 0x7fc0fc80cb0dee 0x1ab464285270a86 0x90c0df8049049a) (w 0x97c00186050482 0x142c17784ab1052 0x1efc41687b5104a 0x32a001c149104e))))))) (q (q (q (q (q (q (w 0x1ab4293854303fe 0x1a2c0e081bf049a 0x20a412f800306be 0x209428582ef0956) (w 0x209c3df882d0f6a 0x12ac45488288007 0x229c4bf8cd3105a 0xc1b2868b0d1a)) (q (w 0xbbc3da88250a16 0x201c12f8415105a 0x1efc41384ab1052 0x11fc308882c8007) (w 0xde41bb8403189e 0x185c410406586f6 0x12ac414881d00ca 0x142c18e40658006))) (q (q (w 0x278c3158827104a 0x185c410888b0d56 0xddc40f8611085a 0x194255882906f2) (w 0xe3f887bf0006 0x1961bd83770be1 0x1bf407981b50f11 0xac471040cb8006)) (q (w 0x1b9c21684db0d22 0x20b417781c7103e 0xddc30b860f100e 0xf54255882906fa) (w 0x6d641288270006 0x1eb432782c71c41 0x23643088049100e 0x1ac434887890006)))) (q (q (q (w 0x12ac41483791116 0x20b441381bf06ee 0x1aac4f181c70a62 0xf540da88211116) (w 0xc1be837906ee 0x1fc42558829104a 0x101c0658728836b 0x2a5444583f11042)) (q (w 0x20a41bc8377121a 0x1e22065c1b50956 0x1aac49386fd00be 0xde446c804907ee) (w 0x6fc0da87f10006 0xdf406586e50a62 0x32e413882506ee 0xc255810d0fe1))) (q (q (w 0x16ea001c0cb104e 0x1fc2065c50b021a 0xc3ec850b0a9e 0x1b5c6e5838a836b) (w 0x142c0ef824d15fe 0x6d421580030fb2 0x184c41441b5904e 0x141c28588268383)) (q (w 0x1f640da86130c1e 0x183c41641b58006 0x94c158836283f3 0x2d6c3838bd30676) (w 0x83c14a86510bd2 0x71c37386910fe2 0x20a4413860f105a 0x201c1be83770c26))))) (q (q (q (q (w 0x209400187d9019e 0x60c2c742c7836a 0x342c394878906bf 0x243437a859f080e) (w 0x71c2a286e51126 0x20941be837906ee 0x1f64067880704be 0xb1c0fc87bf0006)) (q (w 0xa6a0dac1c1036a 0x3cc3a4882d0142 0x313c493848108fe 0xddc44584030d56) (w 0xc3ec837b06f2 0xc3ec8295103a 0x1532079c1b51042 0xddc2018c4f08fe))) (q (q (w 0x6d4410837b06f2 0x3ce414881d01e6 0x1d820e0c42d15ed 0x1adc23b874902de) (w 0x201c1bc83770bb6 0x208400187d9019e 0x7e641480f3036a 0x20b40e38af71049)) (q (w 0x222c35589e303f2 0x1f641be837906ee 0x20a40da88210006 0xa3a079c0f3085a) (w 0x1484416874905fe 0x3cc2ed83c30af2 0xc3ec80cf100e 0x1b4403e41c78d26)))) (q (q (q (w 0x341ec83df0e52 0x11d41e385bd0d0a 0x176c063850d08ee 0xc3ec873915ee) (w 0x3cc3c481b51042 0x10b425f80ed0d26 0x136407e41c7838e 0x31c31a85690d9e)) (q (w 0x10b400187d913d2 0xb8c54c41c7838e 0x3dc23b8a9b0ed2 0x31431a860b08ea) (w 0x33c403842d038e 0x6d441080030fb2 0x1fc407d865c838f 0x7e600187d90182))) (q (q (w 0xa3e03289411cbd 0x201a163c60d01e5 0xc3ec80cf0636 0xa3e032828f08fe) (w 0x12c413853b1049 0x574079828f05c6 0x1e240e3881d00ca 0x201c0da882103f2)) (q (w 0xe00187d9019e 0x242c0018d0b0f7d 0xde41bb80650d7e 0x7e43c481c7103a) (w 0x20b2001c1b51042 0x93a001c003058e 0xc40f404b84e6 0x1b2473181bc8007)))))) (q (q (q (q (q (w 0x3ce217857680cb 0x15b41c183c50b7d 0x16040f986130c1e 0x2d3c31c41b5849a) (w 0x17620f9c50b038f 0x7e62c881b10ada 0x6d430786f30aed 0x6d41c48a9e836b)) (q (w 0x184c2df42738a16 0x7cc13985730712 0x74402541b5836a 0x293c11782848097) (w 0xa8c5de878c83a3 0x94c530853f0a1a 0x1744360808300c2 0x12400880070026))) (q (q (w 0x7dc07a80f90656 0x7440d981b106a6 0x19c24c803d047a 0x293a0e8c613031e) (w 0x184c0e88ad71c4a 0xf41c4823d031e 0x2a04063847283a3 0x11dc10686d700ca)) (q (w 0x7de495878c83e7 0xaec54a87050a25 0x74c29881bd0dca 0x7dc05082e1037e) (w 0x142c42381a90726 0x18c14a87210a0a 0x33c6b38221041a 0x15412988f883ef)))) (q (q (q (w 0x1e34147c5af04e7 0x22b415d82b70c32 0x74c22381bd182e 0x19e4170847308ea) (w 0x359c0f981f7018e 0x18c101829501da 0x15c10680650dae 0x7ce0678221041e)) (q (w 0x1e3404081b91c31 0x26f4005850109fe 0x31c30982e108e6 0x18c3608203052a) (w 0x83c02b820d0dae 0x4e20dcc0cf0442 0x15421b80a91142 0x6a43c6884b0e9a))) (q (q (w 0x141411081b50c26 0x3b40f981b90e42 0x83c02b820d00ca 0xc0c0de40a98442) (w 0x83403180a91266 0x173c40540a98442 0x15a402b872d0142 0x7d40fd807905c6)) (q (w 0x1b0403181d300e6 0xd2c1a6878d037a 0x2a42f48111022e 0x33c07a80f90442) (w 0x4461358c3e8153 0x140a08bc1e91001 0x964313413989aa 0x74e32085028373))))) (q (q (q (q (w 0x51a0f4c0fb158d 0x3f426041f380b2 0x300c57481bc83ef 0x114a039c20f00e6) (w 0x1e1a0fdc471089e 0x5ac3a3872702a6 0x5ae0da884882a7 0x142c356856f0a1d)) (q (w 0xb3414581bf0192 0x83e48888a70596 0x213a15bc7011091 0xb1e33688a70bbe) (w 0x94c03e825d0e59 0xf7c40582c70482 0x18542e185851bf6 0xa4c2db850f0b0e))) (q (q (w 0x1fd410681bd0b82 0x11dc1cb8c3500ae 0x6fc2c085431736 0x80c12681d70016) (w 0x142c57685c507ba 0xb1e1ce8475085a 0x1eba18dc5450085 0xd4e0d081a719b2)) (q (w 0x1af402480ed00e5 0xe7412643778d42 0x205a1bcc2c7002a 0x7aa1bdc8590c2e) (w 0xdea0f5c2550556 0x1de43cc863f02a2 0xbd40ab8be88557 0x1274049888110b2)))) (q (q (q (w 0x21621bdc4c508ee 0x1e64155815709aa 0x7b60e281ec86fb 0xe0e21d88950d41) (w 0x121cbc0030da9 0xc31140058006 0xf560018624878b 0x25121efc0030d35)) (q (w 0xc34e43f18006 0x1056001861a880f 0x29c221bc0031965 0xc04844478006) (w 0x113e0018b9e8123 0x2df2229c0030d11 0xc244446b8006 0x21e00180868913))) (q (q (w 0x224224ec0031c59 0xc45144ab8006 0x42e001810a8a03 0xb2108c0030421) (w 0x2a435340038006 0xf861f08d30805b 0x1cdc0c98a570d26 0x1c2429088590d0a)) (q (w 0x342ed84770e72 0x2eea298c42d08ea 0x122a29dc5db08ee 0x21642a6c6630a1a) (w 0x2cac32386c70a76 0x11d41ce85310eae 0x176c21680cf0fd2 0x185c5dd88588a63)))))))) (q (q (q (q (q (q (q (w 0x28409986470d8e 0x176c15584770a62 0x4bc076877901fe 0x14c407c884a8a63) (w 0x1e6407d884a8a63 0x2c7428945318a62 0xdec27985c30da6 0x2164440837d05ea)) (q (w 0x24c28d87570f32 0x2f406184c50cb2 0x12fc4f784770142 0x10b42ed84c30c6a) (w 0x33c3f485311096 0x19ac017813286f7 0x1a4446b863d010e 0x1d5c27989b30da6))) (q (q (w 0x2f4262851b0fd2 0x12fc4f780a1018e 0x10b43d988650c6a 0x21e0ae85db08ee) (w 0x1b1c066810909e5 0x2cac32586470c76 0x57417680a706ba 0xa5406382e0819b)) (q (w 0x1adc6f48a988213 0x3e43bc80cd0eae 0xdec40b808701da 0x1fa42ed847710b2) (w 0x21e21689e90212 0x1ce404381e90f31 0x12fc04985da810f 0x4262168087019b)))) (q (q (q (w 0x22044d9820f0a19 0x122c24c87e90cc6 0x176c38480c70c96 0x53c08480ed0266) (w 0x136c3bc837b102e 0x426050842d010e 0x42608480c30f31 0x122c1ce86630a19)) (q (w 0x21c084860b08ea 0x722043c84b085a 0x4bc56641098c2a 0x145400141c38386) (w 0x7260ad84d28007 0x10420f4c03317f1 0x6dc118435d825e 0xdee0ab879a8463))) (q (q (w 0x1af21bec4810795 0x12fa1cec0b31632 0x7c52b43cb885a 0x85610a80568823) (w 0x1c9a245cbd700ad 0x204c40b8787088a 0x134e12982448933 0x46228dc6c10fe9)) (q (w 0xb8c392811719e6 0x1a1c4ab83f6822f 0x8cc1b283bf1a96 0x14c6105824b04a6) (w 0x6f4499811712d9 0xb8c0d481d90a62 0x1e146938724822f 0xfe41f986b111ae))))) (q (q (q (q (w 0xf0c07684a30a06 0x8cc29984bf077e 0x6f4105824b199a 0x54c259893309aa) (w 0xb8414881170292 0xa8c12686131992 0x1240ec80cf0e72 0x17c02d800f0026)) (q (w 0x6f208bc6c10a36 0x306412782df03ea 0x236416f81d917fe 0x1112105c1d9022e) (w 0x25b43fe8725180e 0x174453781531002 0x7645ff80cf037a 0xfce309860f0352))) (q (q (w 0xfcc14885c905b5 0x230a1f9c60f03b2 0x1ff43a286c51c46 0x119436188d70f0a) (w 0x1ac076850308ee 0x144c26a84210982 0xb6c15d82b90fea 0x33c0428291031e)) (q (w 0x1fd426a84bc80d7 0x93c0fa82db0a66 0x17b4035418f83b2 0x14142ba818f037a) (w 0x2ffc127825107e6 0x6a405d80c10142 0x934309811711b2 0x82c06381d9002e)))) (q (q (q (w 0x13e41de86e080d7 0x15d43fa81f709f6 0x28412888d907e6 0x159c06380bb0012) (w 0x183c08b824f0c26 0x1ac0ec8017049a 0x13ca00bc20b0182 0x24b4482846518f2)) (q (w 0x35fa035c6870d1e 0x1e6208bcc3b00be 0x17fa0c7c73702b6 0x6ec3cc41f78a16) (w 0x1fbc0ae87848377 0xae620181d48417 0x12044b342db80aa 0x35c414c43f38726))) (q (q (w 0x17bc53044f98eae 0xdae1b58b8089f7 0x20146ba898f0e89 0x14c62d380568a37) (w 0x1a229dc96b00ad 0xc722a7c0bd003e 0xcd421686750aea 0x1e343cb8d2b01f2)) (q (w 0x55c6b686150f0a 0xc741a48784863b 0xc8a18ec1571ada 0x1db2191c1490d6a) (w 0x58c19187f506b6 0x1c6218ec611063a 0x1d32191c0cf064a 0xad6274831d056a)))))) (q (q (q (q (q (w 0xaee15d82af0a25 0x1fda18ec0670e9d 0x5246eb82b501ea 0x57c159872e864b) (w 0xad418e83250ede 0x32b43fb415f8c2e 0x185c590885704ea 0x2102192c15f056a)) (q (w 0x33ec15787f71a56 0xd3c1ba82b50646 0x524308832319f6 0xad442b42af856a) (w 0xad429e87f68acf 0x7c43568d2e8adf 0xabc2b3856f03fa 0xb320fec617056a))) (q (q (w 0x2e9446d82af8cfa 0x80c109837910aa 0x184442e82f50872 0x1e3c0538253019e) (w 0xc7402b861719f6 0x185c3fb827b04fe 0xad40af832503fa 0x70a0fec0cf00da)) (q (w 0x7f60af81fd0c2e 0x1e5c15ac6630f19 0x7f430b8b20864b 0x16e43fa415f82be) (w 0x36424f852107b2 0x4540748457023a 0xc5c70b80bd01c2 0x57c13f85f30052)))) (q (q (q (w 0x36c6f340d98292 0x16ea08ec03b025a 0x115e06781fd994a 0x33c1a7835103f9) (w 0x36422b41fd81b2 0x5240fe83750626 0x160c08e445782be 0x159e00f83870846)) (q (w 0x7f41ba815f08ae 0x7a423841fd8292 0x15f45d944579cd2 0x39a422b852101be) (w 0x40c6778ca481bf 0x36c23881e90ba2 0xc4c452831901be 0x57c05e80cf06ea))) (q (q (w 0x36e0fe80d90292 0x36c1a7835117a1 0xcc08e40db81b2 0xd246c7801f0846) (w 0xd2418981bd0ace 0x5240af80db1b1e 0x9ec0de40db81b2 0x47605e8a7a81bf)) (q (w 0x52406f83130132 0x3660af80db01b2 0x31745ef815119f5 0x37946e8847081b7) (w 0x1e439c884081bf 0x7c06f8521007e 0x9ec0af8149017a 0x3642f980db02a2))))) (q (q (q (q (w 0x6a01fc61702be 0x1e1201fc03f01b2 0xed43c641fd97b6 0x2324381852d1c0a) (w 0xa2c164867f1236 0x15143c2820d0662 0x1e746318795038a 0x1e640fe80570f2e)) (q (w 0x33c03682e30c2a 0xfc13d83750632 0x57c2f980db0292 0x1e1201fc61701b2) (w 0xd520fec03f068e 0xfc06c86171892 0x54400d41fd83fa 0xc6430b87f68633))) (q (q (w 0x124a0fec1fd01b2 0x57c18b8029017a 0x7f41a380db0292 0xa601f861701b2) (w 0x1e1201fc2c10239 0x3643b287f702a2 0xfc28940db8c2e 0xc4c3c68293085a)) (q (w 0x57c01480db0292 0x7f61638d2e807f 0x5441498653017a 0xdd413a801b007e) (w 0x6dc18980db068a 0x57c0a480d90052 0x185414340298c2e 0xd3c1ba81b70366)))) (q (q (q (w 0xc4c30b802916d2 0x11d201fc14902be 0x3842c181e9001a 0x1cd206cc0bd070e) (w 0x25443c9885702b6 0x4b41f58a8b06ea 0xc4c01f80d9008a 0x5240db815f0132)) (q (w 0x185c0148b69069e 0xfc3498102807f 0x364093812d1516 0x6dc1898099069e) (w 0xa45b4815f0292 0x940de403f8c2e 0x11ca012c0bd0ee6 0x10429080e3001a))) (q (q (w 0x52409680bd004a 0x185c0148b6902be 0xa45b484ef007e 0xd4401240458c2e) (w 0xa45b4815f0292 0xe2a06cc03f0c2e 0x38c013800d1326 0x2f401280410a42)) (q (w 0x52402280d9025a 0x185c0148b6902be 0x2f45fe4027807e 0x5242c1803f893e) (w 0x185c0148b6902be 0x9e0138033004e 0x34a020c0bd02bd 0x1e5c3c680458b06))))))) (q (q (q (q (q (q (w 0x1cb4022873481a7 0xe1c1c580d302b6 0xa430b8b690136 0x7f2013c15f004e) (w 0x215c30b80270082 0x182a013c617004e 0x2cb429040298a42 0x1fd2020c60b085a)) (q (w 0x1ce4012809f1322 0x9648180b90e26 0x14343fa83471651 0xf7442440458ba2) (w 0x11414b8533065e 0x940d8856d0a7e 0x1ce41c3855917ee 0x185430880110026))) (q (q (w 0x52403f8903019e 0xdd2012c15f004e 0x1c6ad80e1057a 0xc4c30a8dd500be) (w 0x2e40a48903004a 0x4fa012c15f004e 0x942218d371322 0x9e00980590186)) (q (w 0x204c399817110a9 0x2041f28078808b 0x27e16382b680ff 0x30c0a480270289) (w 0x3d465f8282804f 0x940a481450282 0x27a069c0270186 0x34c3fa40d98186)))) (q (q (q (w 0x34c2a6860a81a7 0x9c06c82b313ea 0x852013c0250186 0x15c4331815303a2) (w 0x27a439c85db0936 0x941588c550796 0x1482069c42d004e 0x34c6b38b5d0822)) (q (w 0x9c01281490d26 0x359a069c7390bb6 0x34c3758583093e 0x9c01282b10bb6) (w 0xf41d28bbe81a7 0x7d411781bc81b3 0x267206dc0830252 0xec1c581bd0732))) (q (q (w 0x379c03d403b807a 0x49e0a48e0081eb 0x2d742818387087d 0x9c0128149024e) (w 0x10fc01180f4824f 0x49c6b381530a06 0x3d601380250292 0xe6401183b30779)) (q (w 0x359c0a98503087e 0x8e01380250292 0x140c21f811f007d 0x38c04d803a807f) (w 0x2d7400f854f01d2 0x3d401180bd007e 0x8e01380250292 0x12cc05e801f01bd))))) (q (q (q (q (w 0x940a480230296 0x368442a4023804e 0x1a642a2884a8077 0x9140ae866d189a) (w 0xec0e28d2f1016 0x16c02b82530092 0xfe013802516ba 0x1f1408e806f0259)) (q (w 0x66414081bd0132 0x7c04184a1017a 0x353c290803d0292 0x9c011849b16ba) (w 0x40c06d406f804a 0xfc03686c105be 0x1eec05e875f0a7e 0x34c00980110942))) (q (q (w 0x20c28e806f1c4a 0x52400f807b00b6 0x2d746a78521007a 0x9401380230936) (w 0x1be10587f6807f 0x38940e8809d177d 0x1ec041805b00ae 0x54c01e86eb0922)) (q (w 0x359c01185710c26 0x9401f814b0292 0x16341f64083804e 0x36408188d90792) (w 0x293c1188285037a 0x20c010800b000e 0x15c4375803d0c26 0x359c0a581530922)))) (q (q (q (w 0x5240698023007e 0x2d72010c027004a 0x9c01281530886 0x11ca011c009001a) (w 0x7c6b386410922 0x9400680090046 0x2a72004c021004e 0x54c32084910852)) (q (w 0x8e0108027004a 0x93c12881f50e61 0x19042ed85b2807f 0x126c05e80e30136) (w 0x8c01080090292 0x126c06f8025004e 0x240a48023017a 0x1cc43a58dee8047))) (q (q (w 0x1fc01f81f5137a 0x11cc1c58a570032 0x26c2d283871bce 0x5242a780e901c6) (w 0x2d746a780090042 0x9c0118d67017a 0x128430c4009804a 0x245ae84950b4a)) (q (w 0x9401380231ace 0x6ec42c40098042 0x8e36f881a8043 0x26aa012c27900ad) (w 0x385c1ba876b0656 0x3247138ce90bce 0x9e0a487ff0ff6 0x1d541ba81631aa5)))))) (q (q (q (q (q (w 0x1ffc3fd80270bce 0x45c5d740278292 0xdbc7138ce9062e 0x9e01387ff0a3e) (w 0x9c6f78bd71be9 0x37b2013c14909d2 0x20546f78df50f02 0x28bc174407f89d2)) (q (w 0x13142c180111496 0x3914094807907f2 0xcd451d801f19ce 0x56c1a480f90e6a) (w 0x13a43cb89170166 0x33c3f380270292 0x6a4308887d08fe 0x1fc3ff88490012))) (q (q (w 0x21243ff8149182a 0x1e5c1ad8776804f 0x9c3aa815702c6 0x10ba013c07f0ffe) (w 0x1e600481490b52 0x50203fcc5f1071 0x5f405a87ff0552 0x1435183c08107)) (q (w 0x1f3423b8a9c800b 0x10b42ee85c30806 0x143443e80271092 0x184430a841310f2) (w 0x36605e809e81a7 0x1fe03f80d381a6 0x33a4109826f1c2d 0xa4c19a81290456)))) (q (q (q (w 0x624695834901f2 0x212426787770ffe 0x3b45fd40db898a 0x1b4c46b86bd0842) (w 0x1b1c49684651092 0x2cc06d802709e6 0x20c3cb80cf0fce 0x1fe03f80d31072)) (q (w 0x20e03f82d30ea9 0x21e416588c51815 0x9c06486150516 0x1fc3aa887d05ea) (w 0x2ac069c0cf0fce 0x1fc3aa87e71072 0x182a06dc0cf0106 0x36c04180d30142))) (q (q (w 0x28404f40db8c22 0x21e420187ab01a6 0x21f425782f50c2a 0x33c3f3802709d2) (w 0x36c041807f0eaa 0xb2a03fc8490c22 0x9b402b40838d06 0x36e713805681a7)) (q (w 0x15a06fc20900ad 0x233c02b40f59806 0xb3c14584348207 0x15a08bc1c50fb6) (w 0x17f414e411d8906 0x47e17f8ce5012e 0x1b0a093c20f0d95 0xddc02b40838106))))) (q (q (q (q (w 0x57e26f80568297 0x88a039c07300ad 0x43402b419986ee 0x6de7108056821b) (w 0x74657586b307e1 0x34a20f4c2691841 0x225471041f5862a 0x9b45ec41fd86ee)) (q (w 0x68c0d082468413 0x85601f8b808417 0x3082111c6cb1cbd 0x2cc3ea423184d6) (w 0x9a6496811a849f 0x1b72135c4510d41 0x852136c50907aa 0xb4210ac1db06d6))) (q (q (w 0xb1c0d442798a16 0x1602142c0a10166 0x85402b42878ab6 0xa5e2858506842b) (w 0xaa628a85170b35 0x13d2159c2990e8d 0x84215bc3fb0996 0xbdc31382c18912)) (q (w 0x111c1ed42d1856e 0x1c342a88e5f0bf6 0xd412342d38da6 0x196c20a80358396) (w 0x4d412c8367015e 0x235c28082a718e2 0x355c16986910c5e 0x4bc162827900ae)))) (q (q (q (w 0x20143d187f90a46 0x83c11141cb8b26 0x1f5444b824f19ca 0xe9c0d48db10396) (w 0x72e3fb88050fea 0x11ac1df86b11785 0x4bc6ab825f08be 0x88e20187a30ff2)) (q (w 0x6a414281270f8d 0xa5c06587d5112e 0x2004201822300ae 0x1fd440287f70396) (w 0x9e402b40cb8a16 0x32e06587ee8397 0x139c2bb42238c26 0x9e628584d10df6))) (q (q (w 0x32140fc81b11919 0x65c1e181df15fe 0x88c0fcc2970a16 0x10ac0fb42238fea) (w 0x10ec107868a850b 0xe8c23b841e852f 0xa5c20b81910a06 0x225c08c87250c82)) (q (w 0x9e440288010faa 0xa1430985770842 0x142c2dd81a9049e 0x1fbc06587f50446) (w 0x4661cd89848197 0x1be065812f00dd 0x64606581590e49 0x140c2e284831b95))))))))) (q (q (q (q (q (q (q (q (w 0x7e414281910c82 0x6c26a86130292 0x1fd4065814f00de 0x1fda037c7ef0a16) (w 0x29aa065c8051cbe 0x8420a7c5150a2e 0xadc2a88407090e 0x84612f846a8323)) (q (w 0x1eca111c6350351 0x1ffa127c1a11c66 0x113c730427980de 0xcf40d7862707be) (w 0xa5e2928056835f 0x11fc2018b3b0611 0xbde063863485a7 0x88e05080b30445))) (q (q (w 0x2ed416f8291007d 0xb7e02b80c703b2 0xc4e44d81d9007d 0x764189829105c1) (w 0xa461488a3885c3 0xe3434983bf1429 0x3f44f684750b06 0x10b409782f7018e)) (q (w 0x397c6df8e6c81fb 0x2cc0c3431387c6 0xc6623b85da862b 0x16c02b433d9816) (w 0x1246ab82de869f 0x15c02482e085bf 0xefc4858d0d07ee 0xd460c38aa70d7e)))) (q (q (q (w 0xa44499848d17a1 0xc4a1aac0bb03b2 0x242c36383f7077e 0x192c3268647124e) (w 0x111c27183628627 0xa9c06585510c06 0x1e8c3fc86870d8e 0x39b2065c7f7100a)) (q (w 0x255c49683f7131a 0x4c41aa80570196 0x20043a280bb06a2 0x1fdc6d882d3023e) (w 0x6a46a587fd100a 0x32e3ff80ed05ee 0x11b451283970db1 0x249c4f1897f08ce))) (q (q (w 0x15143fc864b0c9a 0x5c3ff43518ffa 0xefc493832086ab 0x15c63884310c96) (w 0x6a46a587fd06aa 0x12190c0ed05ee 0x2ea41fb83cd006e 0x140412f819c800b)) (q (w 0x5c02b80050d62 0x32c190808d0262 0x3b417b81a91a96 0x1ffc3fe87a30ff2) (w 0x4bc16f80fc806f 0x32e13c87f5006e 0x15a07ec3130269 0x1246ab813185c2))))) (q (q (q (q (w 0x36c449580a101fa 0x1ff4402812f0fee 0x200207ec1a91a96 0x352c099861306a2) (w 0x2e3c3008c4a833b 0x5c02b86131002 0x1934323897f0d0e 0x36b216fc7ff0ffa)) (q (w 0x1c9402b829111d6 0x4d435480491aae 0x6740508cf305be 0xdc06581a901fa) (w 0x1fd413c88050ffe 0x22428d4037825e 0x20143fb80bd0e8a 0x11b2044c4c50faa))) (q (q (w 0xe3434388930c26 0x24c20b85b50876 0xf2c282808909aa 0x1fd413c85bb0c6a) (w 0x3b401b87d5100a 0x2fa42fe84b08113 0x1fdc6d8809399ca 0x1b0a065c1a9100a)) (q (w 0x10846a584690746 0x3f605984d5097e 0x352c71a84370d71 0x1d9407784ab0d86) (w 0x6a405980cb01fa 0x1e8c3fa80ed0112 0xdc44b87d504f2 0x229c18c85e28113)))) (q (q (q (w 0x4cc16a864b0bfa 0xdc0448897100a 0x13643b240ef8fea 0x1fdc1e18a990d26) (w 0x1d1423b849b0a42 0x3bc05080a70c16 0x1fd413c85bb0a1a 0x3be01b88970faa)) (q (w 0x17f445386131aa9 0x2cc35e82d50c96 0x22407781a90196 0x9e401b87d5112e) (w 0x26fc25e40378fde 0x11a423b84210272 0x34ba044c4d508ce 0x32e13c803702ba))) (q (q (w 0x1b1402d85051595 0xf0c01e842100f6 0x4e423b84a31552 0x15a02dc01f0ffe) (w 0xb8c01f8061083a 0x3ac27e80bb001e 0x26c22d841b01c6 0x16c27f86410856)) (q (w 0x200400f88050a8a 0x6a40a487250e8a 0xac426a86130012 0x4bc3fa80cb0ffa) (w 0x9e401b815902aa 0x9941b240378fde 0x310c09b405b85d6 0x1b1c4ab86d311ae)))))) (q (q (q (q (q (w 0x32e028803680f7 0x284059809f0351 0x1ffc2858482813f 0x142c3ff40ef8c2a) (w 0x1f1a07ec0cf0b76 0x1fdc07e81a9181a 0x31c432386c7100a 0x1fd430b80ef00ae)) (q (w 0x2c6a04fc611013e 0x27c3ea40ef899e 0x1e7c2e2409f819e 0x9e013885681fb) (w 0x6fc16682e31a59 0x17141c58aff0056 0xe2a0acc50b0786 0x676285828515e2))) (q (q (w 0x10840ac89231761 0x142c0598577172e 0x65c25d81f682b3 0xa140288db102b2) (w 0x1b400481a90292 0x13740ad8725019e 0x142c04f812f0fee 0x56630a87f50ffe)) (q (w 0x1c940ac8275134d 0x185c04f87f702b6 0x1fe03f8856813f 0x14ac5478b4b0dc9) (w 0x341c3a2838d0a42 0x284053860b08ea 0x5660288805085a 0x191c0adc6c70679)))) (q (q (q (w 0x69c13641f78266 0xb3414f8452834f 0xbe01781c5059e 0x1fd42dd850502b1) (w 0x33c3ea80b30352 0x1ff440085450fee 0x5660288805013e 0x25fc296823f0b3d)) (q (w 0x1b3428282b91126 0xcf42dd842d0d8e 0x15143fb80cf0fea 0x144402809f0ffa) (w 0x6a46d88c2a847f 0x1fdc4bc8159047e 0x14404f87fd1002 0xbc09b41598ffe))) (q (q (w 0x8fe46b86830266 0x1c0c53585f91cb5 0x61c35f892d12fe 0x27c3fe88010a8a) (w 0x6a40598051100a 0x56406787d50012 0xe54014409f8fee 0x185c30a809e8053)) (q (w 0x213c66a884a813f 0x53c1d04159908e 0x11e42018a5b0726 0x174591414f88fa) (w 0x9b604f878484cb 0x9d6361868303d9 0x1f3213cc42d05f5 0x6a423f87bd0bf2))))) (q (q (q (q (w 0x15142ca874504f2 0x201440087fd0806 0x1844697826d0fea 0x11345cd814484f3) (w 0x9b413c829f8a16 0x33c3ea87ff0c2a 0xb7e06787d484f3 0x13c13081c50489)) (q (w 0xb863bc871d0eea 0x1d12175c2e70c4d 0xbde3fe88051446 0x200417b840d0e49) (w 0x9e4136817d0302 0x13dc055812685ef 0x123c17a84050352 0x20143a287250b76))) (q (q (w 0x142c0be81810fea 0x9e406782f718c6 0x1ffc3fb8611013e 0x151430e409f8c2a) (w 0x7b42a28756824f 0x7360e6805684f3 0x15a0ecc1d900ad 0x73c02b41dd83ba)) (q (w 0xbde4768056839f 0x15a02fc05f00ad 0x9dc02b424b8496 0x84e11e821284ef) (w 0x15a128c25100ad 0x9bc02b41db83b6 0x17602e805684df 0x15a138c27100ad)))) (q (q (q (w 0x8f445a42fb9396 0xc664af80568627 0x65a190c95100ad 0x179c02b4197847a) (w 0xd565ac805686a3 0x15a1b5cc4100ad 0x2d4402b437796b6 0xe5e46c8056872b)) (q (w 0x15a1cccafb00ad 0x319402b439b967a 0xe9664780568743 0x15a1d3cbaf00ad) (w 0x337402b43b38c0e 0xef64198056876b 0x15a1e0cd9d00ad 0x138402b43c99b7a))) (q (q (w 0xdfe1bf8056879b 0x15a1edcb3f00ad 0x32b402b43dd93ee 0xf9672c805687c7) (w 0x15a1f5c9ab00ad 0x30ec02b43ed8efa 0xe7e1cf805687e3 0x15a0f1c1e300ad)) (q (w 0xcb402b440791e6 0x1c60388056865b 0x15a208cc1f00ad 0x115402b441388c2) (w 0x8f611e846e882b 0x15a104c20900ad 0xafc02b44198832 0x12e0258056857f))))))) (q (q (q (q (q (q (w 0x15a088c11100ad 0x335c02b403f807e 0x10765ea80568837 0x15a00bc01700ad) (w 0x7f402b41e983d2 0x107e5c3805683fb 0x15a132c26500ad 0x240d440578462)) (q (w 0x99402e8c308463 0x2004093874484cb 0x5b43924127900a 0x52424587f70e8a) (w 0x2004224872482db 0x9940e281268847 0x27c11881490f02 0x108c0b6412784da))) (q (q (w 0x9b404f8231024e 0x49e30886150ffa 0x5b60a4848b19e1 0x49c0a4829f0ffd) (w 0x185c16f809f04da 0x8c40cd8090813f 0x24b44828c0b09e2 0x1794381870b12ae)) (q (w 0xdc3c240918a8a 0x1a643454037813e 0x9e449184f8824f 0x27c3f7419b90e6) (w 0x6a43f9809284cb 0x341c54c876484db 0x10b4208813b01ee 0x9b209dc7f5083e)))) (q (q (q (w 0x29f44dc426d85de 0x71448d8893059a 0x6441a081b884f3 0x1b1c21d8365054e) (w 0x141409d82790d0e 0x1e8c13685bb085a 0x9941778037058a 0x4ee3fa87fd0ff2)) (q (w 0x1fda0dcc92d03a1 0x1a94212413b8276 0x178c28480b1087a 0x1c0c3ed846708c6) (w 0x1a0448d88c9152a 0x3dc09e41d18cfe 0xb0c3fa87650e4a 0x9940b4817102de))) (q (q (w 0x1fdc09d8149006e 0x42e08584f48277 0x122a09dc13b1009 0x2fbc159413d82fe) (w 0xa64242899e82d3 0x151413386f882e3 0x99e3fe88010e4a 0x23c40081a719a9)) (q (w 0x287c12282cd0062 0x246c45981c511b6 0xbbc1b286871126 0x5c61c9817084db) (w 0x1d140b886630351 0x1fd4400813d0a8a 0x4f6309826505de 0x994400825f04d9))))) (q (q (q (q (w 0x4ec3fe813d0c26 0x5c43a2413d806e 0x200424582ef0a8a 0x8c40a487fd04ca) (w 0x4ec3098037027a 0x28402488ee84db 0x11246f98c530e4a 0xbbc12f85451a96)) (q (w 0x1ff41328801038a 0x4f411880370276 0x201409d861304da 0x7d45928bde8277) (w 0x4ee028813a827b 0x116a001c4790005 0x14e421584a5029a 0x7d6705876c829b))) (q (q (w 0x72e28581cb0239 0x6a423f81671001 0xde413282ef0fee 0x9b6402813b0396) (w 0x142c0ce855b1505 0x4ec136819d8fea 0x277c57f426d858a 0x12ec1e18b9b0716)) (q (w 0x6d41428577032e 0x1bc63181cb04da 0xb1409d850b013e 0x6fc2a186ac84db) (w 0x142c0ff8a82854f 0x7c60f881bc83ff 0xace0748069132a 0x3a2161c2c5016a)))) (q (q (q (w 0xbcc1618527016a 0x7fc0a4850b02de 0x9b400480fd0fee 0x27c0378c6304ca) (w 0xb1409d819d0276 0x65c25d8962833b 0x6740da82850aee 0x142c13681490396)) (q (w 0xb1404f806f18c6 0xeaa037c0510276 0x5943bb413b8afe 0x1bc3ff41658e6a) (w 0x67605b80a280df 0x9b604f80510c31 0x22a065c0cb0f09 0x28c254428580de))) (q (q (w 0x85602f82148147 0x4c6060805f0261 0x20143fe8dcd0e49 0x32e04f80ca8587) (w 0x32c14280170ffd 0x5e435a42c584da 0xa1614280ca85bf 0x5e60bc80c10839)) (q (w 0x1bfc600804f0339 0x201416182670e4a 0x214414280cb1002 0x9941af809f058a) (w 0x183c14280cb04da 0x7e40da419d84da 0xa143ff819d04da 0x163a0cec26d0c1e)))))) (q (q (q (q (q (w 0x67403680370292 0x96c1ff41f980de 0x2584514804900be 0x27c4fa8123008a) (w 0x67403682310292 0x48e01b81f900de 0x674037801700d9 0x594132425b8246)) (q (w 0x1bc036825b02f2 0x7e4091819d006e 0x352c18d880482cb 0x28a402487fd0e4a) (w 0x1bc03681490462 0x23ec16f87f482f3 0x7e4428819d02f2 0x48c0b28265013e))) (q (q (w 0x27c09f4123806e 0x1ffa09fc1f9033a 0x28a40ef8013049a 0x1b401b81230292) (w 0x6d2037c19d00de 0x99447d87ff05be 0x48c0fc813f00de 0x144400819d006e)) (q (w 0x6ec3078858806f 0x1be15b82c080a3 0x13c12e84050145 0x32c0a486b48147) (w 0x5242c789f48247 0x5960628634827f 0x20143fb811f0e89 0x59454081a904ca)))) (q (q (q (w 0x32c14280f71916 0xfe453287f682cb 0x1a4c02383bf00fa 0x7ec3bd89c7154a) (w 0x51456f8327033e 0x2b6415d838d001a 0x10b423b89e708ea 0xa1404f80c50c16)) (q (w 0x2032006c1650196 0x6e2023c81b0a82 0x1a1c26684c90a96 0xbfc6888097157e) (w 0x28c39287810e8a 0x1ff423f80c10262 0x1fe440287650fee 0x6a420b82651a96))) (q (q (w 0x32c142809f001a 0xdc30987f502ca 0x154c588838a801b 0x3dc3ff850b15e2) (w 0x32c0068285006e 0x32c060821480fb 0x247425d8496812f 0x3045cd82e3028e)) (q (w 0x142c23f8aa3032e 0x9943fb87ff100a 0x6a403e8417012e 0xa14006809f0382) (w 0xdc30987f50196 0x58203ec123001b 0x27c03e8d370f02 0xdc309800d0196))))) (q (q (q (q (w 0x3601b860d0fea 0x9bc01bc1cf0495 0x36c21c807d994a 0x25e006839f1c82) (w 0x94c6a785631671 0x1514039892501f2 0x206c40688130546 0x347208097102e)) (q (w 0x37a40fe883a813f 0xd643f480870f32 0xd6430c40a3801a 0x2cc58d409f813e) (w 0xecc6a785630352 0x1cc20180ed01f2 0x1f5c40b8787101a 0x34ba065c00d0546))) (q (q (w 0xd3c299896103c2 0x3403983dd0092 0xaa411281ae81ef 0xd8c0f283530b3a) (w 0x278c36386f5036e 0x255c23c847d0d22 0x222c3b086b10d56 0x48e00683930806)) (q (w 0x1c44596833b0ea1 0xc84119857f0b22 0x34129839f1c82 0x1e5473c80ee82cb) (w 0x100c0b283bf0246 0x34129839f0a0a 0x1e6466f82d681df 0x6a469780ef0fd2)))) (q (q (q (w 0x3e4129801b0766 0x390407b80ed06ee 0x27c30880cb073e 0xd3c03940cb801a) (w 0x32c1588b5d01f2 0x32e006809f0c22 0x1a9c1f2822f00c9 0x390404f80cb0bd2)) (q (w 0x2c14006409f801a 0x3be149800c8197 0x3207bc3450019 0x83400641238696) (w 0x5e6720800c82cb 0x3207cc0f90019 0xcbc00640fb81f6 0x676195800c832f))) (q (q (w 0x320d7c3490019 0xcd400641b98662 0x70619b800c8377 0x320e7c3330019) (w 0xa5400641df8672 0x37e06f800c83cb 0x320fcc3470019 0xd3400641fb8652)) (q (w 0x856318800c841b 0x32112c5690019 0x25c4006406380c6 0x996190800c84b7) (w 0x32133cb990019 0x3094006426d8b82 0xa161ca800c84df 0x32149c3970019)))))))) (q (q (q (q (q (q (w 0x315400640f581ea 0xaa65f9800c852b 0x3215bc5cd0019 0x17a400642bb8ce6) (w 0xb0e2fa800c8583 0x32162c3b30019 0x18dc00642ff8c12 0xc861da800c8637)) (q (w 0x32193c3bd0019 0x280400643298a7a 0xcbe2eb800c8657 0x32198c3cd0019) (w 0x385c00643339a2e 0xcde4c8800c866b 0x3219cc35b0019 0x1a9c0064341996e))) (q (q (w 0xd1e1ed800c868b 0x321a4c3dd0019 0x1bc4006434b8e0e 0xd4e60a800c869b) (w 0x321acc3e30019 0x35c006435b8d5e 0x36e06d800c81af 0x321afc3e50019)) (q (w 0x197400643959caa 0xeae5b1800c872f 0x321d9ca370019 0x1b0400643b5906a) (w 0xf3636b800c877b 0x320dbc1b70019 0xea40064235846a 0xf6e21c800c8753)))) (q (q (q (w 0x321cfc39f0019 0x34ac00641e383c6 0xf8e203800c87bb 0x321f2c5b10019) (w 0x1c4006432d865a 0xffe209800c80e3 0x32203c4150019 0x2f4c006441195d2)) (q (w 0xf4e1e9800c8827 0x32104c2090019 0x12b4006441589b6 0x35606a800c882f) (w 0x3220ec69f0019 0x43400642bf857e 0x196032800c821b 0x32054c0a90019))) (q (q (w 0x2534006402d805a 0x1ce039800c883f 0x320a5c14b0019 0x6640064087810e) (w 0x360fe800c8333 0x7f61df84c50681 0x108e18881970eb1 0x1f1c23f82690d8d)) (q (w 0x21dc1838e6a84d3 0xfc2134c96104d2 0xb4c536430784e2 0x1e5c43e82e908fe) (w 0x6a43f3887910ae 0x27c286842305a7 0x17dc02483a087e3 0x108429a86ed1c8e))))) (q (q (q (q (w 0x28fc5fd875508ee 0x100c05981971626 0x215c3cb80c905d2 0x9b40de87e710f2) (w 0x37c21181a907e2 0xa5a1d0c09f0a1a 0x29c0fb42978092 0x1adc3aa88570f2e)) (q (w 0x1d426b875901da 0x7de04f850d010e 0x2cc3508297059d 0x205214bc68311ae) (w 0xa5c19d825306c6 0x11a214bc28b0d22 0x1ac4361888b131a 0xa5e05981bb052e))) (q (q (w 0x131448588ff0979 0xe7458d864d0842 0x184414b80ed0d7a 0x32417484030166) (w 0x1f9c43c88570f2e 0xe840fb81a905a6 0x27c01341f7813e 0x79406441f783ee)) (q (w 0x27e04f81f7052f 0x73618781cd0729 0x11fc3ce87d310ed 0x7de0d4811b127e) (w 0x1e5a169c1790191 0x1b0c46b87e70d42 0x2154330872e861f 0xc3c0fb87df0f1e)))) (q (q (q (w 0x108c02484210352 0xfb418383a717f6 0x65c0fd80ef0662 0x27c0bc850d05a6) (w 0x1f5c35e878685a7 0xc3e34888d706c6 0x1e3c44f800d1019 0xc3c369888f0fbe)) (q (w 0x9dc01282c50352 0x3b407c835f04a6 0x9de0dc81df0676 0x9dc07783ed06ed) (w 0x6f213bc2d3013e 0x32407783ed006e 0x27c10482d304ee 0x2d741a7839a806f))) (q (q (w 0x941a7832c8413 0x27c01b861516ba 0x94306809e804b 0x1c40ec82d8804b) (w 0xaec0dc83570552 0xf241a5837701a6 0x27c14b80cf02f2 0x28c40b4025804a)) (q (w 0xf6c0f4807c806f 0x9430c828502f2 0x38203ec0251092 0x27e0bc80710552) (w 0x379c23980190525 0x29a4053874c8033 0x62051c4770942 0x2fda051c0a300e2)))))) (q (q (q (q (q (w 0xe7c03983490a66 0x34c07680a281a7 0x1f401287dd1c06 0x34e0a78c0a8147) (w 0x242c363884b108e 0x52c326864712fe 0x943ee80a30352 0x3b402480728147)) (q (w 0x2122099c133026e 0x28e012878d0146 0x1f401286111bf9 0x18443c3407d8146) (w 0x1f442040a3857e 0x3394279407d804a 0x4cc050801908ee 0x1a3c0d48647120a))) (q (q (w 0xbbc0db800d0d0e 0x1e343ee884f1016 0x2104012807d0c2a 0x82403e80250c1a) (w 0x3603e81790c2a 0x206c3eb83151025 0x34012884880fb 0xd1401680fe801b)) (q (w 0x340128179026f 0x3600680250442 0x1ca012c0df00c9 0xfac540406580be) (w 0x20a0a7c0fb082e 0x107c6898e7f0142 0x2fec210805f07d6 0x3ec03284170352)))) (q (q (q (w 0x302c43c86150516 0x1084231892d0d8e 0x53c2ab87e705d2 0x105c0d485530192) (w 0x3407d80650a1a 0x3407d806510ae 0x6de02f8142829f 0x3ec0a781d98292)) (q (w 0x1a440af414f801a 0x397c40586d305de 0x78c4208179109e 0x194068805f186e) (w 0x3420b81a90116 0x57e0a78849029e 0x53c0f1c0651091 0x1c442441e9801a))) (q (q (w 0x3440b6805d028a 0x57c0a4814f03d2 0x53e0a78841001a 0x4c60a781310019) (w 0x19600680fb00c9 0x1d5443c84811b5d 0x107c30680a105d2 0x4c4032805f07d6)) (q (w 0x3407d84170352 0x78c00640659a5e 0xd0c387414f80ca 0x32e43a6415f8e5a) (w 0xa4c0df815f0f02 0x202c00d805f04a6 0x1f740bc861106ee 0x34430688491096))))) (q (q (w 0x105c0d48131029e 0x1944208065001a 0x53e07d81b680cb 0x57e0328149001a) (w 0x6de00681d900c9 0x122c00a81111b0d 0x9b4275819706d6 0x1740a280710a1a)) (w 0x57c0a4841702da 0x6dc068813100ca 0x1760af8841001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,33853797202363193859080249),(2,826975079292537839826751340558),(4,1761313),(6,126458870874158),(11,129207717257262),(12,1058464674117500974),(13,1277980),(14,1117021915708014773),(16,8855446067260836151329),(17,9150449838560012861473),(18,136901479981102),(19,15705309217),(20,72846451587902578569191574),(22,12282314909),(23,93695551297136765048111119),(25,14832845015),(26,6126015639875505131857889691025419),(27,5030631863955947519496639496962080),(29,8486511185786645037089),(31,833264898251276334),(32,1067473522639708310),(33,4169432573505733533710),(34,8486511185785705512993),(35,871584749322729904521200533533),(37,1085494515131858990),(40,9187559518181646008353),(43,129204227285038),(45,11806425149669825126432),(46,126458871070766),(47,10671480878),(48,123707273224246),(49,1507511),(51,123709487775768),(52,7969808679346279465096),(53,794823699591872109683300106262),(54,12214255649),(55,15054128486197919744025),(56,15771820078),(57,129202952192046),(58,120410953138230),(59,127006882013353),(60,8043730759781446647841),(61,106695673542748769691623438),(62,6937198172228675830880256253231135),(63,15705309377),(65,1544765462205054998),(66,1080969475833340048),(67,16107888752),(68,6937411096405271666903026296733718),(69,12215115830),(72,299615645461932316531676872738),(73,299610809205206487161423454240),(74,378348000310943754),(75,131957167497262),(79,71031070344374209823703086),(81,9187487441888393568286),(84,12282208411),(86,19647110820264355939172366),(100,1917106),(101,120409476645021),(102,1013430327111729306),(103,1581239),(104,10671595675),(105,911230266709099974320362020896),(106,1058466873409642653),(107,129203958825006),(108,15503909017),(109,12953428014),(111,11611234350),(114,8855256894083166642233),(119,1482931),(120,1400676114867347478),(121,9150643533480594161876),(122,95118091730990),(123,12953559221),(124,14698127515),(125,14698143899),(126,9150643533480996839638),(128,16926990828142991851642902),(129,1121523314097201198),(131,36573585108045337282740249),(132,16174948416),(133,32156202863227121072993496880998664564072807374874),(134,131957167808558),(135,4868347812305910135883642096189487),(137,4169428075403597389838),(139,886458763679773548573985464342),(140,8892371093803142553736),(141,103371643899066700337438802),(142,1117024664487215150),(143,36573585108057432514625561),(145,12685058205),(146,10671570977),(147,97020761604570819439550502),(152,136354878717998),(153,10552595981365210767382),(155,119859049742494),(156,8302021240248908120221),(157,61149295034321960945753504327458455586),(158,41376602795179631681776243646213005342),(159,8265006136766319755297),(165,86446866464004036719018015),(166,9187464954135685865625),(167,120407261962286),(169,864778000075456545),(172,108208011521560240110452774),(173,15201103523260148752416),(176,1008911880117485601),(178,15772000427),(179,34155733468816078933450784),(180,6937153601551558143637048504352823),(181,15503991002),(184,36573843430028458255114265),(187,16711868629),(188,15771983918),(194,9150598470542459920441),(195,12618117938603604238358),(198,66498041368780108440174737),(199,8855148803294063501345),(200,15054128497742993694752),(203,12013887643),(204,86446866464004035779485718),(205,4868347803238117938556428720988207),(206,12685041819),(210,247723820377620494),(211,6643925002),(212,1753174),(213,115456841883737),(214,34155733468828173024485390),(215,12953559197),(218,129208120254682),(220,12617924778),(221,12617859226),(222,12081004712),(224,103366039781530),(225,1008893188419813409),(227,1058472921193463978),(228,436899743470370833),(229,136355214319662),(230,136901479964718),(231,12617924762),(232,6308128999358263437759449114533935),(233,8302025743848803926161),(234,66196436693305051794628622),(237,127005875298350),(238,15503515694),(239,11946770586),(240,66196436950019579624816654),(242,1499315),(243,86743637538542289527496718),(245,19442231328228242143259605249863049250),(246,93696215596118192817561625),(248,101716906573991),(249,87421510402193),(250,981870490337943585),(251,6937198172229856566662895749570642),(252,12953559213),(253,12685041835),(254,120407060095051),(255,1117024664755691657),(259,163830185680906),(261,166029410197518),(262,12684992669),(263,15533198908101577072662),(264,8782563163055595568294474950107150),(265,128654404575279),(266,91582698169463164836765710),(270,123709487833233),(271,163834547757066),(273,986372984480718871),(274,12282282134),(275,1585320400517333021),(276,10551785333982039891993),(278,87971601793177),(280,704545),(281,129206173704365),(282,12282339469),(284,8855495625549374685325),(286,91280983579209279060885518),(287,130870020250286612505944086),(292,1058470170803470504),(293,96768433111086),(294,129208120033446),(295,11142914320168420458531),(296,93469629595694),(301,129205569691802),(305,9150296712868308394014),(306,129758144315438),(307,1080993118353178778),(308,22655951781149818549869243665967813703431325220895),(309,26296202859673312393682958),(310,16711958709),(311,120409141100703),(312,97318121644078),(313,6530359094367559606298),(314,103669853607938883508887577),(316,1022603459960624828984276213807),(321,12886073408),(322,129207784652846),(323,1085496718316347590),(326,168228769128466),(327,4888645092303966866536469631328282),(328,100617461899414),(329,129203757498414),(330,120960977617053),(331,1917111),(332,12618117929805699014681),(333,1121496924475826326),(334,36574286124867380379582496),(335,129208119722143),(336,12322825909438941159438),(337,129205502337088),(339,129208119271463),(341,1080950782457413665),(342,1441187618107949085),(343,1364621477110136854),(344,105563720744993),(345,5030572429837740257951814373261448),(346,1058469621919891486),(347,136354609963191),(348,66196436765371991681392654),(352,12617965738),(353,16376283319),(354,129207314866222),(355,129208120172694),(360,58488060295676678343869421210990542873),(362,19647258430245742634549270),(363,96722920871102612439957536),(365,66196436765371992688033823),(367,123709756268701),(368,747788327763751478406345515036),(372,128658296201287),(373,1012665177384107977171185975321),(377,1008911879848075288),(379,127558852591662),(381,103915459821614),(383,129205234229421),(384,5030631862445970836595770831593519),(387,11342585902),(388,4169401058205423108110),(389,8486367044206531452959),(391,8782758782368213235033796889542682),(392,124259512541362),(393,103915862712367),(396,1085494517078237230),(397,15168118967),(398,118207701319704),(400,1022418831782789166),(401,9150454350406313246865),(402,123709487824926),(403,129203757522990),(404,869295894964707473),(405,869295894763405457),(407,16644849847),(408,103365368561710),(409,10738720925),(410,869291496448434329),(411,118208171581593),(412,12953313437),(414,12987494234415002558496),(415,54103894787536067051593742),(416,120960977551517),(419,129205233991726),(420,129204562903086),(422,120960977551519),(423,9731956782),(424,106114953125934),(425,14698152095),(426,1040428282355720238),(428,15772024878),(429,12617965722),(430,8301854571868054609943),(435,117269494144196338226946082),(436,279803768724034196522601160718),(441,31131906138136776894832662),(443,11812552750),(444,15772475607),(445,3579060207450853728281),(446,3800466176179932749849),(447,1121523315976249390),(448,12618009843415447429145),(449,299607786041985620508739362830),(451,14430052505),(453,14228750536),(455,436896997509955606),(456,11806425149669288181789),(458,136901547188390),(459,12282183830),(460,101167351980078),(463,131957167767598),(465,130869429999517199419834399),(466,1013397337400287278),(468,12953493658),(469,132506923581613),(470,9150593953747551846433),(472,1589834994254544928),(473,120409141166239),(474,53801368229771473083162638),(477,65588690335122859691311184),(478,1499279),(480,74962256293718160435380270),(482,222653386473482),(485,120960977658010),(486,1630391),(488,594280740356571452454466150447),(489,465496586640511594948123082766),(490,224852409729034),(491,74961333740315296645193758),(493,12953493674),(494,120409476710557),(495,1824012830304206920),(496,8154384206473894936712),(497,8670834500340414627886),(498,136904835522726),(499,72542633375177580191539238),(500,11474419802734741610528),(502,132503232192558),(503,39881505067943283270760265088156033046),(505,31133418915257762749554702),(506,8855256894083166822423),(510,2398328957002448101393),(511,1117021910539894830),(512,100617260548239),(515,1116986176411992110),(516,34155733491334077338738720),(517,8264961083723387428887),(519,1013393482733314071),(520,12148097178),(521,120408470012063),(522,123709756686493),(523,14429708334),(524,127005002817582),(525,1040437628204556334),(526,123705729720470),(527,120407194779790),(531,968389379277144214),(533,14698586323),(534,14698602707),(537,26296202859679910470090783),(541,11806461178467179749408),(544,1364706691409035286),(546,12322934004626560901137),(547,1824012831176761416),(548,4169428079252425007121),(549,886437612163876186140134916160),(550,15503999127),(556,16442949781),(565,8782530966035846037480816169443342),(580,15052993577442018426905),(588,827016490278177953289029214272),(590,15052993577442018517068),(593,123709622419609),(603,123705662242846),(604,299615645461855733345564278798),(611,1916979),(617,1360184397399375886),(619,136354610241751),(625,122105197422654854925770786),(626,8486322008206566809616),(629,124259445424306),(630,129758144553130),(637,131957033476273),(640,1072086299564922611997169942559),(644,2900067),(645,15772475619),(646,15705358563),(647,16376414386),(648,16376414418),(649,16376283314),(652,134155586912434),(655,1917109),(656,119311441690777),(659,9150666051479267647654),(660,869282149592907921),(664,1040432681274703918),(665,15235440819),(667,1117024664621293736),(669,1044962120432017454),(672,12987052816778588848157),(681,124259512524954),(682,297137347494716231541116469282),(683,136354610184402),(687,36573806464460724954718233),(689,864776896872423488),(690,1117024664621465800),(693,1117020816129196200),(694,1117024664621220008),(699,1117021915708031186),(702,14832836817),(704,129208187412678),(712,131957301805228),(714,36574175471427282517884953),(715,136903761952921),(716,118210386190400),(720,963870386419859479),(721,14508844018487257410486286),(722,132505379938449),(726,1035913683047817277),(729,981890282487414817),(738,129208120189132),(741,614090803705659089028242792512),(744,136354609922226),(745,136355885252788),(748,15772483815),(749,14698610903),(757,886440030384621453999480692766),(773,120411020517526),(784,30225064181457168097361938),(787,15089887040847405711394),(788,3837386685927330725902),(790,3514655),(791,3547439),(794,120410952908950),(800,123709286916241),(801,3416349),(803,3383583),(807,34155733405747540530479118),(810,14647165183078376472610),(811,871584749544235018415329902624),(813,3186983),(817,129207717552343),(820,3350827),(821,10551974489564368805902),(823,3481903),(826,8855495621703097540762),(829,36574175471427285001371728),(833,3547447),(840,3547457),(842,36573843403009611417452576),(843,7084369466306188484638),(844,127243907094936548807204902),(848,10551929453568162258958),(859,136903896260761),(861,9150296712869919252510),(862,10551929453568162258970),(881,279794095952431733781381193750),(884,96718529974000387191210001),(887,34155733468806181718056982),(896,127008291610774),(900,123709756727449),(905,118211795427478),(906,14206428078128464511811598),(907,792352958149339777467081490464),(917,26296202859679909463449626),(924,14698602639),(928,9150449851753615007760),(940,128657559052442),(953,106115288629401),(960,10671562897),(980,549912921612689062071761653171611609776142),(984,1040455772965273766),(989,9150593972440189042721),(995,12987052816778589241376),(997,13577312604388730609711),(999,34155991763780352531103776),(1005,13208332681419566800943),(1064,1080969473349263407),(1091,1771099121151472033814),(1095,106394622413788640529014816),(1097,3383655),(1102,9150621011627119288416),(1103,9150593972441799458873),(1104,2941215),(1107,3449209),(1113,3383599),(1116,1035914782559297551),(1124,3481959),(1131,3547423),(1133,11142297321521979711530),(1136,11806425149669892284448),(1137,26296534923593984359268377),(1138,13208337187767973240879),(1144,11437526296992653131814),(1147,36574175493949131160223792),(1150,1013416029701980302),(1151,1504313883556061254),(1152,19647258394216945615552526),(1154,3514721),(1156,1445708812874547232),(1157,3481935),(1158,3514703),(1160,3449143),(1164,1445681871819423758),(1165,3383607),(1167,2629943),(1168,19647073926779507122053142),(1169,2810167),(1170,96768432914478),(1171,3449175),(1172,2810143),(1174,3383639),(1177,12282306713),(1180,116560246309013),(1181,819741997224288271),(1183,9150593984536427307062),(1189,1589806406616612896),(1194,19647258394225192422604814),(1195,3383631),(1200,131956428898385),(1201,10738720922),(1203,26599578080260235488075790),(1209,128653329965117),(1210,13208413754460270542886),(1211,19647110820264355939139598),(1213,14508844000472858901004302),(1215,3481969),(1216,1914091971019407408),(1219,1040455771018895529),(1227,1035947773276839975),(1236,13872496542762679066649),(1238,1117021363333701687),(1239,19647258394225192691040270),(1242,1116992773347090489),(1244,13208332681418425950255),(1245,1400676665629884454),(1250,886440030384621484789832400926),(1252,36572404390318332344270870),(1261,8486213926217247629345),(1263,91819892490382),(1265,3449191),(1271,120410617782426),(1279,11812397102),(1281,31435871654542306642878486),(1287,34156139337732941200875552),(1292,15089887047995372142626),(1293,109412078534798),(1295,36572404367797585294180384),(1296,19647110851799450076315670),(1300,824246703410585742),(1305,16926990841650492131688462),(1306,1441187618644819997),(1311,29319698144468883111936022),(1312,1080963972637270070),(1314,29319698112917294823981070),(1325,1585329197751697440),(1326,10551929449170115747865),(1331,26599578134303431016497166),(1337,136355885252797),(1340,299615645461891771489036132384),(1343,4169297444625050714129),(1344,1117015867252736089),(1346,129204025581643),(1351,1058466873409683661),(1353,127008761258153),(1354,3514711),(1356,436897546729095197),(1358,14497276114),(1363,542278793642921171429886263318),(1364,1058469622188753101),(1365,87971601793039),(1369,136901480038553),(1392,11806353092076122865689),(1395,972895730301067417),(1400,1085496717980950733),(1407,127008761258150),(1408,123707272855606),(1411,66498484158208914712928410),(1424,1008893188151312417),(1434,1080969470195408960),(1444,8855495625552462184620),(1449,4169401058205691543566),(1454,1008911880251637793),(1458,67707852753721205614714937),(1459,1080949679992610877),(1460,1008893188419747873),(1462,118761685827751),(1463,571996609764109550677930729494),(1466,864795044317896860),(1477,981884784525697047),(1478,11031603344631304355874),(1479,11806425149670160719904),(1480,19647258394225192691089440),(1482,279794095989347741577211330592),(1483,8855495625552529277082),(1485,15503999119),(1490,8486511180284925698087),(1491,86871082655759),(1493,1657386792259026961),(1494,12323433926726932578318),(1499,1058469622188712090),(1501,1585320401054203933),(1504,26296202859679909463449614),(1505,1504264404458881038),(1506,12322888965331752198158),(1507,864777994169081871),(1518,1035914781552861214),(1527,1035945574924869696),(1531,14430126223),(1533,128657559011482),(1540,1013397337601654926),(1541,1585329197751664672),(1545,1117012564556652633),(1547,9150634525731381903510),(1558,1035927975692394550),(1559,53199082463666751791022216),(1563,123159933321309),(1580,31133049948863736691679246),(1585,129208119705630),(1588,1288055334031802390),(1592,1288055334098952214),(1594,12322888965331752443921),(1602,9150666051479267508390),(1608,1080993118353195178),(1618,124806650757288),(1626,1932106369059225632),(1628,26296534901072137126412313),(1630,13023865240132715405329),(1634,57128054056024804384047118),(1639,8782877617357913024862267493269518),(1649,7084369463005371957271),(1650,4464530948985931104288),(1658,963870386016215063),(1659,69518842685763405895426071),(1660,1053965470992179231),(1663,4665429632826924035383116312084502),(1664,9150620988537844391975),(1668,34155733486820580227538966),(1670,12322888959833321889823),(1671,11437373169657520111647),(1673,1116998272919207993),(1674,96722920708922994317451296),(1681,1008893184392421391),(1687,15436873824),(1690,11143175519600959127590),(1691,1008911880117420065),(1695,113643491624268673533354039),(1697,107295856132375647535620130),(1702,9187311809207024689182),(1712,9150449851754554531870),(1715,1008911880251703329),(1720,1080990361923018823),(1725,31133086873872682381991961),(1726,1080949679992873053),(1728,119856431489039),(1729,11142914404287569584166),(1730,1080950778497736734),(1741,16926990828142991851642905),(1743,12322934004627232448526),(1754,7490076195850933231630),(1764,8855473083357954695207),(1767,108505556931442743001415728),(1769,34154552733070276633559054),(1773,544759809774612344493396189198),(1776,123705729687694),(1779,14497276047),(1780,9150666030035837517881),(1785,299615645461810701747874029590),(1787,571996609764109550677863374870),(1791,34155733486824979280683033),(1796,16926990787607296603275286),(1798,11806425149670160793647),(1802,96723215973969593341706272),(1807,34155733486830477375823897),(1817,11142342363015744405542),(1820,1080950779504091151),(1822,2398324455051618361358),(1823,279800745413397015364444094489),(1827,26297162157928485549760526),(1829,8486511167094544711713),(1830,819734300642762767),(1833,12618009843414642122777),(1839,12987052816778924843040),(1847,36574175471417937675730958),(1850,26297162157928486757777430),(1854,8486186877130685997079),(1855,103371643899063401802555474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573631 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f4032c22f06ed 0xe6401283050582 0x34098805d039a 0x134421584be801b) (w 0x3421680cc804b 0xe7c299841480bb 0xd4411783ed07c6 0xd1c20880110496)) (q (w 0x340bc80730692 0x9440f781bc819b 0x3d620880f5124a 0x143a088c90b0931) (w 0x940e7813194e6 0x57e00680cd0a1a 0x1f9c723804d0e69 0x6f4183879705d2))) (q (q (w 0x2fec210815f01de 0x1740d480cd01be 0x57e2428966809b 0x1f9c05989c91029) (w 0xa2c19d86170f2e 0x13420381df0376 0x3402e81a9019a 0x17630b800c809b)) (q (w 0x1f5c03082ad0ec5 0x4c60fd813082db 0x62e073818b1271 0x6de0bc804d1091) (w 0x6dc03980110495 0xe0c088864c839b 0x2fdc0d4878d0296 0x2dd40de806104e2)))) (q (q (q (w 0x14cc30b81cd045e 0x340398049073e 0x77c2088407009a 0x21240db81bb0676) (w 0x1360068613009a 0x1f5a088c19d0191 0x168468982d51c12 0x6740ca809e833b)) (q (w 0xaf419381bf0016 0xcec1178357010a 0x15c13881bc813f 0x67653f874080af) (w 0x12415183bf015a 0x6f42c880d704ca 0x1af472640ad81de 0x2fbc22541b7826a))) (q (q (w 0xc3c37383631036 0x67439541cd8352 0x6dc323868702da 0x15c0568233077e) (w 0xa2c07785331552 0x94c0bc809f0372 0xb140d48037073e 0x2b62a28dce813f)) (q (w 0x1e742f586970f0e 0xdc0d4809f0f2a 0xe7c04b8505058a 0x3407c837704a6) (w 0x25e0bc804d01da 0x1a1c1498e150545 0x4cc7048647037e 0x126c3c68d13081e))))) (q (q (q (q (w 0x3fc038801900c2 0x3430b835904a6 0x6604b804d01da 0x3bc02b84450e59) (w 0x211c0e6833b0372 0x1934323890b0d0e 0xdc0d481790296 0xd643ee878d04a6)) (q (w 0xa14282801900ba 0x6602680ed012e 0x2e003800b0525 0x6600686130031) (w 0x6401bc1970191 0x26b43954097809a 0x4440dc828b0fce 0x25c02e81a901da))) (q (q (w 0x13400c850d09ae 0x6442480190f2e 0xac41ed83508033 0x6406680f906ee) (w 0x26ec167404d82f2 0x1cb41c98042812f 0x6fc125825300ae 0x211c4258545012e)) (q (w 0xa2c0bc806d0462 0x10c059878c8087 0x12414285050c26 0xffc03983490822) (w 0x640368231001a 0x54a021c04d02f2 0xc8465280e104e2 0x5240918115041a)))) (q (q (q (w 0x3bc02b85b280e7 0x2c1bb80730372 0xa1430b82b100e2 0x340bc804d0086) (w 0x2c1c1e3400b8032 0xba41fb40438262 0x11dc08d86bf1216 0xf1c02483d90a06)) (q (w 0x10841df804301ea 0x9426a84150682 0x14341188149001a 0x64005805d0562) (w 0x2122021c00b1092 0x10c02e82b101f2 0x6ea005c0190016 0x2a00cc33b0406))) (q (q (w 0x107a005c00d0c1e 0xa62021c0a100be 0xba43aa828b0106 0x61402180c910fa) (w 0x334045814f02fe 0x105c0d4800d01f6 0x23240ac40438016 0x6e414582c90cfe)) (q (w 0x35c0bc828905f6 0x344c3098293037e 0x1c41d288fd1812 0xa14282837700be) (w 0x2c00681790116 0x10c424400b8086 0x5a440d400b8016 0x1361a480c88087)))))) (q (q (q (q (q (w 0x2e006860f0015 0xa5c00580170019 0x2fec424400b8016 0x5e4005811d0a66) (w 0x1940dd400d809a 0x4c03b4017801a 0x3bc00b81bd06aa 0x2c00680f5009a)) (q (w 0x5e177826a801b 0x12e02580130631 0x32400581fb0662 0x92a026c00d02f2) (w 0x13420883ed03ba 0x5e401b800b001a 0x15e2d582f6809b 0xddc0ee82510026))) (q (q (w 0xf6c06d81bc80bb 0x1f9a032c00b0836 0x344c2d087971466 0x62c07440718092) (w 0x6e4145861900e2 0x15b41178de7070a 0x14fc652831f09f6 0x4c003808500ee)) (q (w 0xddc128834f001e 0x13403281dd023a 0x3a2038c00b021a 0x1dc29f831f09f6) (w 0x4c0038153010a 0x774128834f001e 0x2c038814906ee 0x2a003c04d00ca)))) (q (q (q (w 0x1e026800700ba 0xf0429389870a61 0x142c14b404d83b6 0x1360058007009a) (w 0x8941e6805713fd 0x2c00381db009a 0x2fec29980c8800f 0x37c0de837f1092)) (q (w 0x136005810d000e 0x92c081822f1949 0x3d40ee80131736 0x2c003804d0376) (w 0x2c0868036809b 0x167c16b4057809a 0x1934323897f0d0e 0x1740db879680bb))) (q (q (w 0x379c0d4884901f2 0xbdc4b085430bde 0x9441298013069e 0x3b402b81dd06ee) (w 0x1c308860f009a 0x28a026c00b021a 0x1844307804d19f2 0x147c005810d000e)) (q (w 0x1c306800b021a 0x4c1f2853a809b 0x1c1ca8305007e 0x1e005804d03b6) (w 0x4e08680370831 0x36003800b001a 0x6f4081805f1435 0x37c003800b001a))))) (q (q (q (q (w 0x1064005810d0a3e 0x1c00980070016 0x12c0de400d8016 0x1064006800b01be) (w 0x72c28f800b000e 0x1e005800d0c1a 0x97c12188db1171 0x362018e6e8017)) (q (w 0x4e10d8b8d1a69 0x11a201bc20303bd 0x4c5c7403f822e 0x4e12f805b1c66) (w 0x243448286f501a5 0x68c12787a48097 0x193c1e78488809b 0x1d9a02bcdff0dde))) (q (q (w 0xd043b14047808e 0x296c26783bf098a 0x16e36986b11786 0xd8202fc0551ba5) (w 0x95412c82d11432 0x1a1c363806580de 0xf1432d803480e3 0x82c12c84e306ce)) (q (w 0x31c44948186806b 0x2341c9800480e7 0x145c3e58864800b 0x8340e040778a2a) (w 0x120451f408382ca 0x1d1c6718b35010b 0x23622e880d17de 0x25e3478cb51749)))) (q (q (q (w 0x27e2098cc5039d 0x97c5c780971721 0x1d5c1c8873c812f 0x9ba051cd1505da) (w 0x2e3c121833b0406 0xfa066c6910c5e 0x1640a140d38726 0x112440b40598306)) (q (w 0x6a43eb88130e4e 0x204c053837281af 0x36e3a387870fae 0x97c06fc05512ed) (w 0x284076839681c3 0x1540038c71026a 0x57c40440f5800e 0x1d1c5f7881b178e))) (q (q (w 0x157c43940ff8f0e 0xed444087571076 0x40e00381e500aa 0x20343a38b3506f5) (w 0x4462d080e0821b 0x1a844bb864700e1 0x1d5c43287b30fd2 0x6a40888e3910b2)) (q (w 0x4ec27641118b42 0x80c10d82a512fe 0x168c480864d0342 0x148c02a8c71110e) (w 0x39408ac00704be 0x318c003810d0222 0x359c1bc85a10352 0x432072c5d50c1a))))))) (q (q (q (q (q (q (w 0x4366b381a90222 0x664088c20f0c95 0x45e63187d71036 0x4760de855d0bb1) (w 0x7628583ab003a 0x74210805514cd 0x3946898a81021a 0x6a463180071ace)) (q (w 0x1fa2072c3790b42 0x192c12f8881041e 0x1c02a8c7112ee 0x74a086cc63022e) (w 0x135406a85530b8a 0x524158815301f2 0x43208bc1b50a16 0x183c68981170c26))) (q (q (w 0xde40d485a101ca 0x265c02d8ba481cb 0x1a4402a8dd319ee 0x1e3208bc0e111c2) (w 0x241408b878f067a 0x39406d88e10d1e 0x45e0438d67000e 0x158c40580f90795)) (q (w 0x1f5c3a38dff098a 0x21c0038787101a 0x265c0ad8ba48247 0x1c63888870c8e) (w 0x182c15c8b648267 0x4cc0508b8b085a 0x21c003805504be 0x1cfc17687828277)))) (q (q (q (w 0x45c091813b0297 0x1ba08bcd6701ca 0x1c5436382190c4e 0x29c0e2864719fe) (w 0x36c33582f105ce 0x1f5c3a38bc71026 0x1e1c3d2880f101a 0x217c03241239ace)) (q (w 0x4045d281c50ea6 0x1b1c343805512ee 0x1d0a09dcc710c8e 0x4ec3f087df00ca) (w 0x19bc34386c70416 0x25dc638864d0c8e 0x2a6439e406580aa 0x182c31a847701f2))) (q (q (w 0x284053874f0e9a 0x4ec03a8b8a8277 0x1c209dc00700ca 0x53e49082cd1236) (w 0xa2c13c85050621 0x246c3c682c9085a 0x7143c8877f00e2 0x14c1ea4153800e)) (q (w 0x22cc482824500de 0x54c1b286870d1e 0x1e540e2814f014a 0x1e4439f878f0f06) (w 0x1be003813b0efe 0x45c037860d1369 0x1c07281231ace 0x196032800680df))))) (q (q (q (q (w 0x1e0c3ca81c5029d 0x1dfc3c8873f0f1e 0x1d4a032c00700ca 0x244400382ed01a6) (w 0x1f9208bc9e3124e 0x45c3ef874306fa 0x52c0038c710c96 0x1bc0d485a100ca)) (q (w 0x3940038d670246 0x1884000820680cb 0x244432a82cf0cca 0x33fc32587150432) (w 0xd741738229038a 0x2f1c40980db05e2 0x1e9440787d70e8e 0x1d8a000c0070f0e))) (q (q (w 0x3722037c061146a 0x1a1c03781010c26 0x1be63880e10c8e 0x33d406dc0750fb9) (w 0x4003806f06ba 0x12da037c0e500ca 0x386003892104be 0x71407082b50b41)) (q (w 0x1bc39f87830f2a 0x3940328001000e 0x1bc30789b480df 0x603280e50002) (w 0x1d1c40982750085 0x37cc309819a8087 0x10c4ed83931406 0x16843078d130046)))) (q (q (q (w 0x4004823100da 0x600380e500ca 0x196285831b00c5 0x10b406383cd08e9) (w 0xfcc404880b00df 0x20343a38bc71026 0x403280070f0e 0x1dc403840c79ace)) (q (w 0xd6c054876f0e7a 0x28d41b083650676 0x19bc10586470d0e 0x1c02a80f50c9a) (w 0x1e32038c06305c6 0x18343ce406f80de 0x12040b3811f0f32 0x1bc3c540e1800e))) (q (q (w 0x1be3c7873f01c2 0x1c403782e300c5 0x1be0008d67018e 0x202c331860f01fd) (w 0x4032800700de 0x21c307810280e3 0x1a1c03182e311c2 0x31e00380f50c8e)) (q (w 0x183c3ce86bb14f1 0x1e5400383250f16 0x386309879900ca 0x31c070860f04c5) (w 0x1bc309806500e2 0x15d409840718002 0x13541ad80250982 0x4016880b0152)))))) (q (q (q (q (q (w 0x1c403782b10c1e 0xe5c0508088818f 0x2a43a68927121a 0x97c121866d0ce2) (w 0x1c02a81550eae 0xb410182310292 0x18043488e0c8113 0x15142f288f70e1a)) (q (w 0x1e6413186bb04be 0x31c4ed83930112 0x8c4158860f0046 0x194037861300e2) (w 0x2054000c0070002 0x1be26386e28047 0x3243aa828b1c79 0x400380550fce))) (q (q (w 0x43cb40238046 0x600082970046 0x8e07d80c30c69 0x277a038c5990001) (w 0x202c12680fb0546 0x338c0468a3f071a 0x1d1c03881a90902 0x2034000860d166a)) (q (w 0x34415181428113 0x4044814902c2 0x23606881248113 0x22440a40a982c2) (w 0xb3415385e48113 0x1b0c49686830e06 0x142c6fb838d1ca6 0x10c40a80c38902)))) (q (q (q (w 0x338c0448d131036 0x1c40680710352 0x183c038c7d70e8e 0x151410e83e68113) (w 0x8c0da8813038a 0x107a063c817000e 0x6d428582a3089a 0x1c06381a90086)) (q (w 0x206c03887d70002 0x205403886130112 0x3ec06083968087 0x10c000880b00e3) (w 0x226262834c8087 0x265c3a689210fb9 0x97c00480a1018f 0x77c0248cc481c3))) (q (q (w 0x3960038147039e 0x1d344208e1f0fb9 0x4aa07fc0d1186e 0x594189819f0472) (w 0x3bc04e826703e6 0x50421380e50a66 0x21c12f81770012 0x8c01980070086)) (q (w 0x1c07080ff0002 0x8c1bc80870086 0x2a4c0de40e18002 0x154c1e181650716) (w 0x142c5cb826704da 0x1c20480968207 0x48e0b782f2812f 0x104c1018043012e))))) (q (q (q (q (w 0x25e00083b30676 0x2e9417682af1c65 0x80c04b874f0fbe 0x10c00080070826) (w 0x1b8c6168a3e812f 0x28a095c4030902 0x2e540ba81170d16 0x1d4c22481c50e36)) (q (w 0x6a4003812b0e86 0x1d3c37187de8147 0x49400781430146 0x1c02180970516) (w 0x25e050800101f6 0x49408bc2ed029d 0x1d5c43287b31b92 0x28404b87e910b2))) (q (q (w 0x407d8043000e 0x28c1508c0a812f 0x1b4c35881a90806 0x1c0a4825f019a) (w 0x1d3c71f87de8147 0x97c072828b0146 0x107c02481a9000e 0x28e07d81410292)) (q (w 0x1ecc1fa8dc9022d 0x1fa442c875710ca 0x25c0a081490146 0x3ec0d48043000e) (w 0x38407d81030002 0x15842ec40978002 0x142c1368165037a 0x31a051c50b038e)))) (q (q (q (w 0x10c091800704be 0x316473e40c79082 0x12420584030fba 0x97c06380a1028e) (w 0x212c0218001000e 0x31c07f884a818f 0x3840d480970146 0x186400380430002)) (q (w 0x212407d8758812f 0x1f9a063c0970002 0x1d54240816705da 0x4054887910ae) (w 0x6a40038043012e 0x31e3068097818e 0x1d344278c13020d 0x8c42080230012))) (q (q (w 0x31c68980430002 0xe2c2ad85d881c3 0x142c07d855315e2 0x13ac077811c81cb) (w 0x39628583ab01ca 0x39fa049c0930eb5 0x155c3408421152a 0x15d414585530596)) (q (w 0x2b8419d826f0766 0x24c055806b154e 0xe4c0e8406b81f6 0x1d3c42e885503da) (w 0x48c0354093800e 0x6a468980430126 0x31c07080e51502 0x1fb2035c001012e)))))))) (q (q (q (q (q (q (q (w 0x1b43a187df023e 0x2a040d4804300d6 0xb32035c0c701c2 0x211c3a680ab01e2) (w 0x6a46898007132e 0x31c07080e51502 0x22c0358001012e 0x47c3aa406b8002)) (q (w 0x6a4540885710fa 0x1ac05480c70086 0x27a035c00101c2 0xb3414584e5009e) (w 0x25e07d80070596 0x2ac3a984490e35 0x183c035409f87ea 0x1d3412f8cb88153))) (q (q (w 0x107a063c84b132e 0x142c57f80150022 0x3ec0128bb70716 0x385448f809681c3) (w 0x344c0218851013e 0x3ec02c80070002 0x2a407080230352 0x1ac309800100d6)) (q (w 0xc40d3815880b3 0x24841208dd3014a 0x1a1c4598893132e 0x6d4043825f11c2) (w 0x10c0338613000e 0x1640548d1300d6 0x184c06380068063 0x1640da80310352)))) (q (q (q (w 0xd4a018c06b0086 0x15140b840598292 0x8c44258847109e 0x1aa04bcd130e9a) (w 0x1640da80970c26 0x2a403580010062 0x238a018c0010116 0x10c263875512e6)) (q (w 0x3ec16f81a9024a 0x1f9c03580010062 0x28403740978062 0x19c03a80870c6a) (w 0x4940358043012e 0x407d80070062 0x2122033c06b0c26 0x2018c0670062))) (q (q (w 0x2102033c03100e2 0x1a3c482884b14b6 0x3441718c371a2a 0x794003839705ba) (w 0x4021803100ce 0x4fc01880010182 0x2102033c0310002 0x2db423b806b9532)) (q (w 0xe5c06883cd0036 0x4bc06283d7044a 0x6a037c07103ca 0xb7406882e300d6) (w 0x1bc54080c1072e 0x40f2860d00e2 0x19e01880670086 0x60c34388b31b05))))) (q (q (q (q (w 0x6fc17181451a2a 0x89420e82dd0802 0x1c0f280710182 0x19c01880430002) (w 0x19e30980668087 0x52406083bd0289 0x401880670086 0x1e5416d88548003)) (q (w 0x1bbc42e4031800e 0x1bbc3ab40439102 0x348c4b340678e9e 0x37dc17a838d0186) (w 0x1ae2858c63000e 0x1ac3f486ef0fbd 0x1684540804300ce 0x18541bc86170352))) (q (q (w 0x33c003861118c6 0xb6c18e40438002 0x1ae308800080cf 0x694089825705d5) (w 0x1540998d9b00ae 0x227405380070806 0x8fc373852d0a2a 0x19c00381c5014e)) (q (w 0x10b401884d70a0a 0x21c0038043019e 0x15e03580010c2a 0x265c42782f50201) (w 0x15c3a68007014e 0x4067804300d6 0x1e742ca878e80af 0x10c02b873f0f2a)))) (q (q (q (w 0x1ac0008615010e 0x15e00080cf01b6 0x249c24083ef1ca5 0x2152033ca5d0c96) (w 0x249c4f1806701a6 0x1c52e864b1222 0x376a037c1a900cf 0x1d3c02a8d09098a)) (q (w 0x1c03787570ea6 0x19c3a6406f8352 0x212033c1a900de 0x1cfc5ee878f1b0a) (w 0x1f941f987de80df 0x19c038c93b0e86 0x6a4003860d00de 0x406780570b42))) (q (q (w 0x17ec4d440678086 0x21dc45386c71cbe 0x35ec325864710aa 0x1d3a037c00714ba) (w 0x1bc3ad875300e6 0x9d4729406f800e 0x2f743ca879d0f1e 0x1be003806f0e7e)) (q (w 0x2a0403780710f05 0x15c0d485a100ce 0x10c00080cf000e 0x2021c0010c2e) (w 0xcfc3aa40578c2e 0x1c02a887d0192 0x33c03580430fce 0x10e02187970002)))))) (q (q (q (q (q (w 0x210417a80ab0185 0x6a420f884f0e9a 0x142c1bc8b9b089a 0xbd4247869480cf) (w 0x1d3461b88410a8a 0x18544258847109e 0x19c00083390046 0x1cca037c04300d6)) (q (w 0x12402781430302 0xe02024c87316a6 0xa2c21082cf1246 0x2ac2a985d10aae) (w 0x9bc1b6896280e3 0x3ec1d480710aea 0x40038049038a 0x3ec0558aa7077e))) (q (q (w 0x6a403386150086 0x1ac0378a810002 0x28429440498086 0x24b463a84670e36) (w 0xe4c2a086c712ae 0x1243ad87530e7a 0x6a40338339000e 0x1ac0378a810002)) (q (w 0x24a024c04301f6 0x1243a7885d05ea 0x2a040d4804300ce 0x7b2024c06b00de) (w 0x1d3461b884107d2 0x6a40248847109e 0xce4003806700de 0x1fc03580010086)))) (q (q (q (w 0x12600086170002 0x10a00cc0ed0031 0x12400080cf0116 0xf0c0eb87b08087) (w 0x3bc33a81bd0aa6 0x142c00083dd01f2 0x2d241c480f28093 0x10c004850b0092)) (q (w 0x155c25a818c8093 0x19d42ba8553013a 0xf7406580f901de 0x1d32033c1af0c2a) (w 0xc04033878d06fa 0x8c400380491c96 0x18441918615019e 0x402181c31642))) (q (q (w 0x215c0ab87548093 0x185c02180490f2e 0x52414f40498002 0x1d32033c0490086) (w 0x185400d830102c6 0xce411880070c22 0x33c021804900b2 0x602b80670002)) (q (w 0x212402480590085 0x97c4bd40018002 0x20345d28d2310b2 0x158c68440438f1e) (w 0x1a8445089b88093 0x1e6471c8d7110e6 0x14241728d4280af 0x193202cc26b12f6))))) (q (q (q (q (w 0x19e0cc84031302 0x12e37288930095 0x219402b80b300b1 0x205c71c87b31b92) (w 0x35202bc0070f32 0x84402d405989b2 0x1f5c3ef87e91276 0x202dc7a10fc2)) (q (w 0x244401f406b8d6e 0x8fc32586c30dce 0x2f1c4098bef0d42 0x221a037c0b3000e) (w 0x97c06f82ef1a02 0x206c039881280e3 0x37c0f585e2810b 0xbbc23f83831a7e))) (q (q (w 0x1540d2838f10ee 0x2cc638864b114e 0x40400184668127 0x24c0e2839311ca) (w 0x7dc21081d507f6 0x31c4325892713c6 0x6a4059800700aa 0xec414e4003810a)) (q (w 0x4d2042cce509e6 0x235c4ab8005800a 0x26ba049c6d30d8e 0x12440b4097840a) (w 0x2d9c0858bba8093 0x1dc08a82d71afa 0x12600380491a2a 0x124406839110b1)))) (q (q (q (w 0x19bc34386c7009a 0x1934323864312fe 0x1c05986bd0c92 0x3b407c805b0036) (w 0x17540038c630206 0x1552024c06b0352 0x168c62c809d8436 0xe3c03381a51202)) (q (w 0x97c05980550806 0xbc35e406785ca 0x1c323891b005f 0x1274279409f8166) (w 0x37a052c6031432 0x1bc021825f00ce 0x175400380b300ae 0x1c02d80438352))) (q (q (w 0x2e4202dc04900d6 0x19a450c8a0f043e 0x1b6c36e8053088e 0x142462c85470a92) (w 0x12c3ed825f11ca 0x1e543cc8d85038a 0x1e443c387830f1e 0x6a4024805b0efe)) (q (w 0x12630c800700d6 0x16e26789090721 0x19e53384210039 0x20345e3881b08fe) (w 0x1be0d48c63000e 0x11a41c5838d050d 0x192c210842b124e 0x1c02a8c7103aa))))))) (q (q (q (q (q (q (w 0x212053c50b15e2 0x11e4279408588fe 0x2943d4844707be 0xfec0f386470d8e) (w 0x1edc02a8c71071e 0x119a052c0b310da 0x2dbc1d1838d0d86 0x2a605982ef08fe)) (q (w 0x1c05480a5014d 0x296059850b0c1a 0x217469181110d41 0x2cc03780a5113e) (w 0xde40d48c63000e 0x318a037c0490c1a 0xd2033c1a900ce 0x214317850105f2))) (q (q (w 0xd63e38a450da6 0x7c21581190715 0xfe42028723003a 0x24fc03380af006a) (w 0x1f5c3ef87ed1276 0x6a403787a10fc2 0x142c1bc80fd15e2 0x4003852318c6)) (q (w 0xa3a00ec0490c1a 0x15f42e981b30ad6 0x80c0cb8a8f0a26 0x104014852101da) (w 0x2a741c386350e26 0x1834000842d017a 0xc6974035800e 0xe0d480070166)))) (q (q (q (w 0xf543138255012d 0x64417e82f91432 0x1cc0578093010a 0x1f7c3f687e51276) (w 0xc3d087e10fae 0x1c2c980350352 0xe024860d003a 0x18d454c80f90eb9)) (q (w 0x6a421680bd0356 0x35843c7879d010a 0x183400080030f0e 0x2acc00040038092) (w 0xd630c801d83ca 0x21432380f50f39 0x42438b86871a5e 0x29cc1c2856b0b5e))) (q (q (w 0x8bc0d484bb0586 0x162417f80290af6 0xe5c652823502ca 0x24cc19782e30606) (w 0x183403280630176 0xe0008003006a 0x265c52d860312a9 0x97c02a840300f6)) (q (w 0x202c00084a1000e 0xa63c68841010e 0x28a020c0430fb9 0xc01440438006) (w 0xc02040298086 0xba014c0290086 0x19b433889110c5a 0x1e32017c0b3000e))))) (q (q (q (q (w 0x202a014c0030052 0xbbc42740418006 0xde40d480b3021a 0xc0148c630082) (w 0x49a020c0030fba 0x23844cb88470a8a 0x202c003884f05de 0xa4020884b0fba)) (q (w 0x1834014c0350006 0x11fc02a8066806b 0xc0038841109e 0x2cc0d480350052) (w 0xc3ee83790352 0x162413e85ae8083 0xe2a021cc17037a 0x1260008713070e))) (q (q (w 0x10ec12380190269 0x1a64345866d0c96 0x1242c385af0a86 0x169402a88470502) (w 0x408080a10e26 0x265c17783fd0e5a 0x8542694019800e 0x12400385870b5e)) (q (w 0x6460b804301de 0x1cb405087130b4a 0x265c1fe80550202 0x1c42782ef0002) (w 0x213c03988468033 0x10e0d480b31082 0x1c40587dd0032 0xd402080290006)))) (q (q (q (w 0x4da00cc0030f1a 0xc0c18d8ca502ca 0xc0008063061a 0x6630780038032) (w 0x2cc003807100ad 0x8f41538baa8053 0x205c003872710a2 0x129c2e58466806b)) (q (w 0x65422680e908ee 0x142c00081ff006a 0x25fc33783790352 0x31c4325864d124e) (w 0x2cc0868bc705c6 0xde40d480070fae 0xd600186130032 0x43417781151bd1))) (q (q (w 0x3242020c0190166 0x6fc1018c850362 0x97c1a18955135e 0x1843f4893b0ec6) (w 0x6a430980350082 0xc003850b06f2 0x1c2400040358032 0x1a8445088e48083)) (q (w 0x205c2a280410352 0x184c00387d71026 0x6440d8003178e 0xa2024c007006a) (w 0x191c00240298c26 0x240423586870d62 0x2c041a1825f0722 0x1843f2893b0ec6)))))) (q (q (q (q (q (w 0x1c01487a10fc2 0xd402480410352 0x202c002c0190006 0x213c177805e8053) (w 0x1c3098087132e 0x213c02a8016806b 0x1c01a81a9132e 0x640018005036a)) (q (w 0x1600287dd0052 0x5e4e2825f0159 0x1040d4861300ae 0xc3078d610f3a) (w 0x318c3ca81c50f0e 0x1e3400380050f06 0x2fc3054005800a 0x112c5f7880b0936))) (q (q (w 0xbfc11b87171036 0x3294282823502ca 0xb8c1868303056e 0x191c4f1868700c6) (w 0x184c00080f50c96 0x25d200cc01d00ca 0x2f740df82e31b9e 0x2ec3c5822505ba)) (q (w 0x97c0f280010082 0x1e643ce8545000e 0x1e3403287950c26 0x1400e80190f0e) (w 0x3e408140038006 0xc158880b000b 0x5415940198c1a 0x154c1c58aff0056)))) (q (q (q (w 0x52400080f900b2 0x3f42858b5d0562 0x202c00ac0030012 0x278c01f40198032) (w 0x1aac341801d924e 0x2f1c5f78d9f0d62 0x20341188009000e 0x6411880b30076)) (q (w 0x82014c00300da 0xc01480218c1a 0x1f6c1018a848053 0x242c46482471a1a) (w 0x2f1c36186bf0c5e 0x1b40e2823100fa 0xec01480070006 0x66001880d0032))) (q (q (w 0xc15880050145 0x5442040058c1a 0xc00c815d000a 0x19b4488801c800b) (w 0x8c46918393048a 0x8c4059825f000e 0x640ae8ba500da 0x1c00180050076)) (q (w 0x25200ac0030042 0x119c234803908f6 0xe4c6868c69048e 0x242c3168a951a46) (w 0x343c33f86810cde 0x2e9400a87bb113e 0x640ae80050076 0xac408280070166))))) (q (q (q (q (w 0x16001823100da 0x80c14a84410015 0x3ac0e781df0242 0x1c0a6838b0056) (w 0x402c859701f2 0x130a005cc6317ba 0x19fc210890b11fe 0x2a00ac2cf1cea)) (q (w 0x5414580831a9a 0x1c3ca81c50002 0x2e6318bdd01f2 0x199c373862f1a69) (w 0x69c1e282170fb6 0x2c05080b1027a 0x361412f8c5900a6 0x1dfc118814900a2))) (q (q (w 0x318c3ca81c50f0e 0x1642cb800700da 0x183400080030562 0x143c7800316ba) (w 0x91a005c0050f1a 0xa2c00381c5006e 0x10842828518802b 0x178c08d87db0b86)) (q (w 0x1c453892713c6 0x1c0c2e385e28033 0x1f6c33b8893051a 0x7600381a7078a) (w 0x19b400e80530029 0xb34145808f0032 0x3e45ee81d111e2 0x7143c3877f0562)))) (q (q (q (w 0x1c0368c630f2a 0x2c3dd847f1ac2 0x143c780030462 0x2002c0050f1a) (w 0xa440f8400b8176 0x594005822505ba 0x2e00081e5005a 0xac4005860f0009)) (q (w 0x316418540158006 0x19042c08ba710a2 0x4e41db83af07f2 0x16401284a30716) (w 0x8c40a4800701f2 0x2c002861300da 0x6600182b10002 0x1400c81b5108d))) (q (q (w 0x7600182b10016 0x213c42582ef1be5 0x7411880b30726 0x5400c80071016) (w 0x2c03680050c26 0x5a00cc0030562 0x35843cc879d038a 0x643c38c630f2a)) (q (w 0x1b40028613002a 0xc00482b10016 0x1640a8003800e 0x10b404382db000d) (w 0x174172809c8017 0x6945e089010b46 0x11f402a840318e2 0x32414580b30dde))))))))) (q (q (q (q (q (q (q (w 0x148c2ea887904be 0x215c00581a9000e 0x7f4327400b8c1a 0x1c43c80551a12) (w 0x2c07c822310ae 0x134009400b8c1a 0x27c01780770d0e 0x2cc11f897b0dfe)) (q (w 0x2e54172806b0352 0x21e414581c504be 0x2c00380c910e2 0x1f9c00180050c1a) (w 0xc42440058006 0x160018797000a 0xbbc145825f1441 0x2e43e80c910f2))) (q (q (w 0x10ca00ac0d90001 0xa2c00a81a9135a 0xc00280070192 0x21c200ac0030fce) (w 0x2cc43e885700e6 0x135c0d487e7000e 0x1400a80030a1a 0x1e5a002c0031092)) (q (w 0xa5a002c0050006 0x1600280158006 0x1e5c002800319f1 0x10442440058006) (w 0x2cc309800a802f 0x1c30780170352 0xc40a87e7000a 0x663078004802f)))) (q (q (q (w 0x5e00180170f2d 0x4a40dd822b0425 0x83c3458e0d0676 0x26b443c881510fa) (w 0x1b426a80f9000e 0x5c15886130292 0x640b58003000a 0x5c03682310166)) (q (w 0xba473a4019800a 0xa2c20a81c50842 0x1c064884910e2 0x2cc00282b10006) (w 0x6400b823100da 0xe00a80030f2e 0x1630680fb0205 0x1034003805b0035))) (q (q (w 0xa7c0bd872d02e6 0x14420880b1096 0x1600180010c1a 0x2eb427a83bf0111) (w 0x97c06686b10da6 0x1cd400ac40d009e 0x21e43c0884910ae 0xc0008007102a)) (q (w 0xb1a002c0050c1a 0x430c80e50172 0x2e438040178006 0x2140d440198002) (w 0x205443e89ad0032 0x5c42b87e71092 0x9a002c003000a 0xc0028149053e))))) (q (q (q (q (w 0x5e3c08000800b 0x166406b40198006 0x1400c8003000e 0x22c0e28012803b) (w 0xd8c02685ad054a 0x1454348862f1a2a 0x1c27a87cf0da6 0x21040008003066e)) (q (w 0x419b8023186e 0x1400c88510006 0x1c72009c01d000e 0x5cc1994015802a) (w 0x1c02d8001002a 0x211c6c08c58802b 0x6a41e880150fba 0x1c42880030026))) (q (q (w 0x1400c8961003a 0x21c08781a88027 0x6442889610026 0x2aaa009c007000a) (w 0x34dc4b08c5901a2 0x1b400c804510a2 0x1c00981490462 0x2462009c0050006)) (q (w 0x213c4cb86e9009e 0x202c00ac72d04ba 0x1c011801d8116 0x4c00c80030c1a) (w 0x32f40234021800a 0x8e40688130e4e 0x1cbc39d87410109 0xd0c4a5888e804b)))) (q (q (q (w 0x9412e801b1a5e 0x6a430680070046 0x4c00c80050042 0x407d896302e6) (w 0xc306801d0006 0x1400380190026 0x140468d36800b 0x3782002c0030032)) (q (w 0x5fc14f40138506 0x183c002401d8002 0x40bf83528043 0x1f72011c003000a) (w 0x4c00c8023002a 0x7401080070002 0x1f9a00ac003000a 0x3ec0a080a10016))) (q (q (w 0x8400a817f000e 0x400180050026 0x14309800502d6 0xa2c12f8a1e8017) (w 0x21e43f3887d038a 0x4c30788710192 0x140018001000e 0x14309800b002a)) (q (w 0x7d405a841c8017 0x5c00080130046 0x1600180050016 0x21044278085105d) (w 0x34dc06e8ae71016 0xf343c08c091452 0x3ec06882e3077a 0x2dc1cb82dd0536)))))) (q (q (q (q (q (w 0x4001800503ca 0x176429b80808007 0x64c074831706de 0xc30a81ff0002) (w 0x9246da825a800b 0x3a403483170ee6 0x18540ff8c630002 0x11345cd8005174e)) (q (w 0x2e00380030a16 0x143c288842b1271 0x6241b880e708b2 0x32a009c0030002) (w 0x2c3b98b6902ca 0x144b0801301d2 0x3f40ff844d1736 0x428583790c22))) (q (q (w 0xa009c0030c2a 0x4c03f40158c22 0xf8454740138006 0x176c39c801f0a42) (w 0x40018193085a 0x3a41dc85648033 0x4008800f0402 0x3c1948c2e801f)) (q (w 0x7c3b981bd04fe 0x3e00080030326 0x46001825b0752 0x1f9449f8a410121) (w 0x1cac3d087e90fda 0x6e469782e30516 0x64c0fc832b02ca 0xc06781a90002)))) (q (q (q (w 0xdd41018272803b 0x1dcc00780f707b6 0xc0008193000e 0x860598072803f) (w 0x44076801d003d 0x7600980150032 0x7142a2804b0a5d 0x1e543ce879917ba)) (q (w 0x4c00387830f1e 0x7400fc003019e 0x185400c81a9002a 0x11fc33d401d8006) (w 0x361426787950f3a 0xaac00d8d2f02a2 0x4c00a801101f2 0x185400e80190352))) (q (q (w 0x8443e40118006 0x1e5c43888570fce 0x6a400180cf000e 0x4c286801509ae) (w 0x15400640198022 0x21e443e82e9038a 0x1b43cb887110ae 0x135c0d480070032)) (q (w 0x44009850d002a 0xc30a8003019e 0x1b1c11382e0801b 0x4632686470cde) (w 0x1c7c3ca84490f31 0x465d380110d42 0xe3466786e71371 0x2f44f7847501da))))) (q (q (q (q (w 0x135c0e285210a0a 0x10b404380310bb6 0x2e9c000800900ea 0x4c00a8007001a) (w 0x782004c003019e 0x4413480f90842 0x341e88961174e 0x4c00180cf000e)) (q (w 0x24fc1c983088023 0x7c00887e90fca 0x6a41e88015174e 0x33c003800d0012) (w 0xcd2008c0130006 0x3bc0b281bd04a6 0x11fc1ee80cb035a 0x441d68b69031e))) (q (q (w 0x400481a907a2 0x54003800d174e 0x2600180cf0026 0x1a8438f8bc50f29) (w 0x1b4c36388d712ae 0xc30a8008801b 0x12004c00300fe 0xde407e844d1736)) (q (w 0x16001850b0c22 0x100c52d83bb00f5 0x1544278841108e 0x2400a8007186e) (w 0x5942c5823a8023 0x4b404c800f04f6 0xe1c389838b007a 0xcc00881af017a)))) (q (q (q (w 0x1e340008193010e 0xc0048005002a 0x1c3c687dd0086 0x33c0028009002a) (w 0x1514314400f8006 0x1c4238997109e 0x100c008c003019e 0x1c02a884b1082)) (q (w 0x54007878d0462 0xc30a80050012 0x21040e4872c800b 0x2c0598189186e) (w 0x258400480010fba 0x3f40d48c63000a 0xc30880cf06f2 0x38c04d85768017))) (q (q (w 0x2c0a48b6900f2 0x7fc1bc80fd089a 0xc000850b0c22 0x212a005c0050012) (w 0x2104396899706d2 0x1c00180cf186e 0x265c13084b8801f 0x33c003872d108e)) (q (w 0x2e9c043884f0006 0x2c002801512c2 0x195a009c009000e 0xf44059800d07a6) (w 0x3c0d780130352 0x2e9c004878d0fba 0x1400a8961000e 0x3600180cf0016))))))) (q (q (q (w 0x8c41e88011031d 0x25840058015001a 0x2e9c0048003019e 0xa002c007000a) (w 0x2442480050c2a 0x5f407d822c800b 0x2600280010006 0x2122005c0170009)) (q (w 0x3604007400d8012 0x24005800d053e 0x4002817d0672 0x2122005c0070006) (w 0xc000817d053e 0x42000c0050012 0x1c396884b009e 0x5c4b08001002a))) (w 0x1400582310012 0xc30b80030c2a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h39 h55 h59 h61 h62 h67 h69 h95 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u62 (R u61 Z3125 61) 62) 63)
  have u53 := (R u63 (R u62 (R u61 Z3126 61) 62) 63)
  have u45 := (R u63 (R u62 (R u61 Z3127 61) 62) 63)
  have u29 := (R u63 (R u62 (R u61 Z3128 61) 62) 63)
  have good : Claims4 f s2573631 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4061 u29 29),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1021,(R u39 Z2017 39),(R u62 (R u61 Z3186 61) 62)⟩,⟨⟨Z404,Z4163,Z404,Z404⟩,Z1227,Z2230,Z3578⟩,⟨(R (R Z669 u69 69) u73 73),Z1421,(R u128 Z2480 128),Z3854⟩,⟨Z811,(R u34 (R Z1729 u2 2) 34),(R u62 Z2767 62),Z3963⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4085,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u18 Z1087 18),Z2064,Z3324⟩,⟨Z512,(R u18 Z1293 18),Z2259,Z3661⟩,⟨Z716,Z1443,(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R Z2885 u64 64),Z3983⟩⟩,⟨⟨⟨Z293,(R Z4124 u45 45),Z293,Z293⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3449⟩,⟨(R u67 Z555 67),(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨(R (R Z773 u95 95) u111 111),(R u62 Z1515 62),(R (R Z2646 u119 119) u123 123),Z3922⟩,⟨Z922,(R (R Z1877 u45 45) u53 53),(R (R Z2964 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨Z353,Z4142,Z353,Z353⟩,Z1192,Z2179,Z3505⟩,⟨Z612,(R (R Z1393 u95 95) u123 123),(R Z2378 u126 126),Z3787⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),Z2682,Z3943⟩,⟨Z970,(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4068,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1051,Z2025,(R u62 Z3197 62)⟩,⟨(R u1 Z414 1),Z1234,Z2236,Z3615⟩,⟨Z690,Z1426,(R (R Z2513 u53 53) u57 57),Z3862⟩,⟨Z815,(R u98 Z1739 98),Z2783,Z3967⟩⟩,⟨⟨⟨Z184,Z4095,Z184,Z184⟩,(R u82 Z1107 82),Z2093,Z3333⟩,⟨Z519,(R u18 Z1305 18),Z2268,Z3680⟩,⟨Z721,Z1478,Z2604,Z3904⟩,⟨(R u18 Z891 18),(R u34 Z1810 34),(R u128 Z2902 128),Z3995⟩⟩,⟨⟨⟨Z300,(R (R Z4128 u45 45) u53 53),Z300,Z300⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3462⟩,⟨Z565,(R (R Z1363 u31 31) u59 59),Z2342,Z3759⟩,⟨Z777,Z1529,Z2654,Z3926⟩,⟨(R Z940 u3 3),(R (R (R Z1904 u69 69) u97 97) u103 103),Z2994,Z4027⟩⟩,⟨⟨⟨Z378,(R Z4147 u57 57),Z378,Z378⟩,Z1210,(R (R Z2196 u47 47) u59 59),Z3525⟩,⟨Z616,Z1398,Z2435,Z3793⟩,⟨Z793,(R u128 Z1645 128),Z2696,Z3947⟩,⟨(R u18 Z982 18),(R u98 Z1949 98),(R u128 Z3109 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4072,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1070 u69 69) u81 81),Z2053,(R u128 (R u127 Z3297 127) 128)⟩,⟨(R u1 Z421 1),Z1265,Z2250,Z3619⟩,⟨Z700,Z1430,(R (R Z2539 u81 81) u97 97),Z3868⟩,⟨Z819,(R u39 Z1752 39),(R Z2805 u126 126),Z3973⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4115,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1114 82),(R (R Z2114 u73 73) u97 97),Z3341⟩,⟨Z528,(R u82 Z1319 82),Z2274,Z3688⟩,⟨Z735,(R (R Z1495 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3911⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2946,(R Z4007 u53 53)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4133,(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3467⟩,⟨Z593,Z1369,Z2356,Z3763⟩,⟨Z781,Z1540,Z2665,Z3933⟩,⟨Z950,(R u34 Z1911 34),(R Z3013 u126 126),(R Z4031 u57 57)⟩⟩,⟨⟨⟨Z391,(R Z4153 u53 53),Z391,Z391⟩,Z1214,(R (R Z2219 u111 111) u123 123),Z3542⟩,⟨Z620,Z1402,(R (R Z2456 u47 47) u64 64),Z3816⟩,⟨Z797,(R u128 Z1651 128),Z2733,Z3953⟩,⟨(R u82 Z998 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u128 Z3115 128),(R Z4051 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4076 u57 57),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u18 Z1077 18),(R Z2058 u103 103),(R u128 (R Z3316 u126 126) 128)⟩,⟨Z497,(R (R Z1285 u73 73) u81 81),Z2255,Z3637⟩,⟨Z707,Z1439,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z823,(R u67 Z1781 67),(R (R Z2880 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4119 u53 53),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3412⟩,⟨Z545,(R u82 Z1328 82),Z2311,Z3706⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),(R Z3915 u57 57)⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z4017⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4137,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1187,(R u98 Z2163 98),Z3493⟩,⟨Z606,(R Z1388 u95 95),Z2364,Z3771⟩,⟨Z785,Z1606,Z2678,(R Z3937 u57 57)⟩,⟨(R u67 Z960 67),(R u98 Z1932 98),Z3086,Z4036⟩⟩,⟨⟨⟨Z400,(R Z4158 u53 53),Z400,Z400⟩,Z1218,Z2224,Z3561⟩,⟨Z654,Z1407,(R u128 Z2473 128),Z3829⟩,⟨Z807,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3957⟩,⟨(R u82 Z1009 82),Z2011,(R u62 (R u61 Z3182 61) 62),(R Z4057 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4062 u29 29) u57 57),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1023,(R u39 Z2019 39),(R u62 (R u61 Z3187 61) 62)⟩,⟨⟨Z405,(R Z4165 u57 57),Z405,Z405⟩,Z1228,Z2231,Z3579⟩,⟨(R (R Z670 u69 69) u73 73),Z1423,(R Z2483 u111 111),Z3858⟩,⟨Z812,(R u98 Z1735 98),(R u62 Z2768 62),Z3964⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4087,(R u67 Z174 67),(R u67 Z174 67)⟩,(R u18 Z1088 18),Z2068,Z3325⟩,⟨Z513,(R u18 Z1297 18),Z2262,Z3665⟩,⟨Z718,Z1444,Z2594,Z3901⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R u128 Z2896 128),(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4125 u45 45),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3452⟩,⟨(R u67 Z556 67),Z1337,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨(R (R Z774 u95 95) u111 111),(R u62 Z1516 62),Z2647,Z3923⟩,⟨Z924,Z1886,Z2965,(R Z4024 u45 45)⟩⟩,⟨⟨⟨Z361,(R Z4144 u53 53),Z361,Z361⟩,Z1197,(R (R Z2191 u47 47) u59 59),Z3517⟩,⟨Z613,Z1394,(R Z2379 u126 126),Z3789⟩,⟨Z790,(R (R Z1630 u31 31) u64 64),Z2692,Z3944⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R (R Z3094 u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z4069 u45 45),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1053,Z2028,(R (R u62 Z3203 62) u64 64)⟩,⟨(R u1 Z415 1),Z1235,Z2240,Z3616⟩,⟨Z694,Z1427,Z2525,Z3863⟩,⟨Z816,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,Z3970⟩⟩,⟨⟨⟨Z185,(R Z4097 u57 57),Z185,Z185⟩,(R u82 Z1108 82),Z2096,Z3335⟩,⟨Z522,(R u18 Z1306 18),Z2269,Z3683⟩,⟨Z722,Z1479,(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨(R u18 Z894 18),(R u34 Z1811 34),(R u128 Z2903 128),(R Z3997 u45 45)⟩⟩,⟨⟨⟨Z308,(R Z4129 u45 45),Z308,Z308⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3463⟩,⟨Z572,(R (R Z1364 u31 31) u59 59),(R u62 Z2343 62),Z3760⟩,⟨Z778,Z1532,Z2655,Z3929⟩,⟨(R Z941 u3 3),Z1905,Z2995,Z4028⟩⟩,⟨⟨⟨Z382,(R Z4148 u57 57),Z382,Z382⟩,Z1211,Z2211,Z3536⟩,⟨Z617,Z1399,Z2446,Z3794⟩,⟨Z794,(R u128 Z1647 128),Z2697,Z3950⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),(R u128 Z3110 128),(R Z4047 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4073,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1072 u69 69) u81 81),Z2055,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u1 Z423 1),Z1268,Z2252,Z3620⟩,⟨Z702,Z1432,(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z820,(R u39 Z1763 39),Z2859,Z3974⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4116,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),(R (R Z2115 u73 73) u97 97),Z3388⟩,⟨Z531,(R u82 Z1322 82),Z2275,Z3697⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1496 u95 95) u125 125),Z2623,Z3912⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2947,Z4009⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4134,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1182,(R u98 Z2158 98),Z3488⟩,⟨Z594,Z1370,Z2357,Z3764⟩,⟨Z782,(R Z1548 u126 126),Z2670,Z3934⟩,⟨(R u67 Z951 67),(R u34 Z1912 34),(R Z3017 u126 126),Z4032⟩⟩,⟨⟨⟨Z392,Z4154,Z392,Z392⟩,Z1215,(R (R Z2221 u111 111) u123 123),Z3543⟩,⟨(R (R Z643 u29 29) u45 45),Z1403,(R (R Z2458 u47 47) u64 64),Z3823⟩,⟨Z804,(R u128 Z1652 128),Z2736,Z3954⟩,⟨(R u82 Z1000 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u128 Z3116 128),(R Z4054 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4077,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u18 Z1081 18),(R Z2059 u103 103),Z3317⟩,⟨Z498,(R (R Z1287 u73 73) u81 81),Z2256,Z3639⟩,⟨Z710,Z1440,(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨Z826,(R u67 Z1782 67),(R (R Z2881 u55 55) u64 64),(R Z3978 u57 57)⟩⟩,⟨⟨⟨Z287,Z4120,Z287,Z287⟩,Z1126,(R u34 Z2122 34),Z3434⟩,⟨(R u67 Z546 67),(R u82 Z1329 82),Z2320,Z3716⟩,⟨Z751,Z1500,(R (R Z2642 u119 119) u123 123),Z3916⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4138 u57 57),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1189,Z2166,Z3495⟩,⟨Z607,(R (R Z1389 u95 95) u123 123),Z2368,Z3773⟩,⟨Z786,Z1617,Z2679,Z3938⟩,⟨Z961,(R u98 Z1936 98),Z3087,Z4039⟩⟩,⟨⟨⟨Z401,(R (R Z4159 u53 53) u57 57),Z401,Z401⟩,Z1222,Z2226,Z3572⟩,⟨Z660,Z1411,(R u128 Z2475 128),Z3830⟩,⟨Z808,(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),(R Z3958 u57 57)⟩,⟨(R u82 Z1010 82),(R u39 Z2013 39),(R u62 (R u61 Z3183 61) 62),(R Z4058 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4063 u29 29),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1026,(R u39 Z2020 39),(R u62 Z3195 62)⟩,⟨(R u1 Z408 1),Z1230,Z2233,Z3613⟩,⟨Z671,Z1424,Z2488,Z3860⟩,⟨Z813,(R u98 Z1736 98),(R Z2776 u53 53),(R Z3965 u29 29)⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4091,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u18 Z1094 18),(R (R Z2089 u45 45) u57 57),Z3327⟩,⟨Z515,(R u18 Z1299 18),Z2265,Z3668⟩,⟨Z719,Z1445,Z2597,(R Z3902 u29 29)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2898,Z3987⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4126 u45 45),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3458⟩,⟨Z557,Z1341,Z2329,Z3756⟩,⟨(R (R Z775 u95 95) u111 111),Z1527,Z2652,(R Z3924 u29 29)⟩,⟨Z935,(R (R (R Z1900 u69 69) u97 97) u103 103),(R u62 Z2977 62),Z4025⟩⟩,⟨⟨⟨Z362,Z4145,Z362,Z362⟩,Z1200,(R (R Z2193 u47 47) u59 59),Z3521⟩,⟨Z614,Z1395,(R Z2380 u126 126),Z3791⟩,⟨Z791,(R (R Z1631 u31 31) u64 64),Z2694,(R Z3945 u29 29)⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),(R (R Z3096 u59 59) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4070,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1058,Z2031,(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u1 Z417 1),(R (R Z1260 u29 29) u57 57),Z2241,Z3617⟩,⟨Z695,Z1428,(R (R Z2537 u81 81) u97 97),Z3864⟩,⟨Z817,Z1746,(R Z2800 u126 126),(R Z3971 u45 45)⟩⟩,⟨⟨⟨Z186,Z4099,Z186,Z186⟩,(R u82 Z1109 82),Z2102,Z3337⟩,⟨Z524,(R u18 Z1308 18),Z2270,Z3684⟩,⟨Z723,Z1481,(R (R Z2616 u55 55) u59 59),(R Z3908 u45 45)⟩,⟨(R u18 Z896 18),(R u34 Z1813 34),(R u128 Z2905 128),Z3999⟩⟩,⟨⟨⟨(R u39 Z309 39),(R (R Z4130 u45 45) u57 57),(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3464⟩,⟨Z588,(R (R Z1366 u31 31) u59 59),Z2344,Z3761⟩,⟨Z779,Z1534,Z2656,(R Z3930 u45 45)⟩,⟨Z948,(R u34 Z1906 34),Z3001,(R Z4029 u53 53)⟩⟩,⟨⟨⟨Z383,Z4149,Z383,Z383⟩,Z1212,(R (R Z2217 u111 111) u123 123),Z3539⟩,⟨Z618,Z1400,Z2448,Z3799⟩,⟨Z795,(R u128 Z1648 128),Z2699,(R Z3951 u45 45)⟩,⟨(R u18 Z985 18),Z1955,Z3111,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z4074 u53 53),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1074 u69 69) u81 81),Z2056,(R u128 (R u127 Z3299 127) 128)⟩,⟨(R u1 Z424 1),Z1274,Z2253,Z3632⟩,⟨Z703,Z1436,(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z821,(R Z1770 u3 3),Z2872,Z3975⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4117,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R (R Z2116 u73 73) u97 97),Z3395⟩,⟨(R u67 Z543 67),(R u82 Z1323 82),Z2307,Z3703⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1497 u95 95) u125 125),Z2624,(R Z3913 u53 53)⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),Z2948,(R Z4011 u57 57)⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4135,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1184,(R u98 Z2160 98),Z3489⟩,⟨Z601,Z1375,Z2359,Z3765⟩,⟨Z783,(R Z1551 u126 126),Z2671,(R Z3935 u53 53)⟩,⟨Z952,(R u34 Z1917 34),Z3071,(R Z4034 u29 29)⟩⟩,⟨⟨⟨Z395,(R Z4155 u57 57),Z395,Z395⟩,Z1216,(R (R Z2222 u111 111) u123 123),Z3559⟩,⟨Z647,Z1404,(R (R Z2459 u47 47) u64 64),Z3826⟩,⟨Z805,(R Z1653 u95 95),Z2745,Z3955⟩,⟨(R u82 Z1007 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3117,(R (R Z4055 u29 29) u45 45)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4081,Z141,Z141⟩,(R u18 Z1082 18),(R Z2061 u103 103),Z3318⟩,⟨(R (R Z509 u66 66) u73 73),Z1288,Z2257,Z3641⟩,⟨Z714,Z1441,(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨Z827,(R u67 Z1792 67),(R (R Z2883 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨Z288,(R Z4121 u57 57),Z288,Z288⟩,Z1129,(R u34 Z2125 34),Z3439⟩,⟨(R u67 Z547 67),(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3719⟩,⟨(R Z771 u95 95),Z1512,(R Z2644 u123 123),Z3918⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1850,(R (R Z2961 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨Z334,Z4139,Z334,Z334⟩,Z1190,Z2170,Z3496⟩,⟨Z610,(R (R Z1390 u95 95) u123 123),Z2370,Z3774⟩,⟨Z787,Z1623,Z2680,Z3940⟩,⟨(R u67 Z962 67),(R u98 Z1937 98),Z3091,(R Z4040 u45 45)⟩⟩,⟨⟨⟨Z402,(R Z4160 u53 53),Z402,Z402⟩,Z1224,Z2228,Z3575⟩,⟨(R (R Z665 u69 69) u73 73),Z1412,(R u128 Z2477 128),Z3831⟩,⟨Z809,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3959⟩,⟨(R u82 Z1011 82),(R u39 Z2014 39),(R u62 (R u61 Z3184 61) 62),(R Z4059 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4065,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R (R Z1048 u29 29) u53 53),(R u39 Z2021 39),(R u62 Z3196 62)⟩,⟨(R u1 Z411 1),Z1231,Z2235,Z3614⟩,⟨Z680,Z1425,(R Z2511 u53 53),Z3861⟩,⟨Z814,(R u98 Z1737 98),Z2782,Z3966⟩⟩,⟨⟨⟨(R u67 Z176 67),(R Z4093 u53 53),(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1103 82),Z2091,Z3328⟩,⟨Z518,(R u18 Z1302 18),Z2267,Z3670⟩,⟨Z720,Z1446,Z2598,Z3903⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R u128 Z2900 128),Z3989⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4127 u45 45),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3460⟩,⟨(R u67 Z558 67),Z1349,(R u62 Z2341 62),Z3758⟩,⟨(R (R Z776 u95 95) u111 111),Z1528,Z2653,Z3925⟩,⟨(R Z938 u3 3),(R (R (R Z1901 u69 69) u97 97) u103 103),(R u62 Z2978 62),Z4026⟩⟩,⟨⟨⟨Z377,Z4146,Z377,Z377⟩,Z1202,(R (R Z2195 u47 47) u59 59),Z3524⟩,⟨Z615,Z1397,(R Z2381 u126 126),Z3792⟩,⟨Z792,(R Z1632 u64 64),Z2695,Z3946⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R u128 Z3108 128),(R Z4045 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4071,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1064,Z2052,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u1 Z420 1),Z1262,Z2242,Z3618⟩,⟨Z698,Z1429,(R (R Z2538 u81 81) u97 97),Z3866⟩,⟨Z818,(R u39 Z1751 39),(R Z2801 u126 126),Z3972⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4114 u45 45),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),(R (R Z2112 u73 73) u97 97),Z3339⟩,⟨Z525,(R u82 Z1316 82),Z2272,Z3686⟩,⟨Z724,Z1490,(R (R Z2619 u55 55) u59 59),Z3909⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R Z2908 u119 119),Z4005⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z4131 u45 45),(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3465⟩,⟨Z590,(R (R Z1367 u31 31) u59 59),(R u62 Z2345 62),Z3762⟩,⟨Z780,Z1538,Z2664,Z3931⟩,⟨(R u67 Z949 67),(R u34 Z1910 34),(R Z3012 u126 126),Z4030⟩⟩,⟨⟨⟨Z389,Z4150,Z389,Z389⟩,Z1213,(R Z2218 u111 111),Z3540⟩,⟨Z619,Z1401,Z2453,Z3800⟩,⟨Z796,(R u128 Z1650 128),Z2732,Z3952⟩,⟨(R u82 Z997 82),(R u39 Z1965 39),(R u128 Z3114 128),(R Z4050 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4075,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1076,Z2057,(R u128 (R u127 Z3300 127) 128)⟩,⟨(R Z484 u2 2),(R (R Z1282 u73 73) u81 81),Z2254,Z3635⟩,⟨Z705,Z1437,(R u34 (R u18 Z2560 18) 34),Z3878⟩,⟨Z822,Z1780,Z2875,(R Z3976 u53 53)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),Z2117,Z3397⟩,⟨Z544,(R u82 Z1325 82),Z2309,Z3704⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1498 u125 125),Z2630,Z3914⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2958,Z4013⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z4136 u53 53),(R Z321 u3 3),(R Z321 u3 3)⟩,Z1186,(R u98 Z2161 98),Z3491⟩,⟨Z605,Z1381,Z2362,Z3769⟩,⟨Z784,(R Z1552 u126 126),Z2673,Z3936⟩,⟨(R u67 Z953 67),(R u34 Z1918 34),Z3085,Z4035⟩⟩,⟨⟨⟨Z399,Z4156,Z399,Z399⟩,Z1217,Z2223,Z3560⟩,⟨Z648,Z1406,(R (R Z2460 u47 47) u64 64),Z3828⟩,⟨Z806,(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),(R Z3956 u53 53)⟩,⟨(R u82 Z1008 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3121 u123 123),(R Z4056 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z4083 u45 45),(R u67 Z172 67),(R u67 Z172 67)⟩,(R u18 Z1083 18),(R Z2062 u103 103),Z3321⟩,⟨(R (R Z510 u66 66) u73 73),(R u18 Z1290 18),Z2258,Z3645⟩,⟨Z715,Z1442,(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨Z829,(R (R Z1793 u97 97) u103 103),(R (R Z2884 u55 55) u64 64),Z3981⟩⟩,⟨⟨⟨Z289,Z4122,Z289,Z289⟩,Z1135,(R u34 Z2126 34),Z3445⟩,⟨Z548,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3721⟩,⟨(R Z772 u111 111),(R u62 Z1513 62),(R (R Z2645 u119 119) u123 123),Z3919⟩,⟨Z917,Z1852,(R Z2963 u125 125),Z4020⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4141,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1191,Z2174,Z3498⟩,⟨Z611,(R (R Z1392 u95 95) u123 123),(R Z2376 u126 126),Z3784⟩,⟨Z788,(R (R Z1628 u31 31) u64 64),Z2681,Z3941⟩,⟨(R u67 Z963 67),(R u98 Z1938 98),(R (R Z3092 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨Z403,(R Z4162 u57 57),Z403,Z403⟩,Z1225,Z2229,Z3577⟩,⟨(R (R Z666 u69 69) u73 73),Z1413,(R u128 Z2478 128),Z3832⟩,⟨Z810,(R u34 Z1723 34),Z2753,Z3961⟩,⟨(R u82 Z1012 82),(R u39 Z2016 39),(R u62 (R u61 Z3185 61) 62),(R (R Z4060 u29 29) u53 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
