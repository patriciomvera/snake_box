import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2082778 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128653330300956) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863905425) (lf 1441187618913452064) (lf 1117020815994978472)) (node (node (lf 17043571204103) (lf 13087719478) (lf 17043571204103) (lf 17043571204103)) (lf 129204227498123) (lf 1679437) (lf 139104933028053)) (node (node (lf 30238650327047) (lf 16643981390) (lf 30238650327047) (lf 30238650327047)) (lf 100617462112403) (lf 1540279456911376406) (lf 3309861)) (node (lf 85837127663781805736280076) (lf 136902151184567) (lf 139103053766861) (lf 3375481))) (node (node (node (lf 4764852231) (lf 126454441230366) (lf 4764852231) (lf 4764852231)) (lf 10773348927599370633250) (lf 1630403) (lf 68727060930637)) (node (node (lf 783713206245908618) (lf 12482887738) (lf 783713206245908618) (lf 783713206245908618)) (lf 12684992683) (lf 647239) (lf 136904835801273)) (node (node (lf 7895918115861830975622) (lf 128657491050586) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7852171315) (lf 66526426882121) (lf 3391803)) (node (lf 10551681742394114621454) (lf 9150449853405299277976) (lf 1794263) (lf 95667175669776))) (node (node (node (lf 92919001391241) (lf 1335374) (lf 92919001391241) (lf 92919001391241)) (lf 100616656707719) (lf 1630279) (lf 843855)) (node (node (lf 1812127763) (lf 123158187999296) (lf 1812127763) (lf 1812127763)) (lf 96218744414351) (lf 63228026216531) (lf 139104597409980)) (node (node (lf 7969822190145161560200) (lf 16242221170) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 136904298930329) (lf 3342667)) (node (lf 35736342749213) (lf 102816283967642) (lf 8929278099347788546210) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 100067235512366) (lf 11476770955) (lf 11476770955)) (lf 12416524455) (lf 14564270279) (lf 134156727894226)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 6241820693) (lf 3293461)) (node (node (lf 120407060603019) (lf 138554706460786) (lf 120407060603019) (lf 120407060603019)) (lf 66524279136309) (lf 14698569931) (lf 3490145)) (node (lf 53330676293657) (lf 103916399599773) (lf 128108608413863) (lf 133051108442136)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 8265006124671624773784) (lf 106115557171361) (lf 58830516477995)) (node (node (lf 25840603750411) (lf 123157516910646) (lf 25840603750411) (lf 25840603750411)) (lf 129205167022219) (lf 5167996941) (lf 9150688575524852891828)) (node (node (lf 87421443301523) (lf 14362124374) (lf 87421443301523) (lf 87421443301523)) (lf 133602810945683) (lf 119311441748119) (lf 3326251)) (node (lf 103914386186381) (lf 106115288703129) (lf 123709890928797) (lf 3539321))) (node (node (node (lf 13355786375) (lf 136350046027806) (lf 13355786375) (lf 13355786375)) (lf 1417385) (lf 630857) (lf 139104127639725)) (node (node (lf 3288473615) (lf 12483076154) (lf 3288473615) (lf 3288473615)) (lf 11879686285) (lf 5302214671) (lf 136904768684216)) (node (node (lf 31338296188951) (lf 138553095848026) (lf 31338296188951) (lf 31338296188951)) (lf 7852171285) (lf 136903762043093) (lf 3350935)) (node (lf 1288046537603203086) (lf 1414163272303001642) (lf 1843297) (lf 13087408144))) (node (node (node (lf 900812294115631238) (lf 14631067738) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875364007) (lf 47834057990151) (lf 7584194609)) (node (node (lf 5570453523) (lf 12885819456) (lf 5570453523) (lf 5570453523)) (lf 96768768655502) (lf 133605092925651) (lf 3187075)) (node (node (lf 50031738724379) (lf 128658296356966) (lf 50031738724379) (lf 50031738724379)) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3424599)) (node (lf 53328528793625) (lf 35738222026781) (lf 958565) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 11677581358) (lf 13624270987) (lf 13624270987)) (lf 11879653513) (lf 14564270217) (lf 2007157)) (node (node (lf 99516339658901) (lf 16241942642) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 16443416787) (lf 3391773)) (node (lf 102815008776331) (lf 66524279136297) (lf 1810525) (lf 3342691)) (node (lf 106113677910173) (lf 139101174472885) (lf 1044962122311188646) (lf 10469269532)))) (node (node (node (node (lf 1335443) (lf 102265185058846) (lf 1335443) (lf 1335443)) (lf 352291) (lf 106115490054304) (lf 129207851638955)) (node (node (lf 43433863667727) (lf 128655075131446) (lf 43433863667727) (lf 43433863667727)) (lf 1417261) (lf 14832738507) (lf 66528305946681)) (node (node (lf 100615582834823) (lf 14362214486) (lf 100615582834823) (lf 100615582834823)) (lf 133603213598867) (lf 14430134423) (lf 3277107)) (node (lf 121508719730829) (lf 136902151184553) (lf 139103053717661) (lf 3391869))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (lf 1876141) (lf 1745091) (lf 1135037413527748780)) (node (node (lf 720655664502898824) (lf 12483166266) (lf 720655664502898824) (lf 720655664502898824)) (lf 15906218125) (lf 6510206993) (lf 1711436585663037500)) (node (node (lf 84122774184073) (lf 15033303136) (lf 84122774184073) (lf 84122774184073)) (lf 16443154611) (lf 136903762043081) (lf 3506497)) (node (lf 10805829775) (lf 103916399648939) (lf 15101272225) (lf 123154966773776))) (node (node (node (lf 5033271307) (lf 15704809578) (lf 5033271307) (lf 5033271307)) (lf 8486285992611741450374) (lf 127008023044231) (lf 64329148424243)) (node (node (lf 14161191059) (lf 639043) (lf 14161191059) (lf 14161191059)) (lf 35737416622097) (lf 133605092909203) (lf 3326211)) (node (node (lf 50031738740763) (lf 15704391786) (lf 50031738740763) (lf 50031738740763)) (lf 100617327796375) (lf 1558296054712582170) (lf 3391835)) (node (lf 18143888220177) (lf 68723839311901) (lf 2007269) (lf 10201186328))) (node (node (node (lf 7453250302387237781643) (lf 15369355310) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637749897) (lf 50033081294923) (lf 112434676543674628493180980)) (node (node (lf 1237015) (lf 14630469710) (lf 1237015) (lf 1237015)) (lf 864788446912544936) (lf 14564368533) (lf 3408159)) (node (lf 8043492070650799079562) (lf 35737953443865) (lf 53332555816989) (lf 3359091)) (node (lf 123708011454623) (lf 139100905971869) (lf 66528037642313) (lf 102265050841116)))) (node (node (node (node (lf 2617319431) (lf 117658348077086) (lf 2617319431) (lf 2617319431)) (lf 1400995) (lf 581699) (lf 1062978719843958954)) (node (node (lf 96217938927759) (lf 138550679928886) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 14832738445) (lf 1693419987324829752)) (node (node (lf 118209782145171) (lf 123159932829786) (lf 118209782145171) (lf 118209782145171)) (lf 8929061900174174208146) (lf 53332287348821) (lf 3424567)) (node (lf 8117414157133615939724) (lf 9150449853405433594024) (lf 9298154428528259072156) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 1597475) (lf 84122371432583) (lf 84122371432583)) (lf 88859811084653856798556166) (lf 1745101) (lf 925743)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 3154468879) (lf 1728595) (lf 139104664527037)) (node (node (lf 7969714099905612644488) (lf 15705350250) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685058197) (lf 123709622493337) (lf 3293509)) (node (lf 720663361889681550) (lf 103366643826858) (lf 106993846205060452603936802) (lf 9664593936))) (node (node (node (lf 5033385995) (lf 16241680498) (lf 5033385995) (lf 5033385995)) (lf 3825606697) (lf 1646665) (lf 1666395090623021106)) (node (node (lf 12013756563) (lf 14631329882) (lf 12013756563) (lf 12013756563)) (lf 62126769446957) (lf 8929188018558074372242) (lf 3547567)) (node (node (lf 102815008792731) (lf 16241279088) (lf 102815008792731) (lf 102815008792731)) (lf 101167352037526) (lf 14832853147) (lf 3318163)) (node (lf 53328528777233) (lf 106115557187741) (lf 6913024071) (lf 15369175064))) (node (node (node (lf 918828891648401546) (lf 136351119769646) (lf 918828891648401546) (lf 918828891648401546)) (lf 96218878664843) (lf 129207314784459) (lf 136905641320629)) (node (node (lf 47830433718279) (lf 15435874382) (lf 47830433718279) (lf 47830433718279)) (lf 63225878470707) (lf 9003002018649834406036) (lf 3178789)) (node (lf 8043618172539877081226) (lf 101717107974297) (lf 68725987057693) (lf 3539315)) (node (lf 106113677893777) (lf 9298010295745849426076) (lf 136904835915945) (lf 117658213859356))))) (node (node (node (node (node (lf 1138823) (lf 10469900316) (lf 1138823) (lf 1138823)) (lf 123708011454617) (lf 1441187618913386528) (lf 1925227)) (node (node (lf 25840603766799) (lf 12214452278) (lf 25840603766799) (lf 25840603766799)) (lf 102816082649227) (lf 630859) (lf 139104933028021)) (node (node (lf 47830836371463) (lf 16912449614) (lf 47830836371463) (lf 47830836371463)) (lf 133602945179827) (lf 1540278906820018198) (lf 3326245)) (node (lf 103914654638235) (lf 101717107875993) (lf 121510733389981) (lf 3424633))) (node (node (node (lf 4764917767) (lf 128653464518686) (lf 4764917767) (lf 4764917767)) (lf 1384611) (lf 1663171) (lf 68727060930605)) (node (node (lf 783713206245908614) (lf 117660227125306) (lf 783713206245908614) (lf 783713206245908614)) (lf 11611234445) (lf 5302181903) (lf 136905574121688)) (node (node (lf 7896026202252887867526) (lf 14630649946) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3825639445) (lf 66526426882073) (lf 3440955)) (node (lf 1288047087694594070) (lf 1531963) (lf 1794207) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 14362001443) (lf 110511187435657) (lf 110511187435657)) (lf 127005875314855) (lf 47834058006599) (lf 843823)) (node (node (lf 3422740499) (lf 15369502784) (lf 3422740499) (lf 3422740499)) (lf 792729753094504590) (lf 50033618214931) (lf 139104597278908)) (node (node (lf 1269787) (lf 16643981413) (lf 1269787) (lf 1269787)) (lf 1396146674501828646) (lf 136903761928345) (lf 3342675)) (node (lf 53328528793629) (lf 1548349) (lf 827491) (lf 86871619387416))) (node (node (node (lf 13624254603) (lf 102266258800686) (lf 13624254603) (lf 13624254603)) (lf 11342766217) (lf 15638012103) (lf 134156727894194)) (node (node (lf 10182981059645284720658) (lf 15705071722) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106114751783085) (lf 7852433429) (lf 3490073)) (node (node (lf 120409073885339) (lf 138555109113976) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 14698569883) (lf 3514795)) (node (lf 53330676293649) (lf 139100906021037) (lf 127008828350631) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (lf 8265006124671624741008) (lf 106115557105825) (lf 130307900334283)) (node (node (lf 43432789794827) (lf 12214640694) (lf 43432789794827) (lf 43432789794827)) (lf 6862972516324592599178) (lf 761933) (lf 9298262528114529304756)) (node (node (lf 100615582834835) (lf 15369683030) (lf 100615582834835) (lf 100615582834835)) (lf 102816619585683) (lf 14564384967) (lf 3178801)) (node (lf 121506572230797) (lf 136902151184565) (lf 139103322218701) (lf 3187075))) (node (node (node (lf 10134610055) (lf 138549069316126) (lf 10134610055) (lf 10134610055)) (lf 1482921) (lf 11953940565911115726914) (lf 130307900154029)) (node (node (lf 88520417992841) (lf 15369453626) (lf 88520417992841) (lf 88520417992841)) (lf 15906250925) (lf 5302181903) (lf 1121530463204868280)) (node (node (lf 48932092911641) (lf 15369764960) (lf 48932092911641) (lf 48932092911641)) (lf 12416622771) (lf 119311441764505) (lf 3375425)) (node (lf 88521357615247) (lf 1414163272303001626) (lf 1585320401323098144) (lf 9664315408))) (node (node (node (lf 900812294652502150) (lf 15033172003) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005338427527) (lf 98531217785703672605851654) (lf 925801)) (node (node (lf 10134659219) (lf 133053792796736) (lf 10134659219) (lf 10134659219)) (lf 96218677297294) (lf 133605361361107) (lf 3227907)) (node (node (lf 32437673615379) (lf 15435956326) (lf 32437673615379) (lf 32437673615379)) (lf 101717107957927) (lf 1794139) (lf 3490135)) (node (lf 35736342749201) (lf 68723839311931) (lf 1876195) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 117659421818926) (lf 11476885643) (lf 11476885643)) (lf 15637815465) (lf 15638012041) (lf 68727597867123)) (node (node (lf 117108525703317) (lf 16644595832) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783057) (lf 14295916693) (lf 3490077)) (node (lf 120409073901723) (lf 66524279136281) (lf 53332555817045) (lf 3342697)) (node (lf 88521357598865) (lf 106115557073053) (lf 127558852591782) (lf 10940022812)))) (node (node (node (node (lf 1597587) (lf 105563719991326) (lf 1597587) (lf 1597587)) (lf 417827) (lf 106115489988768) (lf 129758144512202)) (node (node (lf 81605370723237347941498886) (lf 12214730806) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288703019) (lf 15906480331) (lf 1693419988130267224)) (node (node (lf 118209782161559) (lf 133055269191766) (lf 118209782161559) (lf 118209782161559)) (lf 6863008549520194945170) (lf 14430036119) (lf 3326259)) (node (lf 6936696433977169445004) (lf 136902151184537) (lf 139103053652125) (lf 3416479))) (node (node (node (lf 13355901063) (lf 12482723875) (lf 13355901063) (lf 13355901063)) (lf 1876149) (lf 1679561) (lf 925803)) (node (node (lf 792721505079378060) (lf 133053390143546) (lf 792721505079378060) (lf 792721505079378060)) (lf 1433647) (lf 7583948817) (lf 1711436585662906428)) (node (node (lf 101715094462613) (lf 136354475212896) (lf 101715094462613) (lf 101715094462613)) (lf 12685090997) (lf 119311441666201) (lf 3522881)) (node (lf 10671579287) (lf 103916399648923) (lf 123709823844512) (lf 15369109520))) (node (node (node (lf 1812062219) (lf 917539) (lf 1812062219) (lf 1812062219)) (lf 8486322021408760414342) (lf 1035945575462789314) (lf 1666395641519816786)) (node (node (lf 10403111059) (lf 1597518) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 133605361344659) (lf 3350935)) (node (node (lf 85232590957988797898440714) (lf 133056611369066) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 828762948696850582) (lf 1558295504352788506) (lf 3440987)) (node (lf 35736342732825) (lf 68723570745373) (lf 1892455) (lf 117657945423896))) (node (node (node (lf 86321394720907) (lf 126455514972206) (lf 86321394720907) (lf 86321394720907)) (lf 1400875) (lf 58829979639883) (lf 112434676557187076642734132)) (node (node (lf 17044108140563) (lf 15033172046) (lf 17044108140563) (lf 17044108140563)) (lf 797232803100295312) (lf 16443482325) (lf 3440927)) (node (lf 8043618172539944263826) (lf 66524816023593) (lf 68725718605909) (lf 3391859)) (node (lf 88521223381137) (lf 139100905906333) (lf 66528037642281) (lf 105563585773596)))) (node (node (node (node (lf 4764803079) (lf 119857371365406) (lf 4764803079) (lf 4764803079)) (lf 1466531) (lf 614467) (lf 129207784521898)) (node (node (lf 96217938911371) (lf 105565599039546) (lf 96217938911371) (lf 96217938911371)) (lf 7315365933) (lf 15906480269) (lf 136905641238745)) (node (node (lf 100615985488007) (lf 14630559834) (lf 100615985488007) (lf 100615985488007)) (lf 8929061901273685835922) (lf 53332287348809) (lf 3506487)) (node (lf 8117414155484147122316) (lf 9150449853405433594008) (lf 1843419) (lf 85771570872336))) (node (node (node (lf 110510650499207) (lf 1335363) (lf 110510650499207) (lf 110510650499207)) (lf 100617059377319) (lf 1876173) (lf 876647)) (node (node (lf 1543675923) (lf 12885540928) (lf 1543675923) (lf 1543675923)) (lf 97318524510375) (lf 50033618231379) (lf 139104664395965)) (node (node (lf 7969822190145161576596) (lf 917605) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16443220149) (lf 136903762026649) (lf 3342661)) (node (lf 1318945) (lf 103366643826842) (lf 133606435250403) (lf 133050571571216))) (node (node (node (lf 5033517067) (lf 16643981347) (lf 5033517067) (lf 5033517067)) (lf 3288670217) (lf 5973286983) (lf 134706483716275)) (node (node (lf 14161240211) (lf 15033172035) (lf 14161240211) (lf 14161240211)) (lf 35737416572945) (lf 5973385299) (lf 3383707)) (node (node (lf 102814874558611) (lf 16643981424) (lf 102814874558611) (lf 102814874558611)) (lf 100617260679318) (lf 121510733439179) (lf 3375457)) (node (lf 53330676293661) (lf 139101174472891) (lf 6912794663) (lf 126454038577176))) (node (node (node (lf 918828892453707914) (lf 138550143057966) (lf 918828892453707914) (lf 918828892453707914)) (lf 129204361732267) (lf 129206375243915) (lf 139104664576213)) (node (node (lf 47832447000599) (lf 15704342606) (lf 47832447000599) (lf 47832447000599)) (lf 92487031301390908245950482) (lf 1761367) (lf 3195173)) (node (lf 1286173) (lf 136901614297269) (lf 139103322218715) (lf 3309941)) (node (lf 123705863938193) (lf 9298023808193998979228) (lf 128108608430249) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 133051376877596) (lf 1204359) (lf 1204359)) (lf 123708011454609) (lf 1441187618644951072) (lf 7315742795)) (node (node (lf 43432789811215) (lf 117659958689846) (lf 43432789811215) (lf 43432789811215)) (lf 129205167055019) (lf 6241755211) (lf 136905641074869)) (node (node (lf 47832447049751) (lf 119861129461846) (lf 47832447049751) (lf 47832447049751)) (lf 102816485367955) (lf 14564384979) (lf 3326247)) (node (lf 121506840682651) (lf 136901614297257) (lf 139103053766813) (lf 3449251))) (node (node (node (lf 9597689991) (lf 10604118046) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 1728707) (lf 110016382146554406048989228)) (node (node (lf 783713206178758790) (lf 119859250413626) (lf 783713206178758790) (lf 783713206178758790)) (lf 15906218155) (lf 647183) (lf 136905574121656)) (node (node (lf 7896026205551422750854) (lf 133055537627226) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7852204085) (lf 66526963769417) (lf 3506491)) (node (lf 1288047087694594062) (lf 33539064487979) (lf 1761439) (lf 102264245534736))) (node (node (node (lf 110512261177481) (lf 14362632278) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774343) (lf 56630687899719) (lf 647215)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 96768768688294) (lf 63228026183699) (lf 139104060407996)) (node (node (lf 32437673631771) (lf 16644874360) (lf 32437673631771) (lf 32437673631771)) (lf 1396146674501828630) (lf 9150593986187843240136) (lf 3359063)) (node (lf 18144022437905) (lf 35738222026805) (lf 860261) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 105564793733166) (lf 10403045515) (lf 10403045515)) (lf 15637749927) (lf 13490512009) (lf 134156727763122)) (node (node (lf 86321931657363) (lf 917571) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526737) (lf 14564368595) (lf 3522841)) (node (lf 102815008776339) (lf 35737953558553) (lf 14698504347) (lf 3539297)) (node (lf 88521357631641) (lf 139100906021021) (lf 127558852821190) (lf 138548666662936)))) (node (node (node (node (lf 1335435) (lf 95668115193886) (lf 1335435) (lf 1335435)) (lf 1335331) (lf 106115288670369) (lf 130307900334251)) (node (node (lf 25840603750407) (lf 15369420854) (lf 25840603750407) (lf 25840603750407)) (lf 8633859947400709554314) (lf 630797) (lf 9298276040562678857908)) (node (node (lf 87421443301511) (lf 126458199326806) (lf 87421443301511) (lf 87421443301511)) (lf 133603213631667) (lf 119311441649815) (lf 3211569)) (node (lf 121508719763613) (lf 136901614280857) (lf 123709890863261) (lf 3219847))) (node (node (node (lf 11208351879) (lf 11678277678) (lf 11208351879) (lf 11208351879)) (lf 1876137) (lf 1646787) (lf 139104127393965)) (node (node (lf 97316510998665) (lf 126456320278586) (lf 97316510998665) (lf 97316510998665)) (lf 12684992653) (lf 6510207049) (lf 2072701)) (node (node (lf 84628054252200188107210772) (lf 126458870415456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685058227) (lf 136904298930391) (lf 3408193)) (node (lf 10805829787) (lf 1414163272302936090) (lf 15101305049) (lf 117657408552976))) (node (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (lf 127005875298439) (lf 127008023060679) (lf 925745)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 133604958691475) (lf 3285391)) (node (node (lf 32437673615371) (lf 136354877866086) (lf 32437673615371) (lf 32437673615371)) (lf 101717107957911) (lf 1558296054712647754) (lf 3539287)) (node (lf 53328528793617) (lf 68723570860061) (lf 1908965) (lf 105563317338136))) (node (node (node (lf 13624369291) (lf 119858445107246) (lf 13624369291) (lf 13624369291)) (lf 12416524425) (lf 1044953874296258696) (lf 68727329415253)) (node (node (lf 954862087250813074) (lf 16913031292) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751766673) (lf 14832836821) (lf 3522845)) (node (lf 120409073868947) (lf 35737953542169) (lf 53332555817037) (lf 3244397)) (node (lf 106113677910169) (lf 139101174472877) (lf 127008761233574) (lf 95667980976156)))) (node (node (node (node (lf 873787397950750854) (lf 13087522846) (lf 873787397950750854) (lf 873787397950750854)) (lf 811043) (lf 106115221553312) (lf 129758144512170)) (node (node (lf 96216999387275) (lf 133053121708086) (lf 96216999387275) (lf 96216999387275)) (lf 4094009387) (lf 13758980237) (lf 1693419988130136120)) (node (node (lf 100615985488019) (lf 136353804124246) (lf 100615985488019) (lf 100615985488019)) (lf 8929061901273753084066) (lf 972895731106496662) (lf 3359031)) (node (lf 8117288054694580748428) (lf 136901614182553) (lf 9298167940976811344076) (lf 3539325))) (node (node (node (lf 13356032135) (lf 12483584058) (lf 13356032135) (lf 13356032135)) (lf 1026919682631073954) (lf 1745097) (lf 925799)) (node (node (lf 792721505079378056) (lf 136351925076026) (lf 792721505079378056) (lf 792721505079378056)) (lf 3288719403) (lf 7584096329) (lf 1711436585126035516)) (node (node (lf 119309428007049) (lf 138553498501216) (lf 119309428007049) (lf 119309428007049)) (lf 12416622741) (lf 136903762043033) (lf 3547567)) (node (lf 10671579279) (lf 103916399583387) (lf 1859683) (lf 126453501706256))) (node (node (node (lf 2885804043) (lf 1335408) (lf 2885804043) (lf 2885804043)) (lf 1384489) (lf 963880284776317062) (lf 1666395641519816754)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 62125695688721) (lf 8929206034056162730178) (lf 3449251)) (node (node (lf 87421711769747) (lf 136355146301546) (lf 87421711769747) (lf 87421711769747)) (lf 101167352135846) (lf 14832853203) (lf 3490139)) (node (lf 53328528777241) (lf 106115557187765) (lf 7047274567) (lf 119856968712216))) (node (node (node (lf 95118293082253) (lf 128654538260526) (lf 95118293082253) (lf 95118293082253)) (lf 90068884478223274941366282) (lf 50033081278475) (lf 139104933028083)) (node (node (lf 30238650343447) (lf 827470) (lf 30238650343447) (lf 30238650343447)) (lf 864788446778294416) (lf 14832803989) (lf 3490079)) (node (lf 8043618172539944263818) (lf 66524816023577) (lf 68725718605901) (lf 3424627)) (node (lf 106113677893785) (lf 7084401006900703232156) (lf 108807456308923179341512744) (lf 13087506460)))) (node (node (node (node (lf 1543626759) (lf 123155906297886) (lf 1543626759) (lf 1543626759)) (lf 1859747) (lf 680003) (lf 1941613)) (node (node (lf 96217938911367) (lf 12482797626) (lf 96217938911367) (lf 96217938911367)) (lf 7315234829) (lf 1062970472097464460) (lf 136905641238713)) (node (node (lf 118209782145159) (lf 15369715802) (lf 118209782145159) (lf 118209782145159)) (lf 1482805) (lf 66526963769431) (lf 3522871)) (node (lf 8117414157133615890572) (lf 9150418326558640242840) (lf 1843415) (lf 86871082516496))) (node (node (node (lf 92919001325703) (lf 1597603) (lf 92919001325703) (lf 92919001325703)) (lf 96218610196615) (lf 1876181) (lf 876623)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (lf 97318524510351) (lf 63227757764691) (lf 139104127525053)) (node (node (lf 7969822186296669536392) (lf 1876080) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443154581) (lf 136904298930377) (lf 3342663)) (node (lf 18144022470681) (lf 103366643761306) (lf 8634112179769926238370) (lf 136349106503696))) (node (node (node (lf 9597722763) (lf 16644333688) (lf 9597722763) (lf 9597722763)) (lf 7046897705) (lf 729161) (lf 134706483585203)) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (lf 62126769446953) (lf 7852433491) (lf 3244303)) (node (node (lf 120407060603027) (lf 16912449648) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 121510733439131) (lf 3408225)) (node (lf 35736342700049) (lf 103916399665309) (lf 128108608643271) (lf 128653061865496))) (node (node (node (lf 1171471) (lf 102266795671606) (lf 1171471) (lf 1171471)) (lf 102815948431499) (lf 129207314768011) (lf 139104664576181)) (node (node (lf 30238650327059) (lf 917582) (lf 30238650327059) (lf 30238650327059)) (lf 92487031319405306755432466) (lf 1540279456911474758) (lf 3227941)) (node (lf 51129237069845) (lf 106115288719529) (lf 139103053766869) (lf 3342709)) (node (lf 123708011454621) (lf 1581121) (lf 136904835670185) (lf 123155772080156))))) (node (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 7084274890716363292816) (lf 106115557171377) (lf 7181459531)) (node (node (lf 43433863553039) (lf 119858981978166) (lf 43433863553039) (lf 43433863553039)) (lf 129204361715851) (lf 7315497035) (lf 9298276040563618513076)) (node (node (lf 47832446984199) (lf 123159664394326) (lf 47832446984199) (lf 47832446984199)) (lf 133603213615283) (lf 119311441748167) (lf 3244331)) (node (lf 121506572230805) (lf 136901614297241) (lf 139103322218709) (lf 3506553))) (node (node (node (lf 11208302727) (lf 133051511095326) (lf 11208302727) (lf 11208302727)) (lf 1482915) (lf 1859779) (lf 139104127639757)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 5302214727) (lf 136905573990584)) (node (node (lf 1253401) (lf 136354072559706) (lf 1253401) (lf 1253401)) (lf 4094074901) (lf 66526963769369) (lf 3522875)) (node (lf 1288047087694561294) (lf 33539064487963) (lf 123159933796510) (lf 105562780467216))) (node (node (node (lf 110512261243017) (lf 14630469667) (lf 110512261243017) (lf 110512261243017)) (lf 100617059360903) (lf 56630687948871) (lf 925805)) (node (node (lf 3422773267) (lf 128655746220096) (lf 3422773267) (lf 3422773267)) (lf 96768768688270) (lf 102158438020455122562727954) (lf 3162371)) (node (node (lf 50029859676187) (lf 16913309820) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501730326) (lf 8265118743802991411352) (lf 3408215)) (node (lf 35736342749209) (lf 35738222026797) (lf 893029) (lf 95667712540696))) (node (node (node (lf 11476787339) (lf 13087653934) (lf 11476787339) (lf 11476787339)) (lf 12416589993) (lf 15638143177) (lf 133605831098546)) (node (node (lf 99516071190675) (lf 1597552) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 14832804051) (lf 3244315)) (node (lf 120407194820755) (lf 66524816023607) (lf 990912328639266970) (lf 3162467)) (node (lf 88521357631633) (lf 106115557138589) (lf 127558852821158) (lf 86871887822876)))) (node (node (node (node (lf 1597579) (lf 100066161770526) (lf 1597579) (lf 1597579)) (lf 319523) (lf 106115490054320) (lf 130307900137643)) (node (node (lf 43432789794823) (lf 126456051843126) (lf 43432789794823) (lf 43432789794823)) (lf 8633913990596238000266) (lf 7315496973) (lf 2039929)) (node (node (lf 100615985504407) (lf 128657222615126) (lf 100615985504407) (lf 100615985504407)) (lf 133602945163411) (lf 14430134471) (lf 3162419)) (node (lf 121506572181645) (lf 106115288604825) (lf 139103322218653) (lf 3375485))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (lf 1482925) (lf 1679555) (lf 1067481769849749676)) (node (node (lf 6493974569610265067656) (lf 128655343566906) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 7584096335) (lf 1711436585663037532)) (node (node (lf 84628054252200188107210760) (lf 128657893703776) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12148170901) (lf 123709622509721) (lf 3440961)) (node (lf 10805829783) (lf 1414162721943142426) (lf 15101304993) (lf 119856431841296))) (node (node (node (lf 1006739467) (lf 15436374118) (lf 1006739467) (lf 1006739467)) (lf 6715398561535624495238) (lf 118210990497927) (lf 1990771)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 35737416622125) (lf 133605361377491) (lf 3293443)) (node (node (lf 50029859659787) (lf 138553901154406) (lf 50029859659787) (lf 50029859659787)) (lf 101717107859607) (lf 1558296054712647706) (lf 3359067)) (node (lf 53330676293663) (lf 68723839311925) (lf 1941733) (lf 13087473688))) (node (node (node (lf 13624500363) (lf 123156980039726) (lf 13624500363) (lf 13624500363)) (lf 15637881001) (lf 1663051) (lf 112434528969722038816768052)) (node (node (lf 954862087519248530) (lf 14362001486) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751733905) (lf 16443449557) (lf 3359007)) (node (lf 120409073868939) (lf 66524816023605) (lf 68725987057755) (lf 3309933)) (node (lf 106113677910161) (lf 139101174472861) (lf 1908841) (lf 100066027552796)))) (node (node (node (node (lf 1006706695) (lf 10603839518) (lf 1006706695) (lf 1006706695)) (lf 1368227) (lf 1597507) (lf 129758144315562)) (node (node (lf 96216999387271) (lf 136351656640566) (lf 96216999387271) (lf 96216999387271)) (lf 4094042157) (lf 15906611405) (lf 13872496542763149099064)) (node (node (lf 118208171532435) (lf 138552827412566) (lf 118208171532435) (lf 118208171532435)) (lf 8929043885775664726162) (lf 1777753) (lf 3408183)) (node (lf 8117414157133615939732) (lf 7084382990303170461848) (lf 8265136760400524181660) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368103) (lf 1876169) (lf 925775)) (node (node (lf 792721505079361672) (lf 138550948364346) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288719375) (lf 7584096273) (lf 139104664527069)) (node (node (lf 6789122479188201341064) (lf 15436914790) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443187381) (lf 136904298930389) (lf 3178821)) (node (lf 10671546511) (lf 102816351084699) (lf 63229100089443) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 16241279011) (lf 5033287691) (lf 5033287691)) (lf 3825541159) (lf 1035945575395639430) (lf 1666395641519685682)) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (lf 35737416605713) (lf 8043744303020015894674) (lf 3514795)) (node (node (lf 87421711769739) (lf 138554169589866) (lf 87421711769739) (lf 87421711769739)) (lf 101167352135830) (lf 14832853195) (lf 3539291)) (node (lf 35736342732817) (lf 106115557187757) (lf 57731273252903) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 11677859886) (lf 112710479126669) (lf 112710479126669)) (lf 102816082665643) (lf 99740291179273090748661770) (lf 136905641320661)) (node (node (lf 47830836387863) (lf 1876046) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 16443416725) (lf 3522847)) (node (lf 8043618171440365453450) (lf 106115288719541) (lf 68725718605853) (lf 3506547)) (node (lf 123705863938201) (lf 9298023808194401697964) (lf 136904835915977) (lf 10469621788)))) (node (node (node (node (lf 2617368583) (lf 15369224222) (lf 2617368583) (lf 2617368583)) (lf 434217) (lf 811075) (lf 68727060930667)) (node (node (lf 711647915559436422) (lf 13087752250) (lf 711647915559436422) (lf 711647915559436422)) (lf 11879686315) (lf 647243) (lf 136905641107641)) (node (node (lf 6715326495144419672198) (lf 126458467762266) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825639475) (lf 53332287348761) (lf 3359035)) (node (lf 1302559) (lf 9150449853405433495704) (lf 1843359) (lf 10939924496))) (node (node (node (lf 110511187370119) (lf 639011) (lf 110511187370119) (lf 110511187370119)) (lf 127005338443943) (lf 1026937276964864194) (lf 876591)) (node (node (lf 5570207763) (lf 119859653066816) (lf 5570207763) (lf 5570207763)) (lf 97318524477583) (lf 63228026200147) (lf 139104597410012)) (node (node (lf 7969822190145161576584) (lf 16241279077) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9002857885867424759956) (lf 123709622395033) (lf 3162443)) (node (lf 18144022470673) (lf 846779546229620890) (lf 8929260084949279064226) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 16912769148) (lf 10403029131) (lf 10403029131)) (lf 11879653543) (lf 598025) (lf 133605898215603)) (node (node (lf 7748434236364146507923) (lf 1876163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446929) (lf 6241853525) (lf 3178773)) (node (node (lf 102814874558603) (lf 136355683172466) (lf 102814874558603) (lf 102814874558603)) (lf 35737953558581) (lf 121510733373595) (lf 3440993)) (node (lf 53328528744465) (lf 139100906021045) (lf 128108608643239) (lf 10201464856))) (node (node (node (lf 17043571204107) (lf 105565330604086) (lf 17043571204107) (lf 17043571204107)) (lf 129205167038635) (lf 981896882577490058) (lf 134706483601589)) (node (node (lf 47832446984211) (lf 16241279054) (lf 47832446984211) (lf 47832446984211)) (lf 102816619602099) (lf 1540279456911474710) (lf 3260709)) (node (lf 85837127663781805736280084) (lf 106115288719513) (lf 121510733455517) (lf 3252619)) (node (lf 106113677861009) (lf 1441187618913452080) (lf 1049465172316979368) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb5616a82df10c9 0xb543d082d30f4d 0x24cc257890085ab 0x18dc47c47a192b6) (w 0x18e443949658c6a 0x190c43b49679296 0x259e4b389698c6a 0x1cac4b5c7970ddd)) (q (w 0x1caa4b7c1a312db 0x25b420149718f2e 0x149c3ef49738346 0x68a4bac95b1262) (w 0x1b64399497782a2 0x101436b87308e67 0x50c1dd49798dea 0x25f63c2878292f7))) (q (q (w 0x16ec2f2497f8e5e 0x260e299843e9303 0x1e0c4c2c7850ebd 0x261e4b5875a8f07) (w 0x1c7a4c4c7970f01 0x1d64380498b8f2e 0x1c0621582210e72 0x184a4c4c9890e29)) (q (w 0xd5a4c6c423084e 0x994300498f86ba 0x1e1e36b87869323 0xb2a37bc6d90ded) (w 0x91c1ac4993850a 0x15c440149958222 0xf2440149979246 0x10041e487fa9333)))) (q (q (q (w 0x267608583569337 0x267e319863b1295 0x1ec24d0c1510349 0x524d1c1cf0396) (w 0x1c3a4d2c21b0622 0x88417d86f90f16 0x269e1b383428e1f 0x1a324d4c3cb07fd)) (q (w 0x9c02549ab866e 0xb1c0348616935b 0x25ee1e1897a935f 0x26c60e480f5034d) (w 0x1b024d9c32b0625 0x1caa4dac2a1054a 0x10041d489b79316 0x69a4dcc1cf0796))) (q (q (w 0x15ec46749bb8de6 0x179a4dec8bf1182 0x14d435449bf8492 0x270e33a86649383) (w 0x2716201896d034d 0x1d724e3c3890469 0x524e4c7910f26 0x1e3a46bc8d7108a)) (q (w 0x1d8c3b046db8db6 0x1c624e5c7310ec3 0x1b6c37746d58daa 0x1e443c9872c8ddf) (w 0x273e3cb874e939b 0x1b5c39249d18eb6 0x27563c9872093a7 0x274c3aa49d78de2))))) (q (q (q (q (w 0x2364424801493a7 0x27664e7878e9093 0x276e42f88ed0029 0x20de45c88370029) (w 0x213642688dd0029 0x20d644f88350029 0x104420a82a707f1 0x277e369873a93bb)) (q (w 0x27862c58587087d 0xfb436282ab0825 0x271e1c789c693c7 0xb12295c52b1305) (w 0xfd436049838492 0x5d4005817293cb 0x5d63cb871482e7 0x1a5238ac7870d29))) (q (q (w 0x5d4395478792fe 0x1c6a4f4c34713cf 0x1bd41a389eb8dae 0x173c2e886be93db) (w 0x27c63c2874893df 0x27d628089f38de6 0x1e043a2c7970e89 0x27e636a86f293ef)) (q (w 0x27ee37a89eb0691 0x34c09249fd85f2 0x2204418801493ff 0x1c5638a874a9063) (w 0xfb4500c2e30825 0x2816124835a9407 0x225a503c581087d 0x282644488850a3a)))) (q (q (q (w 0x1e42505c7450eb5 0x1b5c37a4a0d8f26 0x1bd629a86a68daf 0x271a507c2650469) (w 0xf5c1ed894710be 0x284e17182349423 0x1c4250ac9f50341 0xbf637f82fd0d9a)) (q (w 0x1b3648588450469 0xee237fc7370855 0x1b02388c2190436 0x271c422c5cf0ba2) (w 0x217c11a47118e22 0xe3c388885f928e 0x18dc40b47118712 0x18dc45d49c7904a))) (q (q (w 0x1c0a50cc8c9142f 0xb2a369c2210da6 0xd2c00a870380ca 0x9dc1de83b901b2) (w 0x287633a86a69437 0xee2509c2e71425 0x287e1eb840f053e 0x1aa42e88679141d)) (q (w 0x198a507c2170d4e 0xf6c1dd4a218ba2 0xeec03583b89447 0x289e4e58402944b) (w 0x28a643782831099 0x5ac0b481651091 0x28ae14282c482d7 0x1c5a516c2850c2d)))))) (q (q (q (q (q (w 0xd241d58a2f93aa 0x28ce33a86629463 0x1d4251ac5bb0c29 0x28e63a38a378f26) (w 0x1a8a51dc4c10a9d 0x1e144dd4a3d8cea 0x86c1aa47198e32 0xcb41aa49bb842e)) (q (w 0x29064fa81a6947f 0x290e470863511cd 0x26ec1248a3f1425 0x284e12485ea9377) (w 0x205a51fc2490595 0x2022522c8210c82 0x22ca523c3cb0792 0x22ea524c8050792))) (q (q (w 0x17b2525c8650c8a 0x69a526c421084e 0x1c0c1de4a4f92f2 0x219c00a47038506) (w 0x61c0774a51905a 0x24320c3c0cd09ea 0x52529c8ef0c82 0x3ba420c8d31082)) (q (w 0x160c0ca4a55865e 0x172c2e8866094af 0x296e14182c694b3 0x2542128c21704a1) (w 0xb2252ec63b0c6a 0xee252fc23b05ce 0x1a92530c3d505fe 0x21da531c5cd0ba2)))) (q (q (q (w 0x21d2532c9510c7e 0x299653286390c66 0x1ff449a85771231 0xa84157861694cf) (w 0xe7c115839a94d3 0x8a4117839c8737 0x1dd63c28774873f 0x1e5c3b847858e46)) (q (w 0xe62536c72b14d7 0x1eba537c229045e 0x27342004a71896e 0x1e4c38b4a738d66) (w 0xee253bc77314eb 0x1b6c3b84a7985ee 0xfe23b8c6b30db7 0xccc1dd4a7b8666))) (q (q (w 0x1cac2004a7d8656 0x10044db83aa94ff 0x2a0e3c586c69503 0x2a1611080010df2) (w 0xd123b9c7930ee5 0x13c40774a8794ee 0x2a26234804889e3 0x21a9c2f706a5)) (q (w 0x195a363c6c90d8e 0x262434c46c98cd6 0xa7c1474989868e 0xb2a545c2cb0592) (w 0x2a2e54582170432 0x2a361b283670fc5 0x21924dbc9b70759 0x21f2547c86106ce))))) (q (q (q (q (w 0xbe41d74a9186ca 0x1b6636c87269527 0x16fa393c66b0d65 0x1e3a2dfc21d0b96) (w 0xf044534a959316 0x186a54bc2f705f2 0x186a54cc06b00da 0x1eaa54dc06700d2)) (q (w 0x12dc47e4a9d896e 0x8dc13982ca953f 0x2a8e14282c69543 0x2a9633483c30d85) (w 0x23aa553ca2f0685 0x281a554c8b906ce 0x2a7447e4a078afa 0x1a22555c8f3153b))) (q (q (w 0x279c1a24aad89de 0xcec35f4aaf8802 0xa9c1634ab18d8a 0x97c1634ab38542) (w 0x2ade17c83aa956b 0x1b1255cc4e909b1 0x1e2c39f4abb89e6 0x2af633589028e7f)) (q (w 0x1ee255fc3db0d85 0xb4c560c87705a2 0xb545604ac38566 0x2b061b588cc85ab) (w 0x1fca562c4b31191 0x13b421f4ac7879a 0x232425987a69593 0x2b3611782f49597)))) (q (q (q (w 0x1d42567c53d087d 0x8a41d04a7594ea 0x1aa419b868a95a3 0x148c34a4ad38d46) (w 0x195a56bc66b15ab 0x9bc2ff47718ee2 0x1aa256cc6a30d4e 0xa1c1654adb84d6)) (q (w 0x2b7e130825095bb 0x1f1400a4ae186ae 0xccc20947c58f9e 0x2a0c39b4ae3882a) (w 0x1a3239bc42b0002 0x1662541c6bb0676 0x522ccc3db07b2 0x99c1ce42238446))) (q (q (w 0x2b4a572c4130822 0x248a573c6a30ba2 0xf02574c7af0966 0xf5c1de4aeb861a) (w 0x2bbe36c83aa95db 0x241648281490ff1 0x10fa2dec5cb0b79 0x1152022c22d008a)) (q (w 0x289c2d54af188c2 0x2bce186835a944f 0xccc13f82610469 0xeec1e0835706b6) (w 0x13cc3304af5861a 0x17f429886a295ef 0x1a8c13786a695f3 0x2bf64f3840495f7))))))) (q (q (q (q (q (q (w 0x16aa17ec2fd0441 0x68a57fc1a3130e 0xc343334b0181ee 0x2c1618083569607) (w 0xd12583c7930de1 0x130417c854f14ea 0x11c423a873694eb 0x2c2e4eb83ac9613)) (q (w 0x1afa586c1451602 0x1c641a24b0f855e 0xccc15782348e33 0x2c463538afb0d7e) (w 0x1002589c3d10801 0x19a434947878f0e 0x11940254b158bde 0x7d42084b178052))) (q (q (w 0x1d4658387509633 0x2c1e0a8855112ee 0x2c6e26184bb0e6d 0x2c7629f8539087d) (w 0x1542567c537159d 0x8d258fc473028e 0x92c11f801504f2 0xcc419d83b89643)) (q (w 0x2c960a281a29647 0x2c9e3cc81bf0f81 0x2dc05980250095 0x2ca62b785508097) (w 0x16aa55acab50595 0x2cb62a78b2b93a2 0x11dc36887290e81 0xc343314b2f8002)))) (q (q (q (w 0xef435c86309663 0xcc412783130452 0x2cd6314868c9667 0x90c1a582350d52) (w 0x198433383311666 0x10d423184d70bce 0x16ec30a845515e2 0x2cde33b86009667)) (q (w 0x13941a586a70c01 0x10fc59b86610cc6 0x12bc4374b3984ca 0x219c26b859d1677) (w 0xcc459a8234967b 0x21dc59e86610cce 0x93c59c84350bee 0x20b42f285ed04ca))) (q (q (w 0x2cd62dd886710e2 0x219454781bb0801 0xef41ec81950786 0x51c43187ed15ea) (w 0x1cb43a78b2902a2 0x1e443c787930f2e 0x21e443d856f0d5e 0x19dc33d84f709e6)) (q (w 0x1984437843f0cd2 0x16742268513101a 0x2cd459985a50a1e 0x1b430e886910da) (w 0x11bc23e847b00c6 0x21c4416861b0c2a 0x1e4600585bb10ce 0x1d2a43cc1eb0371))))) (q (q (q (q (w 0x2a3e1a289eb93d6 0xd1257ac3c30779 0x2cd60d18b3393f2 0x21ce439864110d1) (w 0x1d263a489850b55 0x261627f89f3034d 0x4144fac9f50345 0x1c603980709673)) (q (w 0x1984140867b0c61 0x10e443885bb0f22 0xfbc2084b3d90e6 0x2d062dd8872967f) (w 0x186c4d282a50515 0x219c59e8b410cce 0x99459b4b41905a 0x168422a85e50bda))) (q (q (w 0x182c330847f10e6 0x219c4388b3d1682 0xf6458c460b8872 0x1cee39d842a967b) (w 0x17945a0c0350bcd 0x19ec3188229166e 0x21cc21c85bb0cc2 0x1ad2305c8710c16)) (q (w 0x27243574b37939a 0x1d2e3b1874a9687 0xa2a5a2c2891349 0x68a5a3c3130016) (w 0x1ccc5894b49930e 0x12bc4344b4b8eca 0x1c7639a871c969b 0xeaa59dcb3b10d1)))) (q (q (q (w 0x80c2084b4f879a 0x2d4e38e834896a3 0xd541ab803104a1 0x2cee2cd8b3a96ab) (w 0xd41218b45168d 0x1a342fc85e50bce 0x199c30d8331046a 0x18ac4b385bb0cc2)) (q (w 0x182c21f84930c4e 0x182e4338871105a 0x21da5a2c1050345 0x8043e34b47969a) (w 0x1ce43ac877a969b 0xd62338c42b0ce2 0x27c427f473984ce 0x17b4019835a96af))) (q (q (w 0x2d6e13086a896b3 0x8d25aec5f90bce 0x13a433c843f0c56 0x17e412185e696bf) (w 0x19e4181866296c3 0x139c58886c296c7 0x189c33a843f09ca 0x17942fc8b5e9623)) (q (w 0x1406e84550cc6 0xc3c84b5f8b76 0x18c4152861b08fe 0x16745af84d70872) (w 0x16ec2a58b4710de 0x219c3058b1110e6 0x21b23c8c82d10e2 0x1e4643b87911676)))))) (q (q (q (q (q (w 0x17942f3803508a9 0x17944c885ec9623 0x2cee287860a9323 0x186c36183b10625) (w 0x139c23f86310cc6 0xd6426b843909d2 0x14019822b0452 0x1804132826f0006)) (q (w 0x152c59d8b1108aa 0x26443058867105a 0x21c443985bb0f22 0x182c2cd886c8c17) (w 0x1afa305cb4710de 0x9942ff47918cea 0x19e418186649677 0x2d960a8855096bf))) (q (q (w 0x198433383310d19 0x10ac4ef870496cf 0x1c162d884108857 0x1d3a3aac7630ea9) (w 0x4141a2474f92e2 0x277e5a585aa92e3 0x1854309806f08fd 0x2da61e1840e9697)) (q (w 0x1afa5b5c3d90775 0xa841454b6d93c2 0x166c23f4b6f8762 0x2dc621c806f10ce) (w 0x100c5808b4d05a9 0x1e5c3c9872b0de2 0xf2c1d7871f0e42 0x103c431886502a2)))) (q (q (q (w 0x16cc14f827f0376 0x17e434d869d046a 0x167c4358b11101a 0x1b1443d8b670b3a) (w 0x10fc23c849110da 0x9cc433887116e2 0x2dbc330833105ee 0x16ec333861300de)) (q (w 0x20b43058873146a 0x1c7c5a3886e8e3f 0x1c8604281a48e3f 0xd523cbc3650809) (w 0x16fa416c3570062 0x98c4d645bf884e 0x21ae0678a5490c7 0xc622dec21d0b79))) (q (q (w 0x85c12743198436 0x135e21284d6849f 0x1a2a344c5d10d11 0x8742e0468b8ba2) (w 0x115e21084568b83 0x1152229c42108a5 0x86c18b44558842 0xa2e10c828a862f)) (q (w 0xa32147c219051d 0x108c23f428d8432 0x135621284d488ff 0x94a26cc42509b1) (w 0x86c18d4253842e 0x1a1e2e886868637 0xc4a18ac21b0629 0x17444d543138436))))) (q (q (q (q (w 0x1a362e8868c90db 0x17fa317c5cf0c5d 0x173430045ff8b9a 0x18c62e786308c03) (w 0xb5243dc21b1365 0x109455c42d587fa 0x26b62e88aac9357 0x2a0a4d9c42115e1)) (q (w 0x84413a4a5589e6 0x17d62e285f484eb 0x19ca23bc41b08ed 0x172433746738b92) (w 0xbee10982fa8cdf 0x131a312c5c70c49 0x83c11c44c7883a 0x106620c844a8473))) (q (q (w 0x2b72225c2150b71 0x284438845b98136 0x1c3e109870e8e23 0x2c824ddc4071375) (w 0x106c5974a118432 0x2ab620d8b089507 0x286a55cc41d1635 0x1b3c0004a1b844a)) (q (w 0x1b4636880008d9f 0x882000c6cb0001 0x1bec11046cb8df2 0x88637e82208df3) (w 0x1b8a374c7930dd1 0x1d8c37546e38ec6 0x1b9639a86e48dd7 0x1d9a376c7350dd9)))) (q (q (q (w 0x1e3437c46fb8f16 0x63bf80008df3 0x1b82110c77f0441 0x1d6436746e18eb2) (w 0x1bf639487088d9f 0x1b42384c7290e25 0x85c00a46d18e52 0x89e1138014842f)) (q (w 0x5210ec21d0029 0x86400a420d841a 0x86e10d80148433 0x52112c2250029) (w 0x202c00a47139076 0x1cd642780148e53 0x523acc8590029 0x1fac00a476390aa))) (q (q (w 0x1dfe42e80148ecf 0x523c5c8510029 0x1c11a40158f3e 0x360068234800f) (w 0x8d2008c0110469 0x107c2254235907a 0x109c2de444b8b86 0x17062e585c08b7b)) (q (w 0x8723c6c5d114a9 0x20e4106421d884e 0x105e20b8712841b 0x1ca211ac8df0469) (w 0x238439a4713902a 0x1cd647487588e53 0x1d9a3acc8e70ec5 0x23ac3bf47638fea)))))))) (q (q (q (q (q (q (q (w 0x1dfe471878a8ecf 0x2c3200ac7a90029 0x114426b478b837a 0x423c9c0dd0436) (w 0x21b419b86c50542 0x99412783570d3a 0x37422a86630bda 0x124426b800501ae)) (q (w 0x166c588847f0872 0x28d4309806f0b3a 0x182c38f88730b76 0x2d3a305c87110ce) (w 0xd3443d471f8292 0x1fae01382508f3f 0x202e00680070435 0x100241cc1511601))) (q (q (w 0x2b7c1ad483b8792 0xeec0358170907b 0xeec150828c909f 0x2c06d828d8782) (w 0x21563a881a490a3 0x216634a89f709fd 0x2bda42ec1471689 0x13a4333487389ce)) (q (w 0xabc31744e98cc6 0x45410e48e98d86 0xfac2094a558236 0x21d431e886895bb) (w 0x35c26b460b8c16 0x2b7e06e84d690eb 0x692578c6d10ed1 0x1a6257bc6b50dde)))) (q (q (q (w 0x29424bfc40512fe 0x29460068011000e 0xbdc584c4b90cc9 0xd5c12183a0961b) (w 0x140bb4b1b95e6 0x2cbe0a38b009643 0x2d1e187811506ad 0x2d3635285df06a9)) (q (w 0x2d5a4c7c2f7131d 0x2da25a7c6f30a46 0x45c10c4b5786ba 0x2da64ec854e822f) (w 0x21a242cc0fb10b1 0x153a5b7c8770c6e 0x2da43594b718ea2 0x6825b4c3cd0292))) (q (q (w 0xbe459a4b7393e6 0x2dde152863096eb 0x3dc5a74b798c36 0x2dee07d84fe969f) (w 0x21625bec02d042d 0x7144c2485986d6 0x194a5bfc52301ee 0x3dc27f4b818ee6)) (q (w 0x2bc6578844a9707 0x285622380851429 0x2e161a286510d29 0x2a0a5c3c1c51601) (w 0x15dc5b44b89890e 0x188c310870096d3 0x188e31b88768c43 0x21de34088e90d7d))))) (q (q (q (q (w 0x23a60a385770a9d 0x1d4a5c5c33b0d11 0xdfc58c4b8d8eea 0x1b125c8c3d9171f) (w 0x29425c5c6bf1716 0x76c5134a5190e2 0x27c425084fc9727 0x127c2a64b958ea6)) (q (w 0x10fa5cac4c1172a 0x10025cbc5910b26 0x1db43124b9983c2 0x2e6e25c854e8edb) (w 0x2d9a5cec44d0bc9 0x16ec3094b9f8b76 0x19ec26486609743 0x2e8e33e86628993))) (q (q (w 0x16aa5d2c1f90825 0x2ea63598ba79392 0x10044e5c9cb0b55 0x17b423185e69757) (w 0x2ebe1ed83bc975b 0x2d2a5c9c3c91725 0x2d2e2dd8ba10922 0xef45d8c32d062d)) (q (w 0x57c1de4bb38782 0x10125dbc289176b 0x3744284bb98e56 0x184c13f863090a3) (w 0xc341aa4bbb8c36 0x50406580ee977b 0x15fc21f4bbf827e 0x125c5bb457f8b06)))) (q (q (q (w 0x9d22c1c6130c36 0x103a383c2210e0e 0xd41274b778702 0xc625e0c5e70bca) (w 0x2f0e1ad83590656 0x1a9a5e2c11b049a 0x14a421f4bc78a2e 0x17dc5ce45298a62)) (q (w 0x17942308b10973b 0x150c29d843e9793 0x2f361c984149797 0x2f3e3148a690d89) (w 0x10025e8c3930d51 0xf2c2014bd38796 0x18a41f186c497ab 0x1a0c1ef86c297af))) (q (q (w 0xef406c831697b3 0xc2c1ad4bdb8772 0x2f7e1bd86a697bb 0x1b125f0c33b0d15) (w 0x1aa25f1c62907e6 0x2f9e2fc8be5870a 0x2fa62ff822b0d15 0x26ca5f5c3cb144d)) (q (w 0x19e45ef4bed8066 0xc3413f83b897bf 0x2fc65ae8bc097df 0xeea5f9c0f50345) (w 0xc1c3324bf5861a 0xf942cb4bf78cf2 0x2fe633a87910d82 0x2b7e3308adf0cc5)))))) (q (q (q (q (q (w 0x2d525fdc3d7081d 0x16ec5ce4bfd861a 0x2ffe13585fe973b 0x2a0c39e84290831) (w 0x8c02c80c10da2 0x13fc27e854d0a9e 0x166152828a8047 0x106617086f90e19)) (q (w 0x10a637f873f08ed 0x2dea37cc6290d81 0xe1c5f8470d8a3e 0x21dc21f473d8d52) (w 0x2dee134804890ef 0x2e2e21f86271715 0x16aa011c4c10045 0x10d42cb47838f06))) (q (q (w 0xb6416e86d297e3 0xb7608281a685b3 0x104218fc31f0e1d 0x17bc2f54c018702) (w 0x301633b86609807 0x1512603c69b15bd 0xf022a2c4330872 0x1d440d44c098622)) (q (w 0x8a605c1510aa2 0x16ac3ad8745139e 0x215642a854e8047 0x2abe1e582f9155d) (w 0x1aa2606c74b0eed 0x30462fc8c0f872a 0x13fa609c4390c5d 0x130427e4c158982)))) (q (q (q (w 0x1e1e3358786982f 0x261260cc9a50775 0xeb260dc0f70982 0x27845c54c1d93a6) (w 0x307e34186a69717 0x1afa610c6830d85 0x3d438c4c238c4e 0x309e33e86c2984b)) (q (w 0x29d25c0cb810e8d 0xe443544c2981f6 0x30b615586c09857 0x1a9c20884f317c1) (w 0x30be277868a97c3 0x5242a74c318d4a 0x30d62dd89909867 0x30de01880d7042d))) (q (q (w 0x220a61cc4b11105 0x2faa61dc8910c7a 0xa0c1de4beb8ade 0x30fe0aa8830987b) (w 0x220c620c4b30f45 0x224c25788889887 0x277e2bc89de988b 0x1e8a623c375112d)) (q (w 0xa141e04c399872 0x312e2dd861a9893 0x1ad2626c2eb0591 0x17cc3104c4f879a) (w 0x55c61f45f18be2 0x2cde59b8bd48be7 0x2eaa61fc2890781 0x1b425d5c52706ea))))) (q (q (q (q (w 0x1aca628c14b029a 0xc961e78401064a 0x26de1e589b717a9 0x16262c68589087d) (w 0x100a5c9c5711725 0xcb41e04c538382 0x344184c55877a 0x224a418c88d0022)) (q (w 0x31664418c578c6e 0x20c262dc5711659 0x2144414831800e 0x13bc272866098bb) (w 0x318604b82c898bf 0x317a631c2850779 0x139426b4c658b76 0x2ad412982ca98cf))) (q (q (w 0x31ae19686c298d3 0x2902636c28f0589 0x8fc2f34a4181ee 0x21d6272887498df) (w 0x27462d589d10a99 0x11fa638c3070771 0x31ce30d86150926 0x1052418c88d1061)) (q (w 0x31d6177888d871e 0xf9c63bc3890821 0x2b761768adc98f3 0x2c5a63dc3e70821) (w 0x2c5e05880b304d2 0x31f60cc80cd0339 0x2dc138846b0095 0xa9c15586c48097)))) (q (q (q (w 0x3206132825298ff 0x2de65d085bb16f1 0x320e18386790cc5 0xb12642c1ef0829) (w 0x3641dc4c87847e 0x31044494c89877a 0x322e0a381a49883 0x2b62646c1d90fcd)) (q (w 0xd1a569cad317d2 0x19a41ae865314ee 0x26225f4c6a30d52 0x17942f685ef046e) (w 0x27a64f48404991f 0xc4a648c0d50435 0x324e33386610662 0x2eca64ac4b30f61))) (q (q (w 0x9241ac4c978506 0x86410b82ca9933 0x27a61b289e89937 0x17942f68265049d) (w 0x327e0f087d4993b 0x100a41ec83d06ad 0xeaa650c3c903ae 0x1643094aa7954e)) (q (w 0xf0445040598c36 0x17aa651c2f705f2 0x125c2cb4ca588ce 0x195a653c6c30d82) (w 0x298c4a24ca985f2 0x8c42e789e49957 0xbe41a149e58ba2 0x1e5e1698796995b))))))) (q (q (q (q (q (q (w 0x107e20f85c31509 0x2bec1998409072d 0xabc31844098d4e 0xb401785ec8b87) (w 0x32c625b8758995f 0x2c0914cb3802a 0x46c6484cb58006 0x1b1265bc35906aa)) (q (w 0x19d4598462d8c5a 0x18641d883129973 0x1afc3608491065a 0xec430c4cbb8c4e) (w 0x32f635f86c10ab6 0x186c1d885550d85 0x2b7c352887b0ac2 0x109421f852908ce))) (q (q (w 0x198c33080dd1976 0xe5a65fcc5f0cea 0xf6c56f8bf90a5e 0x32ac18986c1197a) (w 0x32fc119822d0b9e 0x37465d868f18be 0x32ee33a86630cc2 0x202c31483e30d81)) (q (w 0x1a8c43d832b0b9a 0x37465d86a715f6 0x19d43318661084a 0x1854249861a9977) (w 0x32f625987a48927 0x22ea65fc50515bd 0x1ee2660c8c1095e 0x2443ce4cc38962)))) (q (q (q (w 0x20c3d54087810e 0x259a043c087102e 0x17fc1158313050a 0x198c33080dd08ce) (w 0x331e25788c8998b 0x2322664c10509fd 0x7343d34cc19982 0x2072665c8c11026)) (q (w 0x124a666c817095e 0x1734233843f198a 0x331662f8661084a 0x202c315827f0c31) (w 0x10ec23c8547072a 0x2eea30cc32b0866 0x133c2cd86190ac2 0x21ec62f84251976))) (q (q (w 0x198406e8cc50d4a 0x311444146198cc6 0x198430c8cbe988b 0x26cc64e461998be) (w 0x23ba65fc28b0006 0x1d6c3a2863709fa 0x205c0a287f689fb 0x5144014cc59142)) (q (w 0x1ff2667c8b1104a 0x12bc453881d028a 0x23ca668ccc5199e 0x16aa669c9310c6e) (w 0x1fdc27e8cd58af2 0x2d1227ec4af1206 0x24444128cc913e6 0x31146688cd309fa))))) (q (q (q (q (w 0xcc01481370376 0x86c12585ed0882 0xcbc0cd8cbf050e 0x151c405832d060e) (w 0x18ac21986a10bf2 0x186c5e485cf0936 0x166c2d18ba116f2 0x2b7c2b085630aaa)) (q (w 0x12e42128cbb0a0a 0x145c331866101ba 0x3d4527402998be 0xa6014861889fb) (w 0x18661de806d08fd 0x132c30a82af0c36 0x202c13f8493087e 0x1a9c43d8afb0656))) (q (q (w 0x1734212866301ba 0x132e33080290d46 0x1c62315cccd1049 0x158456f46a1820a) (w 0x133c30c4cbf8cc2 0xabc2658435197e 0x9fc249861b0c2a 0x1a9c195880b10f6)) (q (w 0xa435185cd15f6 0x198c330842501ba 0x209425788168053 0x18542e183bc8997) (w 0x24440944cf8926 0x1c39a45c39176 0x1a30cc941001a 0x202a39ac2e705c6)))) (q (q (q (w 0xa3a65fc2e705c6 0x20d2666c2c50542 0x3346455800d000e 0x1c10c82170589) (w 0x24f266bc235001a 0x1945be4cd9895e 0x2cb25bec2c7058a 0x12c43d24cdb8982)) (q (w 0x446684cdd9142 0x337e6448b7c99a3 0xef266bc01119ad 0x338613b8cdf99be) (w 0x207c003800d0e25 0x1a2240fc81f0022 0x1e72671c6c109e6 0x4441b4ce58966))) (q (q (w 0x339e4618007001a 0x33a6123811106b5 0x21b633184e910d9 0x89a675c09d106d) (w 0x33aa676c09b013a 0x1e0c34a4ceb8136 0xf0415083ba8f07 0xcac1a5839899df)) (q (w 0x2eb422a4cf184c2 0x33d62dd85ec99e7 0x2da267bc5bb0bcd 0xccc1dc4b698982) (w 0x99c13082c499f3 0x18a46718bd699f7 0x11042f64ce387c6 0x33fe1f18bda99fb)))))) (q (q (q (q (q (w 0x1a22680c4e709ad 0x12c44504abb9576 0x2a2a681c7a5114e 0x1852682c2cb04f6) (w 0x342613d8d078c52 0x342e13b8ab30779 0xb0a67cc32b19f1 0x1a1a161c26704c2)) (q (w 0x12c454f46879576 0x15bc2b88808953f 0x1fb40ea87c69577 0x343625787f68fdb) (w 0x12bc4914d0f9006 0x1f52689c8f11a23 0x1fc268ac9270a4e 0x5268bc8a70ae2))) (q (q (w 0x346604e80990136 0x237268dc4af0f71 0x91c1ad4d1d8962 0x348625887ae9a3f) (w 0x1ef2691c4af0fa1 0x349e4808d258962 0x2aec3fd85791251 0x2af655e88fe9577)) (q (w 0x3052694c6750d81 0x13c409b47498e92 0xf5420844f1827e 0x11d42388ab89a57) (w 0x34b624b862e9573 0x34be36186c1050a 0x4ea698c33719f2 0x9a409b45458a8a)))) (q (q (q (w 0x34d617382349a67 0x186a69bc28518e5 0x19a45844d39850a 0x325664a89309613) (w 0x12cc4014d3b91e6 0x2a7c68d87aa9a7b 0x167c69fcd3b1a37 0xb2413180b49a83)) (q (w 0x299e55d8a669a87 0x105255dc28519f5 0x34b43614d458722 0x34c42084d2d8d82) (w 0x167426b4d3187aa 0x92c1644d478b36 0x8f46304d49995e 0xac01882c89a97))) (q (q (w 0xd546a7cc911a9b 0x119c59d4d5186b2 0x1aa26a9c6a50d4e 0x1a2c27784351676) (w 0x1ac1dd4b3b9aa6 0x3556198833b1646 0x355e15282ab0589 0x35661648067051d)) (q (w 0x99c130822919f6 0x357602181389ab7 0x1b026afc3db081d 0x357a6b0c68307be) (w 0x11cc2a84d638722 0x359e1f886c29acb 0x35a623384611301 0xb226b5c5f90bcd))))) (q (q (q (q (w 0x135a6b6c5e704d6 0x20926b7c455000a 0x21626b8c79d0966 0xd6418948598a46) (w 0x35d621c847e9ae7 0x17dc5d6834b0d51 0x35e603681789aef 0xd526bdc38117f5)) (q (w 0x148c3e44d7d8702 0x13046194d7f912e 0x1f1429187669b03 0x36161c086a89b07) (w 0x361e28e85230fad 0x361c3f1851f1265 0x241c29387d29b13 0x36361be84149b17))) (q (q (w 0x362c48a4d8f85ce 0x11cc4ab4d899b12 0x1f4428f88ee9b23 0x365619883549b27) (w 0x1f726cbc6db0d61 0x1f7a6ccc92f0a3e 0x366e28f8d93095e 0x367617183ed081d)) (q (w 0x20926cfc0670589 0x35418c4da1895e 0x207a6d1c35906aa 0x26ba6d2c3eb07ce) (w 0x367c16449af850e 0x17c24d80789b3f 0x369e0cb819d0d8a 0x36a61c8838b103d)))) (q (q (q (w 0x130460a8c0d0cb1 0x9ac13282c89b57 0x2fce0de8bf29b5b 0x296a6d7c39316a1) (w 0xc141dd4db18136 0x8fc66b4db382ca 0x1a8a6dac5cb0b7a 0x174421e85cd0a8e)) (q (w 0xa0c6484db7886e 0x1d026dcc3bb077a 0x78c40e46fd8dfa 0x2c8a3a0c9a30f3a) (w 0x18c03d49a3850a 0xbb417788309b77 0x36fe07481409b7b 0x38417b8669067d))) (q (q (w 0x28340bf83ab0d66 0x3861e686e913aa 0x370621984390a8d 0x30da2e0c4270b81) (w 0x142443a4c37884a 0x188e32286228a13 0x31e23a0c7411995 0x7fc63a487583ea)) (q (w 0x31e66c38d8a98eb 0x347a405c0111015 0x10943c94ccb823a 0x2cbe0de8b2e8f27) (w 0x338a10ac215083d 0x29645b3441f845e 0x2f160028bc496cf 0x34c2214c41b0851))))))))) (q (q (q (q (q (q (q (q (w 0x298c6a94ce3845e 0x18862e386209a3f 0x28a2f8c5c50be1 0x11fa050c0a10006) (w 0x28e309861500de 0x325a405c2351015 0x7845d54c978016 0x34c6152862e9757)) (q (w 0x24e00086dd0125 0x1b7649a81c31011 0x198a668c8ab19a1 0x2f0a6a9c4e90d1a) (w 0xf445394d87848e 0x305c33587149b17 0x16ec5a084548e2b 0x52466d4b419302))) (q (q (w 0xc5904cdb8ae2 0x370e1cf840e9643 0x178601a85e11901 0x37161bb83e9081d) (w 0x371e48184b10f7d 0x37263cd84b10fed 0x372e66b8377081d 0xd5a6e6c1151609)) (q (w 0x173c0514dcf865a 0x172c6e9c43b1ba3 0xdf41bb8a509bab 0xc64002825094a3) (w 0x375e1248d1e84a3 0x376608a830f06b5 0x339640e820519c9 0x2df26edc1d50fe5)))) (q (q (q (w 0x2eb43004ddd80d6 0x12cc3de4ddf8bce 0x33962578ce49bc3 0x378e16382a30165) (w 0x6e26e6cdcd0021 0x379604d82c700d6 0x1854309806f0515 0x2cfe0f48b3e8517)) (q (w 0x31ea6f3c4f701d9 0x91c10b4de983d2 0x46c64d4deb996e 0xf343934ded822a) (w 0x37c618183549bdf 0x37ce30a84930c61 0x36062b48d811379 0x346fac0111935))) (q (q (w 0xb8c17382350e6a 0x3400887668e6b 0x17b26fbc945000e 0x169446b4cf399e6) (w 0x30544834df98012 0x11cc2a94dfb9232 0x37fe06981709bfb 0x1aca700c27b0589)) (q (w 0x1ea4ecc8e913b2 0xf5466b4e038936 0x34c1dd4e0587ae 0x382608983569c0f) (w 0x2ef2436c30d10d9 0x251a705cbfd04be 0x25164a289410cd6 0x1d9c4ed866b0c31))))) (q (q (q (q (w 0x2514003800d0022 0x34008821c928b 0x377a4a3c5cb000e 0xbfc4054e0d8492) (w 0x384600882169c1f 0x2fea709c235001a 0x19ac4ac4e1585c6 0xaec2074e1792ba)) (q (w 0x103a530c3d514c2 0x386e1c88e1985ce 0x32241de806d02e1 0x387e1428cde9c3b) (w 0x109c211842f1775 0xef41f08e0e9c43 0x25c1654e238782 0x389e18683b89c4b))) (q (q (w 0xc345de803106ad 0x38ae34386c09c53 0x3052716c5ab1039 0xf8c40f4e2f8a46) (w 0x304c3444e318666 0x17aa609cd2d1c56 0x304a719c5bd08a2 0xac1ac4e35866e)) (q (w 0x303432b4e37805a 0xc3417f868a981b 0x38ee12382ca9c73 0xd5a71ec2a71b3d) (w 0x2a6c4c94e3f81a6 0x304c1558e2a9c83 0x37cc15586149827 0x391608c83569c87)))) (q (q (q (w 0x383a723c24906a9 0x39261ab83590486 0x1c9a725c24319e5 0x2c2435946db8db6) (w 0x27243934b098a9e 0x30c46c249c98b56 0x36161738c869863 0x1aa2726c16d16f9)) (q (w 0x17e4727c6a5185e 0xa146c24e518722 0x394e10184149b0b 0x3ec4c44e55871e) (w 0x1a924c4c36b0a46 0x9246794e578722 0x396e17c83449cb3 0x251a6cbcd970ca9))) (q (q (w 0x251a72eccf919f6 0x395e3528e570716 0x397e1bd8385128d 0x1a9a730c3df0775) (w 0x443e24e63872e 0x1f6400387d9001a 0x2c3e58786c28f8b 0x4400680070efd)) (q (w 0x8ec1ac4e659272 0x9dc6444e678706 0x4400382189cd3 0x39b62d088f09cd7) (w 0x4400680071081 0x5143fd4e6f91ee 0x39ce0d289a11ce3 0x39d6457863b1159)))))) (q (q (q (q (q (w 0x39c273bc6750d49 0x11cc5834e7182a2 0x39ee1ed83b89cf3 0xb1273ec3db0d81) (w 0x1f4a73fc23704e6 0x21323e9c10501ea 0x3a060068011000e 0x3a0e0ec81d50f31)) (q (w 0x3a160a481510fcd 0x228a743c1470fe1 0x3a263e5881101ee 0x1f4c3e480f71109) (w 0x7140e487b0910b 0x3a3600680149d17 0x1ca2740c92b1d01 0x24dc0068011000e))) (q (q (w 0x3a461f484109d1f 0x23ea30cc0110c31 0x5e2749c6450c7e 0xd1a74ac00f0026) (w 0x5145f94e97820a 0x3a6e0f784129d33 0x341a74ec3071745 0xa9c1624d0784fe)) (q (w 0x3a8616984029d3f 0x3a8e1b281c70801 0x30aa752c49b0c61 0x18cc4984c2b8bf2) (w 0x19144794ea7925e 0x85a755c86f1d53 0xc419d8d551c0e 0xcc419b835506ae)))) (q (q (q (w 0x3abe3a888e89d5b 0x65c0c980770b29 0xb440418a4e9d63 0x32a62608ca89d67) (w 0x1df275ac6351261 0xc8417d866f0e12 0x16ac3348bc685f7 0x173435143218d66)) (q (w 0x99c178466f8ba2 0x2f1e00583128e13 0x3ade3ed81c71041 0xb1275cc2eb0825) (w 0x2d9a75dc3b90696 0x3af621384250862 0x27661e8857713b1 0x3afe1c683951cdd))) (q (q (w 0x104a760c30d0cc9 0x8bc5684ec385da 0x307660e855095a3 0x2ca762c2491aad) (w 0x6e2763c2b10556 0x1892764c09d021a 0x1ccc5cc46258ede 0x2e6623e861a8edf)) (q (w 0x3b2e126811106b1 0x377a766c64f1b45 0x1b4a767c5e71b5a 0x10fa1b0c36906c2) (w 0xa1c1634ed1975a 0x296a76aca9b1da7 0x32bc6794a5b812a 0x23bc31b89109daf))))) (q (q (q (q (w 0x3b6e2a086a69db3 0x16ec6b5c23f1ad5 0x886110876c9dbb 0x16ca3b6c5410b65) (w 0x159a76fc5170ad2 0x5540dc4ee18286 0x13a426b4ee38212 0x8dc1a44ee58cce)) (q (w 0x283451b8b089dcf 0x3ba603e82c89613 0x29ea6accd59190d 0x275c0d44a7b9566) (w 0x1a9a776c3ad1dd7 0x2b32777c6790716 0x4043634acd8456 0x7422e87369de3))) (q (q (w 0x123402784e30176 0x6940d185ab0d66 0x1d843c7818102fe 0x1c944c586eb0dae) (w 0xf340a285790756 0x138e1758ba4809f 0x2a225d2cb1d0b65 0xce409d8137004e)) (q (w 0x15c46194a898666 0x19ce26e86729de7 0xfd277ac0e9067d 0x19d43614ef78542) (w 0x1cac4c58ab69df3 0x2d461c48b509df7 0x1042778c0fd1de1 0x15bc3594efd8716)))) (q (q (q (w 0x195433986589dff 0x1df63be844b0ce7 0x3c0636586d30df6 0x395a781c5bb1975) (w 0x3741894e578bf2 0x1da63b4877c9e0b 0x19ee2dd867b1da1 0x3b6a3bec8851031)) (q (w 0x16ec6794ed18726 0xa7c15586169e0f 0xea4063831e9e13 0x1d4059431f875a) (w 0xd546cf8d4e9e17 0x2cea6a7c2491932 0x1b02786cd1f0662 0x3542787c3370666))) (q (q (w 0x3c4611d8d519b3e 0x31b2789c5b70cb1 0x119c5ff4c6d9b3e 0x2e5a5ffca1d1cee) (w 0x287473b8ef908ce 0x16ec1818ba29e2b 0x19ee313867a9747 0x3c5e196833306a9)) (q (w 0x3c2278cc23b1b45 0x18f44804f1b80d2 0x29744a44f1d92aa 0xd9c200499f933e) (w 0x22ec31e88c694bb 0x3c8615383fa9e3f 0x195a364c4c10d91 0x2144804f238982))))))) (q (q (q (q (q (q (w 0x1ca431d877e9e4b 0x241238d509e4f 0x2ed61418bb49e53 0xd6a795c9f91d2d) (w 0x44003800d042e 0x200a796ce0f046a 0x3cc64008f2f8c66 0xeec1e082a107f5)) (q (w 0x2404257895a87f7 0x437381529e67 0xabc15283bc8003 0x694048890282a7) (w 0x2dbc31f89568dcf 0x3cd64b681a48c7f 0x1d6c3788a0d0641 0xb6c202432192d6))) (q (q (w 0x2d1279bc36305b7 0x253a599c1051666 0x20c4e24f398c86 0x3cee2dd84928107) (w 0x23ec79ec4af12a1 0x3d0631b88029e7f 0x36c6334f438fee 0x253c2dd89569e8b)) (q (w 0x25727a3c6410c7a 0x3d2e4818f498c6e 0xa2712c2851c49 0x23f232fc65d0cbe) (w 0x23f27a6c6450c72 0x3d4647d8f4f8c66 0x3b9a7a9cf4d16dd 0x18dc4984ee78daa)))) (q (q (q (w 0x20e16880829eab 0x248a168cee70de5 0x14742d54ee78c66 0x3d3e31e8f4e9eaf) (w 0x2bb27acc46b0091 0x32576cbfb053e 0x9941ac4bfb9aaa 0x191432188f89aab)) (q (w 0x2c4432089369eb7 0x10dc2e688df11ee 0x51c57f4f5d8b96 0x3d7e2fc85ea95ff) (w 0x6360c681850775 0x1a9427684670a8d 0x17e44b34f618d4e 0x3d9617282c69ec7))) (q (q (w 0x18e43ef4f6784ee 0x2a3462387c89ed3 0x2a3456087cc988f 0x221407d87c2951b) (w 0x2440d34ac189f6 0xb227b6c0f71ed7 0xb227b7c2e90476 0x39aa7b8c23b0e72)) (q (w 0x1a9a735c235001a 0x2b7a7b9c683071a 0x340b84f758cea 0x28ec4654f778022) (w 0x28941f1800c9ef3 0x12362468a829ef7 0x3cb2601c4411805 0x1b027bec38306f2))))) (q (q (q (q (w 0xd5a756c3df1d5a 0x15c457f4f7d9efa 0x3dfe4f982dc95ff 0x185a30cc9410c31) (w 0x85c1aa494188fa 0x3e0e003800d1f03 0x10ec21e859713dd 0x33427b80ee9f0b)) (q (w 0x1efc2b787ae9f0f 0x3e2e27b886a9f13 0x3e3640183d112b9 0x248a7c7c06502e1) (w 0xf027c8c803028e 0xf027c9c80b1cd6 0x3df27cace6b1eee 0xad42014f979c1e))) (q (q (w 0x25ac4ea872b075a 0x188c4504f998de2 0x23c40a487f69f37 0x3e7e1218da29f3b) (w 0x268415b82b9136d 0xae61e581511f32 0x17162e485c50d25 0x172621384210bc9)) (q (w 0x1d324dbc27f17b5 0x8747724b5396a6 0xef27ccc30d1c52 0x1d40cc4fa184fa) (w 0xc00281709f47 0x54c13f86149f4b 0x347078e6082a7 0x3e564058f949cc3)))) (q (q (q (w 0x3a327d0c3e11f41 0x3e4a746c0070022 0x202a7c9c3df07c6 0x140bc4fa78662) (w 0x16ec5324fa98006 0x1dc0ca4fab92ce 0x3ebe34086a69f5b 0x35e27d1c3f31f45)) (q (w 0x26726bcc49d18fa 0x3a409b499d81b2 0xfcc2c9862c9f63 0x3e0e4058f828c5b) (w 0x3ece07483f1032d 0x39227c0c21b1f01 0x2fba7cbcf970706 0xc347be4fb587c6))) (q (q (w 0x3ede1e4879a9efb 0x3ee61bc83031c11 0x33f27ddc5bb1c95 0x38e43534fbd8b6a) (w 0x3efe23f86169c73 0x1684316827f0c52 0x9bc13085e69f83 0x35e66bc81989f87)) (q (w 0x3f1640b85a311e1 0x1e6a7e3c10d1081 0x22c27e4c1db03c6 0x93410e4fcb895e) (w 0x2fbc7be4fcd8b7a 0xe3433c86a69efb 0x3c00987289f9f 0x34466888fc49fa3)))))) (q (q (q (q (q (w 0x3f4e47d861f11f9 0x39ba7eac94718e5 0x3f527ebc7f707ba 0x3f562d18e6b001a) (w 0x3f6644183671201 0x3400380110ec5 0x3f767e588a09fb7 0x3f7e1f983f119a1)) (q (w 0x3f8629d80eb0275 0x3400380110eb1 0x3f960ed87f69fc7 0x3f9e17c84c10cb1) (w 0x214c49d88e50e01 0x1fae13187ea8e03 0xab61fb82ad0329 0x3fa630a82a10515))) (q (q (w 0x198433180dd10f5 0x1984782866281bb 0x3fae25788409e0b 0x3fb61dc865b0d81) (w 0x4ea7f7c2af0c29 0xbdc1a44ff18a2e 0x3fd62198c349fe7 0x1b1267ec23719f9)) (q (w 0x70c3f94ff78aae 0x3fee14f8e6a9ff3 0x32b27fec1c30fe1 0x447724fff846e) (w 0x7343cd50019016 0xfa469650038386 0xc409c5005845e 0x40264058ee4a00f)))) (q (q (q (w 0x402e2d185a52001 0x4036196833b0cc5 0x402a36ec6dd1055 0x1684366500b928e) (w 0xf5463b46cd9f2a 0x31de1f48c76a01f 0x3e0e11a80111f05 0x32368018c8d0f39)) (q (w 0x104a808c1c31649 0x374c735501383ea 0x1ff26e9c94718e6 0x11f41115015837e) (w 0x19f469650178846 0x28940b85019845e 0x3694208501b8776 0x40767b086c29b4b))) (q (q (w 0x407e3ef81e11191 0x40860e781c90f99 0x408e0e781e10f85 0x402600889472011) (w 0x4400680071091 0x17e473b8da2a04b 0x70c3e050278486 0x7543f350298392)) (q (w 0x3f8a814d0290f86 0x149c4804fe3927a 0x25d4257902b8fa2 0x3396672882492eb) (w 0x22d2812c91d2049 0xdec60f502d8a4e 0x3a6e1768e9aa05f 0x383c818ce6b1cf5))))) (q (q (q (q (w 0x11042f55033908a 0x40de3d98e8ca06b 0x3a0c3e081df0f35 0x1f140ea8fda9d07) (w 0x40ee1f68e9aa073 0x40f662582a51741 0x258a81fc56f1205 0x1f2a820c7e50a4e)) (q (w 0x39b4477502da05a 0x36242d08d14a087 0x33145804d158b52 0x15e448150458fa2) (w 0x12bc7f150478fee 0xbb47f150499cde 0xbbc0fc8d44a097 0x9ac5de8c30a09b))) (q (q (w 0x413e1be822b04be 0x25d62d489750b55 0x41460e681df0f85 0x41443ce81c90f31) (w 0x1f440ea87f6a0a3 0x1f7c0ea8802a0a7 0x414e82984af20ab 0x40e43e281d50ffd)) (q (w 0x415e78b8da2a073 0x41660d287511ac9 0x409282dccab1015 0x3e2282ec3eb07ce) (w 0x202c5194f89896e 0x317c2fe85469467 0x25da82fce77143a 0x2fba830cc1513e6)))) (q (q (q (w 0xac579506387ae 0x8ac7cf85bea0cb 0x22dc0a88928a0cf 0x2b760fc8adca0d3) (w 0x41ae08c811d0439 0x20f27cfc22b1f3d 0x384241ec80b000e 0x38460068235000e)) (q (w 0x1be2616cc2d1a59 0x19d468f46f987da 0x2d5412f840e9a3f 0xcc418c506d86aa) (w 0x345e68b88a4a0df 0xd5c1ac825f1c1d 0x41c61ed88451abe 0x26ca41ec37d1079))) (q (q (w 0x3a32286c0330a1a 0x73480187b310ea 0xbce15582f29d1b 0x22923d9c4b70f65) (w 0x69473987f1028e 0x400e1f584109ce7 0x368a582c10b1609 0x368a59dca631676)) (q (w 0x4da128cb5504a2 0x25dc3fd4b5581ca 0x9ac2f35073964a 0x3f6a83bc24320eb) (w 0x147c4884fdb8ffe 0x366448750798fbe 0x1f2c28f88a29b33 0x1f0428f87f8a0f7)))))))) (q (q (q (q (q (q (q (w 0x380e1588e02a0fb 0x3e1a752c2b11d49 0xd045604f87867a 0x3e860af8fa09583) (w 0x3f7a825c2ef2095 0x3c6fc4fdf87ca 0x3b8e0f28ee29bf3 0x381a5fdc5d117f5)) (q (w 0x8ac7284e0781aa 0x2a261158a889ca3 0x8827e0cfa11f81 0x174433d42218b8e) (w 0x20e0e580828cf7 0x409a759c1cb1d65 0x70c0275027870a 0x30c61c08c30809f))) (q (q (w 0x1982786ca631e19 0x4c6fc507f8b76 0x409e11590269bf3 0x2bfa530c37714c1) (w 0x76c4ef4aff8386 0x46c08a821893bf 0x420e3d98fe2a103 0x248a74dc3d71d35)) (q (w 0xa9473550858c6a 0x40c64059030854b 0x1f2a843c14918b5 0x3632844c7a503be) (w 0xddc7484d8d85de 0x211441e90709d23 0x58c5b5483d87b6 0x41c62bd8ade96d7)))) (q (q (q (w 0x1e2a845c0f71649 0x1094330508d879a 0x42461bb8d2aa11f 0x206c3d781c50fa9) (w 0x42560e2879aa127 0x200a593cb270f85 0x2c9284bc825037a 0x6f484a5099837a)) (q (w 0x85c6be5095964e 0x416c003800d0022 0x1a3c1ea904f046a 0x413e153838114c6) (w 0x30c6115826b1861 0x33ca84dc2af1be5 0x1c0068011042e 0x427e4a3909d846a))) (q (q (w 0x389c209829f2065 0x256a819ce9107b6 0x41c44f74de19bc2 0x24b221ec5d1087a) (w 0x51c5b94eb59d6a 0x41c611d8a2a96e7 0x229a850c30b0435 0x23f2851c8a30a3a)) (q (w 0x42964b2894b0c82 0x337a853c2eb1a7d 0x482710c2851c42 0x422c40150a981aa) (w 0x353a855c7df104a 0x240a856c249149a 0x1042857c94f0c82 0x172c4a389bb06ee))))) (q (q (q (q (w 0x26ee17182e71c1a 0x32343d890151039 0x244485588b0a02b 0x24d428e8916a157) (w 0x42ce2b785aaa163 0x280285acae31fc5 0x367c6664a0187d6 0x26ee4dd82490826)) (q (w 0x333648f863b1241 0x1ff285bd0970fbd 0x12cc3da50b9837a 0x19ac2db8d96a177) (w 0x42fe2b7891ea17b 0x430645686351161 0x30ca861c27b058d 0x262c4e783ab161a))) (q (q (w 0x3c661158f18a18b 0x2dba747c6351d1d 0xdf47cf50c78c72 0x43260a283aa9f3f) (w 0x6f440250cb879a 0xddc63d50cd8fc2 0x37be2bb8dee98f7 0x2132867c37f0829)) (q (w 0x198a7f5c7591fd6 0x1b044a385cf1016 0x7443ce50d18df2 0x2c9e84a8b270fce) (w 0x1f147ed81bd103d 0xea284acb2705da 0x3a02869c3c304e6 0xbac20747b38f66)))) (q (q (q (w 0x435e25787d6a1ab 0x256c488851d1261 0x2dce5b98e2ea1b3 0x22d286dc37d19ad) (w 0xb9c20a50a3a146 0x3a14738881aa1bb 0x304c1be9032a1bf 0x3a441ed84130822)) (q (w 0x3b0e1f68ec29827 0x36e2722c30b1c89 0x36e6090801301a6 0x40ce1aa82bb0771) (w 0x39aa870cd4d1b71 0x383c81950e384ee 0x439604a8ed2a067 0x408e81090231025))) (q (q (w 0x2322873c1df0f4d 0x3462874c8c50c6a 0x2bca675cceb03c6 0x1ca2570c30d15c2) (w 0x3bfa875c7590c6a 0x39825d3c56f174e 0x2ef2876c3bd07c6 0x1947bb823b0586)) (q (w 0xf041ef83e302de 0xb0e18682831c4e 0x3986876827d1cc1 0xef41dd830b0431) (w 0x5940ac87629eef 0x43be1ba87e0a1db 0x204a873d0e70f99 0xa1c5cc4ff99ff2)))))) (q (q (q (q (q (w 0x43c61728d1a9733 0x64a879c11917b9 0xc2c1e050f583e6 0x192c4bf50f7850a) (w 0x73c3f3464b8c9a 0x205a4bfcff903b6 0x1c4a7fcc8bb039e 0x1d9a87cc837039e)) (q (w 0x247a3b3c16502d2 0x13047895085a10a 0xb6e1b982da9e27 0x11fa1b9c3cb174d) (w 0x8ec16250fb8922 0x30f661e8f76a1fb 0x31aa3b8c66b0ee1 0x36c3334c6b8662))) (q (q (w 0x7843cc4f7781b2 0x359440b50ff83c6 0x21cc2ca51019046 0x1fcc0ec87a6a207) (w 0x19044804fc99f92 0x10044c783aaa20b 0x25324c7c7310e4a 0x71c3e8494da20a)) (q (w 0xb2c13390e2a20b 0x189c5b651078592 0x3f4c3584b6d8866 0x442e14183c0a213) (w 0x443618784d10ccd 0x3ede2008fb70f49 0x1fdc4508577189d 0x10844c84c4f91e2)))) (q (q (q (w 0x3f4c627510f885a 0x1fdc86588a0989f 0x1e1455b5111902e 0x444e1ae8e5a8f0b) (w 0x186a3becac10ef9 0x310c4494e1d9c3a 0xf443358a729887 0x4456154807a94e7)) (q (w 0x102633a84091df1 0x445e0b281690eb1 0x10fa88cca6d0809 0x324a88dc93d11ce) (w 0x447621384250026 0x4e409f833501dd 0x3b9e7738920a23f 0x21fa60ec3cb1839))) (q (q (w 0x18f44575121951a 0x18dc4a851239142 0x18f448151259e9e 0x39e4424512792ae) (w 0x474389877f1082 0x7043cd477f81e2 0x5442a74e798396 0x44ae4bb87512253)) (q (w 0x39ba896c3cb1755 0x371c49a512f8c7a 0x44c669089189b8f 0x41443eb8e8b1039) (w 0x3fe67fc88f29d17 0x23cc45d81e30f55 0x44ce3aa898ea0a3 0x36827a8d1251ea1))))) (q (q (q (q (w 0x3bf2663ccc7039e 0x7043fd4da187ce 0x6f440951359036 0x1f0289bc7f30f9a) (w 0x327c45f5139838e 0x407e257901e993f 0x101289dc38b1bd1 0x12bc453474f8e9e)) (q (w 0x44fe0e388b8a27b 0x45064d0875116c9 0x3a8e75180f512dd 0x16526e8c5cb1ba1) (w 0x1ec28a1c433086a 0x43fe87f87d703ba 0x2d2c2dd84972205 0x451632088c4a207))) (q (q (w 0x42928a3cd131231 0x440e7a8859d2206 0x23c2692c1f91a49 0x248a8a4c9230c6e) (w 0x3543cf514b8c6e 0x2b663378ad88f3f 0x19828a6c4990095 0x35128a7c6a30bba)) (q (w 0x24d28a8c39115b6 0x21d442f5153895e 0x70489c515598ea 0x455e1738d44a273) (w 0x251c86ec38f21b9 0x45660fa88751402 0x2cae0e78b2b16c9 0x22ec40b81cb0f55)))) (q (q (q (w 0x1ff40e0881ca2b7 0x1b024bfc97f1182 0x196c76289b51d3e 0x924706894706b6) (w 0x3d4c7dc81131cce 0x27b64f681a29d3f 0x16ec24b84c90b2d 0x16746694fb99696)) (q (w 0x2fc62198bf0a2bb 0x4292577caef0ec9 0x440c2d4915f9f72 0x273c8948d12a2c3) (w 0xcbc09e89750eb6 0x11ac25c85111016 0x41fc331826519e2 0x18a435b8bad1302))) (q (q (w 0x2d2c2dd89c7089a 0x164421f85a50ad2 0x45748b085931ba2 0x33c685291031ea2) (w 0x16947fc8cc722b9 0x2302678ccf10b3a 0x29fa873d0ff21ce 0x1ff474283c9218a)) (q (w 0x25fe4bf89191182 0x1e7e288879f1385 0xa9c4da82c51ea5 0x139c653833307ea) (w 0x3742ef85dd0a2a 0x453c28a45dd8b3a 0xa9c8a68d1a94ff 0x139c2cb8ca707ea))))))) (q (q (q (q (q (q (w 0x2f7c1c3820914fe 0x1a8c2b4897f0bba 0x28743cf835d0cea 0x2b642d2859d0746) (w 0x17762ce867517e2 0x26d461682c514c9 0xd2c195880b07e6 0x17dc2de866301ba)) (q (w 0x19bc1d185dd172e 0x19d43518a1d15f6 0x2b6206ed10319e2 0x167433a8bf11f72) (w 0x1e7e2fb90a48bbb 0x1a8c06e85dd172e 0x440c67886750cde 0x17760df801481bb))) (q (q (w 0x1674881915f1ea1 0x2f7e35b866492ff 0x33c60dd8eb91d15 0x3a141d5497592ea) (w 0xfbc2718d3ea18b 0x3744bf8f532206 0x3f9445d40dd8b3a 0x26664cc88c89fcb)) (q (w 0x43fe2a48d692149 0x3d428a6cc470809 0x14ac2d684ed21fe 0x2964881897f0b26) (w 0x199287fc0dd0a0a 0x1b641d582f70a0a 0x1ff40a48d650eae 0x19d429688f3125e)))) (q (q (q (w 0x16ac80f8fe4a29f 0x4314586854ea2bf 0x273c3b286d91d0a 0x145c2d2915f0eb6) (w 0x329c1e1914f0a6a 0x43fc296867509da 0x2c362b4910301ba 0x19844058e570b79)) (q (w 0x40141f685051386 0x329c2cb843b161a 0x14b4881867509da 0x14b48a380dd21fe) (w 0x1d5a586d0ff01ba 0xfbc2a688c30ede 0x12e41ae84730786 0x298c49c87d9108a))) (q (q (w 0x24ac48e88f714b2 0x440c2b48b0d172e 0x43fc29885350a5a 0x37445cb452d81ba) (w 0x14c4296897f0b26 0x37688180dd21fe 0x10bc218859d0b2d 0x10c42ce85948a5b)) (q (w 0x145c5954431885e 0x22e487c877f0a2a 0x3c21084250012 0x13ec6fc88150026) (w 0x2364471847311ba 0x25d45b7453191a6 0x14c43ad8f4d171e 0x184c4718d65139e))))) (q (q (q (q (w 0x1aec33a858f11ba 0x54429684310d6e 0x44743308df9102a 0x109421188d911a6) (w 0x13ec1d180dd084e 0x74c3f340dd8ad2 0x14b689b91390f86 0x1f42298c3750fa9)) (q (w 0x2fca2cac7f7037a 0x20a444b876f828e 0x205a3bfc7e3100e 0x22c23ecc7f711d2) (w 0x9dc405491d997a 0x2ed460c4975860e 0x2c3606e912294b3 0x25d61de89750775))) (q (q (w 0x3182595c3e11fad 0x18f47324b8f8496 0xa364d2828c9833 0x3186126811d15e5) (w 0x2fd4035815b0431 0x56c10e4cbd9c4e 0x90c2888af29bf3 0x44f445845119d82)) (q (w 0xf844a34e579142 0x3d7e11f8f5ea00b 0x43e6228824b0bd9 0x26940ad82190771) (w 0x1e5a52ccbb514b2 0x220c3e881e11396 0x1e5e47988bb11fa 0xd524e5c15f1bf1)))) (q (q (q (w 0x37e61868e5f0486 0x91622882450bd5 0x43fe0af815b1081 0x3289bcc611979) (w 0xa0c10c4fa19f42 0x44f613582c4a273 0x337a8a3c1850825 0x453e20082cd0786)) (q (w 0x457e24b84911459 0x3b028a9d1531205 0x398a8b0c4e709e6 0x139c2798bf715f6) (w 0x3742ce8e5689e7 0x440c2ce8fb881bb 0x1f9c0eb879c9cc7 0x453e8a78404a2c7))) (q (q (w 0x25427f2cfe511e5 0x355c7f651658c7a 0x17ec80c800704ee 0x296412590f91c66) (w 0x267c53283e5108a 0x3741f28845172e 0x38b22fdd10312fe 0x1cc44b58761034a)) (q (w 0x145c299914d0e56 0x1d04165846d00fa 0xba412f826b04d2 0xb340a183071016) (w 0x337c1de83b9089e 0x3d4c1f2828514b2 0x163c2b485fb1f82 0xf944228b970b4a)))))) (q (q (q (q (q (w 0x3304881897f01ba 0x113e881897f0b1e 0x14ce1ed884f1cf5 0x7bc68d81ef1929) (w 0x14ca2fdc1ef1556 0x1b3232ec4d10cba 0x337c18382e305ce 0xf6c42282851cf6)) (q (w 0x124424b8612909f 0x3d4a264c4c90b2e 0x37422784fb109e 0x213e7a885a52206) (w 0x337c18382e71015 0xf6c42282851cf6 0x3a743068f0e92ff 0x3f044bf8f529557))) (q (q (w 0x3748818f51109e 0x99c5ff444f889e 0x325668d8c94909f 0x3252279c4ed09e5) (w 0x1c241368797016e 0x17e457d8e770a2e 0x8261048b6f0cea 0x8223cbc9471465)) (q (w 0x142c33085bd1ebe 0x12643668afb0a0a 0x329c2cb83df07c6 0x19d42b484fb09e6) (w 0x8262ce8f850b4a 0x9dc69482ab19bd 0x3d4c57d8f9507c6 0x3e1410485351ee6)))) (q (q (q (w 0x19d406e859d0b4a 0x270a104d103089e 0x1b341d88afb0a0a 0xf7c1f184910c2e) (w 0x13ec65385970d7a 0x13ce2d2859d0cea 0x2fc427984ed15b1 0x398c65d85cb0b3a)) (q (w 0x113c33a80dd0412 0x3e9408f4209a206 0x2b642738a7f0b4a 0x32242ce8bf1194e) (w 0xe2c1c982a5175e 0x125c2948a1d15f6 0x8241ed8e7d108a 0x440c227867501ba))) (q (q (w 0x34c466f8f52823f 0x82633a83e5185a 0x6140c5804b1a7d 0xc1c1c68709077e) (w 0x18a430689471cba 0x3c5457c82091976 0x164c29486a30b1e 0xf944228b970cea)) (q (w 0x30b48a38bae8413 0x8241c590d1054a 0x21145cb8f1515f2 0x16442c783e517f2) (w 0x113c33a811f0b26 0x205a08fd10301ba 0x389a104c8bb149e 0x26421dfcbf500d6))))) (q (q (q (q (w 0xb0c579851320d6 0x1442161c5a50492 0xc345128f7b0d76 0x13ce1868b1a889f) (w 0xa34279811902e1 0x3a7c1618ead089e 0x2fc47c285a518c2 0x45842ce8597092e)) (q (w 0x2fd41df81708587 0x16f48868b310f1a 0x2c3488185a50586 0x332c7a942c3823e) (w 0xc3416183e5197a 0xb0e08f9103161a 0x2b82227c3c31389 0x1b348358af30482))) (q (q (w 0x457c30b8ead0512 0x3ee42cb84970922 0x458427d8f850992 0x1674881811f1f6a) (w 0x2aac1d044c98b4a 0x38a45798f7d0482 0x374465e8e27023a 0x374264859307ca)) (q (w 0xb0e08f91030586 0x16f42f185490a29 0x4648868bdd06fe 0x2fc4299865d1c8a) (w 0xf6c8b0830d194e 0xe840c68c128743 0x440c161859d0b4a 0xe8608f80dd061a)))) (q (q (q (w 0x32f4748811d1079 0xa14264818d226e 0xf6c73d83a120c6 0x440c16180dd061a) (w 0x37e44a3411d823e 0x8741df83df07c6 0x3b042688cb918c2 0x14241ab418d8cea)) (q (w 0x16f47da8e5f143a 0x32e41868ec1031a 0x47c08e80dd0cea 0x184c47140dda206) (w 0x1adc21384230c7a 0x109446984310cc2 0x458a06ec0dd084e 0x2af4480411d9cf2))) (q (q (w 0x37bc54a871e823f 0x1bdc25281a4831b 0xb0e24f85510eae 0xd6c66581190431) (w 0xd7417b8a808233 0xe861248c9906b6 0x3cb47078cf906ad 0x8ec67d83588863)) (q (w 0x9ac6cf44318862 0x86c01582ca893f 0x38ea264c30b06a2 0x38f438144f38056) (w 0x14461638b6e8a0b 0x423a28ac54117a1 0x1df44074533884e 0x19e48004549910a)))))))))) (q (q (q (q (q (q (q (w 0x27cc281459195be 0x220c35088168b2f 0xb412945e391de 0x1f4484688a08cbb) (w 0x1af648187f7102e 0x1a9a366c9d31865 0xe2c66b477d8b62 0x13043ec478d8722)) (q (w 0x1f66477890311e2 0x203e0d189771d0d 0x357c1ed838b17b5 0xe2c42290e2907b) (w 0x357c1ed8d63107a 0x221604281a6907b 0xe5a4f9c2851c39 0x353c5b74a25866e))) (q (q (w 0x16242d94a33859a 0xdec6ca86a694ff 0x33cc13d85c09503 0x2a561728b8f058a) (w 0x2aae0a28f351941 0x28ce2018ea11465 0x66a55ec2e31c01 0x99c78c4ad98562)) (q (w 0xc005812095c3 0x138405e873695f3 0x4b405e81a289c3 0x62c05840bd81e6) (w 0x256431b88fe81e7 0x1cde0b48c3e8317 0x652586c00b1bb9 0x2e9258dc07302ae)))) (q (q (q (w 0xa9c7fb42018402 0x3b025d7c6291e12 0x34c1e04bd18972 0x27dc56a4bf98616) (w 0x324fbce2f0cd6 0x304e1418d0b156a 0x17b25e8c66917a1 0xde41ab4c3f8492)) (q (w 0x5940b685a6992b 0x34dc5da89f2994f 0x2d624f9c59b0b3e 0x33f42814b59849a) (w 0x2ed636a89f10692 0x110422385eb1259 0x32ee0a28b329973 0x13042a94cc185f2))) (q (q (w 0x34c619986c299fb 0x1a9a6b1c6830d4e 0x32a26cac6831e1e 0x1d442a947858f0a) (w 0x37767c5813a9ba3 0x37be00680071be9 0x2f6a6fac1052255 0x2e346194df999f2)) (q (w 0xbe44584e019952 0x51c6e8885c9c3b 0x311e62391209ba3 0x2a9a716c1c71ed9) (w 0x2e346544aa785f2 0x2e342a74d819b02 0x195e17b81430cae 0x2c4216bc2d70da5))))) (q (q (q (q (w 0x281c36146d38b92 0x41cc40788a49c67 0x3d40e389e89c77 0x38f667c86a693d3) (w 0x71c7514e458d06 0x39e61c28f109cc7 0x228473dc285229d 0x27b40ba81510e56)) (q (w 0x220c7ec81051d2e 0x234c7a890a50492 0x9ec7354e7d846e 0x220c7ec8e969d0f) (w 0x3e5a74fc2370492 0x3a5c4414ea18216 0x29fa751c2370492 0x1d405b8043026a))) (q (q (w 0x4d6102841480eb 0x2d2c2c386b715bd 0x29fe2dd859d0b36 0xf9445d8c530fed) (w 0x22ea5a5c3c307b6 0x148c5c14c539fb2 0x403411f800c9707 0x27cc0348e411566)) (q (w 0x166c2dd8c4b18e6 0xf941dc4e41850a 0x27dc481897105ee 0x38bc3a6871d06d6) (w 0xbac45d4ead81ee 0x69c5bf81c70f56 0x28fc124807d058a 0x2cbc3fb8ead1106)))) (q (q (q (w 0x3dc717874d0dee 0x43fc7114ead8982 0xa1447b82e91c4a 0x2edc71b809e9c47) (w 0x271410483c306ba 0x2e4445d8e2322b6 0xb14166807d102e 0x2d2c53c4b91850a)) (q (w 0x1dcc39587d90cb2 0x6a4378896b146e 0x205c5c887f7028e 0x1f447888ef0982) (w 0x2e4614282c5059a 0x456c45d91190cb1 0xb94171835d05ee 0x3c47cb8c9906b6))) (q (q (w 0xb142da82cd1722 0x23dc51f82491dae 0x23c447784c1050a 0x1fdc59e88ba9723) (w 0x25c40a3835d1fb2 0x1de437b871d0352 0x220c08284c10cb2 0x194c5a5811e967b)) (q (w 0x1bc44b587730e56 0x328c1dc81430352 0xb342da8b3d05ee 0x264c162807d1dae) (w 0x23fc75687d10982 0x220c0828901050a 0x2cac3fb4b3d91de 0x381445d8e7d0382)))))) (q (q (q (q (q (w 0xa1447b88d319be 0x3d34434823f1ea2 0x70473e4b2ba14a 0x3f5c1ea8b4b9176) (w 0x429411f8ab31cde 0x3d344348b2b057e 0x2d445a587f69657 0x2cac1de8bdb21fe)) (q (w 0x1f445c88b3d0496 0xa1472088ff1d5a 0x23bc2cd88f111ee 0x1674480859f102e) (w 0x3d3443490a51ea2 0x44a40dd8ede9657 0x1d2c3aa81a3182a 0x2cf626081510dae))) (q (q (w 0x9cc2da8ed70595 0xd241d78659046e 0x2cf438d87250eee 0x23c40a884c105f2) (w 0x167447781050b36 0x35b25a5c59f102e 0x31ca5c8cddf1dae 0x80c00584150576)) (q (w 0xdac17b87d11dca 0x3a8c1a488bb06ba 0x414480859b1d3e 0x167c40b859d11de) (w 0x44a25dbc2370b76 0x31ca6b6c4ff1dbe 0xbdc00583af04e6 0x35b425c86671926)))) (q (q (q (w 0x1d544ea81a30376 0x1c6c38b86d70e96 0x23fc2dd8b91176e 0x23bc44181051696) (w 0x21a48528f510b3a 0x2cac45081511e9a 0x166c478859f102e 0x183467d8e6e976f)) (q (w 0x1b0c35f8bcf1e2e 0x44a42a9856908de 0xde47434d6d82a2 0x1f43e88a3f0706) (w 0x1bdc4f881a91706 0x391c6b687570ea6 0x1964334811f05ee 0x23dc59e87770ca6))) (q (q (w 0x167c40b81511202 0x23fc26085b50492 0x23c42ce88ef0b76 0x27c6824b3d8b36) (w 0x2c1c1880b152a 0x2f0c3e8832b000a 0x3c407b8c9906b6 0x9245c885bb167a)) (q (w 0x21a459588a1176e 0x23dc7a68f51214a 0x167c40b859d11de 0x11dc37e82749657) (w 0x154c14a805b090a 0x1d541d783ab2252 0x19643bc87770db2 0x13cc04f405b82a2))))) (q (q (q (q (w 0x9ec54a8af90596 0xd6c7238e5f070e 0xbe444142758b82 0x180c02d82f704ea) (w 0x130440b85b50b82 0x9d615988ef11fe 0xcc5e18b4b1105 0x9d42f68cf3000a)) (q (w 0x166c59588f10b3e 0x9d62ce88ff1142 0x116c24286090851 0xebc7f3805509be) (w 0x332428191290aa6 0x1d544ea87730352 0x1c6c38b86d70e96 0x220c08282f90692))) (q (q (w 0x23d413a82370492 0x167c40b88a102a2 0x167447788ff0982 0x17fa13ac59b11e2) (w 0xa5635386a50a7a 0x3d4c47e827512c9 0x1be4616841284eb 0x429222dc67507da)) (q (w 0x137e7a884858b76 0xabc15086151ea1 0x1be61718f528c13 0x1be426f86090825) (w 0x1bf62bb8b088c13 0x1bc417b8903079a 0x2d1459984090fee 0x6ec2d785b103fa)))) (q (q (q (w 0xe041c988830c12 0x544595859d11de 0x23c42cf88171142 0x182613a835d0b36) (w 0xf0c59ecef91205 0x1f425a5c40117a6 0x2d145808883070e 0x240c2c787f6976f)) (q (w 0x10045e98b4b0792 0xd745db896b0e56 0x9ec6ab8a34976f 0x3d44852823710d2) (w 0x1bcc36a8e971e9a 0x35b613d8f64985b 0x1f47a68f5110d2 0x220c0828c2d0352))) (q (q (w 0x456c0e387d1070e 0x23bc30488bb176e 0x22840a88b2b0b3a 0x166c478859f102e) (w 0x2eda304c27506ba 0xe2c7374bb7838e 0x1f445db88bb0722 0x167447786091d7e)) (q (w 0x205c45081511656 0x9d42cd88f10b3e 0x4d617781348c13 0x16c40fe840907f1) (w 0x386c73c84150b5e 0x234c7378f5305ce 0x49c30482751656 0x41143778c4e8813))))))) (q (q (w 0xf9c2dd89030b2a 0x14dc2088adf07d2 0x19e4777877d052a 0x1674477859b0456) (w 0x9d4595859f102e 0x1df422d42958c12 0x7f4801445b8cea 0xbdc1d28b088ddf)) (q (w 0x22840a889d52222 0xe963fb8577102e 0xe942ca86f12089 0x116c48186ef0d7a) (w 0x23c409382950812 0x167c40b859d11de 0x182413a859b1656 0x52b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,1282437145588709876344517400990511179273355296),(20,9187577560622870315190),(34,7822338328240803946633),(37,8596975459854200217740),(39,2535548817783202240660741470543901),(44,8670987639222433071242),(45,19109802617489906538005272892369387551),(56,61057026490673648194666635),(58,37887561902407578559521737262484365457),(65,2398346971400487747601),(67,86871082655759),(73,1582191371073917348503010435743750),(80,95668115996815),(81,1062978719844090060),(94,708186330525489717430808944659),(110,133605495619799),(112,69289822828910869351608530264234631194),(121,66799055198962212339302536),(139,64986920911189875035816070),(140,532372856547274895651708911754),(142,711654512695713825),(143,1135043461780512846),(154,1013416031379857553),(169,1058470169796780186),(181,842260551895662682),(185,981886983952629915),(186,3383607),(195,121508115734677),(197,1982578),(198,37783396492986988307562525),(256,68917073743771113484394641),(260,475416730533405106881914126350),(262,80273610948643),(266,29922832695026112912244742),(267,873790146729820294),(268,873792345753075846),(269,873796743799586950),(270,124804368777350),(272,277331515939561726010775109666),(273,873791246241448070),(274,873793445264703622),(275,873797843311214726),(282,107214464712872),(284,10847144907794660253702),(290,1044962121572753543),(295,819750800968704134),(296,599232499111769452597506064552),(297,1035927981128999046),(314,133056007979086),(325,8707921672960638042284),(326,601709588411321238805166506118),(327,1053944578930204810),(330,1013416031513329689),(338,1067478468093370536),(342,41875144472763757057525538908229812372),(348,37782289463144991374442527),(353,3394610780561505247258),(360,1292624905967648790),(362,95667175825457),(363,1012665177679242374300435759121),(364,123616834470152191827386402),(365,11806461178465904492561),(366,10551929453568162258958),(377,1067450430144184464),(381,36272091640008663909163026),(382,2312442300355490579888528234397714),(393,837769598330101906),(394,1089973376620331187),(395,1089971177462849682),(396,1089973376486105234),(397,1089973376620322962),(399,52174511276858908223245567086349860904),(400,710652844971044110869247524896),(402,114859759342597481028821024),(425,828762947891413043),(432,123617129618052973334986786),(441,309520072249192119219465445408),(461,1116998273120780440),(463,1116994424628682904),(464,4685689757393953241241532473016346),(479,1094478076094898315),(509,76169411027718040785748122),(523,80273610948675),(524,2271877479334687806636249575604240),(527,9335169527061300076717),(532,262473514573395310948597170186),(533,10884029409635961733186),(536,68915671624572380950904982),(542,9335147001915733975254),(549,194620672491619),(551,57124143269711187126960142),(553,126458200129735),(554,117661167575174),(555,126458200121478),(571,12175328513094859710474),(575,119860459298954),(578,16309379299),(582,262466865149147846887761592326),(585,129207784546474),(591,1049434931787513995),(611,12470512453668838203410),(612,480377259277109102104450097290),(613,10603995166),(615,9298217483319410770074),(618,1089990970954121427),(619,981902380739747986),(620,1089988771796639890),(623,1990883),(624,16617236399593237087901235419493253126),(625,869298093920854161),(628,133605831123122),(632,455616342022563348727372857480),(633,824254950485975175),(638,160949132097932079029763121166),(642,842269349196906635),(644,119861331779735),(646,14564253847),(648,96768432914478),(650,1121523865665151129),(660,9187505488733838868674),(661,8412692696941886718105),(662,864778000343957537),(664,8043465029807218630713),(665,16376553667),(674,5030592243528309458705257524805780),(676,963870386419859479),(703,8412710713539151020189),(705,1135036313882042570),(708,8412728729037172129949),(712,5050921699085469258634026959601832),(714,702645109988270111),(715,1292580927314640918),(716,66801195268999683409158331),(732,1058442130840871051),(734,15705358563),(735,16242229475),(736,16242262243),(737,864777994169081871),(738,206716307021912),(740,15571148995),(750,44131105699797611298676765),(752,128106460790951),(753,529893348768457662137108791310),(760,2535600816102142132265419658395682),(761,6715331001493094449206),(762,13282160193960348811304),(765,123158255640735),(767,128108541313192),(768,136355079848104),(772,123707541889102),(773,1094498417932353582),(780,1089970077414260850),(784,2535581007851665260734022372622370),(785,1425487),(786,14905473674646081077292),(789,15033679902),(790,139101979648157),(791,130307833036972),(792,138554371571884),(799,138554169999484),(805,4464621020978478514208),(811,54105149440898290397438034),(814,1035927981128999055),(815,9187573052623585460403),(823,16711983320),(824,2515308503280075497729613917339700),(825,921139219441970303187357696050),(829,626471715551038917278556504230),(835,9150688575525389566132),(836,1117027414004367540),(837,1135041812513849524),(838,1135043461982617780),(848,26296202859679909463449614),(867,14351864145614343323654),(868,111830250545370408986271794),(869,14315123789751604543522),(870,11621863147636018077725),(871,14942159955973048975366),(872,15089733908562725388294),(873,1044962122311319752),(874,3449143),(875,3514655),(876,3547451),(877,13688047119174080364604),(878,9298167906338033598497),(880,3318037),(881,3514649),(882,3547417),(883,86447493819931330070437914),(884,3416349),(885,3514653),(886,3547421),(890,1121530462063755417),(891,3547423),(892,12953460909),(893,3187043),(894,1032515441575152628214060523546),(895,14315123807345938333762),(896,33853022344527157685223464),(897,846779546028261515),(898,1013429226123526328),(899,2150183021712667094620374800023562),(900,864792845160399020),(902,12618009843415447429145),(903,282280554095039643588122443794),(904,7121285487298574753916),(905,711649014735487006),(906,309521584070549424160954171448),(908,16926990841650492131688462),(910,3547447),(911,11585118278274758623261),(912,10551893412126692425745),(915,14020088512500852293692),(916,1035908187906162790),(921,3547457),(922,8412584591307564245134),(923,1058448728715944075),(924,824256049930616982),(925,15052993570294320398402),(926,75264192600716640590872729),(927,3187019),(928,1008911880251637793),(930,3383639),(932,284755528881373903497283764246),(933,3514711),(935,1562784808583954464),(936,2842911),(938,3514715),(940,80273610948720),(944,3514721),(945,702641815480746012),(947,9150427321111833264248),(948,8276139231400080858977336694308914),(950,1121520017038639257),(951,10551947467966604615705),(952,37783396492987539606962226),(953,3416435),(954,3449203),(958,1121530462734844065),(959,708176662587380121594640662619),(961,36574286124867380446691360),(962,287236849089221411937397956634),(963,309521584070535900715876286496),(965,26296350451642499535708185),(966,75264044855604722401665196),(968,1139547611231781084),(969,69823509818040105039192202),(971,76473745663674068514472104),(975,16712016073),(976,16644833400),(985,69219268125025044333199473),(994,810742502202212376),(1001,963853886832238615),(1004,856730677555863145197710762062),(1013,126455515504777),(1014,6420169582762187407393),(1029,1026919683100868776),(1031,86445058993852977741291542),(1039,810742502202261534),(1046,101167352135815),(1048,819754099772031030),(1050,837749804301860922),(1051,864771402066083904),(1052,86441553801713006451875865),(1053,11806208973589243494429),(1054,626472924439766858985140256943),(1056,80273610948686),(1058,16980418748),(1060,981864992377716826),(1062,1008886590141939808),(1063,9335174031210347634857),(1064,1053958323832209555),(1066,27808651527870649867649038),(1068,4464634531228745654297),(1070,86441553801710807428620317),(1071,1135006073687965820),(1073,109962371203209),(1077,116560246309013),(1078,76171477315281164759933111),(1081,133605831188693),(1082,106115020071065),(1083,626472924144776597936163848386),(1084,5866758253904959512718),(1085,837771247731761298),(1090,10551893412126692392977),(1094,869291496448458905),(1131,963850593868234838),(1140,12765709898993713274909),(1154,8043744272225300602907),(1166,102264245706810),(1184,1062978719373934731),(1186,76171477310752275358351477),(1187,124806650757288),(1190,16644882552),(1202,1884273),(1203,1884334),(1204,1425511),(1205,3383583),(1206,2629919),(1207,1445673074652561430),(1208,11437373169657520209951),(1209,19647258394216945615585302),(1210,73450656103665879947215002),(1211,10551947470165694996502),(1212,1292568830941724704),(1213,102816283074587),(1214,3449209),(1215,626471110792787526907942265004),(1216,1094503917638443206),(1217,1040432131049119914),(1218,26599578134303431016497166),(1219,2892063),(1220,4464580488031405129753),(1221,3383611),(1222,15839617219),(1223,1059731987518848873676346228762),(1224,9150625517433353994438),(1225,1058448728514674830),(1226,828762948495417479),(1227,981870488190722141),(1228,864776897878794299),(1229,792347517355601883927392223264),(1230,828762947153240211),(1231,1917158),(1232,10551947470165694996494),(1233,1103511113872875695),(1234,8965991420966902775942),(1235,11437526296992653131814),(1236,11806479192865622130736),(1237,1103514963975757970),(1238,1117027414004408500),(1239,1062978716488294539),(1240,10551974489564368805902),(1241,119311374540934),(1242,139104596893867),(1243,73148682903179255057121453),(1244,309514328670813196232205615135),(1245,614088990169261131205445017760),(1246,8154325639884241059904),(1247,1044962122311065775),(1248,1121523864993988761),(1249,1139547611231568050),(1250,19647258394216945615552526),(1251,1294366),(1252,309521584070576447957808676896),(1253,1022419930287661190),(1254,3121473),(1255,3383643),(1256,29319845736440270149992480),(1257,2842939),(1258,3416379),(1259,2580767),(1260,37783211917454912755327005),(1261,1134987379708313724),(1262,76169447916704787734986908),(1263,4612122915974116999197),(1264,9335079445721964413122),(1265,1139531664957218976),(1266,9335083931177300951196),(1267,2629943),(1268,2398324453952576544793),(1269,2810167),(1270,16926990787607296603275286),(1271,16980418780),(1272,3449175),(1273,8670987651866951114927),(1274,26599578080260235488083990),(1275,309521584070549423609117614102),(1276,2547999),(1277,1292563332980850710),(1278,10588949044705714552854),(1279,7896026205551691227270),(1280,869290946961080477),(1281,1139516820342284448),(1282,1040432131183337622),(1283,9335079443522806939842),(1284,9150593984536427307062),(1285,2892119),(1286,3416445),(1287,9187573042176412975271),(1288,571997214079711165617330774162),(1289,1044962120432017583),(1290,2089306092920087586909012038434833),(1291,12885827648),(1292,1572928),(1293,480377561656164984347566645382),(1294,1139547611231617208),(1295,869297544769192109),(1296,133606032556210),(1297,1139516821147631770),(1298,9039769388963176186008),(1299,29319845722916825407553568),(1300,67706745750898610778406958),(1301,1058448728581857446),(1302,1062978718233223343),(1303,2580791),(1304,18136064257745605194104854),(1305,6490943060106375858699622473498656),(1306,1094504467595583658),(1307,3416411),(1308,2842967),(1309,12765664863547799822362),(1310,1139547611231748312),(1311,1040432130981970062),(1312,26599578080260235488075790),(1313,1884355),(1314,15436333086),(1315,1134992872366907451),(1316,8929061886975671803965),(1317,12886327360),(1318,15503745190),(1319,19647110820264355939139598),(1320,7121276478999942758446),(1321,15436791894),(1322,1022417731398590602),(1323,66196252509633430609363084),(1324,73449401725068867697614982),(1325,842269899086766219),(1326,11806461178467179749408),(1327,869295345141883022),(1328,7121285486199667286183),(1329,16711983288),(1330,1917102),(1331,1135030266030686301),(1332,129206173802669),(1333,3383667),(1334,3039553),(1335,1116998273120780461),(1336,981863891188064346),(1337,309521584070553915114117136413),(1338,2332704912893443004169322554933270),(1339,3039543),(1340,103366643761203),(1341,76169300342752747478810766),(1342,102816753819802),(1343,76473524266718039268630722),(1344,1121515066753458342),(1345,262466865186225991416331452422),(1346,2028404384168011861222355525255174),(1347,1670866251771428886),(1348,57128423450335020332531856),(1349,8633913992245169733770),(1350,1116998270905163831),(1351,1544765462205054998),(1352,6863008486290155315225),(1353,11585073224686030372890),(1354,73148535446313658018480273),(1355,67706118485021866007650355),(1356,129207784136843),(1357,129207784038539),(1358,9664471118),(1359,794641),(1360,96216797241383),(1361,1058448728581857422),(1362,139102985822269),(1363,34758831188952601950732314),(1364,1116999922856960055),(1365,160950038533970314825782403086),(1366,2028466290842674116885172300431366),(1367,309519768837001462063827255318),(1368,139104060407989),(1369,103915594293390),(1370,96218677321870),(1371,11585073225236054728730),(1372,2028466291749516073564784185065478),(1373,1058448729185837225),(1374,1058452027049615526),(1375,1139544860908855483),(1376,711652309847171095),(1377,79169199677487),(1378,105558418391057),(1379,7084252354570109820987),(1380,8412710712439907877058),(1381,105562780590144),(1382,105565264421008),(1383,9187505493132019597506),(1384,1116998273120706712),(1385,623997044361362754163825082568),(1386,13872496542762007986201),(1387,113643639274792352479641625),(1388,71636972226331059042861204),(1389,1121515066820534441),(1390,106114483200145),(1391,9003105606939157643476),(1392,8929061901823307538601),(1393,106115020226720),(1394,74960522106096258303393944),(1395,9298280542513307254996),(1396,119856431841359),(1397,1094477526070542490),(1398,869297544769151130),(1399,1589803657770450970),(1400,262474119589653374185372729350),(1401,1094477526070509718),(1402,102815746965565),(1403,309517654212945806846964482062),(1404,963857191877664907),(1405,136905573990569),(1406,1400655221998616608),(1407,3579078226246335963158),(1408,10551929440923711389721),(1409,1094498968359362743),(1410,828762948898070675),(1411,27808651491856696322809878),(1412,1032515441575152628765896966170),(1413,1292566082363932698),(1414,873795096478441611),(1415,139104597278893),(1416,8560329705974331408578),(1417,11806479192865420607517),(1418,1693488165703065688),(1419,7342524800849396482188),(1420,869298094524833945),(1421,66496823753066854013345931),(1422,8412728726838417309849),(1423,104576031414278396255133725),(1424,981886983818403975),(1425,134702725243050),(1426,10551803340134145040406),(1427,711654513233231905),(1428,12765709902292852490266),(1429,16644841550),(1430,29319845736440270149648410),(1431,10551947485558790660121),(1432,1099011914909311159),(1433,26296202859679909463449626),(1434,16926990841650492131721238),(1435,309517654212968340240143351840),(1436,26599578080272879938953242),(1437,623997044361362731071933178036),(1438,9187573044375704272974),(1439,1139516820946149533),(1440,8966176093294126874824),(1441,1589839395724034140),(1442,10551929453568162258970),(1443,1094475876803010707),(1444,1589788262728417302),(1445,6490987640758459115337683764183072),(1446,75264635322574957228515506),(1447,10588976081698453446681),(1448,1013416031648391321),(1449,1544764912113598486),(1450,55616491367525793297227912),(1451,106114683740217),(1452,1040455771018903687),(1453,1121523865060974759),(1454,1121523315976634537),(1455,1121529911972389045),(1456,1121523315976364201),(1457,1121529913046130869),(1458,12765561280205473407007),(1459,9298276039463033012434),(1460,37783212025546253091168285),(1461,986394433817034909),(1462,76473561160204537420161218),(1463,1425454),(1464,1292583676697788442),(1465,20106906138682654987015912187284865038),(1466,284744042757759830836367278102),(1467,1121502422705299632),(1468,9298253517067185127626),(1469,900817241917956230),(1470,7158129430352400441490),(1471,36573216146123571549315086),(1472,1544798451580813394),(1473,12618117929806504124441),(1474,7626953570371634206016490371997718),(1475,10551929440373620023313),(1476,269902967976462551764787347462),(1477,5132063721132041249219137427275970),(1478,3039579),(1479,1040428282691068039),(1480,9150625516333036855462),(1481,29319808829428677921341469),(1482,4243165518152600313935),(1483,9335079443521531822237),(1484,1058470171944280203),(1485,1558361475721682970),(1486,9187573052624927908041),(1487,623996742166823858302160109778),(1488,1094504467595583690),(1489,9335147005214604058805),(1490,68917073743771113484451993),(1491,37783211944481459865616416),(1492,37783211944482009621430304),(1493,4464548965583463874585),(1494,127008761258150),(1495,1139539913039290541),(1496,1089975025887764626),(1497,8929066404872709161106),(1498,1042415336882693115867868577814),(1500,1855518784363036704),(1501,9298217483320551882939),(1502,1094477526137757862),(1503,534854176828936409132123234440),(1504,8560329705972183711912),(1505,8929061901822569136274),(1506,8929264565456209174663),(1507,837769598330101899),(1508,8560329705974532849858),(1509,9187505488733100589209),(1510,1121502421899804825),(1511,1139539913106604205),(1512,1094477526070108243),(1513,11806479192865622130720),(1514,11806479192865622065184),(1515,1139539913106481325),(1516,1139547609687875765),(1517,8929070911221921120426),(1518,842273746773524627),(1519,9335147006313444819122),(1520,623997044361322215168565248160),(1521,1139539913106366621),(1522,1121523865061089449),(1523,1121523315305275561),(1524,5050894460773731803735194545209366),(1525,309514329630174497402702397472),(1526,119311374540951),(1527,8966176069101918019757),(1528,1008927827197239452),(1529,10551785325185745502233),(1530,1094478076094898330),(1531,1121529911972421813),(1532,842273747041968275),(1533,1103484724587069579),(1534,73450729886136926427529384),(1535,9335174031210347692209),(1536,1121502422705299616),(1537,127004733939783),(1538,1121529913046376658),(1539,616567590404861637347895853268),(1540,1094477525197996179),(1541,27808651491856696255627278),(1542,1544798451580682290),(1543,1121523865060974745),(1544,1121523315305160857),(1545,68915671611061580860604555),(1546,12618090910408166268950),(1547,12618090910408166268998),(1548,1053941280395296847),(1549,284753715345052483775252078606),(1550,309512818472836928721450778650),(1551,1139547609419415733),(1552,1139547609687883957),(1553,1139544861915709645),(1554,16926990841650492131713038),(1555,1139544311153000629),(1556,2332704912893443004169322554933273),(1557,1121523315305357481),(1558,710651031176315172070258827295),(1559,1135041812513890484),(1560,76171514204247570341306537),(1561,12765561280206010277917),(1562,74962366992199753001402566),(1563,116009685147786),(1564,100065222598710),(1565,15704965174),(1566,58639839069354977142194310),(1567,1040455772025577647),(1568,100065222451254),(1569,12214992950),(1570,15033876534),(1571,1116998272919207993),(1572,1058448728716075162),(1573,1094503917571096746),(1574,869290946491195534),(1576,123615100291544634567647238),(1577,1116998272918601785),(1578,102816485294234),(1579,12214460470),(1580,1490998),(1581,29319808829438021958082586),(1582,819684821075894287),(1583,133605831155925),(1584,8966158069546815512711),(1585,1058449279075868826),(1586,1094503917571219669),(1587,981904030141407378),(1588,8486322025257252274310),(1589,139102986346675),(1590,8633913992795529773222),(1591,1044962122311000233),(1592,1094478076094881962),(1593,1058470171877130378),(1594,106114214731921),(1595,1139516820744831129),(1596,1008923974476701785),(1597,869295345544462493),(1598,8117414157133615882380),(1599,139102986313901),(1600,1049465169229701254),(1601,1121529913046163637),(1602,869295894964723857),(1603,1040428282691272873),(1604,103366643761299),(1605,10551947455322220896270),(1606,711654512695975969),(1607,571996609764109550677930729494),(1608,873796744135131270),(1609,8966135548799832473746),(1610,824258249557745814),(1611,8929066404873044705419),(1612,1040432681274695830),(1613,7158124910807975280774),(1614,8523413684433464967302),(1615,8043645190835213647905),(1616,11806208973588706598929),(1617,6272586602631016144947),(1618,1040450824424702118),(1619,1008923976825790611),(1620,111829918476942290041921591),(1621,15369437304),(1622,11437499272096421175334),(1623,127008760782983),(1624,657601420891791377),(1625,657604719695413345),(1626,963870386017198219),(1627,7158165463547197513866),(1628,70125962426643834552836167),(1629,215419400557778545337688121373),(1630,73449401725068868234485894),(1631,564559297937638673671957897362),(1632,284752505349182113926925770781),(1633,79172354187343),(1634,837756402579128347),(1635,864777996383936545),(1636,12617969311018801094687),(1637,968374537145409671),(1638,128658297274458),(1639,837756402579406875),(1640,837768498281513018),(1641,1835104),(1642,12987070831177165439005),(1643,8412526042313250930856),(1644,15368724559),(1645,284755528844466903999347687453),(1646,102264245854266),(1647,7158183480145401471146),(1648,7158183480145401471149),(1649,9334921798841600958624),(1650,869283249372389406),(1651,864790096045736000),(1652,824256600088977543),(1653,58034896418080613427060769),(1654,7158151948349799022735),(1655,102816283992218),(1656,67706967188404633487999009),(1657,1040455773099180166),(1658,1094503917571063974),(1659,1094503917638443174),(1660,102816753819818),(1661,101716571013289),(1662,12765664862997775466522),(1663,76473487157030168680571050),(1664,995415378779332754),(1665,123157785739322),(1666,6862977020473640075402),(1667,1139539913509134509),(1668,1139539913509036205),(1669,842269349196808334),(1670,85769491062812),(1671,10469777436),(1672,119853277724702),(1673,14630527066),(1674,1116976276981891161),(1675,8265123232005697019962),(1676,788217355763310608),(1677,1179745),(1678,123158389186577),(1679,9335174031210347692199),(1680,981863890114265167),(1681,83570467807256),(1682,74960521984485320441995343),(1683,136349106503777),(1684,1139547611231781052),(1685,869297544769216672),(1686,1139544861848338604),(1687,76473560948512811589664939),(1688,1139544860908789941),(1689,55617118610871343442477204),(1690,7195099482442733838508),(1691,8670987648018593210506),(1692,1058470170803527855),(1693,15033565280),(1694,85767208796177),(1695,1835152),(1696,1302672),(1697,6494042136800023158926),(1698,1121502421899878560),(1699,123709286932626),(1700,1040455770549117063),(1701,792729753027223687),(1702,96768768532615),(1703,8523269561548874842287),(1704,7158165463547868733606),(1705,9298276039463032750258),(1706,1049439880529387670),(1707,130303873360038),(1708,579425760714622238660811366566),(1709,1053944579802652841),(1710,65289410570967669760229521),(1711,1139516821147680944),(1712,1139547610761617589),(1713,1139547609688113333),(1714,12765628834750780792858),(1715,1139544860908757149),(1716,1094503917571219657),(1717,1121523315976298665),(1718,1058442131310518414),(1719,8043744303020015943879),(1720,86871082917918),(1721,56221839824645732097507474),(1722,119861063278730),(1723,75264155684704996470218931),(1724,39216688545571643131650155491791970444),(1725,9187347846252058771629),(1726,1121502422369714342),(1727,9150404799260976144438),(1728,2464493701900816116815082977611822957934862365),(1729,74959009283906837427200087),(1730,8671010152272834715817),(1731,73146875099735434166681735),(1732,1117015867252736089),(1733,37783211921949165929889821),(1734,869295344739156113),(1735,869295345141883040),(1736,9298212923638247186507),(1737,963853889651286094),(1738,1139547610761855157),(1739,37783212025555599678210098),(1740,8634085150470546735193),(1741,963853889651286103),(1742,1139516820946280621),(1743,96768768655499),(1744,1121502422235349149),(1745,8929061902373466046630),(1746,58337459954917691727519774),(1747,626464157735231702525732356240),(1748,9187347845151808798750),(1749,34760233285634986286137366),(1750,128104850071694),(1751,1121520015226929305),(1752,842269899086880907),(1753,846779546430857363),(1754,70730536080009972552138919),(1755,1121522216330772632),(1756,529895163227535145601818878086),(1757,918845935957803149),(1758,7121262966551994310710),(1759,65288783476248604570755208),(1760,1008925627905581208),(1761,74960522106096258035064984),(1762,1139516820879220912),(1763,138553498665084),(1764,85771571437596),(1765,564558995521729838427049132200),(1766,68915560944106289157628051),(1767,851281496925184150),(1768,225331384312115152915699851293),(1769,8670951598329846628490),(1770,15772459226),(1771,9187577528183787217063),(1772,1094475325906346131),(1773,7084252339176946802713),(1774,606655908033303576105819775126),(1775,1117019716348870822),(1776,136349106503759),(1777,6494042138999046414478),(1778,6494042131852153766027),(1779,1103480874954039442),(1780,869295895300268189),(1781,58639691477383589835980938),(1782,58639654547857848767987850),(1783,68915929865478614002499726),(1784,1094475876803190950),(1785,1135036313881641130),(1786,227808473501008999829354053663),(1787,1116991675178483832),(1788,8929070911222122463402),(1789,846818694760842776950768074774),(1790,12765628834200420999194),(1791,8043492070650799120522),(1792,2353044268041280957057245622231069),(1793,130302598029450),(1794,68915893012529460567990440),(1795,103366643605651),(1796,968375087236792473),(1797,73450729886136926427553966),(1798,9150625516330956480680),(1799,8412557571359201657000),(1800,1026919682631073959),(1801,8412526040113757872262),(1802,869297544769167533),(1803,1135040155125457008),(1804,869298094524981417),(1805,1121502422705234089),(1806,837732760126152755),(1807,8670843516337842946223),(1808,9298217462428689891503),(1810,8670811983992216232071),(1811,1094478076094898346),(1812,1094477526137757831),(1813,9335169527061367193780),(1814,86441406191734919298015257),(1815,103367622207080622914215958),(1816,76471531802160003930112030),(1817,76473561128674390548431036),(1818,626472622319213121990771024044),(1819,101167351849095),(1820,623997043402050974995499638963),(1821,86446239720617418101612566),(1822,9187577545776241746090),(1823,828762948696760467),(1824,73450914551760239201837231),(1825,1135036313881682090),(1826,9335174016364055011498),(1827,1040432681274720431),(1828,69823878640316744065187990),(1829,8523413693229625057414),(1830,66195846802871445708161179),(1831,9298280542513306992820),(1832,9298280542513239957673),(1833,1013416031379914905),(1834,1013416030842986649),(1835,15033909306),(1836,8523413693229625106566),(1837,11437499272096421175318),(1838,8375664084311025746090),(1839,1121521114201645228),(1840,76472970648196653763477643),(1841,2398346975798534291481),(1842,1053941280395296874),(1843,824254950418882710),(1844,846779546028318867),(1845,1026919682631098536),(1846,14429143118),(1847,98967590600782),(1848,981870484633411611),(1849,86446239720617418101612558),(1850,128658297012282),(1851,1139547611231748280),(1852,9187352347652193116329),(1853,792352656692724705340707766304),(1855,96768767647783),(1856,1008905284121591904),(1857,702645114417979425),(1858,711654509138894875),(1860,7896044219949998620695),(1861,1008893188151312417),(1862,477896845173195353846318374943),(1863,1035926881885814897),(1864,1139516820879220896),(1865,1916975),(1866,981891933634019483),(1867,11437373169657520111647),(1868,10551803352778528759833),(1869,869297544030838929),(1870,1139544311555645621),(1872,69823878640316193571020947),(1873,767592646280131090042400997407),(1874,16913375373),(1875,15705309280),(1876,15033172015),(1877,15033811040),(1879,10588994098295986184221),(1880,41875225666782005104206695762565955729),(1881,2398328957001978265617),(1882,15436873824),(1883,8486213926217247629345),(1884,869298093920878737),(1885,56826413437437686773571754),(1886,138555110088899),(1887,1121498023584800846),(1888,1099011913835569335),(1889,1139516820207960209),(1890,1067480117562171565),(1891,1067448230181216398),(1892,6457081089160232771719),(1893,1040432681274515591),(1894,6863017558368784269427),(1895,9150625516330419536014),(1896,1121530462734917785),(1897,1058442681200525451),(1898,1058470169058599051),(1899,1040455773099180175),(1900,1753174),(1901,1121530462734844057),(1902,9187573052624927580329),(1904,990912328639266843),(1905,716158662683549838),(1906,8966135553199758000274),(1907,15705260122),(1908,96768768655375),(1909,1418650926796947470),(1910,18136064199188363872485390),(1912,117570471175457090184601610),(1913,12765583798204147130397),(1914,73751411801025943633633433),(1915,7084401006900703223964),(1916,1139547611231649980),(1917,11843327642267988451354),(1918,1121502422705283232),(1919,14020088509750865256508),(1920,4125806661722910743014263376384913609589063714),(1921,9335174031210683621558),(1922,9003105606937009897652),(1923,8966176092743229816966),(1924,129206173704365),(1925,6494033124652764766350),(1926,76171514204267911373545639),(1927,139104060121269),(1929,111829881547431942942285874),(1931,103916131229862),(1932,8929061902373466005673),(1933,1058443230822129803),(1934,16644915320),(1935,15705047104),(1936,9298023808193999020188),(1937,13651113095329869389874),(1938,1116958680366063631),(1939,1053968766440915078),(1940,828762948562706567),(1941,10588822942266880737311),(1943,10469859356),(1944,15704752156),(1945,16643981409),(1947,11806208971389213605905),(1948,138553901154351),(1949,1094503917571121322),(1950,128649974784079),(1951,15704342625),(1952,10469629980),(1953,1277980),(1954,981904030141407387),(1955,1135040711994867791),(1956,16912449615),(1957,2064508),(1958,47),(1959,107),(1960,234),(1961,174),(1962,15033172047),(1963,12987052816778924843040),(1964,1049431081818857606),(1965,1884207),(1966,1876182),(1967,1121523314097250473),(1968,75264635291046463315312792),(1969,136904835449001),(1971,842269349196734606),(1972,10200932376),(1973,10551893420373096783894),(1975,824254950418817166),(1976,824254950418858126),(1977,1139547609419391129),(1978,76473745663672971553325268),(1979,133605830647955),(1980,856727654281533940799067652122),(1983,12654858277971051143182),(1984,7158165463545855164550),(1985,8412544060560386654376),(1986,1139536614840287388),(1987,134700644655253),(1988,9298140877040802078813),(1989,134702188167317),(1990,1134992875521056829),(1991,8043492070650799079567),(1992,981870488190181403),(1993,9335079425928473149594),(1994,564566551271195428713596698780),(1996,601704753445912548736354107530),(1997,12483674170),(1998,981870485908709403),(1999,8929264569304701395113),(2000,8412557569709195894923),(2001,76472675437228434505547921),(2002,981871590655615111),(2003,1103507265045233832),(2004,981886983952621703),(2005,16309313710),(2006,66498483964537087903039633),(2007,1139547609419653304),(2008,55617266144289887205113992),(2009,76472675473257231524511897),(2011,792337845949288161273671057424),(2013,73450914551752539801723014),(2014,127004733890631),(2015,8707921668563799457930),(2017,127008761127081),(2018,6040436766),(2019,5866753749205552021582),(2020,864776900026572833),(2021,102261091590202),(2022,8634098644228005576842),(2023,1121529912375025817),(2024,126456924520550),(2025,128651249950798),(2026,8670996634326120333471),(2027,6973711527561803710492),(2029,810742502202245148),(2030,12483043386),(2031,1139514620849135674),(2032,75263491412736369298186390),(2033,98967590600816),(2034,1008911880116879393),(2035,111829881506892948957519927),(2036,8707921672960839467182),(2037,123155101335686),(2039,1058470169930997930),(2040,6789122479188201341017),(2041,1396214294466838550),(2042,74962366992199753001443526),(2044,1008911880251097121),(2045,1026919682966642856),(2046,6862891410292029530143),(2047,11437733490063571353655),(2050,8375673092610127626397),(2051,65288156192370657376403591),(2052,73450656238788712510881960),(2053,8966144539505473159327),(2054,133605830926517),(2055,869297544567718041),(2056,10551974491763392094230),(2057,869298093987963033),(2058,1008893188419747873),(2059,8670956114573656211590),(2061,65893393987040002270527634),(2062,626472924513693461712236642456),(2063,864774697849053217),(2064,864774697848676383),(2065,864778000075071521),(2066,981883686357368922),(2067,9335174024610325127337),(2068,711654513232846881),(2069,1116976276981882958),(2070,9150422813660022513722),(2071,1139547609419407541),(2072,76472970675220451356410024),(2073,4624854911611423452702424729747624),(2074,127558852329543),(2075,810742502202146832),(2076,54408008319310178454085665),(2077,1139516820207952017),(2078,1094503917571096749),(2079,1134960438653182030),(2080,9298275989428407902297),(2081,6040502350),(2083,1134992874514653262),(2084,98967590600801),(2085,869293696008462448),(2086,1121502421430018193),(2087,76171513983568989845381297),(2088,1008911879311573025),(2089,85772108308513),(2090,702645112270495777),(2091,8929075414271926919334),(2092,264946977058585738679398121486),(2093,6789212565475876470904),(2094,8043649714780571410522),(2095,5132066197314019215469570044534936),(2096,284753715345052498618726211606),(2098,8965959893569615552647),(2099,8929246551057766998185),(2100,9298140900131283918875),(2101,1022435325195247754),(2102,69520355917831526730317998),(2103,1103514962096447634),(2104,8670811988390934077609),(2106,1040455770616176806),(2107,1040455771018895529),(2108,963853890657984601),(2109,7896044216647773003834),(2110,7895909108658951888924),(2111,1099011915513651410),(2112,7158160953350030549130),(2113,8449419528261176787041),(2114,15436824666),(2115,29319808829438023770046493),(2116,6862873421734660751393),(2117,86441406101644783734988825),(2120,869297544702107808),(2121,8043492068451037167649),(2122,477899263356943538126392066081),(2123,711654510547968025),(2124,10551803339584254976022),(2125,9298226495469085237418),(2126,69823878815973622005727400),(2127,8523422700428678496424),(2128,7158178974346951868550),(2129,9150593984536695742522),(2130,230),(2131,123158255771823),(2132,7896012694752607789190),(2133,708166386865487349836332007456),(2134,1040432681274704047),(2135,16913318012),(2136,9298167937122211668057),(2137,12987070831177367224352),(2138,7121235940555579719792),(2139,711654513232969761),(2140,8264843959342521901081),(2141,1035907086716551247),(2142,309521584070625995801053593650),(2143,8486484127351483146333),(2144,15436562490),(2145,1058442681200779406),(2146,94906506713487256108621874),(2147,1425521),(2148,11584825526706189361181),(2149,11585118260681968443421),(2150,8928926776787827171359),(2151,869295345208918169),(2153,1414234198319259698),(2154,869298094524981393),(2155,1008889886998650904),(2156,1117015867252408409),(2157,564558995411049376183882211500),(2158,869290946692645017),(2159,981871590654828571),(2160,529895163227539658547697746071),(2162,1058442681200550027),(2163,1008911879848984609),(2164,15436611648),(2165,126453636219014),(2166,6899798441129537486876),(2167,8928908745346887721017),(2168,97318524526689),(2169,968376736504135827),(2170,56825306493165181198278796),(2171,8670811988390866796691),(2172,1040455773166362759),(2173,121510666264714),(2174,824255500577489065),(2175,842259452384034894),(2176,104580717184511244448808986),(2178,684590028676145183),(2179,68915671633582329186009230),(2180,14020579407059325927484),(2181,842270998598467723),(2183,1117019716483563715),(2185,11437814554856864014358),(2186,918831641232777354),(2187,842260551895662704),(2189,116561924391024),(2190,133603750527158),(2191,534854175943384603354314457224),(2193,15704997946),(2194,1917007),(2195,16913350780),(2196,12765561280206010277919),(2197,27808651527885493341773846),(2198,37783396411922745173434393),(2199,98967590600811),(2200,1008926172962832463),(2201,859185701154617269142688104474),(2202,8043492070646436339745),(2204,7158178969948368552070),(2205,1121502422235340957),(2206,1049434931854647462),(2207,878307482668359705),(2208,27808651491856696322809870),(2209,1135030266232520905),(2210,126456722743360),(2212,1785946),(2213,14630469711),(2215,792340264944765192415425789984),(2216,1121515067424448672),(2217,138553498501233),(2218,76169447853639547732762748),(2219,1121502421832769696),(2220,1022423230030520473),(2222,1761376),(2223,1058467422225785007),(2226,15704391759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082778,get4 s2082778 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082778 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10548a882a71cdd 0x15041018daf0cf2 0xa543e843a59db6 0x182413a8b2b074a) (w 0x16ec1e59108852b 0x39dc5e486691206 0xe9646986a90d4a 0xd942ef8df11105)) (q (w 0x16b429b8b4b15be 0x17e473786790d4e 0x28343958965074a 0x71c58086f112d6) (w 0x2cac2ce88ef11fa 0x167c40b88a102a2 0x182413a859b11e2 0x25921d2c2951176))) (q (q (w 0x150433c8e6f1822 0x23f41d287d11db6 0xe9630482751656 0x28ca204c96511f9) (w 0x2c04441896b0e56 0x116e46981c71cc6 0x1af630e8a351fa5 0x1bbe1398f3b1ea1)) (q (w 0xa8c3fb81f71af1 0x1af42b485770542 0x1e3c35886b30c3a 0x1f4437783ad1316) (w 0x240c21f83cb08b6 0x234c33486750cee 0x167447788fd11ee 0x167c40b88a102a2)))) (q (q (q (w 0x182413a859b11e2 0x17dc1d282951176 0x2cf21d2cb2b0812 0x1f4422d83c30796) (w 0xe943538edb0b5a 0x167447788fd0812 0x205c45081511656 0x9d42cd88f10b3e)) (q (w 0xe9614a88bb0c12 0x1f441e5845b12c9 0x1aa473b85411206 0x182414a88bb074a) (w 0x23f4450815104ea 0x1674477859b11e2 0x9d6595859f102e 0x39ba14ac1c71601))) (q (q (w 0x104c1c8838b0df2 0x1fdc0fe83d90822 0x23bc2cd88f1165e 0x2cac2cf88170b3a) (w 0x14543e843a584ea 0x1aa222dcb2b074a 0x3dc3e845158e0a 0x182628b8541182a)) (q (w 0x17ac2da823717d1 0x16d42f3461d8bca 0x1dcc74b8653046e 0x140c3a687470e3a) (w 0x19a4082861d0882 0x15041c386a31106 0x13041ae859f102e 0x23c42ce88ef11fe))))) (q (q (q (q (w 0x341c7a8461d8b36 0x3f0c21a8e6f0d16 0x1ac619b88d31622 0x21a42818ea32069) (w 0x1ddc7a6871d0e96 0x1ac42da86530ef2 0x23bc47f835d0cd2 0x31240a182948d63)) (q (w 0x3d3417b88bb10d2 0x1dcc32c845b0d67 0x1d1c2da85c10dee 0x1a8c3048bc90e9a) (w 0x18743e880f70d62 0x23c446988ff0982 0x205c2ce88ef0b36 0x102413a8b2b0b3e))) (q (q (w 0x1ac65a08f508c3b 0x2cac204859d0a7a 0x25ec14a46bd8c3a 0x71c39986f70802) (w 0x10242dd8f508ddf 0x3d42382c61d0df3 0x23dc39e897b9c82 0x1af430e8b2b04ea)) (q (w 0xe5a39ec4090e0a 0x23bc1a08c2d08b6 0xd742cf88170b3a 0x10243828fc31cde) (w 0x2cac35e86a30cf2 0x214222dc73d0c3a 0x2c0c77280db02a6 0x116c441830d137e)))) (q (q (q (w 0x19e43828fc31cde 0x166c30e86bd0d46 0x102413a8b2b0b3a 0x13045c0860888b7) (w 0x187435888fe8c3b 0x14f45e486690b6a 0x102422d86a90d4a 0x23bc2cd88f111a6)) (q (w 0x2cac2cf88170b3a 0x116e2fc89648813 0x16742cd8537180d 0xa147b185908c3b) (w 0x167447b859b04fe 0x1ac630e86a70cee 0x1ac42678a9918e5 0x187450e82750b36))) (q (q (w 0x3d4459584090df2 0x16b46118ace899f 0x116c737461d8d4e 0x234c683861d0d06) (w 0xa147a9445b91ee 0x9d47a886150d63 0x3d4435884928d7b 0x2a640a946f984ea)) (q (w 0x1be45dd863108fe 0x166c7a8845b0d7a 0x23f459582750812 0x36ac1d286b282a7) (w 0x1f443a680f70dee 0x1a9c76d85170c12 0x9d4595859f102e 0x133c47f859b11e2)))))) (q (q (q (q (q (w 0x16d47a8859d11de 0x35d478443a582a6 0xb143458e6f1f42 0x21a43ec82851646) (w 0x194c3bb8f4d0eaa 0x23dc2cf83a50cd2 0x23bc47f84c104ea 0x3d442cd88f10b3a)) (q (w 0x177c59585f90b6a 0x54c20484cf0b7e 0x1a0c5eb8e6e874b 0x17e41d2861d13c2) (w 0x3d440a985bf0bee 0x2cac47b88d3099e 0x33e20a9c40904ea 0xb3410443a58d62))) (q (q (w 0x1f416280f7038e 0x28fc12488bb0fa2 0xd7440b8381070e 0x11bc0e08dd08413) (w 0xf5c53487f71176 0x8244418bdb07c2 0x21a472088ff0982 0x39bc13f8f4d214a)) (q (w 0x166c47888f7074a 0x167c40b859d11de 0x2cac0a9826f04ea 0x1d8a0a9cf510812) (w 0x2400788e3163e 0xcec196866484eb 0x102613d8fee874b 0x2f6a22dc37d1c31)))) (q (q (q (w 0xa142138b2312fe 0x2afc1ed8bd713e6 0x116c819840e899f 0x367c04f46099c2a) (w 0x1822359ca5f0476 0x3f8a35ec23307aa 0x7f463d46f98c6e 0x1f0407b88848e0b)) (q (w 0x6ec10282030f36 0x294c7238b6e8e7b 0xddc18187d98c8a 0x16bc63587d890a3) (w 0x2452434c3771d22 0x228c208818d0efa 0xbdc17f832d0662 0x1f6438287f906ee))) (q (q (w 0x21444898869122e 0x152c0cf85a706ee 0x1f661ec84e28e0b 0x21461ac8bed0d51) (w 0x3812434c5df0589 0x16347d6488d911a 0x25fe7fd83bc92cb 0x3ba4f9c9790349)) (q (w 0x8bc17844f589ea 0xb8c66f42f18456 0x42ca519c27707ae 0x28943544a539686) (w 0x158c26b4a258d46 0xeec33384e901b6 0x3882588c307201a 0x2cae1578d070556))))) (q (q (q (q (w 0x2cf611f9075190d 0x1976163865d0589 0xa7c1558d291bf1 0x189c23c8a2c9687) (w 0x157e2af90fa9697 0x8bc5c0c6831a59 0x1aae5e586aa976f 0x135a5ddc1630acd)) (q (w 0x1576273855d01b6 0x2fa61dc82850b79 0x2fb61f083dd19ad 0x220c44884c11bf9) (w 0x32a2603c895110e 0x4146648e5b0d22 0x1dd44f887570e3a 0x22fa348c4c10ea6))) (q (q (w 0x99c7fd499b9336 0x2a12611c4130822 0x96c00b8297064e 0x4bc20280bd025a) (w 0x16ec639425b834e 0x23243ec8f52864f 0x70c0e787b91006 0x34b23ecc931039a)) (q (w 0x70441d49b5936a 0x30b612490a4950b 0x1d62627c615133d 0x42926bac15b02be) (w 0xa9c7f14d799932 0x36be19982c519f6 0x37c66bc8283185a 0x239c16580651879)))) (q (q (q (w 0x30b41418df10006 0x354451990da987b 0x30b417f830b197e 0xef26f8c8e7127a) (w 0x1cac4b587210286 0xb146d782cd080a 0x20940e588fd06ba 0x441c04b87b9013a)) (q (w 0x24f46bc82ff185a 0x232461e830b0eb2 0xa147a84c3d9be2 0x30b41ad8c3d1be3) (w 0xde41c18fe2987b 0x96e12d84009c33 0x46c3ac91172215 0x1d62711cc3d022a))) (q (q (w 0x30f408a811b1b62 0x36c61338d9e8237 0x110448885231481 0x33ec2f5807d0232) (w 0x71c6d8899f220e 0x2324838811b104a 0x3f8c1be826704de 0xd341a7893d11ce)) (q (w 0x256c70c87df187a 0x1a64601899e8237 0x1d144be89930a02 0x293c395872f00fa) (w 0x148c87082cd080a 0x71c4ad80f11222 0xbd2601c7df104a 0x36c66cf82cb012a))))))) (q (q (q (q (q (q (w 0x4646014e7d8506 0xd7447382cb1bda 0x3a1e61e834d069e 0x1d6487981151805) (w 0xd7473e8e870056 0x8ac70c8c3d069e 0x46c1bb88c90666 0xdec1c28fe28237)) (q (w 0x25bc200411b8236 0x9dc6d783b892df 0x30f41a7834d0236 0x13cc03287588237) (w 0x25ca601cc3d0596 0xb341ea88c90382 0x239c5598b7d1bde 0x50c41283c3127a))) (q (q (w 0x1d646ba80651006 0xf04601823b048e 0x30f45fc80f11c46 0x20940e589c492e7) (w 0x32fc04d87b91192 0x132403e8095059a 0xbfc1a882cb058a 0x24f447383c312e6)) (q (w 0x25ce61e8bf901e2 0xd4416580650991 0x25cc1dc83bd0993 0x267a4b9cc3d11ce) (w 0x391c4cf4c038492 0x25cc1d882850236 0x30dc2de8b02997f 0xa0c1428bbd0492)))) (q (q (q (w 0x4640858db89c33 0xb040158c910eb2 0x30f447382832102 0x388e83b899e9b73) (w 0x24f416483551c1e 0x46c70c85c104ee 0x32fc6dc8285187a 0x25cc1428c0312e6)) (q (w 0x2f9c2868f5e8237 0x300e89a88be92e7 0x1f9c3fd8b650fe1 0x2294601899a987b) (w 0x1c240858a6e9337 0x2d42384c1410272 0x22c2601cf9507aa 0x230265fc92302a2))) (q (q (w 0x31245b74db9a042 0x1a5432884fe9cfb 0x2fcc379897d13e2 0x3a1e29180f51666) (w 0xe04600904f0829 0x3a8e757876e9d3f 0x3a64756c9d72195 0x38146e54e9985f2)) (q (w 0x1af61bb86bc9b97 0xb8c13b83d71d75 0x27ac72d4eaf9c2a 0x3aee07d89eb8a02) (w 0x5147754edf8a46 0x12e42a94145a196 0x140c26d84c69dd7 0x17403d44c78a02))))) (q (q (q (q (w 0x66a777c0b5016e 0x7cc6ae4f1189d6 0x13f61b284fc9abb 0xa14163825f1325) (w 0x1b0c5918bda9e2b 0x321c2df8d369e5b 0x3c5414282e9012a 0x3cee06c8f8e9e6b)) (q (w 0x3d961b281c71849 0x4dc09d84691591 0x4f4055813a88d3 0x14e429f8b8a8157) (w 0x3ce0c280f28a73 0x358434186270d55 0x165c16e453f871a 0x127c7274597820a))) (q (q (w 0xd441a682ff061a 0x10d42338e38893f 0xbfc1868e4f0bfe 0xbfc282880a8d57) (w 0x127c1a8834d14c6 0x190c69c8866893f 0x108c10e85d31e4e 0x14145268fd08a0b)) (q (w 0x1416185821b06a2 0x3fea433cc0d09fd 0x3ca427985c11c46 0xd4417f830d1326) (w 0xd3453185051c6e 0x2b265eb8f508a0b 0xf6c6af826b0a29 0x20740e38db88a2b)))) (q (q (q (w 0x24625c5d0230fae 0x3bfa483c9071b56 0x3d4a4e6c403139a 0x12546dd45058a0a) (w 0x303683c893097af 0x2dbc28283510e05 0x127e24f850486a3 0xecc73089732149)) (q (w 0x14141a68a6306a2 0x100a1a8cb6f093e 0x185a1d9c8c91f1a 0x14dc7d7449f88f6) (w 0xd467a683508a0b 0x231441080830f69 0xd647248f0c8107 0xbfc186880b070a))) (q (q (w 0xe1c6db470386a2 0x1fb443747b594c6 0x25ce7578f528fdb 0x2114405845b1ea5) (w 0x36de4b982ff07b6 0x46a6dcc4b7206d 0x182417582e70f66 0x25cc17f8f4d16de)) (q (w 0x187c85e4609881e 0x38346f989371cca 0x217c30c894720b6 0x43f230fc2f71016) (w 0xc3408d861f05ce 0xf0c1d88f5305fe 0x18266db89730c12 0x24e430fc2850c29)))))) (q (q (q (q (q (w 0x1e0453586550b6e 0x149c49b8a510d2a 0x17342e785e71e9a 0x3a046fb89450f8a) (w 0xdf44058619128e 0x18241ae834b06fe 0x25cc17f830d05ee 0x32ac38145b79b6e)) (q (w 0x36dc2db868f0702 0x8ec7c145b792e6 0xd5450f8f530d7a 0x43dc4cf46098b6e) (w 0xbac84146bd81a6 0x85c14183c1161a 0x20b41ab83550d7a 0x8b450f823311be))) (q (q (w 0x24ac7a688711c8e 0x24f2304c5b70c12 0x29444df89370c6a 0x172c11885cd1e9a) (w 0x101c1dc46bd8c12 0xddc7578dcb1cd6 0x182435e8f5306fa 0x16fc62745b78b6e)) (q (w 0xcc41aa8e470576 0x1b0433e8f0f1b8a 0x1af66ce8f828c13 0x1e0a06ec5a101b9) (w 0x1c0e35e835d0cd2 0x6ec6788a032015 0xdfc06e8d890e06 0x15a430486870d7a)))) (q (q (q (w 0x211422d86c10d8a 0x19842aa8ade8c13 0xdf46a8455590e6 0xa3a343c2e70476) (w 0x367c1628d51131a 0x1af6173823b06fa 0x101e66b84071f05 0x23dc1f683e919b2)) (q (w 0xfb41f486bd080e 0x3542304c5b70c12 0x8ec1be8f190a66 0x1ae41f4840705ce) (w 0x3f8a203c5cf07da 0x335c17587039b72 0x21c61758d1a8f67 0x1d2449148df9b8a))) (q (q (w 0x116c46f87b28e93 0x18242db84070b9e 0x3b14314899e8f67 0x182679986090f66) (w 0x3454845898719a9 0x70c2d089150fc6 0x1ece49385a31052 0xbac3d981ff219d)) (q (w 0x1ece48084b10f7a 0x31ec6c78a011bed 0x1ecc4038d2511bf 0x7e469347b39202) (w 0x194417d48df91be 0x421c5d480c909ba 0x2402064c3cd0ade 0x7bc26ec8290586))))) (q (q (q (q (w 0x5242b781bb1a4e 0x258c3d988df100e 0x7be2db88b50c12 0x5244b1856f09b9) (w 0x13762db88b5100e 0x43c2088dcf13b9 0x13742d28d8906fe 0x32457744dd8b6e)) (q (w 0xf341a084dd19aa 0x22d4403814912c6 0xbac64240c98b6e 0x1f8c3de882906fe) (w 0x3240ea81d90386 0x1ecc46f880703de 0x18242db88b512c6 0x32540878c8c8193))) (q (q (w 0x10544ee82eb065a 0x7660dd837f0822 0x26475c8a7b1909 0x764741902905d6) (w 0x383474741d98376 0x31ec50089471fc6 0x6ec6c781d903df 0x363c0f741d996de)) (q (w 0x3af46a841ef96de 0xb9c11d837d1e32 0x335c66c8e6e86fb 0xdfe1be870305d6) (w 0x10a226ec5a511dd 0x18ec22e848309b6 0x2434583912b15fe 0xbdc1ab8e4701e2)))) (q (q (q (w 0x1fe40268705009e 0x206448488d51086 0x103a214c37711ae 0xddc704832d10e2) (w 0x10441968c9488bb 0x136e1bb81ed021e 0xbdc181871f1009 0x209c1e68b088c77)) (q (w 0xd5c07881a30fce 0x130437b86d90c76 0x16ac59687650eba 0x3a141bb84290a3a) (w 0x25841818c948853 0x2cb457f84c101e2 0x42c44158809122e 0x117426d8e850852))) (q (q (w 0x32443a8995160a 0x3b92214c3770c12 0x258448183031e8e 0x421c41584c11b9a) (w 0x13ec119854b2116 0x37a441c882a8e07 0x1bdc1bb87031012 0xb0a381c5ab0eca)) (q (w 0x1694415890302a2 0x1f948208703122e 0x25dc0788d788e07 0x16ac3b286f706ee) (w 0x40aa3d9c9c70e0b 0x149c3e181510586 0x149e21480c90f66 0x272407083a51225)))))))) (q (q (q (q (q (q (q (w 0x2cb41e6875d0972 0x31e448287f90b56 0x32429385a51bd2 0x38621483770a96) (w 0x18ea293ce472149 0x37a429382f70d92 0x1b6453589c706ee 0x16ac38287650eb6)) (q (w 0x10a438180e10a3a 0x3240ec837f06fa 0x3862db8b6f0c12 0x7bc0fc8f8912b9) (w 0x152c070856f14ce 0x3372070cb6f0c12 0x16dc07081ef03f2 0xd5c0788e3a83df))) (q (q (w 0x7e61bb85b70606 0x121c2f88d650441 0x1abc1e988a104ba 0x272425f87830d26) (w 0x15440fc88b30cd6 0x7bc3f888e9028e 0x22741bf831d0a96 0x273c3b286f71066)) (q (w 0x25f43ae8a0d0eb6 0x22dc2b785ab0ebe 0x182406481d901c2 0x8520f7c5b716de) (w 0x194c06080f904ba 0x2b5c34983d3165a 0x19ac4e484c1182a 0x25f43ad8a6b0e8a)))) (q (q (q (w 0x3062b785ab0ebe 0x30445983030a4d 0x228c3f887cb009a 0x37a46e684db1bd6) (w 0xdf40f788110b4a 0xdfc1bb831d0466 0x22dc44f80c903b2 0x16dc5b7860901c2)) (q (w 0x40b422e90a28183 0x18241bf80e10182 0x3d42060c5b716de 0x30b416280c984f6) (w 0x2dbc06080e185c6 0xbac6a78eb48183 0x1a1c74083771a76 0x346c07cc0e111ba))) (q (q (w 0x9245268d4f05d6 0x3e0a0ecc377214a 0x76407083810f6a 0x7646c7904883df) (w 0x1aca0fcc0f901c2 0x101c1fc8f29209a 0x3e0c22d82e70d7a 0x169434783811956)) (q (w 0x3041be9024842b 0x16dc2d082150c12 0x76407c80e10566 0x3e0c2068cd68183) (w 0x18241be8e6f19b2 0x76407c80e10b6e 0x7d409040f983f2 0x3ca41ac81b70026))))) (q (q (q (q (w 0x1af4343840707f2 0x116c173823b14be 0x30407c838103de 0x16dc07081d903f2) (w 0x97c4278da28183 0x3e60608f5281c3 0x7661308a7d1cd5 0x177c4a386790d49)) (q (w 0x1aa20f7ce5f0486 0x34120fcc3870a82 0x9246798003195e 0x97651a8950842b) (w 0xdf610282eb0829 0x2dbc169864511f9 0x42b4326889285a7 0xd941ae82cd05a6))) (q (q (w 0xdfe07d850085a7 0x1e3420743d38a3e 0x101e1638e0504ee 0x103660083db1d3d) (w 0x383a214cacf0d51 0xd641ab8e150476 0x11767568b2488b7 0x117226dc0f72255)) (q (w 0x35f41ac82f701e2 0x3c5c208445d8702 0x194477f437786ee 0x28dc50683ab2252) (w 0x26840a886f113aa 0x54c07c45278ade 0x382c61886aa8b6f 0x17c61c08b7720da)))) (q (q (q (w 0x8ec1238a611c25 0x385422d835106aa 0xd6211dc38114c6 0xb4832445b86a2) (w 0x18ee88288168c13 0xa840ec89471441 0xccc130830d15d6 0x1f9c37e882a8ca3)) (q (w 0x1cb44b581a51036 0x1bf437846538e56 0x1fcc45f88cf034a 0x194e32984011026) (w 0x86410e84251605 0x1aae7138e070d0f 0xd5c1ad865117e9 0x25e414a4651861a))) (q (q (w 0xed61da8e4c8d67 0x2eb235ec22f19fd 0x17f460746c98496 0x116e22d83548dfb) (w 0xa92381c241070a 0x17dc50342a58b9e 0x1c167238f528b9f 0x1e9a3afc33715c9)) (q (w 0x4743f98813037e 0x1ece0b490ec823b 0x15523dac6750cc1 0x6f4845455581ba) (w 0x210e1bc8b049073 0x2c6a427c00f1619 0x7ec4b2489d83ce 0x1aae1df86aa9147)))))) (q (q (q (q (q (w 0x2db221ec5cb0879 0x4254296443b8876 0x13f60e384fc91ab 0x2f2230fcb2b0c3d) (w 0x42dc85548d78b92 0x241611a8dee91bf 0x2aaa108c2110e0d 0x4c13a47078382)) (q (w 0x24261b58ede84eb 0x2d0a264c3b70991 0x8cc29f490d854e 0x14e62a085388a7f) (w 0x304a489c0f716e5 0x19bc569493782d2 0x1d611880749273 0x244a217c42f0875))) (q (q (w 0x26c49b443b837a 0x24de1728de29227 0xb7203ac1f300e9 0x165a4a2c00100a6) (w 0x16f24a8c447010a 0x157433249618bf2 0x25961ed83bb157e 0x25ce1f183df128d)) (q (w 0x34a24bcc16f2215 0x25cc21f86c3092e 0x125e33a85f90bee 0x1ff24c3c2cd1dd1) (w 0x166c07c49c98292 0x7c467285b693bb 0x1cf43fc4a1f81f2 0x6ec645859d03fa)))) (q (q (q (w 0x2448618b6e8e7b 0x37842db4a2180fa 0x16da528c0f9040a 0x10ec4ac4a5f8c6e) (w 0x248c3ef88031222 0x287c0fe820313ba 0x297c52880f90b3a 0x41fc58a89808877)) (q (w 0x12e44be84411296 0x2dfc3798a41142a 0x1ee439e852301ee 0x6ec4918f910fbe) (w 0x244410281fd0406 0x16dc5288a5f0876 0x3e42ce8a1f13ba 0x1cf61f48c268877))) (q (q (w 0x10ee2db843b2249 0x148c07b84ab13e9 0x1ef40dd859d0f5a 0x1e6c0a382030f32) (w 0x10ec04287af03fa 0x8144ee8a1f0b6e 0x21440f40f981f2 0x2acc209443ba06e)) (q (w 0x211481847ad85c6 0x375400649dd87b6 0x1be42db49f59ba6 0x104c1718622942b) (w 0x287e07c85b707ae 0x287c50a8d8f0c45 0x287e07c85b72122 0x1be2528c6450b6d))))) (q (q (q (q (w 0x26ec1248377157a 0x29445b78d8f214a 0x3e650f80f90b6e 0x8ac07c838101c1) (w 0x17e473b8f9e81c3 0x38437cc0f90702 0x10547488a1501c3 0x188a4ddc0f90702)) (q (w 0x28541bb833b1bae 0xe0420a8c01054e 0x252a1bbc5b701f2 0x190485d4a1f8c82) (w 0x2d8450f8d8d0b6e 0x35f413586a50cb6 0xe0420a825f1862 0xdde2db80f906ee))) (q (q (w 0x1174528c2490c45 0x200c458895d104a 0x7c40dd80f90b6e 0x1176852837703fa) (w 0x117252fc2cd2159 0x1ee222ec5b70966 0x16dc22e8a618c6e 0x116a22ec377040a)) (q (w 0x3e41c0845d14a2 0xf5450a4a518b6e 0x29ee07c8d7b16ee 0x117407c823b0be1) (w 0x16c45f2423b94a2 0x8ec2058a7b04ca 0xe041bb845d08b6 0x16bc362423b81f2)))) (q (q (q (w 0x97c124820505e6 0xe0422d840d07b6 0xbce852823b01f2 0x1df21bbc6230b6d) (w 0x36744dd8a150d06 0xe0417980e106ee 0x2852070c23b01f2 0x37146af83ed0df2)) (q (w 0x8ec85280e116ee 0xddc06080f90702 0x3861718d348183 0x1ff207cc4c116e1) (w 0x249a11dc8031a1a 0x42e43eb42f38a62 0x51c1614377a052 0x27d413d84928703))) (q (q (w 0x2e742dd8edd087e 0x19e42d08dd511ce 0x2a6c78a440b8cee 0x1176635880a881b) (w 0x28d416382ab1c86 0x86c11f82871536 0x143c33190f90bda 0x37483f85bb09a2)) (q (w 0x14c629985a11baa 0x4292206c40d1a6d 0x16de3228b6f0a62 0x134411382871be5) (w 0x19fc33e8b9f1d7a 0x43e42d08dd5045e 0xdac61245f18b76 0x2ac17b87df0392))))))) (q (q (q (q (q (q (w 0x1d6404f8667019e 0x224c289850b0a1e 0x35442f68d9f00fa 0x8fc7e1826b1b5a) (w 0x43e42d289c718de 0x18dc473864516de 0xc9c5e38d528df3 0x383413d861f1a12)) (q (w 0x24c24ddc5bb13ea 0x17c44ad89bb0df2 0x16842db90a50b76 0x19145b786370b3a) (w 0x429420585308b6f 0x19145b786370b6e 0x18c4051440b9ea2 0x3b745b384390b6f))) (q (q (w 0x210413d8e6b09a2 0x102c47b85a1064e 0x3d4485285bb21f2 0x2a6c72182c68df3) (w 0x16ec37c8287142b 0x1f4237ccf51214a 0x3bb406780f5027a 0x199c64983c304e6)) (q (w 0x1b1451a807d1106 0x544289850b0a1e 0x36b4138826b215a 0x3f0c45085ed0cf6) (w 0x27d4206823f18de 0x271c06e86f91a12 0x102c47888d30b4a 0x429429885bb0b42)))) (q (q (q (w 0x19e42f840dd9ea2 0x3d44852853101ba 0x65c29640dd9ea6 0x2a641de440b8376) (w 0x17c0ce450f98e6 0x65a02fc17902e6 0xdd445a4173855a 0x7fc02442ad8f96)) (q (w 0x2802289c13d0276 0xf9452c453183ea 0x23c40a888a08be3 0x5446fe46f9902e) (w 0xc9e13d832694a3 0x125624d84950c25 0x31ca0bcca9902f1 0x97c39c4a15942a))) (q (q (w 0x14005809e8e73 0x2a6e6c8892894f7 0x399a3ecc7d91049 0x256a555cf530226) (w 0x2af644988c906ce 0x3b6076820b0339 0x3d4a105c4ef0d19 0x1e42277c1bb1402)) (q (w 0x4392569cef9055e 0xb7c3ce4aef85ca 0xba46a54aff904a 0x16742d2862a960b) (w 0x3d7c28586a8961b 0x16f46da8d58962b 0x2cae1738b1b8452 0xb225a1c1431735))))) (q (q (q (q (w 0x22da012c027004a 0x291e52387f107a2 0x65a5b0c67d1acd 0x40fc478405f80be) (w 0x3a2c43a901496cf 0x1a8c2e78d6296db 0x2cda2e7c2330d06 0xa9430d4b378796)) (q (w 0x12440514b738c26 0xeba248c5b30c26 0x130417c855313a6 0x196417b8a0496ef) (w 0x2dfe32785b50b7e 0xde442189951f01 0x2e760238bbe9737 0x1ff446081d70f61))) (q (q (w 0x2d745b941d79f92 0x2d8c0144ba98b76 0x27401b4bc78cf2 0x2f1c5b94037821a) (w 0x224c4b888249793 0xa1c6d84be5957a 0x1f0c1ba88289803 0x1f9c1e490c4981f)) (q (w 0x309e12582ca9827 0x29d218dc0d50635 0x274c55b4c2d9d0a 0x632618cc3313a7) (w 0x130442c418d85f2 0x31be1c38eda989f 0x1d8a63cc751165d 0x3c00988150bba)))) (q (q (q (w 0x437466b45dd8012 0x3ae41f48a0305d6 0x2dc04a807a98f7 0x31ec3e2826d016a) (w 0xbac1be8a0307d2 0x31ee2c5858f1d72 0x278264ac3e916a1 0x8b41c78b1d173a)) (q (w 0x162c2c3858f0456 0x10fc31988e2973b 0x161c2c5911b0462 0x32ae85285f718fe) (w 0x1fdc44184c11c01 0x278266cc8f11142 0x32ac30b84230f3e 0x31fc155829f0462))) (q (q (w 0xaac694818a9957 0x2a1c6544ce5854e 0x1fec3f780fb05f2 0x32a46204a878f82) (w 0x130461987530eea 0x19a45438cd915d2 0xd741c983a30d46 0x31fc2bd858f0ad2)) (q (w 0xbb617680c11956 0x1a8e4438cc11035 0x339465582ed0d51 0x248c654889285db) (w 0x1cac5358cd90c6e 0xb34354835d07fe 0x31fc2bd858f0ad2 0x2a1e1e483a31956)))))) (q (q (q (q (q (w 0x2a1c43f8d811379 0x1b0433486ad0b52 0x26f663f82a70556 0x26f4401863719b1) (w 0x31fc2bd858f0ad2 0xa9c15586c10cd2 0x136c3f349bd8746 0x13042cf87c111aa)) (q (w 0x15a4114822f0ff6 0x7e463f857b0b1e 0x2dba26dccab137a 0x237c31c86370412) (w 0x1d5c85286f70b3e 0x163c2b484c11866 0x2a1e35481f90746 0x25ac2cf88391035))) (q (q (w 0x22fc0e9883b0e56 0xd7426d8a870faa 0xbb44de81f90d52 0x15ec6728cab053e) (w 0x1acc40d42ed98fe 0x74c0a1859f117e 0x22943ea88bf077a 0x31fc2bd829f059a)) (q (w 0xd7406081f9054e 0x204226dccab0d52 0x1ace0a18147077a 0x10147918a791135) (w 0x1d5c3a987330eea 0x167c46a86b30a9e 0x8bc16684db0982 0x163c2b4829f0452)))) (q (q (q (w 0xaac63f86c10cd2 0xd7406081f9054e 0x195a0fcccab0d52 0x1fec1de83b90982) (w 0x15a414f81f90fe2 0x1b04334857b0b1e 0x7e615382ab18fe 0x153a26dc6bd0fe1)) (q (w 0x195e0a381c10e9e 0xaac694829f0d79 0x167c40846b3854e 0x3e6a32bc5690cae) (w 0xb3432b889b05c6 0x34a426d84c10d66 0xa7c63f858f0556 0x1aa226dc1f9054e))) (q (q (w 0x136e65584db06ba 0x7e426d86bd1149 0x34a414f8ce505da 0x31fc2bd82a70556) (w 0x278a0fcc59d1db2 0x39c80d42ed8406 0x136e5df814110d6 0x4e232bc59b2291)) (q (w 0x185a359c13f066a 0x11bc413827317be 0x130488083ad05ee 0xf2460985510972) (w 0x20444098c330292 0x273c4c585690fce 0x209e53f90a48e9f 0x2c7c4638f791172))))) (q (q (q (q (w 0x1fcc45e88bb028e 0x195c2c785690b3a 0x23562c78f429073 0x322c26084a911fd) (w 0x51c0e0854f0aa2 0x20024dec9cf12d6 0x26f446a4a798c7a 0x163c79849bd8ad2)) (q (w 0xaa41338010950f 0x2d409f86b3223e 0x68c03e80f10162 0x2ba60a381c11916) (w 0x2ba43fa8827150d 0x163c2ce89bd087a 0x195c2d685af0b0e 0x2c7e4e7883912d6))) (q (q (w 0x2c7c4858ae90ff1 0x161c2c7859d1072 0x25ac32b85ad0b5e 0x20e62cf89c7139e) (w 0x271a485ce072035 0x185c7a84ae98b3e 0x43ec03d8e030546 0x162c2c7859b00ba)) (q (w 0x29f47c9897e80bb 0x50c0a38e850fe2 0x3cec1dc42a384ce 0x1994402497f877a) (w 0x153c35b84b90982 0x1bc44008a370c2e 0x302c0d4846f08e6 0xb940524b1f8ad2)))) (q (q (q (w 0x447c7ed80050016 0x11bc61e4bdf8d66 0x3fec7ed897f1e12 0x1fc415e8b1e92ff) (w 0x4944ff83bb0e12 0x25fc7b983790656 0x1bc451b8d651002 0x3c4099802b0352)) (q (w 0x1fcc1ff83c317be 0xd742b487f90fee 0xa8c13382cd00fa 0x1c2631b89588267) (w 0x28dc0a9854f0982 0x6a406b86f10cca 0x3c40158ed9024a 0x1acc1bc832b066e))) (q (q (w 0x16b42d785690b3a 0x1f457486570b3e 0x25fe0e084048fe7 0x188a4ffc06921f5) (w 0x25fc45d8ce705ca 0x99c15181330fe6 0x167402e80b7059a 0x16bc2c3858f0b36)) (q (w 0x1cac32b859f0b5a 0xd7421b8ae91072 0x447c1bc81248fe7 0x4454001800b001a) (w 0x2c405a82670552 0x163c2ce859f0fe6 0x16b42d7858b0b0e 0x391c2df47f3886e))))))))) (q (q (q (q (q (q (q (q (w 0x494317861b05e2 0x1ec5eb800300c2 0xbc611780b1016a 0xac11380951ea5) (w 0x1b0426b866505e2 0xce419e886b01ce 0x1fcc0a0813f177e 0x163c2cd859d085a)) (q (w 0x16b42d7858b0b0e 0xafc05b42f18b3e 0xd54007807b014a 0x8bc119812513c2) (w 0x2efc43580e70056 0x16742cf8141027e 0x16bc2c585870b1e 0x25fc45c40a58b5a))) (q (q (w 0x166c2ce89e10266 0x16b42d785870b1e 0x20e439586570b3e 0xbc4052835d15d2) (w 0x25fc4614133859a 0x163c16681330ffe 0xd7457488390e56 0x2da052c2f1014a)) (q (w 0x1762d780a500ba 0x44540078f5d13c1 0xbc402e80b1016a 0x16bc2c5858f0b3a) (w 0x8b411882f480bb 0xf2426d891c814b 0x25fc201835d0786 0x2c6645896b0e56)))) (q (q (q (w 0x161c058808514c1 0x47416685ad0b5e 0x166c2cf86570b1e 0x54c565815300ba) (w 0x34f43cd40b180ba 0x1742c780b10fee 0x1d3c3958ca08163 0x4ce40987e71022)) (q (w 0x5045df833909b5 0x207c486839885e3 0x242c133832b069a 0x32221a6c2671c62) (w 0xd34359911f1ff6 0x4cc17882671c62 0x29405888190f3a 0x166c2ce859f059a))) (q (q (w 0x16b42d785870b1e 0xeea052c05d0cae 0x4e4359886b030e 0x1746b888168163) (w 0x42b4092434d8b3e 0x42947a68b6f1a9a 0x50409f8bbf01ce 0x167c2d685af0b0e)) (q (w 0x136e2ce80a50b1e 0xb1c13080c91c21 0x3bdc42283350592 0xcd47a68b6f058e) (w 0x20ec43e40c98b1e 0xd3c74b87ef10fe 0x3eda3f9c35d046e 0x2b1445d48199d66))))) (q (q (q (q (w 0x2dbc40c88398f4e 0x1b5439587f30592 0x3c440786f312d6 0x136c1ae80c90272) (w 0x16b42d7859d1db2 0x167c02e811d0cae 0x3261a680a50b1e 0xd7408e8ac30809)) (q (w 0x19443f747f396de 0x3c40828143137a 0x322c0d381a50ff2 0x20e43f9872b12d6) (w 0x4742ce8b6f010e 0x39ba3f9c58f0b3e 0x68c07886b30876 0x25ac54381471916))) (q (q (w 0xb241308aa3023a 0xbc43f982c704ee 0x163c2c385af0b5a 0xd34064859f0b36) (w 0x10ee32b805d014a 0x21140588dff03b1 0x100467340b185e2 0x1cac05883c30666)) (q (w 0x98413b82830876 0xd743f982c9058e 0x2941a680c905e2 0x16b42d785870b36) (w 0x167c02e811d0cae 0x44bc73240a58b1e 0xde41c180b193ea 0xb147848f508193)))) (q (q (q (w 0x19c26d834f0192 0x447c0158125013e 0x2940508a7b13fe 0x163c2cd859d00ba) (w 0x167c2d685af0b0e 0x19e395883a80bb 0x1f9c40988110e9e 0x2dbc50990a48143)) (q (w 0x166c4b58e73010e 0x3d0a043c58f0b3e 0x163c043872b1076 0x2474450408786ba) (w 0x11942358087014b 0x28441c800f13c2 0x163c4f08043023a 0x3b6402e86570b3e))) (q (q (w 0x2794007835d0b3a 0xe62064c58f06f2 0x3b4a178c2330cde 0x21547a882d500fa) (w 0x101452482cd0982 0x15a44de872b0802 0xd742ce8ed90b1e 0xd7408e80a11072)) (q (w 0x167c2c7859d1db2 0x51c74287f085ab 0x47405082d5069b 0x163c2ce8ed906ba) (w 0x19f41cc42d58b3e 0x10c16a89c30cca 0x32443d82f113c2 0x1674007800b09ae)))))) (q (q (q (q (q (w 0x195c2d685870b36 0x1fba064c05d04da 0x21fa16ac7f11bea 0x1d5c08287331076) (w 0x22b21a7cc332256 0x18f44a888af1302 0xd3c45087a510fa 0xcdc33284b905aa)) (q (w 0x119451e83990656 0x15a488e89e108d6 0x2842d6826d05e2 0x167476c835d023a) (w 0x215216ac59f0b1e 0x1e9445980850982 0x26f4033443b9142 0xd3c26088cb00cf))) (q (q (w 0x414616434f8ad2 0x10ec1a787ef100a 0x474050834d05aa 0x3b642cf858f0ad2) (w 0xd3a16ac35d0b3a 0x22e444f911d0382 0x10c4e389e10fea 0x163c2cf82f105aa)) (q (w 0x167476c86570b5a 0xb5602e826d06ba 0xbc645c88c313c1 0x163c3ff87f513c1) (w 0x9d65b98274869f 0x27844e7842711a6 0x19c41d843d0e56 0x271c2c785690b3a)))) (q (q (q (w 0x278221dc34f0b3e 0x10ea26dc8ab113e 0xbc41a784db0382 0x167476c859f138e) (w 0x28404388388877 0x167476c835d023a 0x1194052859f0b1e 0xde421d846b0086)) (q (w 0x9b406490fb05aa 0x17432b859b06ba 0x136c021891c810f 0xb5a052c05d1142) (w 0x1c1c39d82db06de 0x24ec429895b1076 0x12ec5b284711006 0x28dc259872b083a))) (q (q (w 0x214378896b10aa 0x1eea064c4590e42 0x1edc26090a514fe 0x3a142b4905910aa) (w 0x1e8a16ac58f0b3e 0x1d540788105131e 0xb542548551160e 0x15a4064879b0792)) (q (w 0x163c2cf86571d0a 0x54c02e8043085a 0x1e7457f81328193 0x11ac02186a90192) (w 0x195c2d6858f0b3e 0x21c2ce8ed900ba 0x18dc88d4087814a 0x17344f088d3014b))))) (q (q (q (q (w 0x2782064c58b0b0e 0x3248528f5d0b92 0x21e50c859d010e 0x271c17881c1069d) (w 0x3262c7811d0086 0x2dba08ec59d1eb9 0x18f432288e318c6 0x4c46981711f26)) (q (w 0x10408e89e1001e 0x324043858f0b36 0x446a099c59f00ba 0x4c46980150966) (w 0x162c2c38009001e 0xb5408e89e085ab 0x8947ca411d8266 0x61c1464133844e))) (q (q (w 0x9fc23486a91c56 0x39a464487f3054a 0x162c7ca83e31c0e 0x11ac32b85ad0b5e) (w 0x11c01f81330086 0x21c08e842d086e 0x166c2c7805d0192 0x39ec4da41878b3e)) (q (w 0x19944de872b0fe6 0xeec1ae83370aba 0x381c6448ed90276 0x61c1ef80e7060a) (w 0x163c2cd859d0266 0x21c32b85ad0b5e 0x10dc216859f0192 0x47401f8043008e)))) (q (q (q (w 0x494234413380ba 0x406c4358e0f0656 0x3d420c3c22f07be 0x1aa40928e27083e) (w 0x13d423585ad08d2 0x61c7ca827d07c6 0x16bc216803f0016 0x166c2ce85870b16)) (q (w 0x47421b858f008e 0x167c02e80c9010e 0x195c50d87f2851b 0xf8c01f8043085a) (w 0x163c023859b1f2a 0x324043811d086e 0xe6216ac05d0b3e 0xa3416a86bd147a))) (q (q (w 0x2c0c38f9504fa 0x163c2cd859d0266 0x16b42d7858b0b0e 0x10b42cf80c9010e) (w 0xfc2358047086e 0x20e4574805d023a 0xfe02e811d0086 0x27d40a98a030c45)) (q (w 0x16bc5ce8c950b36 0x3d4a023cf51007e 0xd34452405d9406 0x28dc13a40879ce2) (w 0x2d1409d86f1071e 0x220409284f5028e 0x108c46c87f511a6 0x11c21380090026))))))) (q (q (q (q (q (q (w 0x163c2b4859b0b3e 0x3b6464a85ad0b5e 0x11e2ce803f0182 0x17747618c750469) (w 0x3245ce80b08193 0x16bc01f8c95008e 0x1742cf859b0b1e 0x35c2023c03f0b5e)) (q (w 0x205c5ce881f1d86 0xfc64a8047102a 0x2b9201fc5af0b3e 0x8bc1f6841303f2) (w 0x31ec3e340478182 0x2e0c59385950122 0x1bdc4f881a30352 0x15a42a787570ea6))) (q (q (w 0x271c06085491db2 0x16742c785af007e 0x110c55c40c98b3e 0x2ce451b84490aa2) (w 0x1f845a285230de2 0x23fc49f8857112a 0x15a406484c1219a 0xfc4e380c11db2)) (q (w 0x4762cf859d0b1e 0x4744af80f90efd 0xe2c0608ed90ad2 0x8cc1f484110546) (w 0x2b8c2ce803f138e 0x3e62cf858f0b5e 0x22d4099c1bd2255 0x3240c3c8070fc6)))) (q (q (q (w 0x3e433289650972 0x271c2a485690546 0x8cc2cf858f007e 0xe2c19b832b15c6) (w 0x16742d783e90822 0x2d3c71d40c98182 0x3b6433289650972 0xeec0a18e8681f3)) (q (w 0x3e449286a3114a 0x221c49387d5037a 0xcac19b80c90ff6 0xfa4208835d0716) (w 0x271c06085491db2 0x166c2c785af007e 0x3e2064c59f0b3a 0x1a8c65d892505ee))) (q (q (w 0x1aec2cc836b114a 0x45440de8ae5124e 0x1fec44390250faa 0x7e606085491db2) (w 0x431443e836b12e1 0x1bcc17b89d50daa 0x3b6471d80f90de2 0x11477740f98182)) (q (w 0x18dc3ef423385de 0x3042a480f9046b 0x54c1198de1164e 0xf0c35d85990a66) (w 0x10f4804915115ca 0x271c06481f90182 0x16bc2d6803f008e 0x166c2c785870b16))))) (q (q (q (q (w 0x61a07cc59f0b3a 0xd3408e895f0982 0x8b48a88ae50b32 0x3042a48ed90ad2) (w 0x11c4e380c903f2 0x162c2d785ad007e 0x16742cd858f0b0e 0x4ca08ec0f90b3e)) (q (w 0x3f6c30c8cd10982 0x3e408e89dd0f8a 0x11c4e380c903f2 0x167c0608ed90a92) (w 0x163c2b4859b0b3a 0x16b42d7858b0b0e 0xb4c2014047807e 0x2014459883b1492))) (q (q (w 0x153c26088cb0fc2 0x25ac51b872b214a 0x3b641a68e3b0de2 0x11c29685690b3a) (w 0x166c2c7803f0b3e 0x3e65b881a28193 0x3dc08ec2350fa1 0x3dc26080f88267)) (q (w 0x18dc48887df12b2 0x167446a8153028e 0x167c023852d0ad2 0x271c32b858f007e) (w 0x17dc4f041878b3e 0x18a4242849083f3 0x40242d685af1ea2 0x166c2ce8187087a)))) (q (q (q (w 0x9d633a8afa845b 0x10f453f85bb221d 0x16b40c382750b3a 0x61e852822d1ea2) (w 0x1bcc31b86d517c9 0x39141dc81a305ee 0x2dbc63182850286 0x14b42d681530c8a)) (q (w 0x61c1ef858f008e 0x167c01f85491db2 0x8b62cf89c70b3a 0x8b417f86b10771) (w 0x8b67a8818707be 0x3d42050c0a11035 0x61c33e8533104e 0x221c66088a484fb))) (q (q (w 0x28406487fb124a 0x40bc60f854906ba 0x11c29685ad0b36 0x61c2c7803f0b3e) (w 0x9f42ce822d1db2 0x249c7438886830f 0x3243fd87d5124a 0x152462380a1010e)) (q (w 0x167c023852d0b36 0x8b476c858f007e 0xa360c3827d0b3a 0x32471d896d1335) (w 0x167c023852d0b36 0x9f4116858f007e 0x1f3403387c08547 0xa8c07b8e890faa)))))) (q (q (q (q (q (w 0x167c023852d0b36 0x8b476c858f007e 0x44ca033c27d0b3a 0x1f04260854f0792) (w 0x3dc74487d50f9a 0x21c76c852d01e2 0x32417988be8547 0x16742cf80670546)) (q (w 0x11c01f858f0ad2 0x61c2cd827d045a 0xdd405040c9851a 0x14b43e188131052) (w 0x257c87788ca8143 0x61c05080670192 0x11c1168ed904fa 0x16742cf858f007e))) (q (q (w 0x2e47c0403f8b36 0x2be417b870f105a 0x263c20190c50526 0x249c40383c90f16) (w 0x311c156894311d6 0x1cac37889d50dae 0x21c76c8b0112d6 0xdb41b2835d0a5a)) (q (w 0x1c3a023c37506e2 0x30dc05c89c3127e 0xbdc41683550242 0x100c862829315f2) (w 0x1b5c1e4878b131e 0x25ac39586f113aa 0x17fa033ced91602 0x3c5c29e82650bbe)))) (q (q (q (w 0x287473b8f7507ea 0x22cc050cad31df2 0x141401f859b0b3a 0x19c05088048193) (w 0x14b4043803f0192 0x14141b8836d06ca 0x167c2ce859b008e 0x12c621406786ba)) (q (w 0x2b3c201849b059a 0x287473b83c90b62 0x1fbc43e88810f22 0x14b401f89ef112a) (w 0x12e4b5872b0b3e 0x263c1fa850916bd 0xf245698ef9143a 0x32403387fb124a))) (q (q (w 0xd741b280470096 0x3b6458086d7007e 0x14b42cd80870b3a 0x2a1445a40478b3e) (w 0x3be43348ad5100e 0x10041e18a490d86 0x1bcc4be803f008e 0x3b64580896b0e56)) (q (w 0x14b42cd80870b3a 0x129c0a940478b3e 0x12e26085530a06 0x247c2018a5f110d) (w 0xf241ae836516de 0x22944cd86450c82 0x11c02588f10ff6 0x27c43788a3701ee))))) (q (q (q (q (w 0x2c044b5872b0de6 0x166c043859d1db2 0x12a023c59f0a5a 0x27c43788a3701ee) (w 0x167476c8b010de6 0x4740238a1880cf 0x2e441c19066808f 0x14e43c28c111126)) (q (w 0x256485288e7047e 0x18dc7f18f511246 0x167476c89ef0b36 0x3d345b786c30cd2) (w 0x224a050c153007e 0x256485287851c8e 0xcdc0a986371246 0x3b642cd80a118d6))) (q (q (w 0x2dbc36186690b3a 0x2662050c03f1e9a 0xf2445d40c98c6e 0x28406481878fee) (w 0x167c023859b010e 0x28631b88b0808f 0x11e02380c99142 0x3d42116c5390b65)) (q (w 0x1b14023827d8c52 0x9ec6d74047807e 0x92478b905707ea 0x2adc4eb885c851b) (w 0x25640e0828d1126 0x3d4485288031246 0x54c322863716de 0x166c043859d1db2)))) (q (q (q (w 0x32402383c30b3e 0x34241fa40479432 0x42945b785bb201a 0xa360a980470c8a) (w 0xa8e03e80910a21 0x1b12146c28d1ea1 0x9f601f828d04fa 0x42945b7823f0cf5)) (q (w 0x54c31782ad8c8a 0x27bc2ce859b2012 0x3d42169c67d007e 0x43aa169c2d30c4e) (w 0x3c009911d1c96 0x1b1416984270012 0x16742cd827d2012 0xa34361867d13de))) (q (q (w 0x11e5748047007e 0x30417682ab1b85 0x3d4213ec03f0d8a 0x30488e8153055a) (w 0x19d413e90090d8a 0x1cf44f7859d0b36 0x54a13ec03f008e 0xab65b7828d8c8a)) (q (w 0x8fc5c842d385ce 0x3d442dd828b05ab 0xfb435c9009214a 0x16744f7867504fa) (w 0xfc023873d0b36 0x16ec595862284fb 0x9d2145c0c11e0a 0xb5e01f89ef159e)))))))) (q (q (q (q (q (w 0x2c3c804828b2149 0x27bc2ce859b04fa 0x54c01f80470e7a 0x396c5ab8ab684fb) (w 0x1bcc36a86f113aa 0x221c71788968517 0x1bcc4f880c10516 0x1fc40de806685b7)) (q (w 0x21c3e588a51166 0x167c13e859b15d2 0x3102178c0471caa 0x6ec1028e3b0516) (w 0x15242cd80871a8a 0x16742cf80c11caa 0xb6c31b88de85e7 0x166c0438ed905e6))) (q (q (w 0x167c0608e550a92 0xbc438482350b3a 0x2ba40238e5502a6 0xb4e02382d304fa) (w 0x13047898b8d14a1 0x3994679872905f2 0x1c4188cd1204a 0x39bc4fa800d0022)) (q (w 0xbb430c8e11128e 0x3b6401f89ef192a 0x2ba402380c10b3a 0xb6e169859b04fa) (w 0x2522176c63d02a5 0x27c45da8503088e 0x2fcc17c84c10de6 0x1f744a988011242)))) (q (q (q (w 0x166c574808705da 0x11c06085491db2 0xb6c0a9859d0b3e 0x301a176c27d0b82) (w 0x1f2444387ef18f2 0x3042ce8ed905da 0x166c5748087008e 0xbb616d827d0b3e)) (q (w 0x35fc5e78d6313e9 0x154c27f846f0a2e 0x1bc43798a3713e2 0x221c3f78b2f0982) (w 0x32a2178c7c9112a 0x1dcc4ea8ab7154a 0xd36378870905e7 0x1f40488c4d16dd))) (q (q (w 0x21c71d81a9164e 0x18a434189f4869f 0xdac36286c3124e 0x249455b8e5b0786) (w 0xbb4178834d0faa 0x9f40438ed9007e 0x1b5437889d505a6 0x15240a9834f0de6)) (q (w 0x2ba416d859d0182 0xbb62cf859b008e 0x11cc6688bcf115d 0x145c6e88d6308de) (w 0x38bc60a84c1116a 0x22cc3f8887d037a 0x27c417687cb114a 0x3b6401f834f0de6))))) (q (q (q (q (w 0xb4c2cd827d15d2 0x167c02380c10a92 0xbb616d81530b3a 0x18745e786831c21) (w 0x11bc23988b5115e 0x27b46e8835d06d6 0x1fc443e81bd0982 0x227c3e588a51166)) (q (w 0x2ba4043803f13de 0xb4c76c827d0b36 0x167c02380c10a92 0x8dc16d81530b3a) (w 0x1c5c1a4434d85da 0x38421a7c2f905e6 0x8144f1841107d2 0xd744ac84b30f76))) (q (q (w 0x27bc1a790cd13da 0x166c5748087007e 0x15241698ed904fa 0x16742cf80470182) (w 0xbb411b82db02a6 0x27f484c434f869a 0xd3c3fd87d5124a 0x152413e8ae90b36)) (q (w 0x167c02380c105b6 0xd3417682370b3a 0x42643a88c0685db 0xbb43e487ef05e2) (w 0xb4c16d8549069a 0x304574808704fa 0x3b6401f859b008e 0x4522023c59f0b3a)))) (w 0x3b642cd818b0096 0x27c43788a370b3a 0x4b8de6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,1282437145588709876344517400990511179273355296),(18,96768768417927),(20,9187577560622870315190),(27,59848285179034902077702279),(31,16980386013),(34,7822338328240803946633),(35,139103321931932),(37,1292666149062000662),(39,2535548817783202240660741470543901),(44,8670987639222433071242),(45,19109802617489906538005272892369387551),(46,139101174341792),(47,4462669911486872350414054800654482),(51,68006320514305004631441433),(56,61057026490673648194666635),(58,557131657406760469144823603345),(65,569510452340436130371662635030),(73,1582191371073917348503010435743750),(80,12482895930),(81,1062978719844090060),(82,116561924390991),(85,65288783350142316842197135),(88,119858848432296),(94,708186330525489717430808944659),(96,1581239),(100,1523770),(110,1990871),(112,878308042290372783),(118,2497982945946756794163882231927359095702683788),(121,8154168030943002083464),(124,27808651527870649867649046),(139,64986920911189875035816070),(140,532372856547274895651708911754),(141,102816619552880),(142,1245208),(143,1135043461780512846),(153,83568722436119),(154,1013416031379857553),(162,37781108803954885181751310),(169,1843278),(181,842260551895662682),(185,5111711971772808855189187672096916),(186,3383607),(188,71032730812567764683939986),(195,864776895597092923),(197,1982578),(198,37783396492986988307603485),(235,1008911880117420065),(236,68915671633577930871070874),(247,75264598429086809742213287),(252,626472924107896624987082825922),(256,68917073743771113484394641),(260,5050891975526987234980849873772622),(261,1135043461982658740),(262,80273610948643),(264,262473513392659557448776220682),(266,69823804974938738677637293),(267,873790146729820294),(268,873792345753075846),(269,873796743799586950),(270,124804368777350),(272,277331515939561726010775109666),(273,873791246241448070),(274,873793445264703622),(275,873797843311214726),(278,5132048863735691372399656778858649),(281,4300375974150206034262998354460817),(282,10201194520),(284,10847144907794660253702),(285,15033663516),(290,1044962121572753543),(295,819750800968704134),(296,599232499111769452597506064552),(297,1035927981128999046),(301,239478555724302879372056982676053456799775627191435274),(302,8966180596339903955050),(314,1139547611231617193),(325,710635919714376543991970873366),(326,1843247),(327,1053944578930204810),(330,10551929459065653248025),(337,792726998207422479),(338,130304208887976),(342,1843374),(348,37782289463144991374442527),(353,3394610780561505247258),(360,1292624905967648790),(362,9150625516333036855465),(363,76473745663672420857823401),(364,123616834470152191827386402),(366,10551929453568162258958),(377,8458391268877788209022059355234330),(381,36272091640008663909163026),(382,2312442300355490579888528234397714),(393,837769598330101906),(394,1089973376620331187),(395,1089971177462849682),(396,1089973376486105234),(397,1089973376620322967),(399,52174511276858908223245567086349860904),(400,710652844971044110869247524896),(402,114859759342597481028821024),(403,73450914551754738288140426),(424,1121499123834839191),(425,828762947891413043),(432,123617129618052973334986786),(441,309520072249192119219465445408),(443,8264852999535111446559),(446,1013416031379906705),(447,12617969311017995788313),(448,3394610780561505247261),(461,1116998273120780440),(463,1116994424628682904),(464,4685689757393953241241532473016346),(466,133604757184693),(473,96723363592960381469196320),(474,66195846811884692344004763),(479,1094478076094898315),(489,12618009843414642122777),(509,76169411027718040785748122),(515,616563055457122893113695993998),(516,1058470169931014317),(517,544751652661596248284513599521),(518,8670987648018593210537),(523,80273610948675),(524,2271877479334687806636249575604240),(532,75264192587205291147804856),(533,10884029409635961733186),(535,1139544861915750605),(536,68915671624572380950904982),(549,194620672491619),(551,57124143269711187126960142),(553,126458200129735),(554,117661167575174),(555,126458200121478),(557,1121499123901980838),(558,9335079442970366541992),(571,12175328513094859710474),(575,119860459298954),(578,16309379299),(582,262466865149147846887761592326),(585,129207784546474),(586,129207784546445),(587,42041886288398561291628534474988863675),(591,1062978718434410635),(611,846853145309220564801958363154),(612,58639802157850232190361751),(613,10603995166),(615,626468692572330509765713510575),(618,1089990970954121427),(619,981902380739747986),(620,1089988771796639890),(622,10671013966),(623,1990883),(624,16617236399593237087901235419493253126),(625,869298093920854161),(628,133605831123122),(631,106114483200033),(632,455616342022563348727372857480),(633,824254950485975175),(638,2398324453952106733582),(646,14564253847),(647,8670987648018660417706),(649,4381495708741934918596408827347078),(650,76473745582590034238177449),(659,2535585955985303143781221217329166),(660,9187505488733838868674),(661,8412692696941886718105),(664,869290946961055897),(665,16376553667),(671,626472924181688086187300266137),(674,5030592243528309458705257524805780),(676,963870386419859479),(682,134156727894237),(687,121509659238538),(703,8412710713539151020189),(705,1135036313882042570),(708,8412728729037172129949),(712,5050921699085469258634026959601832),(715,26297162157928485549760526),(731,9298217483321491423404),(732,1058442130840871051),(734,15705358563),(735,16242229475),(736,16242262243),(737,864777994169081871),(738,206716307021912),(740,15571148995),(743,76473745609625927599800501),(752,128106460790951),(753,529893348768457662137108791310),(760,76473524082046261934661766),(761,6715331001493094449206),(762,13282160193960348811304),(765,123158255640735),(768,136355079848104),(772,1094477526070321287),(773,1094498417932353582),(782,626472924513743009007202222264),(783,1058470169796796589),(784,2535581007851665260734022372622370),(785,1425487),(786,14905473674646081077292),(789,15033679902),(790,139101979648157),(791,130307833036972),(792,138554371571884),(797,711652309243273249),(799,138554169999484),(805,4464621020978478514208),(808,1094477526070411414),(809,2810224685700863216557257870946810973326098446),(814,8486322025807343861928),(815,9187573052623585460403),(823,16711983320),(824,2515308503280075497729613917339700),(825,921139219441970303187357696050),(835,73449143448125039587704966),(836,1117027414004367540),(837,1135041812513849524),(838,1135043461982617780),(840,859166961513258265664530341919),(848,26296202859679909463449614),(853,8965964399369407094918),(862,9335142475223409205418),(867,14351864145614343323654),(868,1040455772226838663),(869,14315123789751604543522),(870,11621863147636018077725),(871,14942159955973048975366),(872,15089733908562725388294),(873,1044962122311319752),(874,3449143),(875,3514655),(876,3547451),(877,13688047119174080364604),(878,9298167906338033598497),(880,3318037),(881,3514649),(882,3547417),(883,86447493819931330070437914),(884,3416349),(885,3514653),(886,3547421),(887,1072112597870639041122626953241),(890,1121530462063755417),(891,3547423),(892,981886983951990811),(893,3187043),(894,1121515067961319577),(895,14315123807345938333762),(896,33853022344527157685223464),(897,1121499123834757255),(898,127005942538418),(899,19647221500728248306376718),(902,12618009843415447429145),(904,7121285487298574753916),(905,711649014735487006),(906,309521584070549424160954171448),(908,16926990841650492131688462),(910,3547447),(911,11585118278274758623261),(912,10551893412126692425745),(915,14020088512500852293692),(921,3547457),(922,8412584591307564245134),(923,1058448728715944075),(924,100617193595030),(925,15052993570294320398402),(927,3187019),(928,1008911880251637793),(930,3383639),(932,4421850053658601821823194192150550),(933,3514711),(938,3514715),(940,80273610948720),(943,614092313313290003285789638808),(944,3514721),(945,702641815480746012),(947,9150427321111833264248),(948,8276139231400080858977336694308914),(950,1121520017038639257),(951,10551947467966604615705),(952,37783396492987539606962226),(953,3416435),(954,3449203),(958,1121530462734844065),(961,36574286124867380446691360),(962,287236849089221411937397956634),(963,309521584070535900715876286496),(966,75264044855604722401665196),(969,69823509818040105039192202),(971,76473745663674068514472104),(975,16712016073),(976,16644833400),(982,869290946961080462),(985,842260551895662620),(986,1139547611231699154),(994,810742502202212376),(1001,963853886832238615),(1004,1008909131472306209),(1013,126455515504777),(1014,8264925057129149480993),(1029,1026919683100868776),(1039,810742502202261534),(1046,101167352135815),(1048,819754099772031030),(1050,837749804301860922),(1051,864771402066083904),(1053,11806208973589243494429),(1054,626472924439766858985140256943),(1056,80273610948686),(1057,100617461899411),(1058,16980418748),(1060,981864992377716826),(1062,1008886590141939808),(1063,96768768565387),(1064,75264192524140601371189414),(1068,4464634531228745654297),(1071,1135006073687965820),(1073,109962371203209),(1075,35063091916325800731099158),(1076,8597223194668955984042),(1078,76171477315281164759933111),(1080,106114751783009),(1081,133605831188693),(1082,106115020071065),(1083,626472924144776597936163848386),(1084,5866758253904959512718),(1090,10551893412126692392977),(1094,564558995558641340972977619097),(1102,8117283551094550700171),(1105,8301958157414907936913),(1131,1044962122311344342),(1140,12765709898993713274909),(1154,8412526041763293757582),(1155,4543799557756877142689200296312854),(1156,36574249186331140179812377),(1161,8412557569709665673355),(1179,788225053284245646),(1180,76171514204267913521299656),(1184,1062978719373934731),(1186,26125345419253054536899987026500122338348511674374),(1187,124806650757288),(1190,16644882552),(1200,1121524965713928361),(1202,76473561196225635710099634),(1203,1884334),(1204,1425511),(1205,3383583),(1206,2629919),(1207,19647258430245742634549270),(1208,11437373169657520209951),(1209,1139535512979595432),(1210,73450656103665879947215002),(1211,10551947470165694996502),(1212,986391134678147211),(1213,8966158076696191262895),(1214,3449209),(1216,1094503917638443206),(1217,1040432131049119914),(1218,26599578134303431016497166),(1219,96218407903247),(1220,4464580488031405129753),(1221,3383611),(1222,15839617219),(1223,1059731987518848873676346228762),(1224,9150625517433353994438),(1225,1058448728514674830),(1226,828762948495417479),(1227,981870488190722141),(1228,864776897878794299),(1230,828762947153240211),(1231,1917158),(1232,10551947470165694996494),(1233,1103511113872875695),(1234,8965991420966902775942),(1235,11437526296992653131814),(1236,11806479192865622130736),(1237,1103514963975757970),(1238,1117027414004408500),(1239,1062978716488294539),(1240,10551974489564368805902),(1241,119311374540934),(1243,73148682903179255057121453),(1244,309514328670813196232205615135),(1245,614091710400100371088589316264),(1247,1044962122311065775),(1248,1121523864993988761),(1249,1139547611231568050),(1250,19647258394216945615552526),(1251,1294366),(1252,8264843959346414444571),(1253,1022419930287661190),(1254,309520072249192106574746091552),(1255,3383643),(1256,29319845736440270149992480),(1257,12802558334100885135386),(1258,3416379),(1259,2580767),(1260,37783211917454912755327005),(1261,1134987379708313724),(1262,9334921798841533825192),(1263,4612122915974116999197),(1265,1139531664957218976),(1267,2629943),(1268,2398324453952576544793),(1269,284752808613717738307371589654),(1270,16926990787607296603275286),(1271,16980418780),(1272,3449175),(1273,19647110820264355939172366),(1274,1058465771280498856),(1275,309521584070549423609117614102),(1276,2547999),(1277,1292563332980850710),(1279,121510666264719),(1280,869290946961080477),(1281,1139516820342284448),(1282,1040432131183337622),(1283,9335079443522806939842),(1284,9150593984536427307062),(1285,2892119),(1286,3416445),(1287,9187573042176412975271),(1288,571997214079711165617330774162),(1289,1044962120432017583),(1290,9298217483321491185834),(1291,12885827648),(1292,1572928),(1294,1139547611231617208),(1295,15435956303),(1296,8670762443290964123663),(1297,1139516821147631770),(1298,75264192533143952200892568),(1299,29319845722916825407553568),(1300,67706745750898610778406958),(1301,1058448728581857446),(1302,1062978718233223343),(1303,2580791),(1304,18136064257745605194104854),(1305,873804443132747949),(1306,1094504467595583658),(1307,3416411),(1308,2842967),(1309,12765664863547799822362),(1310,1139547611231748312),(1311,1040432130981970062),(1312,26599578080260235488075790),(1313,1884355),(1314,15436333086),(1315,1135009371148263485),(1317,12886327360),(1318,15503745190),(1319,19647110820264355939139598),(1321,309520072655047512639608127520),(1322,1022417731398590602),(1323,66196252509633430609363084),(1324,73449401725068867697614982),(1325,842269899086766219),(1326,11806461178467179749408),(1328,9664323600),(1329,16711983288),(1330,1917102),(1331,1135030266030686301),(1332,129206173802669),(1333,3383667),(1334,3039553),(1335,1116998273120780461),(1336,981863891188064346),(1337,309521584070553915114117136413),(1338,2332704912893443004169322554933270),(1339,3039543),(1340,128653330079772),(1341,86871284777103),(1342,102816753819802),(1344,1121515066753458342),(1345,262466865186225991416331452422),(1348,57128423450335020332531856),(1349,8633913992245169733770),(1350,1116998270905163831),(1351,1544765462205054998),(1352,6863008486290155315225),(1353,11585073224686030372890),(1354,73148535446313658018480273),(1355,67706118485021866007650355),(1356,129207784136843),(1357,9298212975317508284491),(1358,9664471118),(1359,794641),(1360,96216797241383),(1361,1058448728581857422),(1363,34758831188952601950732314),(1364,1116999922856960055),(1365,118209782292633),(1366,2028466290842674116885172300431366),(1367,309519768837001462063827255318),(1368,139104060407989),(1369,103915594293390),(1370,96218677321870),(1371,11585073225236054728730),(1373,1058448729185837225),(1374,1116998272918880313),(1375,1139544860908855483),(1376,711652309847171095),(1379,7084252354570109820987),(1380,139102986395821),(1382,105565264421008),(1384,1116998273120706712),(1385,1139547611231649965),(1386,13872496542762007986201),(1387,113643639274792352479641625),(1388,71636972226331059042861204),(1389,1121515066820534441),(1390,106114483200145),(1391,9003105606939157643476),(1392,8929061901823307538601),(1393,106115020226720),(1394,74960522106096258303393944),(1395,9298280542513307254996),(1396,1843230),(1397,1094477526070542490),(1398,869297544769151130),(1399,1058442131310518411),(1400,262474119589653374185372729350),(1401,1094477526070509718),(1402,102815746965565),(1403,309517654212945806846964482062),(1405,136905573990569),(1406,1400655221998616608),(1408,10551929440923711389721),(1409,1094498968359362743),(1410,96218610016391),(1412,1032515441575152628765896966170),(1413,1292566082363932698),(1414,1761310),(1416,1094498968627798197),(1417,11806479192865420607517),(1418,75264192600710591129444521),(1419,7342524800849396482188),(1420,869298094524833945),(1421,70730536107033769406750889),(1422,8412728726838417309849),(1424,981886983818403975),(1425,134702725243050),(1426,10551803340134145040406),(1428,12765709902292852490266),(1430,29319845736440270149648410),(1432,1099011914909311159),(1433,26296202859679909463449626),(1434,16926990841650492131721238),(1435,37782916774043986778521632),(1436,26599578080272879938953242),(1437,623997044361362731071933178036),(1438,1040455770481967273),(1439,1139516820946149533),(1440,8966176093294126874824),(1441,1558361479949549659),(1442,10551929453568162258970),(1443,1094475876803010707),(1444,1589788262728417302),(1445,9335110967619747274927),(1446,75264635322574957228515506),(1447,10588976081698453446681),(1448,1013416031648391321),(1449,1544764912113598486),(1450,55616491367525793297227912),(1452,1040455771018903687),(1453,1121523865060974759),(1454,1121523315976634537),(1456,1139544311152943261),(1457,1121529913046130869),(1458,12765561280205473407007),(1459,1135026959375114318),(1460,37783212025546253091168285),(1461,986394433817034909),(1462,8265010639266368323617),(1463,1425454),(1465,1058470170803470504),(1466,284744042757759830836367278102),(1467,284753715308100463677694885914),(1468,9298253517067185127626),(1469,900817241917956230),(1470,7158129430352400441490),(1471,111834013960417611940257874),(1472,9335174026259726770348),(1473,12618117929806504124441),(1474,7626953570371634206016490371997718),(1475,10551929440373620023313),(1476,269902967976462551764787347462),(1477,1008911880251703329),(1479,1040428282691068039),(1480,9150625516333036855462),(1481,29319808829428677921341469),(1482,4243165518152600313935),(1483,9335079443521531822237),(1484,1058470171944280203),(1485,7158160958848662446218),(1487,623996742166823858302160109778),(1488,1094504467595583690),(1489,9335147005214604058805),(1490,68917073743771113484451993),(1491,37783211944481459865616416),(1492,75264598447103409489789108),(1493,4464548965583463874585),(1494,127008761258150),(1495,1139539913039290541),(1496,1089975025887764626),(1497,8929066404872709161106),(1499,1139547610627408053),(1500,1855518784363036704),(1501,8117553796212875288733),(1502,1094477526137757862),(1503,534854176828936409132123234440),(1504,8560329705972183711912),(1505,8929061901822569136274),(1506,8929264565456209174663),(1507,1121529913650462901),(1508,9187573052624592257192),(1509,9187505488733100589209),(1510,1121502421899804825),(1512,1094477526070108243),(1513,11806479192865622130720),(1514,11806479192865622065184),(1515,111611974221965),(1516,1139547609687875765),(1517,8929070911221921120426),(1518,842273746773524627),(1520,623997044361322215168565248160),(1521,1139539913106366621),(1523,1121523315305275561),(1524,8486524694388450672815),(1525,309514329630174497402702397472),(1526,68915745429563624255717533),(1527,8966176069101918019757),(1528,1008927827197239452),(1530,1094478076094898330),(1531,1121529911972421813),(1532,842273747041968275),(1533,1103484724587069579),(1534,73450729886136926427529384),(1535,9335174031210347692209),(1536,71031476240308272547283083),(1537,37887561961831118702683090136088150169),(1538,1121529913046376658),(1540,1094477525197996179),(1542,1008923974476628057),(1543,9150296712868308394014),(1544,1121523315305160857),(1546,12618090910408166268950),(1547,12618090910408166268998),(1548,1053941280395296847),(1549,284753715345052483775252078606),(1550,309512818472836928721450778650),(1551,1139547609419415733),(1552,1139547609687883957),(1553,8412584595705812050080),(1554,16926990841650492131713038),(1555,1040427732599685255),(1556,2332704912893443004169322554933273),(1557,1121523315305357481),(1559,1135041812513890484),(1560,2332704912893258541233834354253850),(1561,12765561280206010277917),(1562,74962366992199753001402566),(1564,100065222598710),(1565,15704965174),(1567,1040455772025577647),(1570,15033876534),(1571,1116998272919207993),(1572,1058448728716075162),(1573,1094503917571096746),(1575,36574286205931623916429337),(1576,123615100291544634567647238),(1577,1116998272918601785),(1578,102816485294234),(1579,12214460470),(1580,1490998),(1581,29319808829438021958082586),(1582,819684821075894287),(1583,133605831155925),(1584,8966158069546815512711),(1585,1058449279075868826),(1586,1094503917571219669),(1587,981904030141407378),(1588,8486322025257252274310),(1590,8633913992795529773222),(1591,1121530462734835865),(1592,1094478076094881962),(1593,1058470171877130378),(1594,106114214731921),(1595,1139516820744831129),(1598,8117414157133615882380),(1599,139102986313901),(1600,1049465169229701254),(1601,1121529913046163637),(1602,869295894964723857),(1603,1040428282691272873),(1604,103366643761299),(1606,711654512695975969),(1607,571996609764109550677930729494),(1608,873796744135131270),(1609,8966135548799832473746),(1611,8929066404873044705419),(1612,1040432681274695830),(1613,7158124910807975280774),(1614,8523413684433464967302),(1615,8043645190835213647905),(1616,11806208973588706598929),(1617,6272586602631016144947),(1618,1040450824424702118),(1619,1008923976825790611),(1620,111829918476942290041921591),(1622,11437499272096421175334),(1623,127008760782983),(1624,657601420891791377),(1625,657604719695413345),(1626,963870386017198219),(1627,7158165463547197513866),(1628,70125962426643834552836167),(1630,73449401725068868234485894),(1631,981886980864598043),(1632,284752505349182113926925770781),(1633,79172354187343),(1634,837756402579128347),(1635,864777996383936545),(1636,12617969311018801094687),(1637,968374537145409671),(1638,128658297274458),(1639,837756402579406875),(1641,1835104),(1642,12987070831177165439005),(1643,8412526042313250930856),(1645,284755528844466903999347687453),(1646,102264245854266),(1647,7158183480145401471146),(1648,7158183480145401471149),(1649,9334921798841600958624),(1651,864790096045736000),(1652,824256600088977543),(1653,58034896418080613427060769),(1654,7158151948349799022735),(1655,102816283992218),(1656,67706967188404633487999009),(1657,1040455773099180166),(1658,1094503917571063974),(1659,1094503917638443174),(1660,102816753819818),(1661,101716571013289),(1662,12765664862997775466522),(1664,995415378779332754),(1665,123157785739322),(1666,6862977020473640075402),(1667,1139539913509134509),(1668,1139539913509036205),(1669,842269349196808334),(1671,10469777436),(1672,119853277724702),(1673,14630527066),(1675,8265123232005697019962),(1676,788217355763310608),(1677,1179745),(1678,123158389186577),(1679,9335174031210347692199),(1680,981863890114265167),(1681,83570467807256),(1683,136349106503777),(1685,869297544769216672),(1686,1139544861848338604),(1687,76473560948512811589664939),(1688,1139544860908789941),(1689,55617118610871343442477204),(1691,8670987648018593210506),(1692,1058470170803527855),(1695,1835152),(1696,1302672),(1697,6494042136800023158926),(1699,123709286932626),(1700,1040455770549117063),(1702,96768768532615),(1705,9298276039463032750258),(1706,1049439880529387670),(1707,130303873360038),(1709,1053944579802652841),(1710,65289410557456870878118033),(1712,1139547610761617589),(1716,1094503917571219657),(1717,1121523315976298665),(1718,1058442131310518414),(1719,8043744303020015943879),(1721,56221839824645732097507474),(1722,842259452384034928),(1723,75264155684704996470218931),(1729,74959009283906837427200087),(1730,8671010152272834715817),(1731,73146875099735434166681735),(1732,1117015867252736089),(1733,37783211921949165929889821),(1737,963853889651286094),(1738,1139547610761855157),(1739,37783212025555599678210098),(1740,8634085150470546735193),(1741,963853889651286103),(1743,96768768655499),(1744,1121502422235349149),(1746,58337459954917691727519774),(1747,626464157735231702525732356240),(1748,9187347845151808798750),(1749,34760233285634986286137366),(1750,128104850071694),(1753,846779546430857363),(1754,70730536080009972552138919),(1758,7121262966551994310710),(1759,65288783476248604570755208),(1760,1008925627905581208),(1763,138553498665084),(1764,85771571437596),(1768,225331384312115152915699851293),(1769,8670951598329846628490),(1770,15772459226),(1772,1094475325906346131),(1773,7084252339176946802713),(1774,606655908033303576105819775126),(1775,1117019716348870822),(1777,6494042138999046414478),(1778,6494042131852153766027),(1779,1103480874954039442),(1781,58639691477383589835980938),(1782,58639654547857848767987850),(1784,12550791339),(1785,1135036313881641130),(1788,8929070911222122463402),(1789,846818694760842776950768074774),(1794,68915893012529460567990440),(1795,103366643605651),(1798,9150625516330956480680),(1799,8412557571359201657000),(1800,1026919682631073959),(1802,869297544769167533),(1803,1135040155125457008),(1804,73449143452635238231269527),(1805,1121502422705234089),(1806,837732760126152755),(1807,8670843516337842946223),(1808,9298217462428689891503),(1810,8670811983992216232071),(1811,1094478076094898346),(1812,1094477526137757831),(1813,9335169527061367193780),(1814,86441406191734919298015257),(1817,76473561128674390548431036),(1818,626472622319213121990771024044),(1821,86446239720617418101612566),(1822,9187577545776241746090),(1823,828762948696760467),(1824,73450914551760239201837231),(1825,1135036313881682090),(1827,1040432681274720431),(1830,66195846802871445708161179),(1831,9298280542513306992820),(1832,9298280542513239957673),(1833,1013416031379914905),(1835,15033909306),(1836,8523413693229625106566),(1837,11437499272096421175318),(1838,8375664084311025746090),(1839,1121521114201645228),(1841,2398346975798534291481),(1842,1053941280395296874),(1843,824254950418882710),(1845,1026919682631098536),(1846,14429143118),(1847,98967590600782),(1850,128658297012282),(1851,1139547611231748280),(1852,9187352347652193116329),(1853,792352656692724705340707766304),(1854,1058448728715903022),(1855,96768767647783),(1856,1008905284121591904),(1857,702645114417979425),(1861,1008893188151312417),(1862,477896845173195353846318374943),(1865,1916975),(1866,981891933634019483),(1867,11437373169657520111647),(1868,37783174879836731571675161),(1869,869297544030838929),(1870,1139544311555645621),(1872,69823878640316193571020947),(1873,37782289539703984942719001),(1874,16913375373),(1875,15705309280),(1876,15033172015),(1877,15033811040),(1880,41875225666782005104206695762565955729),(1881,2398328957001978265617),(1882,15436873824),(1883,8486213926217247629345),(1884,869298093920878737),(1885,284752808613717738307371589657),(1886,138555110088899),(1887,1121498023584800846),(1888,1099011913835569335),(1889,1139516820207960209),(1890,1067480117562171565),(1891,1067448230181216398),(1892,6457081089160232771719),(1893,1040432681274515591),(1894,6863017558368784269427),(1895,9150625516330419536014),(1896,1121530462734917785),(1897,1058442681200525451),(1898,1058470169058599051),(1899,1040455773099180175),(1900,1753174),(1901,1121530462734844057),(1902,9187573052624927580329),(1904,990912328639266843),(1905,716158662683549838),(1906,8966135553199758000274),(1907,15705260122),(1909,1558361475654434842),(1912,117570471175457090184601610),(1913,12765583798204147130397),(1914,73751411801025943633633433),(1916,1139547611231649980),(1917,11843327642267988451354),(1918,1121502422705283232),(1920,4125806661722910743014263376384913609589063714),(1921,9335174031210683621558),(1922,9003105606937009897652),(1923,8966176092743229816966),(1924,129206173704365),(1925,6494033124652764766350),(1927,139104060121269),(1928,66498779342142890883367052),(1930,1058448728514699406),(1931,103916131229862),(1932,8929061902373466005673),(1933,1058443230822129803),(1934,16644915320),(1935,15705047104),(1936,9298023808193999020188),(1937,13651113095329869389874),(1938,1116958680366063631),(1941,10588822942266880737311),(1942,76473487305652255388516522),(1943,10469859356),(1946,73148683038287243408384145),(1947,11806208971389213605905),(1948,138553901154351),(1950,128649974784079),(1951,15704342625),(1952,10469629980),(1953,1277980),(1954,981904030141407387),(1956,16912449615),(1957,2064508),(1958,47),(1959,107),(1960,234),(1961,174),(1962,15033172047),(1963,12987052816778924843040),(1964,1049431081818857606),(1965,1884207),(1967,1121523314097250473),(1968,75264635291046463315312792),(1969,136904835449001),(1970,2398324455051618361358),(1971,842269349196734606),(1972,10200932376),(1973,10551893420373096783894),(1975,824254950418817166),(1976,824254950418858126),(1977,1139547609419391129),(1978,76473745663672971553325268),(1979,133605830647955),(1983,12654858277971051143182),(1985,8412544060560386654376),(1986,1139536614840287388),(1987,134700644655253),(1989,134702188167317),(1990,1134992875521056829),(1992,981870488190181403),(1993,9335079425928473149594),(1994,564566551271195428713596698780),(1996,601704753445912548736354107530),(1998,981870485908709403),(2001,76472675437228434505547921),(2002,981871590655615111),(2003,1103507265045233832),(2004,981886983952621703),(2005,16309313710),(2008,55617266144289887205113992),(2009,76472675473257231524511897),(2013,73450914551752539801723014),(2014,127004733890631),(2015,8707921668563799457930),(2017,127008761127081),(2018,6040436766),(2019,5866753749205552021582),(2021,102261091590202),(2022,8634098644228005576842),(2023,1121529912375025817),(2026,8670996634326120333471),(2027,6973711527561803710492),(2029,810742502202245148),(2030,12483043386),(2031,1139514620849135674),(2032,75263491412736369298186390),(2033,98967590600816),(2034,1008911880116879393),(2035,111829881506892948957519927),(2036,8707921672960839467182),(2037,123155101335686),(2040,6789122479188201341017),(2041,1396214294466838550),(2042,74962366992199753001443526),(2044,1008911880251097121),(2045,1026919682966642856),(2046,6862891410292029530143),(2047,11437733490063571353655),(2050,8375673092610127626397),(2051,65288156192370657376403591),(2052,73450656238788712510881960),(2053,8966144539505473159327),(2054,133605830926517),(2055,869297544567718041),(2056,10551974491763392094230),(2057,869298093987963033),(2058,1008893188419747873),(2059,8670956114573656211590),(2062,626472924513693461712236642456),(2063,864774697849053217),(2066,981883686357368922),(2067,9335174024610325127337),(2068,711654513232846881),(2069,1116976276981882958),(2071,1139547609419407541),(2076,54408008319310178454085665),(2077,1139516820207952017),(2078,1094503917571096749),(2081,6040502350),(2083,1134992874514653262),(2085,869293696008462448),(2086,1121502421430018193),(2088,1008911879311573025),(2089,85772108308513),(2090,702645112270495777),(2094,8043649714780571410522),(2095,5132066197314019215469570044534936),(2096,284753715345052498618726211606),(2100,9298140900131283918875),(2101,1022435325195247754),(2103,1103514962096447634),(2109,7896044216647773003834),(2110,7895909108658951888924),(2111,1099011915513651410),(2114,15436824666),(2115,29319808829438023770046493),(2116,6862873421734660751393),(2121,8043492068451037167649),(2123,711654510547968025),(2125,9298226495469085237418),(2126,69823878815973622005727400),(2127,8523422700428678496424),(2128,7158178974346951868550),(2129,9150593984536695742522),(2130,230),(2131,123158255771823),(2132,7896012694752607789190),(2134,1040432681274704047),(2135,16913318012),(2137,12987070831177367224352),(2138,7121235940555579719792),(2139,711654513232969761),(2143,8486484127351483146333),(2144,15436562490),(2147,1425521),(2148,11584825526706189361181),(2153,1414234198319259698),(2154,869298094524981393),(2155,1008889886998650904),(2156,1117015867252408409),(2158,869290946692645017),(2159,981871590654828571),(2162,1058442681200550027),(2163,1008911879848984609),(2164,15436611648),(2168,97318524526689),(2170,56825306493165181198278796),(2172,1040455773166362759),(2173,121510666264714),(2175,842259452384034894),(2185,11437814554856864014358),(2187,842260551895662704),(2189,116561924391024),(2190,133603750527158),(2193,15704997946),(2194,1917007),(2195,16913350780),(2196,12765561280206010277919),(2197,27808651527885493341773846),(2198,37783396411922745173434393),(2200,1008926172962832463),(2204,7158178969948368552070),(2205,1121502422235340957),(2206,1049434931854647462),(2207,878307482668359705),(2208,27808651491856696322809870),(2209,1135030266232520905),(2210,126456722743360),(2212,1785946),(2213,14630469711),(2215,792340264944765192415425789984),(2216,1121515067424448672),(2217,138553498501233),(2218,76169447853639547732762748),(2219,1121502421832769696),(2220,1022423230030520473),(2222,1761376),(2223,1058467422225785007),(2226,15704391759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082778 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c37c8637197d 0x65a025c59b0b3e 0x40941f886c3067a 0x1f40fd8f6f1f46) (w 0x22140d38b6f0f5e 0x30445f81c71c5a 0x50c37c8151110e 0x167476c803f0b36)) (q (w 0x21fa043c0470b3e 0x104402f81971c7e 0xfc43618337067a 0x339c060883084fb) (w 0x9f64f7845d04fa 0xb4e4f18be31e3d 0x170c3d38f6f16dd 0x1e8a16dc07d10fe))) (q (q (w 0x3041f784131b7a 0xb4c13e822b05b6 0x68c0d48b870376 0x166c0258087052a) (w 0x167c2ce8ed9007e 0x34c0cb404b808e 0xcdc19e835700be 0x1f1422e83f10d86)) (q (w 0x2dbc7b7893713de 0x72c03e80910f32 0x5444bb81a90376 0x21e06087cd0faa) (w 0x154c13ec4a70a05 0x1bc43798a3713e2 0x1f840a884c1010e 0x12c3e887d50f92)))) (q (q (q (w 0x166c023859f007e 0x305a025c59d1db2 0x4cc0254087894e 0x167c4e3859d1db2) (w 0x3041f78ae48097 0xb5c2178f508267 0x2b4c33a87970a66 0xb52169c03f13de)) (q (w 0x3d348528b6f0b76 0x11c5b082d305af 0xb4e7a8859d007e 0xb4c8048be31ea1) (w 0x167402582db96c2 0x11c01f89ef0b36 0xb4e16990088097 0xfc4f7859b05b5))) (q (q (w 0x232216dc59d008e 0xbcc38b42ed838e 0x1f543f081511cb6 0x12ac484892685e3) (w 0xbe45998c2502a2 0x166c31b82ed12b2 0x23fc0e3806685db 0xbb447888bb0df2)) (q (w 0xb6c546803f05e2 0x12c2ce8ed91582 0x167c4e3859f0b36 0x10443af86c280cf) (w 0xfc03383ef03fa 0x19e0258341008e 0x1044361869f0b65 0xb6e01f83ef03fa))))) (q (q (q (q (w 0xb24852860d1dad 0x3d345b78d5b19f6 0xd041cb826104ce 0x189c052815285db) (w 0xfc36280670d02 0x1f541b288be814b 0x2960528f5085e3 0x10b4219879f0851)) (q (w 0x27bc36282ed014a 0xb6c025859d007e 0x2960338683008e 0x23243ef8cbf1cc5) (w 0x167c0a989c70c6e 0x294176c3c30b36 0x11c03382db0096 0x29417686c2814b))) (q (q (w 0x11c03382db007e 0x42025c0c90096 0xac403c81390082 0x65c0ce800b01a6) (w 0x26b421c80eb00be 0x1dc10040678d12 0xfc4f7819d1b4e 0x1e6023804b03ee)) (q (w 0xac40cc8e951749 0x167c4f7859b0c5a 0x1b14023804b03ee 0x1b0c03382d3007e) (w 0xfc4f7859b0d8a 0x12c0fb859f0b3a 0x166c1694067808e 0xfcc2ce803f13de)))) (q (q (q (w 0x8b2033c04700ce 0x27bc31b8f5111ce 0x11c02581f7007e 0x652033c15300ce) (w 0x29618c80d9019e 0x3ecc0748e9500f1 0x166c2cf822f07e2 0x11c02581f7007e)) (q (w 0x1e43b6806680f3 0x11c02581f7007e 0x12e13a8796808f 0xee2033cc112149) (w 0x3e5422e8e6b1fbe 0x1aa203cc3a313de 0x2f6c1a883851aaa 0x17e485242018772))) (q (q (w 0x19146f88b6e845b 0xf94100804702a6 0x2f6403c89ef0096 0x167c2cd803f008e) (w 0x3d3479a8b6e8403 0x167c2cd82071ea2 0x166c03c80670b66 0x11c5ec804b0b3e)) (q (w 0x12e100803f13de 0x446a033c3910a29 0x80631b8f510c4e 0xfc34f86bf02a6) (w 0x16f2103c53d0a6e 0x14cc73b861d092e 0x166c2ce86751eea 0xb4e023803f13de)))))) (q (q (q (q (q (w 0x3d7c24f802f013d 0xa1411f82cb1e6a 0xbb6121845a85b7 0x80488d82db16dd) (w 0x18dc7a890a51e9a 0x167c023859b02a6 0x14dc10382d30a7a 0x2f6403c80670096)) (q (w 0x11c01f859b0b3e 0x1f425385968097 0x200c78a81c11ba2 0x3cb41ef83e500f2) (w 0xa1426088931192 0x248c4ac811b099e 0x2dbc7a889c71222 0x167c0a986370c8a))) (q (q (w 0x166c023803f0b3a 0x147d28bb280cf 0x25ec322860a8403 0x10cc0a989ef214a) (w 0x81e0338047007e 0x1e410382d70c5d 0x167c2cd803f07be 0x1674023804b00ce)) (q (w 0x20940e088028097 0x3d4424280a280f3 0x81c2cd80670096 0x11c14282ac8097) (w 0xee432d850e840f 0x11c2cd820705a7 0x19c01f804b0d86 0xfc0238ac91ea2)))) (q (q (q (w 0x11e31d88ba807f 0x34c2025c3871d95 0x12842804067866e 0xb5e37989f1040f) (w 0x130460a8a391865 0x24cc0f187bc85b7 0x109c211861a85e7 0xd3e73d834d850a)) (q (w 0x1e5a1a8c38b1a55 0x287413a866f0666 0x16ec7bb436d9df2 0x74e0e987fc86df) (w 0x13821b8c65d1ea5 0x269462443f388be 0xdb6569836c883b 0x3d6220fc3d518e1))) (q (q (w 0x72c412442f84e2 0x4e221dc8c90f72 0x1a44894443d81ca 0x19ac65444598982) (w 0x31946b4843e88bb 0x11a601c900688cb 0x243c41182950fb9 0x32fc14a87de88d7)) (q (w 0x146c34295904a 0x20ac8348b0088e3 0x35c32844738fca 0xc345818ee501b6) (w 0x32bc1258ece81b7 0x179c1378dde890b 0x125e08884708923 0x185224dc6370fed))))) (q (q (q (q (w 0x3d44bb449fa136 0x12ee04c8d3e8967 0x133e1f383eb0021 0xcc141811719e5) (w 0x289208bc5ed0596 0x2a2a26dc5e50a1a 0x27da270c21d013a 0x1d542a644f586ea)) (q (w 0x14261818ee48a0b 0x2740868b210371 0xdbc54c81768a1f 0x223420945118b76) (w 0x14b61f28e268a2b 0xa1424f8e431c41 0x14e677e8c228a6f 0x1a9229ec36b068d))) (q (q (w 0x154e1428cf91646 0xd5a1bfc52306fd 0x1a1427c455d870e 0x161e25281a689f3) (w 0xcac502458b85ae 0x16660878c988b2b 0x2b622d7c3e51c3d 0x56463145b189ee)) (q (w 0x92c71245c387ba 0x131e3a184c68bbb 0x30022f2c0c11431 0x71444245ff845e) (w 0x18664a281a28c17 0x7e61b681f91479 0x396a1b6c24908b5 0xfc48a1461b8daa)))) (q (q (q (w 0x18be1ee8e068c3b 0x86231dccf50315 0x307232bc15702aa 0x15b437f466f8ade) (w 0x36843e2467b8ad6 0x34b2348d04d15ba 0x387c7a846a39c6a 0x19f44b246b187b6)) (q (w 0x76413083b713ba 0x1e8a0ecc3db108a 0x3c943de46b398ba 0x175c4be86968d73) (w 0x68459c89ed0de6 0x6ac4708669102a 0xb242f6896500fa 0x6ec1ae81d9076e))) (q (q (w 0x360c47584210826 0x10943da8009001e 0x1f3c07d8013084e 0xf6c20786ad0e22) (w 0x30435888811db2 0x107c40541a18286 0x234a2ebc3b919f6 0x20540f88d191a3a)) (q (w 0x288c03e82f7184a 0x175c0ec81a10592 0x211435687110f9e 0x104c0dd840f06ba) (w 0x304440801307b6 0x2ccc40a41a18d62 0xee40f6814305ee 0x8a413b839f12ea))))))) (q (q (q (q (q (q (w 0x30444081bb06ba 0x109c21287b50342 0x3b6420784130d62 0x34ba0d0c3db108a) (w 0xb8c4ee841f0cfa 0x6861ed81a105ce 0x318c54c855f1a71 0x169a0eccabf07b6)) (q (w 0x318c0b78169007e 0x15ec69f41f187b6 0x92c4c981ab0402 0x7642df81f10436) (w 0x6141dc8c89069a 0x2afc6968c63050a 0xbac0d083db0182 0x61617389dd19c6))) (q (q (w 0x27740c289a31ea1 0xa14351418585ce 0x614207883d1bf2 0x6160d083db0182) (w 0x6840c282770d79 0x224a0c2cf530182 0x1d220d0c7df01f6 0x6ae49881a1132e)) (q (w 0x62a0ecc5d11f4d 0xa2c0d141f18cce 0x86e2e488e08403 0xf6e0a483cd1861) (w 0x17aa20fc1051db1 0x270c0c5442588c2 0x17464fd82dc8abf 0x10922ebcf0317fd)))) (q (q (q (w 0x16743e944258bee 0x14a62948c1e8ccf 0x256a34bc9fb1109 0x62a351c9010c6e) (w 0x126c03c46b19812 0x16da0e0ca190382 0x271a24dc0a31d8e 0xae445041c18382)) (q (w 0x1aee322890311e2 0x36b4804830316b1 0x26fc10a8f071dae 0x36c35d8b6f0492) (w 0xfc50c80dd0382 0x16ec4e3859b1baa 0x121237ccf51214a 0x147728c930cbe))) (q (q (w 0x2642384c5bb01ba 0x26ec1988adf086a 0x178411f85bb1baa 0x2852387c0dd1e0e) (w 0xa40ec871184f6 0x3c1c11f85bb0e1e 0xa9450a472981ba 0x10d40518adf0662)) (q (w 0x16ec3948b410866 0xa9606e8f07047e 0x3745a084330b6d 0x1ca62dd859b007e) (w 0x16ec6ea8ff50b6d 0x164439485e10e7b 0x13a4772800b064e 0x1c24783823f054a))))) (q (q (q (q (w 0xfc06e86bb16de 0xa962dd859b1baa 0x166c6ea8e411ea5 0x271c85286f9054a) (w 0xa9650c81c11ea2 0x1f476b82d105b9 0x38451942d1820a 0x3692070c2310a2a)) (q (w 0x413434881c91b52 0x6ec8148e8b09de 0xbac5e642318b52 0xba417289048b23) (w 0xa5614a88c88bc3 0x167c1f083d70549 0xb4e2cd827f05a6 0x14e2348c59d213d))) (q (q (w 0x3a643fb45398542 0x240c3e888831142 0x3a8c40146f9902e 0x25743ef89231126) (w 0x71c3cc4729904a 0x72c3e147438f3a 0x33f20eec74303ba 0x1bcc51b89f104fa)) (q (w 0x29a44db427d8de2 0x2f4456a4743845e 0x1bbc3a687891706 0xdd44fb818b061a) (w 0x19fc83f46ef81ee 0x147c2c5467f973e 0x254038474981ee 0x25651a818a80e3)))) (q (q (q (w 0xeba3a7c5bb178d 0x411c3c14751945e 0x193c18c4753823e 0xc0e181818a8633) (w 0x62a183c3070315 0x19e40c543098612 0x19f633e818a8cf3 0x62a331c6630315)) (q (w 0x19940c546618cc2 0x16ee2dd818a8ccb 0x1a2a344c64f0d11 0x26940c5468b8c9e) (w 0x170632785c08ebf 0xc5a32dc65b0315 0x19d40c543178c9e 0x1336266818a8ceb))) (q (q (w 0x136226ac64f09a9 0x134c0c544d98c9e 0x1346268818a89a7 0xc52186c30d0315) (w 0x19dc0c543158c9e 0xc46188818a8cef 0x62a187c30f0315 0x193c4d5476d941e)) (q (w 0x16fe32785be8eff 0x62a3c1c64f15cd 0x2bcc0c5478b9606 0x1e5e5cf818a8f23) (w 0x62a3ccc9810315 0x21cc0c5479b968e 0x13a6274818a8f3b 0x2f123cfcba10315)))))) (q (q (q (q (q (w 0x2b7c0c547a38c9e 0x1ebe5fe818a8f4b 0x62a3dacc350315 0x193c5f047b798be) (w 0x1ef63278bc28f77 0x62a014c0290315 0x193c49c47c196f2 0x1f1e641818a8f8b)) (q (w 0x62a3e4c64f192d 0x354c0c547d390da 0x1f8e5a0818a8fc3 0x62a3f9c64f1c2d) (w 0x2cc40c547f99c52 0x203e713818a900b 0x62a40ccbbd0315 0x193c71548239d7a))) (q (q (w 0x20c63278e50904f 0x62a41ccec10315 0x2fdc0c5483d9cee 0x215e649818a90ab) (w 0x62a42ecbef0315 0x193c617486b9d3a 0x21ce5d1818a90db 0x62a43dcb630315)) (q (w 0x2c240c5488d9dca 0x225e781818a912b 0x62a44fcc4b0315 0x3e640c548ab9dba) (w 0x22ce7d5818a915b 0x62a45ac64f17b5 0x40340c548c39e0a 0x23567dd818a9197)))) (q (q (q (w 0x62a46cd03d0315 0x193c59d48dfa016 0x946327825091c3 0x62a471d07f0315) (w 0x347c0c548ffa0be 0x242e3278f189213 0x62a486cf770315 0x29640c5490f98c2)) (q (w 0xefe1df818a923b 0x62a490ccbd0315 0x193c5d8492592ea 0x24e688e818a924f) (w 0x47a32fc65f0315 0x2bac0c5411f8c9e 0x25163278ae0927f 0x37e24a4d0090315))) (q (q (w 0x3dd40c549518c9e 0x14ce299818a92a7 0x62a4acc64f1529 0x39040c5495f9622) (w 0x25d63278f3492cb 0x3cb24bdce190315 0x33dc0c5497f8c9e 0x26465fa818a9303)) (q (w 0x62a1d2c3a50315 0x15540c541ef83de 0x266e3278e4e8aab 0x62a12ec25d0315) (w 0x19440c546878d0e 0x1aae355818a8ca3 0x62a4d2c64f1765 0x18240c546538ca6))))) (q (q (q (q (w 0x1af632786bc8c13 0x62a4d5cc050315 0x17c40c54327864e 0xc6e327831a8be3) (w 0x62a4d6cba90315 0x26ec0c549b5978e 0x9d613a818a936f 0x29206ec0dd0315)) (q (w 0x2f240c540a58c9e 0x14b6296818a9377 0x62a284c5090315 0x11940c5436f86de) (w 0x1446288818a88cb 0x125a238c64f08e1 0x10740c544978c9e 0x26f6327906e883b))) (q (q (w 0x62a06dc0db0315 0x3c1c0c549bf9bb2 0x7e60fc818a9387 0x62a2ebc5d70315) (w 0x1c240c549dd9f9e 0x1c3e387818a8e13 0x62a39ec73d0315 0xb4c0c542a5854a)) (q (w 0x137e26f818a85a7 0x62a3a1c64f0e85 0x1d3c0c5467f8cfe 0x193e32787528317) (w 0x8ac19b81d906a9 0x17342f3474f845e 0x54a3a9c80b128e 0xe1c07689e18c6e)))) (q (q (q (w 0x11fc21984390c02 0x15940b88a1313fe 0x318c08d809d005e 0x326406087bd043a) (w 0xb9430a80950452 0x1a416282a9054e 0x9ec1658d570c2e 0x350453d402f8492)) (q (w 0xb2c16282e5005e 0x3264195824904f6 0x1a64cc88b0805f 0x3efa076c1f314ad) (w 0x5c6316862904f6 0xe141bd8d050021 0x454005835917ba 0x26661b38a72822b))) (q (q (w 0x279617482e50019 0x31a2366c6cd0e3d 0x1c7e001809b050e 0x234c4f7c63711cd) (w 0x27f686b87de93f7 0x283e2e085df0b71 0x33ca508ca11058d 0x2232509c2870b82)) (q (w 0x305a50dc3131b6a 0x15c428e8f571416 0x28760f0811c9417 0x288e58084c1169d) (w 0xb22517c2770d79 0x28d611f82e90132 0x26457187ad1209 0x28e67a98c7505d6)))))))) (q (q (q (q (q (q (q (w 0x16ca451c8a31639 0x1dc5d24a3d831e 0x4e2524c0430b12 0x28f603b8b1d147a) (w 0x2f02528c26715b5 0x16ec4474a578a6e 0x30ec31a88610a6e 0x14da430c8930c72)) (q (w 0xbcc466488f8b76 0x1fc40ed88a685e7 0x272448c4a599136 0x11dc30386729393) (w 0x1b7c370873f0ef6 0x12fc1b3836501c6 0x12240288323017e 0x5fc61985511076))) (q (q (w 0x1d543ba872b0302 0x1c94391898b0dd6 0xbe40a483c90756 0x2fe5b6874080a3) (w 0x38e42681cd0029 0x33c4191d0dd103d 0x3ae405f81bb1402 0x18e41f781bb101a)) (q (w 0x11846524477904a 0xfbc67890c68913 0x67c2c78b8b1262 0x67c01f83768ce7) (w 0xddc0e4867286ef 0xfbc6788b6f1ed2 0x67c1bb858f1716 0x30541ae8a8e86ef)))) (q (q (q (w 0x248c6068b3f05f2 0x19ce0c288251162 0x1d2c6fd8c1514e1 0x1b8684488a68dbf) (w 0x147c6c4838b1d01 0x1b8472d871b0dbe 0x104c208826706ba 0x18e45b78a011d72)) (q (w 0x6141f781bb0ce6 0x3b640608c5901f6 0xddc2c78585023a 0x1cfe80f88ba8dd7) (w 0x1dee2c78a1d19a5 0x1bac3bd873f1181 0x16945c546eb8b1e 0x1baa39fc6eb0b1e))) (q (q (w 0x163c1bb84770b4a 0x7840e944778e7e 0x74c6ed88c083a7 0x11dc01f81d3823a) (w 0x30a409582da8b1f 0x204416dc14901f6 0x1f9c2ce8ed9030a 0x15ec2cf87c31036)) (q (w 0x316423b83770ad2 0x20722bdc58f0182 0x18e43f646eba052 0xfa475c90550e7f) (w 0x8cc81c477b8376 0x7543fa81bb0ef6 0x1bac81d84350866 0x163c1bb84770af6))))) (q (q (q (q (w 0xbbc1ae8c848fcf 0x1dec38e90391cb6 0x3ec3f88c150e9a 0x169476c818520fa) (w 0x1fd43f38a070ff6 0x30462c81d50ffe 0x11dc2bd86eb2076 0x8ca3bdc58f06ee)) (q (w 0x1cfc498423391ba 0x8cc74083e91d72 0xb6c48c857d0b02 0x6ec76c8185114e) (w 0x40ec0608c590ad2 0x1ff42c783770dd6 0x169423b857b0ef6 0xddc23b857b0dd6))) (q (q (w 0x7443fe4233823a 0x74674187b10fae 0x8ce23b857b0466 0xdde7f186371cdd) (w 0x8ac1278ced1da5 0x3e1c09d424f844e 0x34606881f088ef 0x13dc19e8f8b01de)) (q (w 0x15ee6d6890481df 0x26c04e8ceb1099 0xcb619683148afb 0x1a9c57d838d16e5) (w 0x181c33485b511f6 0x15346548fe708de 0x23c42608a370ee6 0x6cc75845818b46)))) (q (q (q (w 0x307c342833b0276 0x1a9c2cf85a301d2 0x24142f08f0a8b1f 0x1aa404c8dad0b1e) (w 0x37742ae458f9ea6 0x11dc43c46eb821e 0xcf45df447783d6 0x378a098c4f70262)) (q (w 0x36b453189050bc2 0x7ac7a980990d52 0x3a94309828e867b 0xaec0598bd700c2) (w 0x37cc7a844f78132 0x1aa464085df09ee 0x33cc507821c89ef 0xcec1dd84f70f8a))) (q (q (w 0x19e41988c1f0d0a 0x504021833d045e 0x4240d9810d0262 0x1aa435386eb08ee) (w 0x7ac7a980990b4a 0xcf629c8e6a8263 0x10de21b85cd0da5 0x23c441f88d10045)) (q (w 0x11de7a781ab0c6e 0x407227bc59f0bf5 0x23ca29cc68307d2 0x18dc3fb88f119b6) (w 0x3b620d5c1ab1cae 0x334c23bc4771b36 0x299c0608ed90ba6 0x7442d1859f0b4a)))))) (q (q (q (q (q (w 0xd447ea41d18b3e 0x21621a8c4f71062 0xd4449985cd8cd6 0x18f4453892f1d36) (w 0x24d43eb84c105b6 0x24ac48c88f30ffa 0x167c53385a51db2 0x30462c81d10b46)) (q (w 0x11dc76c42dba0a6 0x17ee327890088ef 0x169406085d308ed 0xb6c2d1859f14ce) (w 0xd4674d835085b7 0x24cc1a883db114d 0x130431e892f0b9a 0x23cc3fe89350fae))) (q (q (w 0xb6c49589191112 0x16940608ed903a2 0x7462d1859f14ce 0x437480780e10161) (w 0x240c1ed88a081c3 0x130431e87f71106 0xd468988fc485b7 0x200444883db115d)) (q (w 0xd4426082db12ae 0x67c2e084371472 0x299c0e88f5301c2 0x30476c84f70b3e) (w 0x316216dc5a30b4a 0x1b646e383cd156e 0x130461981490eae 0x34440608d0f06a3)))) (q (q (q (w 0x375451c8cd31fba 0x7447a980e105b6 0x3b642cf819f14ce 0x3862d184f70b4a) (w 0x21d429890dd0161 0x44ec4aa41d19ea6 0x22443ee8e650b9a 0xb6e06084c10c7a)) (q (w 0xb6c82e84e31a41 0xb6e2d28ed90b46 0x130489d85cd1e39 0x23c43e888831cde) (w 0x30476c85a305b6 0x167c75342db8b4a 0xf3416d9126879b 0xb6c41882d485b7))) (q (q (w 0x168c2d281d10b82 0xb5627b80e11402 0x3aec0d08d230fad 0x110472b8c4513d6) (w 0x10541ae826f0bd6 0x361411f82e71b12 0x13dc07081d11062 0x167c2d280c11db2)) (q (w 0x2b8a0d0c2d50b46 0xb540d089f5214e 0x167c27b80e11402 0x2dba070cf530b46) (w 0x6867a680b11406 0x3d345b790dd0239 0x2c463b811c83a3 0x13dc2d1805d03a2))))) (q (q (q (q (w 0x1b7c38d405d81c2 0x6ac07d86731cb6 0x2dbc1758e57188a 0x19c6c482331e9a) (w 0xfa4208835d0716 0x6140608ed915c6 0xe440d041d1824e 0x168c59f81330343)) (q (w 0x3aec51a86e08267 0x31140d5844116de 0x98413785eb1e9a 0xd740d0839d1b12) (w 0x4cc0c280c11db2 0x168c2d2859f03a2 0x38402e8127033e 0xb9c7a9413389ee))) (q (q (w 0x104420a83ed0162 0x168c0cf81d10266 0x169407084f70b3e 0x167c72b405d80ba) (w 0x4ce51a8d3e81c3 0x2e3c8728ee31935 0x26a417982cd0132 0x2ab20d0c8eb17a6)) (q (w 0x396c2a680ff020e 0x1cac2608175139e 0x201c4aa81a11286 0x282442d82f90d9a) (w 0x2e5428e851b0a32 0x167c7a9805d0b4a 0x2e520d0c4c10c7a 0x68446681ab8a3a)))) (q (q (q (w 0xf2c3b841a180ba 0x2224460893305f2 0x167c1bc838d0342 0x746260835d00ba) (w 0x33cc3a9802f0b81 0xe0c0878249140a 0xbe7a985a50f46 0x6862cf81a11ea9)) (q (w 0x6c487d81991e81 0xd4415382a9036a 0x256416282cb0c2e 0x167c2d285b91aae) (w 0x3f9a119c5a304f6 0x315c16accad14ee 0x28542da8233046e 0x3b642d189f504f6))) (q (q (w 0x3d5431e8f3d0b4a 0x74401781a1072a 0x3b642cf8f5306ba 0xde401741a18b4a) (w 0x6842b78f54805f 0x168c8a58f490b3e 0x74636d845c8343 0x3b8c4ac82e51421)) (q (w 0x8ce7a985a50132 0x240475f838d153a 0xbe436687f703a2 0x240c5b384c10796) (w 0x234c47988bb1106 0xbc0d088f711e2 0x3b6402e859f0b46 0xbe070811d0b4a))))))) (q (q (q (q (q (q (w 0x1a431489af02e1 0x29320b8c6371ea2 0x17020d0c8811ffe 0xb241628ed704f6) (w 0x168c0b88cd683a3 0xf0c4228f5300ba 0xb562da82d482e3 0x3d4449188931a12)) (q (w 0x169476c85a30c6e 0x3c242e042db9ea6 0x8dc16585e713fe 0x1b04362869d05b6) (w 0x3fec7a985a30556 0xe341ae838702e2 0xb6e1e18845072a 0xb6c482809905e9))) (q (q (w 0x1741e1884502e2 0x5c61ca838d1ea6 0x32a216dc5a30161 0x248c44983ff14da) (w 0x1b0433486371192 0xb3416d82ab054e 0xb52155c05d0b46 0x224c0e88d09046e)) (q (w 0x18dc0588f511246 0xd742d181710556 0xe1c7a985a51db2 0x38411a8395071a) (w 0x43645ca4171805e 0x167c2d286371246 0x19c155c5690b46 0x3b14153882685ab)))) (q (q (q (w 0x43c1248a050ea6 0x17413382d50732 0x74466b42d59ea6 0xbce1c182db8492) (w 0x321c6ad860d104d 0x211417983991f86 0x8644d9843c86a3 0x367c2f5809d036e)) (q (w 0x321c0f284270592 0x3f0c130826f04da 0x1694537839907ea 0x7443a943cd9ea6) (w 0xe0c0878249140a 0x1742d28351079a 0x18345c843519ea6 0x139c26a43cd858a))) (q (q (w 0x183430086d287b7 0x6d40aa82c717e2 0x167c2d285a301be 0x10b4300821a87d3) (w 0x93c08483e887db 0x34b41e6824b07da 0x8ac7a985a50ba6 0x3c3c19a83db045e)) (q (w 0xccc03383370656 0x168c16a835106f2 0x5c411a85a51db2 0xe9c32c4171805e) (w 0x181c3998a6b0802 0x8c4e887650eb6 0x14742608f57165a 0x21e40398fc6846b))))) (q (q (q (q (w 0x3d4c04c8ee321ea 0x264199833501e6 0x8cc48240739ea6 0x28d45cb804300e6) (w 0x8d48288fe50132 0x23dc1ae85d30ad2 0x234441f85a311e2 0x17445d88f311a6)) (q (w 0x292021c59f1ea6 0xaa40878a0503ca 0x2e4c73783990fee 0x19c1a882cd04ce) (w 0x3b64480851d0086 0x23cc2d188f10b4a 0x167c7a9805d1176 0x2f8c2b485808087))) (q (q (w 0xb7c2028f510e5a 0x8cc5e590510f56 0x234c47b859f0c5a 0x1ce47e805d1176) (w 0x3f943fb857100a1 0xe1c1c6888300e6 0x22ec3e880431d7e 0x1ab40b888f111e6)) (q (w 0x169476c80e1005e 0xd7402e85a30b3e 0xef45348f50805f 0x153c2a6814308de) (w 0x9dc8a7872b139e 0xa142e0404391a6 0x1461338fc3190e 0xf8c7f28b670085)))) (q (q (q (w 0x22ec47988f107c2 0xef40da8a3e8087 0x39bc13b8043116a 0x23c4260805d0b3e) (w 0x1fda021c4dd0b46 0x56428e8fe518b6 0xe3453e89010286 0x13047a980510086)) (q (w 0x23c447984dd0fa2 0xd7402e85a30b3e 0x19c5334043805e 0x6ac0b540738ad2) (w 0x329c1598a290ece 0x1cc24285a50b3e 0x3b640ac82850b82 0x16941c68a7d19f2))) (q (q (w 0x1ce2cf8f530b46 0x29650283b7147d 0x38613b82851831 0x3841638f2112a1) (w 0x3e14517890481c3 0x6cc0da80a501c2 0x14402e85a302b2 0x296039859f1ea6)) (q (w 0x3820b5cf851f25 0xef42d1816b0976 0x3d4c02e807300a2 0x42070c0a50b3e) (w 0x3841f08947086e 0x3d4c02885a5062e 0x2941de83c100e6 0x260c153875281c3)))))) (q (q (q (q (q (w 0xf041de80e10492 0x2940398f5300a2 0x251c21b8e6a814b 0x14403980a504ee) (w 0x10c4fe85a51ea6 0x27f2017c59f005e 0x2e52021c7d10b3e 0x1d1404340738ade)) (q (w 0x13042d589d10eb6 0x235c0998946810f 0x167c7a985a50d52 0x2942fc8fe2814b) (w 0x15bc257895d17b2 0x169476c80870ad2 0x12bc039895c814b 0x3b6405282770d7a))) (q (q (w 0x248c2d28f530b32 0x18dc2cf85a31262 0x7ac2c7813080e7 0x145c69f80a594c6) (w 0x3c52039c59f00e6 0x35ac4d985c1013a 0x3d4c2d28c111ebe 0x2d9c7a7802281c3)) (q (w 0x8e468883f11e2 0xf7c6b086271701 0x145c5e58e6f0046 0x1eac04c80a51ece) (w 0x234c47980e1153e 0x168c2e98a6300e6 0x16942cf8f531db2 0x1ce32588fc8047)))) (q (q (q (w 0x1702098c1690f91 0x274242824b1326 0xa9c69982f482d7 0x264c16280990362) (w 0x15120b8cf53050a 0x29a4685847f0362 0x33c0b8823f1c22 0x4246448c550782)) (q (w 0xa1469b821d194e 0x3d4c2d285a31baa 0x12ec7a941718b3e 0x21e469f41ab8b3e) (w 0x85c65381090356 0x17045c8823f07da 0x174c011816b02e2 0x166409885a500ba))) (q (q (w 0x4012011c59f1ea6 0x75c5668c6301c2 0x27404c81b502e2 0x8c02e8993058a) (w 0x168c7a88d37050a 0x167c7a985990262 0x154c7c9886c8047 0x329c64486a50d52)) (q (w 0x177c125821702e2 0xa1469b8023047e 0x168c7a88dd5069a 0x1664098805d0b4a) (w 0xbc021859f1ea6 0x41c07f8af08047 0x1d2c3ba85031fce 0x1c943918475094e))))) (q (q (q (q (w 0xbe426083af16ee 0x3f142d1914a8087 0x18f402140e1833e 0x229c44489c90087) (w 0x41e42588db11e6 0xeb417c83c910fd 0x3bcc3ab86d9075e 0x3d0c064816b8292)) (q (w 0x41c1398ed90982 0x168c2e9827302e3 0xbc2cf8f530b32 0x8c76c80e100ba) (w 0x7940d5c5a5024e 0x177c6848a148467 0x8d635482f51ea2 0x421c4e884a71141))) (q (q (w 0x15c42608a0b0a3a 0x421c04388a0849f 0x93c69382350a2e 0x37242b882c70982) (w 0x17401785a3010f 0x169409380231db2 0xb2c0f281bb01c2 0x3d4c0d88233156a)) (q (w 0xf2477d8ca0849f 0x22243d887fd1392 0xb3412788c1114e 0x6c40f28233058e) (w 0x1664011805d0b46 0x49c017859f1ea6 0x93e2cf8cd28467 0x1d2c60a85170469)))) (q (q (q (w 0x8d607883490e36 0x92c65881570372 0xb2c55a8ee3046e 0x1740178f530b46) (w 0x3842d281271db2 0xc5216ac24f0466 0x3f8426a42df959a 0x168c08480e501be)) (q (w 0x87467940df8b4a 0x169404e809b057e 0x6e411b82348137 0x37c04d82cb156a) (w 0x3842d28ed90b46 0x3d4c2cc82df0466 0x174093802f0046 0xb54125801481bf))) (q (q (w 0x6d40ab81550596 0x21a06fcf5301be 0x3b642d182cb156a 0x8c0178f530b4a) (w 0x75c12780e1024e 0x3722043c05d0b3e 0x3f9c3bb87551de6 0x21c15f8cf30b6a)) (q (w 0x13047a985a30a1e 0x49c0118ed901c2 0x21e12782330b4a 0x4ec09b848916f5) (w 0x6dc15f809b01ca 0x32ca11acf53013a 0x147435142bf82ae 0x1c6c3a58c1505ab))))))))) (q (q (q (q (q (q (q (q (w 0xafc0dc80f10692 0xb2c77182370496 0xbe404380df046a 0x3b64070802f1ea6) (w 0x93c11985a5024e 0xbc7a985991872 0x93c66e824f024e 0x326a043c1270046)) (q (w 0x340a06fca4d1426 0x8d62cf81270046 0x4fc074803d1ff5 0x3ef432c403d8276) (w 0x1b643a68779182e 0x145c62c82f9075e 0xf406f42bf8982 0xafc09d80cd02ee))) (q (q (w 0x50c035828f1baa 0xbc2cc85a30372 0x169409380231db2 0xaf415d827301c2) (w 0x37a01ec29f1ea6 0x8d401e8109021a 0x169404382bb057a 0x12201ec2331ea6)) (q (w 0x36fc0c981950c3a 0x18413c800d01d2 0x36fc5b98f5080c3 0x87421684230092) (w 0xbc2d18061042e 0x6cc0848233024e 0x6dc164823f021a 0x1262cf8f53007a)))) (q (q (q (w 0x316460a82f916a5 0x172c21b40618a2e 0x1d8c1438a78810f 0x1304083816b0fee) (w 0x147478e423584e6 0x3bd44fa42799d4e 0xf0c334827904f6 0x1dcc60a83a91e46)) (q (w 0x1c6c38b874b13aa 0x9cc7a982f90692 0x8d402480a5188a 0x21c2d185d300c2) (w 0x3c40708ed900ba 0xbc2cc80230636 0x37c11f8237024e 0x169408481b7021a))) (q (q (w 0x448a024c59f1ea6 0x4340248835050e 0x49c0118f530212 0x4fc012842e8093) (w 0x2943548233007a 0x96093802f1ea6 0xf40f58039027d 0x3d4c04e824b0592)) (q (w 0x20d2086c127005e 0x3340bb85f31526 0x21e409d814300d6 0x3d4c2d181eb0132) (w 0x3940b8423584e6 0x3794217821b0432 0x8cc01e813b027e 0x3d4c2cc85a30ba6))))) (q (q (q (q (w 0x3b6402e802f0b3e 0x3842d281270046 0x5c6024810d04e6 0x20d436a8aa90341) (w 0x5dc2f987230432 0x8d409d806b019a 0x5c40f5809910f2 0x1742d18025021a)) (q (w 0xbc7a985990046 0x10a012c049024e 0x20d4420820d082e 0x1fdc3f48042821b) (w 0x13045bb816b0836 0x296468b8b2c8087 0x4340aa81070086 0x9cc260814300d6))) (q (q (w 0x4dc21785ea8087 0x3b8c07280990582 0x21e2035cf5303ca 0x1ac10e41078132) (w 0xb0476b81ab1bca 0x41c119803d0372 0x168c2e989b30086 0x16940118ed900ba)) (q (w 0x316428b804901c2 0x167c7a98599004a 0x143a012c127005e 0x17840f580391f62) (w 0x27412582c9007a 0x21c2d18049004a 0x8c0178f530b4a 0x2746134025824e)))) (q (q (q (w 0x3b8c0ab8fea8087 0x1a44e98ef28093 0x1ae45888031126 0x61c7f38a6d0805) (w 0x22ec45088831fca 0x2a642da806b0c6e 0x4de0a184c11ea2 0x1fdc0668ff1210d)) (q (w 0x18dc0bb88a11fca 0x124669806b026e 0x7ac26088790286 0x3e740c38a308093) (w 0x33645088831946 0x1ae260863700d5 0x1ac7e581491e81 0x33466985a51db2))) (q (q (w 0x282035c5a30b3e 0xaac0ca406180c2 0x1840528dbf015a 0xb2c11b85a51db2) (w 0x3a47a982c703d6 0x11bc2b4850480c3 0xd24038889d0e36 0x1844418ca31082)) (q (w 0x4240d9806b01d2 0xf42f0804901e2 0xb2c1638237059a 0xbc2cc80870b46) (w 0x3b6407084c100ba 0x10c2d281270046 0x8e2cf8f53004a 0x9611d908719a5)))))) (q (q (q (q (q (w 0x167c7a984bb0045 0x41f42b884768047 0x3b64260802519a6 0x948a58fc4804b) (w 0x364c47940259cae 0xf604382da805f 0xb2414285c11dad 0x87469b4049858a)) (q (w 0xfb411340618bba 0x17045db848500d7 0x4c41ef8db300c2 0x178451a85a30ba6) (w 0x350404c85a5010e 0x6ec0f380248143 0x167c2d285a3033e 0x960e98024814b))) (q (q (w 0x2ac45cb803b01e5 0x89c02184850c1a 0x178451a83ed1ea2 0x5540ab8099010e) (w 0x1740118d41004a 0x174c2d185a50b3e 0x1834021403b833e 0x2eb45cb40ad843a)) (q (w 0x2b463982bb149a 0x2edc3418c210d82 0xfc40ab81550076 0x28405281b9004a) (w 0x167c2d185d3033e 0x21c2f0802300ba 0xee6a080990b4a 0xaec03b8b170bd9)))) (q (q (q (w 0x2861728e430b6e 0x47439180fb0c35 0x3f9a052c2f9075e 0xebc17887230eea) (w 0x9cc62c82f9014a 0x168c2da821d0086 0x169476c802300ba 0x2b60508f50814b)) (q (w 0x55c0aa8e57014a 0x79c0dc814302b2 0x26401185a30b3e 0x334a052c03b1a82) (w 0x2940e98a6708ee 0x167c2d185d30076 0xee2d2802300ba 0x29653384771d4d))) (q (q (w 0xf7c6d98bb700d5 0x3d9c5518e6b014a 0x67c0e9802514b6 0xb1c2cf85a50b46) (w 0x434424406b8132 0x50c0ac81550be6 0x168c0f381b91bca 0xb1c13985a51db2)) (q (w 0xec5c7806b0132 0x8c043805d0ba6 0xee6a08a350b4a 0x2d403d843310c5) (w 0x1ae16489370166 0x293403dc5c1022d 0x9462a82bb050a 0x174c0cf806b0bc2))))) (q (q (q (q (w 0x21c02e859f0b46 0x6cc0d78d410132 0x8c2d2803b196a 0x2642e1807a804b) (w 0x3442035ca4d1a82 0x316417c89071b56 0x344a03dced90a2e 0x311417c89071b56)) (q (w 0x29672b8ed91b12 0x327c1788aaf1251 0x147c08e40cd917e 0x311417c80cd1b56) (w 0x1ec0528d9519a6 0x3b640cf85b50c1a 0x16942cf85a31cae 0x3865cb8c20819b))) (q (q (w 0x2e440508bad07e2 0xb2c035828f019a 0x3c402e85a3149a 0x8c01d8cb5035e) (w 0x169404385e1004a 0x1ae6a082e50132 0x16d403dc07b1449 0x2edc5cb8c730bee)) (q (w 0x21c1f886830d86 0x16d42ef807a8143 0x32d407880a1015a 0x4c15d80870bc2) (w 0x31ca03dc24b0246 0x1ec0528f510b6a 0x1ac15d8c551cae 0x168c2cf819f0bc2)))) (q (q (q (w 0x28d404c808700ba 0x6cc0d780f11a82 0x8c2d2803b196a 0x1adc19f406b804a) (w 0x126c30983f1032e 0x32c0d980f1019a 0x2cc03b847f01aa 0x39ac317828f0b46)) (q (w 0x48c0128087146a 0xb1c0d78b8f126e 0x32d46a0809900d6 0x8c1cd85a50076) (w 0x17dc070407b80ba 0x1ec2db84db07e2 0x1dc317828f019a 0x24dc05980131cd6))) (q (q (w 0x1ac5c782c70246 0x3c40d78cb5004a 0x168c04c8a350076 0x8c2d2808700ba) (w 0x967a980239a82 0xe141bd8e5f2139 0xc06f403b810e 0x21c08a803b1bd6)) (q (w 0xb2c2d28959149a 0x350404c80250492 0x32dc6f6859480bb 0x17470685c1050e) (w 0x29344ac82cb120a 0x21c1248099146a 0x3d4c0128d410b4a 0x1ae3198c0c80bb))))))) (q (q (q (q (q (q (w 0x387a03dcdf10589 0x17dc3c14087869a 0x2b1c46740a1886a 0x15dc51d40a5948e) (w 0xd9c28e864a815b 0x3361ec84128167 0x37e47b86371279 0x226a041c6430105)) (q (w 0x1c4a052c0a5148e 0x156c68040e181c6 0x3ce06f843e81c7 0x2c72086c0df0a55) (w 0x37c3cb411581be 0x4606f8010822f 0x1a006c0df0019 0x37c43b400781be))) (q (q (w 0x4de06f857e8247 0x1ed20a4c0df1795 0x37c405415781be 0x5c606f8cd682d7) (w 0x383a0bbc0df0e69 0x37c702418781be 0x68606f8e6a832b 0x237a0d5c0df1f05)) (q (w 0x37c49241af81be 0x79e06f858883a7 0x10c2106c0df1c65 0x37c482421b81be) (w 0x8d606f89488467 0x244a11dc0df0f19 0x37c5f6427981be 0xaae06f8964851f)))) (q (q (q (w 0x300a15ec0df1d41 0x37c7fd42bf81be 0xb6e06f84068583 0x10a216fc0df1c21) (w 0x37c23242f181be 0xc6e06f8514862f 0x7e219ac0df099d 0x37c34841f981be)) (q (w 0xcfe06f85e0866f 0x14a21a8c0df0cfd 0x37c4f2439b81be 0xeb606f88a2874f) (w 0x28f21dbc0df1491 0x37c2bd43c181be 0xcf606f833c879b 0x14f206fc0df05e5))) (q (q (w 0xfcc09742f381f6 0xc8a1edc48b025a 0xc8e0fa853110ea 0x65a1efc28f010d) (w 0x5c21f1c13702ba 0x65404343e990ea 0x2cf416f8dde87e7 0xa1444b886b1a0e)) (q (w 0x23421fac5bb111e 0x1f4a203c8e50c6e 0xf2486444179cba 0x10144c381a68793) (w 0x293a20dc7330dee 0x2302214c2cd00fa 0xc4a218c935030a 0xc4e19881d905a6))))) (q (q (q (q (w 0xc4c3d2843502ad 0x9942dd80dd111a 0x1431d824d0f32 0x1674189888c82af) (w 0x9942dd81570052 0x18ec12680050f32 0x223432f870e82af 0x1cf2189c5bb10ae)) (q (w 0x2c19389f50316 0x37401f82ab0626 0x1e6413285bb193a 0x66a155c1570c76) (w 0x3fa4187890d01a2 0x43ec3078219092a 0x164639842308fe 0x3c4202cc0dd01b6))) (q (q (w 0x379a068cd4701c6 0x38e0cc819b03ee 0x1e740f385f70d19 0x127c068866101c6) (w 0x14245b9806300de 0x164007800b1532 0x3742cf803f054a 0x55c3cc82650b76)) (q (w 0x18ec15582490182 0xbc4314811680b3 0x254121834b03b2 0x16ec24980f3175a) (w 0x45c5ae8a5681a3 0x135c0688857007e 0x11fc3d2800b111a 0x227c0798463089a)))) (q (q (q (w 0x10842dd8493062e 0x66c15240d180b2 0x3a94060859f02f2 0x133432f84eb100a) (w 0x26ac33b81f9093e 0x10842498317012a 0x3443ce84e900b2 0x18043f140e38b76)) (q (w 0x25406e86310452 0x16ec06884350926 0x226a068c03f01c6 0x275439583a90806) (w 0x35ba071c6f112d6 0x1a6c3f141578a0e 0x55c33081170b3a 0x55e01f80590b76))) (q (q (w 0xd4019869d1ae5 0x1f8c16981f1000a 0x8d43d28d6f08aa 0x16ec4da8b5d0b3a) (w 0x89a01ac15700b2 0x35bc3f0845109a2 0x10cc01a81170f26 0x16421085bb0146)) (q (w 0x3443cf806f007e 0x1bc21c80a280df 0x10e43e0406f8b76 0x344037860f007e) (w 0x45c06e8d6e8147 0x28c01f8059006a 0xfc21987c0806b 0xd4068806f0c1e)))))) (q (q (q (q (q (w 0x31c36884c6806b 0x12ac045808f041e 0x3a5c4b88105198a 0x101c4e38b4505ba) (w 0x30c28c82fa80b3 0x33542bc8d8b164a 0x21f444487ef009e 0x164445882f1132)) (q (w 0x1d143b08407138e 0x1cac398896b02ea 0x29450c81c10802 0x30462c40599db2) (w 0x104c0ff809e80df 0xb1c157847d0496 0x197404a889f058a 0xe7c7a982e304f6))) (q (q (w 0x28e06085a30452 0x42cc25c855f119d 0x37445e851f0e1a 0x1d6c1a482f705f2) (w 0x25ac62386d513e2 0x3d425989ed0de6 0x2e2c46087cd10fe 0x22fc2f28151033e)) (q (w 0x53c0d240c39136 0x315419f408b8116 0x266a063c07d0546 0x1a068c5f9070a) (w 0x3742d341178e06 0x2bc078808282af 0x9b45b785bb0f22 0x105c3e9824104ce)))) (q (q (q (w 0x18243fc8117000e 0x20e40783c30182 0x56c4e580dd1119 0x2992057c30d02c6) (w 0x1fe408b8083082e 0x6241ee83e1015e 0x564407852d0306 0x2be08d88b08107)) (q (w 0xd6420184c915e9 0x25ac1ae872b06aa 0x1f416681a513e6 0x17941428993058a) (w 0x3ca08bc249149a 0x315411941798d0a 0x60e1428f151a16 0x2644018e99138d))) (q (q (w 0xa845598add04ba 0x8ec4ae87df055e 0xdf401f8eb90b22 0x429444987b905d6) (w 0x8143dc41898182 0xa2c0d441898312 0x224c0c48105010a 0x271c76c8637197e)) (q (w 0x167c2ce8153006a 0xe8c30180c10b36 0x2f341184189a14a 0xf9c00841998376) (w 0x41348728b8f1936 0x1ee403e8a2109c6 0x68c44281a7199e 0xb120fcc63711ce))))) (q (q (q (q (w 0xd7411b840f21a6 0x275436a8e5b0692 0xe8c0fc86f10de6 0x30431b889305f2) (w 0x7d44cb82c2840b 0x16845e68cbf1246 0x41407a8ed90fbe 0x83e06086371126)) (q (w 0x158411b8ff303e1 0x1b546a48b731386 0x55c455818b01ba 0x7e410286f309be) (w 0x24c44498199041e 0x42941d180c10c6e 0xb420c4c9c70312 0x6660f882c705ee))) (q (q (w 0x39bc76c856104f6 0x22ac0c580dd16e6 0x220c85284df02ae 0x8dc03e85d083f3) (w 0x74613d81d1058e 0xf9c1f788311cdd 0x410a102c23b081e 0x8140a88e6d03a2)) (q (w 0x7e417c8201198a 0x30485281891106 0x2c2c71d41898746 0x68a0fcc3a321be) (w 0x22ac5b742059616 0x18d47a68ee7123e 0x167c40d420f9246 0x1f5464f81c71232)))) (q (q (q (w 0x17f40f34227917e 0xa942a086a90b66 0x2d2118c3950b3e 0x34fa120c0410132) (w 0xbbc8ab8b6f051a 0x9760dd8391082a 0x1f343d381c51025 0x191402341dd83ba)) (q (w 0x99612e8b6f0b3e 0x3d3443781e110c9 0x99612e8265023a 0x439c17480991a85) (w 0x1f3a136c1bb1716 0x3ada145c815227e 0x26cc7af91450c82 0x167c0ee8047160a))) (q (q (w 0x99412e80dd04da 0x35ac48e8b1a84db 0x2dc22b81911156 0x2c1402285fd08da) (w 0x774145858d03ce 0x167c15285b314a2 0x19dc11581bb01ba 0x2d6c164404595f6)) (q (w 0x439c17480991b5a 0x99413680451716 0x15f42d3404584ba 0x520c8cf530592) (w 0x3c45c80b70396 0x8c44e3818f0012 0x32c0c8859f0b66 0x9ac0a08bbf027e)))))))) (q (q (q (q (q (q (w 0x1db4354867704e2 0x8ac06e8afb22a2 0x1141ca81bb0452 0x3d4c12081568013) (w 0x11400485410376 0x22e40f187a8801f 0x6dc5aa401591ba 0x2de7a981bb0afa)) (q (w 0x44e464d82871435 0xb2455a8ee3047a 0x32e114822b01ba 0xfdc0b984990325) (w 0x20f403d82290456 0x2dc072842f04c6 0x32c2be809d036a 0x75c00a80f31cf2))) (q (q (w 0x55c2a18395001e 0x15040dd8f5322ae 0x3e02280090a76 0x88a03dc10f0e71) (w 0x22ac38f8453006e 0x2dc771807b1ea2 0xba413481d7002a 0x455c0ab800f04be)) (q (w 0x242a185411ea6 0x3740dd8045072a 0x3e0da841c8013 0x567a982e91a7d) (w 0x10404c81eb0169 0x55c7a980151a7e 0x7dc4f78230802b 0x54c1358e53054a)))) (q (q (q (w 0x542cf85410d52 0x21442f54015872a 0xde2fc83850486 0x1167a880352149) (w 0x18c44c683171eb5 0x540228dc10452 0x30ac7ad407b81ba 0x22cc47f407b80f6)) (q (w 0x1141c882b300f6 0xb1203dc0dd002a 0x3d845b786bf0c1a 0x23fc44b89090bae) (w 0x3741c880c10cea 0xfe40f48156816b 0x386c8ab82290456 0x5402280b516de))) (q (q (w 0x6c40ab40b580f6 0x2dbc8ab80b51e2a 0x1ee7a8804500f6 0x2d647f89611079) (w 0x12242a384ed0245 0x19d429982751b82 0x5402280b504c2 0x1edc4a940b581ba)) (q (w 0x2d42de40b781ba 0x429205ac275016e 0x14cc05a80b7862e 0x37413a86751b82) (w 0x2da05ac045002a 0x1146e0869f0a66 0x32e7a880dd002a 0x48e4cf8f5f14c9))))) (q (q (q (q (w 0x151c2168461016e 0x2de06e8dc10cee 0x32c05b822d0d49 0x16f205bc015008a) (w 0x36c18688ad0e6e 0x3d8a065c79b01ba 0x1aa41358a431cf2 0x50605b838517ce)) (q (w 0x18cc4a788ab12ad 0x257431c8b6f0c6a 0x101454887ca831f 0x42cc3b2873317d6) (w 0x231445588c68323 0x2dbc35786490322 0x1d7431a8639141a 0x6462b790b30c66))) (q (q (w 0x18d449788ab1259 0x64e7548b6f0c66 0x27320c8c18f0322 0x147c3e683cb0c9a) (w 0x6440c98ed920f6 0x22c20c8c0dd031e 0x303449888c906e6 0x63e06e818f0322)) (q (w 0x63a0c8c56f14a5 0x255a0c7cafb0cd2 0x18d4319894f111e 0x64e4ae863916de) (w 0x63a0d8c5bb16b9 0x2d405b81410326 0x2400a804500f6 0x84c17e4193841e)))) (q (q (q (w 0xd9438683450986 0x43a20dbc3cf01f6 0x110409181b70362 0x1c743a2886107a6) (w 0x171c14d87650eb6 0x147c0c890b3174e 0x3b6457d866904aa 0x2dba091c3a301ba)) (q (w 0x18d431c87db111e 0x1f7c31987dd0fbe 0x2dc0a0818f0246 0x54022807b016a) (w 0x48e10781930012 0xa143b6913d0d51 0x2dbc75382291576 0x63c09189310c72))) (q (q (w 0x1ec05a80b70282 0x83c0048015008a 0x15b42b586708013 0x2740074015880e) (w 0x187c2068234801f 0x287a03dc0dd12be 0x3f3204ec8fd00ba 0x36c3c8815b0b76)) (q (w 0x2d608883bf1322 0x2de1a8867d11c5 0x16ec0c58711035d 0x48e2d18009112e) (w 0x33c30a8ad900b1 0x89413d840906ba 0x1b240ec86a90ebe 0x19dc07981f10bee)))))) (q (q (q (q (w 0x11e42ab85610aca 0x26b40148b990846 0xa606e88970b76 0x24841ee83e10469) (w 0x564235405981ba 0x225430283d11002 0x15bc06e81431652 0x273c3b286f70eba)) (q (w 0x2d0c41c41418eb6 0xf2c33491231322 0x273c35a86af0786 0x63e3ae8a0d0eb6) (w 0x10041ae8e4714c9 0xc340a089910786 0x28740c787650e66 0x2dba0a0c56f0bca))) (q (q (w 0xa64856831f056a 0x2f541ae82cd04b2 0x50489183cb17a6 0x15bc1a0818f0b8e) (w 0x1b6439985e5143a 0x1ac6cc41418eca 0x179450e81410b56 0x1ae2b785a901ba)) (q (w 0x1684485894501bd 0x34fa06fc22b1ea6 0x12841e941418b36 0x16420c7c6f313e2) (w 0x2a643e4419183fe 0x6be5b781939a6e 0x6de2df8645133e 0x2d1403e81430305)))) (q (q (q (w 0xf846e941cb85ba 0x25d41de87c918aa 0xa142ee85a11aea 0xa243ac41d78236) (w 0x9fc45a41dd934a 0x177c35241e387c2 0x3c544c98e5d17f6 0x19142df874316de)) (q (w 0x1d6454c806d00ca 0xbac46441dd83ba 0x1e47c68af683d3 0x8820f5c95d104a) (w 0x604192820f891e 0x3e3442981eb0427 0x9643788a0d0dd2 0xecc401895d1626))) (q (q (w 0x20940d2896b0e56 0xecc0f5829907fa 0xff40d2896b0e56 0x1b3c31241eb904a) (w 0x742438057053a 0x15440c086b5018a 0x1ba450681a311d2 0x1cac396896b139e)) (w 0x2e22110c4070aee 0x15dc4748551018a 0x18b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,98967590600839),(4,136903828775026),(6,98967590600843),(7,581890458266250539640495882354),(8,98967590600851),(10,2515308503280075556285756197109812),(17,1040431581226066035),(18,127005808124019),(20,1526541427682356827714424691059927348869220374779760885850),(23,1008923974476439630),(26,1058472921126355058),(27,1121523315171057833),(29,9187518997881440100524),(30,571992982433514145343633424499),(31,2072801),(33,1040427732599824519),(34,15101280370),(35,864778000074915873),(36,69823362131478281614311539),(37,1121523313090437255),(39,2535548817783202240660741470543901),(40,8523238036900702134387),(44,539800496930583644039686439026),(45,19109802617489906538005272892369387551),(46,15503450227),(47,4462669911486872350414054800654482),(48,581901641973834159522176966794),(51,139102986379445),(52,864793393506418749),(53,579425760603833660335813566555),(55,1581110),(56,61057211016662830317445259),(57,4464508425490236112928),(58,557131657406760469144823603345),(60,711654510548230177),(61,8670987648018593210482),(65,6899906535768206827634),(67,1058449279075877039),(69,10551947481160811274251),(73,1582191371073917348503010435743750),(74,1062978720179241074),(77,8523192995405796360335),(78,10671251568),(80,9298280536464919437427),(81,74962071772216086003818610),(82,1135012671697158205),(85,65288783350142316842197135),(86,104576695600647841765367834),(87,100617058910266),(88,119858848432296),(89,36574175444400187866800160),(90,38385880473478205121821023215524307058),(91,9150643533480057020530),(94,708186330525489717430808944659),(95,1008905832937685025),(96,1581239),(97,554663031141406837847166861343),(98,31606366852236409864466753550672788484139815878662),(99,463042471469926981962423328783),(100,1523770),(101,69521278250531612580372594),(102,869297544232173725),(104,76171514154702476680700019),(109,8338910223695779127410),(110,1761394),(111,69823546594419266970394739),(112,67705675727151245697269793),(113,710635617851608818881090895904),(118,542279700448223087761007190156),(119,1103506163989913714),(121,116561924391106),(124,27808651527870649867649046),(131,6457076582811759198353),(134,977399330331181209),(138,1013429226861772953),(139,581901640830118012546023940122),(140,532372856547274895651708911754),(141,102816619552880),(142,1245208),(143,1135043453391888462),(145,75264303281156890840785010),(152,6899902034917492613235),(153,1040454670970331295),(154,1013416031379857553),(155,995415927595483293),(160,1794192),(162,37781108803954885181751310),(164,1121515617918664857),(169,1843278),(171,123159933337714),(181,98968060395688),(184,810744701695393960),(185,5111711971772808855189187672096916),(186,3383607),(187,869293696008708238),(188,9187582042779671871669),(193,1058448728514576526),(194,139102583791803),(195,842273747646120104),(196,338960288069368540785619125155393119182870),(197,1121525515335147634),(198,37783396492986988307603485),(199,10588867995307195424793),(200,1121502421832638609),(201,71032730812568316050530419),(202,7121294495597609738408),(204,2576043721251092130289403407570311899773141023),(208,98967590625448),(213,828762948831117480),(215,71032730812568316050038830),(216,9187537021627878678642),(219,8486484161441712463951),(224,105563720744993),(229,708172733763010338040922243103),(232,21468381325679019548170103882295806334637957177366),(233,6936818041063652671602),(235,4766938250142955070100749144711280),(236,134702188298408),(238,41376988198106951776755895076840669263),(241,71031291804397131225342067),(243,1013431425616593053),(244,797233351043711040),(245,41873886874213373051508871978371203086),(247,75264155689190452209442930),(248,124258908258418),(252,4421956529798799172582221770121238),(256,3914940843157395123115444261830678),(258,18136064199188913963876374),(259,1540279456911450134),(260,5050891975526987234980849873772622),(261,1135043461982658740),(262,9335151500016058122428),(263,277331515939453635221403222029),(264,262473513392659557448776220682),(265,19084351082393267171343189583785440624153211959359492107509786),(266,69823804974938738677637293),(267,873790146729820294),(268,873792345753075846),(269,6899906538517992652950),(270,124804368777350),(272,3579439764158967585178246059538173872339894287),(274,873793445264703622),(275,981890282084319265),(281,810744151738220686),(282,8043744285425212391538),(284,10847144907794660253702),(285,9187347845152077373612),(290,1044962121572753543),(295,1302624),(296,569508639911113083534869594227),(297,1035927981128999046),(301,239478555724302879372056982676053456799775627191435274),(316,842272098110136459),(318,710612342524821478048868286486),(326,1843247),(327,6973711529761297465501),(330,708167596012793995239099334743),(337,792726998207422479),(338,1013415479879106674),(342,1843374),(348,37782289463144991374442527),(350,8523238035800989048979),(351,4564081961016324924588918098329753),(352,98967926169768),(353,3394610780561505247258),(360,4685796232024100369847218736463903),(362,136345952133207),(363,1292581477406072854),(364,123616834470152191827386402),(365,75262753556493017099337870),(366,10551929453568162258958),(367,98967590600871),(374,9187518983037966016681),(377,11437526309087280939033),(385,100617462112370),(387,102816485367922),(388,99517816004722),(390,102816619585650),(391,100617327632498),(392,102816350888050),(394,837769598330101875),(395,8671010165468115255410),(396,837768498751094899),(397,7121285482350973812889),(400,710652844971044110869247524896),(401,7121231429258632699934),(402,114859759342597481028821024),(406,851282596369686643),(410,869298643206906003),(411,1040455221061714088),(414,9187347842402962702496),(415,810745251450986638),(422,129205704024239),(423,96722736381154319414001696),(425,828762947891413043),(432,123617129618052973334986786),(438,9187518983037966016687),(439,1058472916428152946),(440,1035927981665894568),(443,12081004712),(446,1013416031379906705),(447,12618117929805699014681),(448,3394610780561505247261),(461,76473745537560085748187317),(464,4685689757393953241241532473016346),(466,115461405974642),(467,810745251450986635),(470,557138609062179067750801113233),(473,96723363592960381469196320),(474,66195846811884692344004763),(475,557131656484337686070504300681),(480,4564022529919694324292320278716552),(484,11584848044704326213661),(486,1049437680969285774),(489,12618009843414642122777),(493,25577393817150390941041997243886271631642970898438),(495,8670811984542576214173),(497,542278190656160757165270925459),(500,58337164838544307507142809),(502,136352529449062),(505,8670839012187721556136),(506,8671010148973964288114),(509,76169411027718040785748122),(515,67),(516,1058470169931014317),(517,544751652661596248284513599521),(518,8670987648018593210537),(523,5111781294903814681997194361651314),(524,2271877479334687806636249575604240),(525,1072108970650359255324858507286),(527,117651435413527),(530,1121523315372531878),(532,53500243579517186164908054),(533,10884029409635961733186),(535,128102769434758),(536,8265105218154795892800),(541,864777999538323489),(549,194620672491619),(551,57124143269711187126960142),(554,117661167575174),(556,299616249518986732075724759071),(557,1121499123901980838),(564,65288156192370657376477319),(568,6863013050369096867955),(569,5801393134317497642352485331558432),(578,1117019716348928135),(582,262466865149147846887761592326),(584,1117019716349010086),(587,6863013050369298194547),(601,86441553675610017862246425),(613,10603995166),(617,120410684416114),(620,963886882650996851),(623,1859698),(624,579424551788798115483334361226),(625,869298093920854161),(631,106114483200033),(632,455616342022563348727372857480),(633,824254950485975175),(634,309521584070549423609721593878),(636,75263749811297729922900116),(638,2398324453952106733582),(646,14564253847),(648,71032915280008501645238386),(649,4381495708741934918596408827347078),(659,2535585955985303143781221217329166),(664,869290946961055897),(667,1135036313881764015),(668,626472923775778651222440321176),(671,626472924181688086187300266137),(676,963870386419859479),(681,9187537022175688433839),(682,134155587002482),(686,1121496924475826326),(705,1135036313882042570),(707,1288072926284996630),(709,3247018813573319352342),(714,8523229028602338467990),(715,26297162157928485549760526),(716,8523224525002308313241),(727,76473228934141082649092253),(728,606662256222175263997708968090),(731,9298217483321491423404),(732,1058442130840871051),(733,129208120270962),(734,15705358563),(735,15436898419),(736,15705333875),(738,206716307021912),(740,15571148995),(742,37783396492984790827851801),(743,76473745609625927599800501),(753,529893348768457662137108791310),(754,1499200),(760,76471716269595242729095282),(762,13282160193960348811304),(765,5111781285532056648456095901614112),(767,71031476267331519578947723),(773,10551893411576533925905),(780,26125345419253054536899987026500122338348176130054),(784,2535581007851665260734022372622370),(785,1425487),(789,15033679902),(792,138554371571884),(799,138554169999484),(805,4464621020978478514208),(808,842273745968218226),(809,2810190653143896133157276239311239086921170958),(811,7158106903557298151558),(813,134705409581170),(814,8486322025807343861928),(816,134155586912370),(817,134155586650226),(818,134154512908402),(819,1013393482733314071),(823,309514329630111447007919161370),(826,139104933027954),(828,136905640812658),(829,117269494288334069109948482),(830,139104664068210),(835,56524034345510701504708722),(836,1117027411990839411),(837,1135041810500321395),(838,1135043461982617780),(843,195611150781955346336275677201),(848,26296202859679909463449614),(849,2031736),(853,6936818045460558168178),(856,842266599142613106),(857,819734300642762767),(860,1116971880478400527),(861,76170370253843043344187423),(862,9334894774494520754291),(867,14351864145614343323654),(869,14315123789751604543522),(872,15089733908562725388294),(873,1044962122311319752),(874,3449143),(875,3514655),(878,9298167906338033598497),(881,3514649),(882,3547417),(883,86447493819931330070437914),(884,3416349),(886,3547421),(887,3793263719720637203357147699863577),(890,1121530462063755417),(891,3547423),(892,623978001565770236149292228686),(893,3187043),(894,1121515067961319577),(895,14315123807345938333762),(896,33853022344527157685223464),(898,127005942538418),(899,19647221500728248306376718),(900,581901641973829659772786368626),(906,309521584070549424160954171448),(908,16926990841650492131688462),(910,3547447),(912,10551893412126692425745),(915,14020088512500852293692),(916,623987672972327153182689853522),(921,3547457),(923,1058448728715944075),(925,15052993570294320398402),(926,623996741871657931575458627698),(928,1008911880251637793),(930,3383639),(932,3579060206900091281433),(933,3514711),(935,134702456807590),(936,1400651923061030938),(938,3514715),(940,80273610948720),(943,7158178972145177116786),(944,3514721),(948,8276139231400080858977336694308914),(951,10551947467966604615705),(953,3416435),(954,3449203),(958,1121530462734844065),(959,1103499570611110003),(962,287236849089221411937397956634),(963,309521584070535900715876286496),(965,1017928977057505394),(968,842273746773524594),(976,16644833400),(982,869290946961080462),(983,69520134538887693346340978),(985,842260551895662620),(989,623997043586536433429639331955),(990,6863013045421294633075),(995,1121520564580032626),(1001,76171477238698530483658866),(1004,1008909131472306209),(1008,9298276030114096889970),(1013,126455515504777),(1017,1134973634403524720),(1020,842274297670066290),(1036,842274297670320242),(1039,810742502202261534),(1041,138555109695602),(1046,101167352135815),(1048,9298280536463375671411),(1051,864771402066083904),(1056,80273610948686),(1057,100617461899411),(1063,96768768565387),(1066,1121511768487010418),(1070,8670816494190054449266),(1071,1135006073687965820),(1075,35063091916325800731099158),(1076,8597223194668955984042),(1078,1135041810835865715),(1080,106114751783009),(1081,9335110974215340597362),(1082,106115020071065),(1085,1121520564311597170),(1090,10551893412126692392977),(1109,9187537021625127215218),(1114,6936818044912748806259),(1121,9003029023752843591794),(1125,124257498996850),(1130,71032915261992454740557938),(1131,1044962122311344342),(1132,1058472919582482546),(1136,623997043918442713819720876147),(1157,6863017558368448749683),(1159,8523364138790316728434),(1168,58639839069354975934070898),(1171,851280397144834163),(1179,788225053284245646),(1180,107214867447922),(1183,842273747041992818),(1184,1062978719373934731),(1186,6863013051470286495859),(1187,124806650757288),(1190,16644882552),(1196,69823362077433436214272115),(1199,1017931176080744562),(1203,1884334),(1204,1425511),(1205,3383583),(1206,2629919),(1207,19647258430245742634549270),(1208,11437373169657520209951),(1209,1139535512979595432),(1211,10551947470165694996502),(1212,986391134678147211),(1213,56524071293057989585592434),(1214,3449209),(1215,76472675504797274000932979),(1216,1058473471284396146),(1217,1040432131049119914),(1218,26599578134303431016497166),(1220,4464580488031405129753),(1221,3383611),(1223,1059731987518848873676346228762),(1224,846779546565034098),(1225,1058448728514674830),(1226,828762948495417479),(1227,981870488190722141),(1228,309521584070553915114050027549),(1230,828762947153240211),(1231,1917158),(1232,10551947470165694996494),(1233,1103511113872875695),(1234,6899902032168378056819),(1235,11437526296992653131814),(1237,1121520566325100658),(1239,1062978716488294539),(1240,10551974489564368805902),(1243,614089292400828621554351145074),(1244,309514328670813196232205615135),(1245,9187537018878160076914),(1246,1103484175300837491),(1247,824250001945419890),(1248,1121523864993988761),(1249,8671010163816297185394),(1250,19647258394216945615552526),(1251,1294366),(1255,3383643),(1258,3416379),(1259,2580767),(1260,37783211917454912755327005),(1261,1134987379708313724),(1262,1121515066619011186),(1263,4612122915974116999197),(1264,1843313),(1265,1139531664957218976),(1267,2629943),(1268,2398324453952576544793),(1269,284752808613717738307371589654),(1272,3449175),(1273,19647110820264355939172366),(1274,1058465771280498856),(1275,309521584070549423609117614102),(1276,2547999),(1277,195),(1282,1040432131183337622),(1286,3416445),(1290,9298217483321491185834),(1291,12885827648),(1297,299616249482075199291347124249),(1299,29319845722916825407553568),(1301,1058448728581857446),(1302,1062978718233223343),(1305,873804443132747949),(1306,1040427732532715665),(1307,3416411),(1309,12765664863547799822362),(1311,1040432130981970062),(1312,26599578080260235488075790),(1314,15436333086),(1317,12886327360),(1318,15503745190),(1319,19647110820264355939139598),(1322,1022417731398590602),(1326,11806461178467179749408),(1328,9664323600),(1331,1135030266030686301),(1332,129206173802669),(1333,3383667),(1335,1116998273120780461),(1338,2332704912893443004169322554933270),(1341,86871284777103),(1342,102816753819802),(1344,1121515066753458342),(1345,262466865186225991416331452422),(1348,57128423450335020332531856),(1349,8633913992245169733770),(1355,67706118485021866007650355),(1356,129207784136843),(1357,9298212975317508284491),(1359,794641),(1360,96216797241383),(1361,1058448728581857422),(1363,34758831188952601950732314),(1365,118209782292633),(1367,309519768837001462063827255318),(1368,139104060407989),(1369,103915594293390),(1371,11585073225236054728730),(1373,1058448729185837225),(1374,1116998272918880313),(1382,105565264421008),(1384,1116998273120706712),(1386,13872496542762007986201),(1387,113643639274792352479641625),(1390,106114483200145),(1393,106115020226720),(1396,1843230),(1398,869297544769151130),(1399,1058442131310518411),(1406,1400655221998616608),(1408,10551929440923711389721),(1410,96218610016391),(1414,1761310),(1417,11806479192865420607517),(1418,75264192600710591129444521),(1420,869298094524833945),(1433,26296202859679909463449626),(1434,16926990841650492131721238),(1435,37782916774043986778521632),(1436,26599578080272879938953242),(1442,10551929453568162258970),(1444,1589788262728417302),(1445,9335110967619747274927),(1446,75264635322574957228515506),(1448,1013416031648391321),(1458,12765561280205473407007),(1459,1135026959375114318),(1460,37783212025546253091168285),(1461,986394433817034909),(1463,1425454),(1465,1058470170803470504),(1466,284744042757759830836367278102),(1470,7158129430352400441490),(1471,111834013960417611940257874),(1474,7626953570371634206016490371997718),(1477,1008911880251703329),(1479,1040428282691068039),(1480,9150625516333036855462),(1484,1058470171944280203),(1485,7158160958848662446218),(1491,37783211944481459865616416),(1493,4464548965583463874585),(1495,1139539913039290541),(1500,1855518784363036704),(1501,8117553796212875288733),(1514,11806479192865622065184),(1521,1139539913106366621),(1524,8486524694388450672815),(1532,842273747041968275),(1536,71031476240308272547283083),(1542,1008923974476628057),(1543,9150296712868308394014),(1544,1121523315305160857),(1546,12618090910408166268950),(1547,12618090910408166268998),(1549,284753715345052483775252078606),(1551,1139547609419415733),(1552,1139547609687883957),(1556,2332704912893443004169322554933273),(1567,1040455772025577647),(1570,15033876534),(1571,1116998272919207993),(1572,1058448728716075162),(1575,36574286205931623916429337),(1576,123615100291544634567647238),(1577,1116998272918601785),(1578,102816485294234),(1580,1490998),(1585,1058449279075868826),(1587,981904030141407378),(1588,8486322025257252274310),(1590,8633913992795529773222),(1591,1121530462734835865),(1593,1058470171877130378),(1594,106114214731921),(1598,8117414157133615882380),(1599,139102986313901),(1603,1040428282691272873),(1604,103366643761299),(1606,711654512695975969),(1607,571996609764109550677930729494),(1608,873796744135131270),(1612,1040432681274695830),(1617,6272586602631016144947),(1619,1008923976825790611),(1620,111829918476942290041921591),(1622,11437499272096421175334),(1628,70125962426643834552836167),(1631,981886980864598043),(1632,284752505349182113926925770781),(1633,79172354187343),(1635,864777996383936545),(1636,12617969311018801094687),(1637,968374537145409671),(1638,128658297274458),(1639,837756402579406875),(1641,1835104),(1642,12987070831177165439005),(1647,7158183480145401471146),(1648,7158183480145401471149),(1652,824256600088977543),(1655,102816283992218),(1657,1040455773099180166),(1660,102816753819818),(1662,12765664862997775466522),(1666,6862977020473640075402),(1668,1139539913509036205),(1677,1179745),(1691,8670987648018593210506),(1695,1835152),(1702,96768768532615),(1710,65289410557456870878118033),(1718,1058442131310518414),(1722,842259452384034928),(1723,75264155684704996470218931),(1730,8671010152272834715817),(1739,37783212025555599678210098),(1743,96768768655499),(1749,34760233285634986286137366),(1750,128104850071694),(1760,1008925627905581208),(1775,1117019716348870822),(1784,12550791339),(1798,9150625516330956480680),(1802,869297544769167533),(1806,837732760126152755),(1810,8670811983992216232071),(1821,86446239720617418101612566),(1822,9187577545776241746090),(1827,1040432681274720431),(1830,66195846802871445708161179),(1835,15033909306),(1836,8523413693229625106566),(1837,11437499272096421175318),(1839,1121521114201645228),(1841,2398346975798534291481),(1843,824254950418882710),(1847,98967590600782),(1850,128658297012282),(1852,9187352347652193116329),(1853,792352656692724705340707766304),(1854,1058448728715903022),(1855,96768767647783),(1856,1008905284121591904),(1862,477896845173195353846318374943),(1865,1916975),(1867,11437373169657520111647),(1875,15705309280),(1876,15033172015),(1877,15033811040),(1881,2398328957001978265617),(1882,15436873824),(1884,869298093920878737),(1885,284752808613717738307371589657),(1889,1139516820207960209),(1890,1067480117562171565),(1892,6457081089160232771719),(1894,6863017558368784269427),(1896,1121530462734917785),(1898,1058470169058599051),(1900,1753174),(1901,1121530462734844057),(1904,990912328639266843),(1907,15705260122),(1909,1558361475654434842),(1912,117570471175457090184601610),(1913,12765583798204147130397),(1917,11843327642267988451354),(1920,4125806661722910743014263376384913609589063714),(1924,129206173704365),(1930,1058448728514699406),(1931,103916131229862),(1933,1058443230822129803),(1935,15705047104),(1941,10588822942266880737311),(1943,10469859356),(1947,11806208971389213605905),(1948,138553901154351),(1951,15704342625),(1953,1277980),(1954,981904030141407387),(1956,16912449615),(1957,2064508),(1958,47),(1959,107),(1960,234),(1961,174),(1965,1884207),(1968,75264635291046463315312792),(1970,2398324455051618361358),(1971,842269349196734606),(1973,10551893420373096783894),(1976,824254950418858126),(1977,1139547609419391129),(1983,12654858277971051143182),(1990,1134992875521056829),(1992,981870488190181403),(2004,981886983952621703),(2017,127008761127081),(2022,8634098644228005576842),(2027,6973711527561803710492),(2029,810742502202245148),(2030,12483043386),(2033,98967590600816),(2035,111829881506892948957519927),(2044,1008911880251097121),(2046,6862891410292029530143),(2055,869297544567718041),(2056,10551974491763392094230),(2057,869298093987963033),(2058,1008893188419747873),(2059,8670956114573656211590),(2062,626472924513693461712236642456),(2067,9335174024610325127337),(2069,1116976276981882958),(2071,1139547609419407541),(2081,6040502350),(2085,869293696008462448),(2096,284753715345052498618726211606),(2101,1022435325195247754),(2114,15436824666),(2121,8043492068451037167649),(2123,711654510547968025),(2128,7158178974346951868550),(2129,9150593984536695742522),(2130,230),(2131,123158255771823),(2132,7896012694752607789190),(2134,1040432681274704047),(2135,16913318012),(2137,12987070831177367224352),(2138,7121235940555579719792),(2139,711654513232969761),(2143,8486484127351483146333),(2144,15436562490),(2154,869298094524981393),(2156,1117015867252408409),(2158,869290946692645017),(2159,981871590654828571),(2162,1058442681200550027),(2164,15436611648),(2168,97318524526689),(2170,56825306493165181198278796),(2172,1040455773166362759),(2173,121510666264714),(2175,842259452384034894),(2185,11437814554856864014358),(2187,842260551895662704),(2193,15704997946),(2194,1917007),(2195,16913350780),(2197,27808651527885493341773846),(2198,37783396411922745173434393),(2204,7158178969948368552070),(2208,27808651491856696322809870),(2212,1785946),(2213,14630469711),(2215,792340264944765192415425789984),(2216,1121515067424448672),(2217,138553498501233),(2218,76169447853639547732762748),(2220,1022423230030520473),(2222,1761376),(2223,1058467422225785007),(2226,15704391759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082778 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273c376878f0425 0x3162bb80c50eae 0x5fc2a880bb0919 0x1e3c37689cf0302) (w 0x15dc06286b50f2a 0xc9410786b48177 0x1bc43748a0d0302 0x23404480bb0346)) (q (w 0x2a8c5b782cf0122 0x2c4c1d98259059a 0x15dc0f5807d0442 0xff4429895d1f1a) (w 0x248c40188250c06 0x2362cd89308113 0x24640188250386 0x398a05dca0516dd))) (q (q (w 0x502062c8c900d2 0x3d4062820105d6 0x3164588825212e 0x42d20bfc1910281) (w 0x7fc63a82eb13c6 0x3143ef81410ab2 0x13c04640c58286 0x24ec42980c512ba)) (q (w 0x22c417c8803104a 0x101c0b3816d02ba 0x2d142d08910811b 0x1e41e487250dae) (w 0x20940a1808d1192 0xbe40ae880302ce 0x236449816d1162 0x316852836f1ea1)))) (q (q (q (w 0x3640698a050119 0x2360628f53214a 0x1d7c062c4df03e1 0x134c0058013000a) (w 0x31626980c482bb 0x155c0cd82b10c29 0x3f8c4dd840904f6 0x3d4c89290a51156)) (q (w 0x19d44ae804f1006 0x23449d88530cb6 0x20942cd893111fa 0xbdc0ae88b10b46) (w 0x101c06280cf0612 0x59c26f866082cf 0x1dac2fa416789a6 0x1a4c1b0844306d2))) (q (q (w 0x1e0414885010d2a 0x1c6c0ba8fe30e96 0x8dc5b78349047e 0x230c67986691e9a) (w 0x4364320894b09be 0x224c082816712b6 0x31417b830f0612 0x166c49d8853000a)) (q (w 0x20942d0891111fa 0x502062c15d0b46 0x3f8a0aec32d21aa 0x5741828aed1b0a) (w 0x31404685c10b7e 0x14dc7a841679ea6 0x5747a985a1030a 0xd7455e8f5302ce))))) (q (q (q (q (w 0x81a0aec341018a 0x5744b8871b0e96 0x166c47e82f721b2 0x24442d18825020a) (w 0x128c1e9415d8b42 0x1b5c41287df1362 0x26e445841678e96 0x449431e81830ed2)) (q (w 0x95410f82530ba6 0xb24139870b05c2 0x2dbc15186c70da2 0xa5c029807d011e) (w 0x3dac4428401059a 0x73c2028b330d42 0x23442980b9000a 0x166c49888fd018a))) (q (q (w 0x1c6c36b81050682 0x5d439587170ee6 0x24442d1882512e2 0x2212047c4070b42) (w 0x3d4c0c887b9039a 0x1b5c04788c902ce 0x24c447e89710e36 0x168c41281050b36)) (q (w 0x23e34785a11222 0x36b420782db0659 0xb743dc807d05d6 0x59e0828341110a) (w 0x12f4245842b0471 0x16ac12b8449088e 0x1d6c1a485011992 0x1bcc4b586d513e2)))) (q (q (q (w 0xbdc49d84ad02ce 0x101c159835d020a 0x24419683e282cf 0x31400981bb0fb2) (w 0x5b62d1859b019e 0x59e48881670c45 0x3d9c4ac85df05a1 0x252c69f85f91fc6)) (q (w 0x3d4c48883050c82 0x23f42cd85a3104a 0xbdc0ae80c50b42 0x200c03b90f48303) (w 0x83469f895d009e 0x5240c088b1065a 0x59c46483650fbe 0x1a9428b846702da))) (q (q (w 0x574047835d0d4e 0x24ec42980130682 0x33c17b80c5011a 0x166c49885a111fa) (w 0x13e20385a3104a 0x73c48887490fbd 0x29ec68240cf9262 0x2c01e824905ca)) (q (w 0x399c7f1815da14a 0xc0446480cf1ea6 0x13c44980c12142 0x166c2d188fd104a) (w 0x4c64880c50b42 0x39f2027c0050016 0x252a0b3d1250c8a 0x16d42ec82370bd2)))))) (q (q (q (q (q (w 0x4f432c8349085e 0x110428b87730daa 0x165c4c286f10de6 0x256a0b6c10505ba) (w 0xcc418a41818fe6 0xcd20f5c0c5009e 0x81e0fa8b1921ba 0x3541aa835d12dd)) (q (w 0x3d42106c24901e2 0x83e0468f5318c6 0x84e47e808d02cd 0x87e04280c70f71) (w 0x60c32a85b505a1 0x1bc48528f510ee6 0x3d345b7821f05ba 0x1f64488882511fa))) (q (q (w 0x1684449859b0b46 0x13c85083b10cd2 0x14107821305ee 0x314046800b0026) (w 0x399c0ae81d8841f 0x23f42cd80cf1ea6 0x4c6488825018a 0x13c19880050016)) (q (w 0x7ac06088c90b42 0x3d3405d404f841e 0xedc1e040bba14a 0x63c25289b082bb) (w 0x33c46480c11126 0x244441288fd0fbe 0x2f8c7f140cf9262 0x275c1e4418f8b0a)))) (q (q (q (w 0x73c2c341d9a022 0x14020f5c10505ae 0x84e25084a51efe 0xe247f1421f820a) (w 0x42c05d4221871e 0x88410342239126 0x7ac10f88c909de 0x24c4488882511fa)) (q (w 0x16842cd80cf1ea6 0x5cc0f98cc283d7 0x159c23c80f309f2 0x166c49880a1026e) (w 0x63e2e7818e8443 0x4f409d81f3085d 0x1aa40c7822101ae 0x3044047835d040e))) (q (q (w 0x3940f5851721b2 0x23f40468013000a 0x42942cd80cf1ea6 0x83c45882f91ea2) (w 0x4362046c5a1018a 0x76410f88c902fe 0x41404688030122 0x209445888fd05f2)) (q (w 0x33c7a989311222 0x31410785a10b36 0x166c067804f0446 0x2362d1804f8b42) (w 0x23e85285111ea1 0x23c048c05d2149 0x234002911702aa 0x31612489be811f))))) (q (q (q (q (w 0x3d4c04781071a7d 0x256a047c1090b3e 0x198c38e867905e6 0x8cc1e983090e9a) (w 0x35b451a8911046e 0x128406e8cf30132 0x23f47a884df1a7e 0x224c04787df000a)) (q (w 0x3d42047c5a9018a 0x2340478931006a 0x274047cf53214a 0x41e0468044813b) (w 0x11144ad8521182d 0x1b1c06c86ff0aba 0x15cc2ba805702e6 0x3940fb88430ad2))) (q (q (w 0x268451d8cfd0206 0x1d2c3aa8977052a 0x214c05c898f0dae 0xe844a586ad1276) (w 0x209465f82b916de 0x2340838923013a 0x30446488b10796 0x2444852820d080e)) (q (w 0xf2c15c8b6f0b3a 0x209449188b1197e 0x304464808d013a 0xc2c0b3815281b3) (w 0x257206cc0d902b6 0x36606c8103807e 0x4262d98d5d03cd 0x26741fb82a700e9)))) (q (q (q (w 0x16b41d68c7d1aea 0xfc0ae88430212 0x71c3ef80e50216 0x232406c81bb0876) (w 0x209400980050182 0x1dcc6544075813a 0x35d43a387f31162 0x15041d68cc912b6)) (q (w 0x27441280050a2e 0xfc07280751126 0x248c08384c10026 0x59c45840d9811a) (w 0x16fc050895b08b2 0x43ec2c180d501a6 0x16cc084856903ce 0x54c488916501b2))) (q (q (w 0x2094491800b0b3a 0x1d4449808d013a 0xfc0fb80e5020e 0x181c54140d38026) (w 0x33f4040808500fe 0x22c465f8fe70352 0x206082892310a6 0x1fcc1ec8abd0d29)) (q (w 0x2040ad803f032e 0x1bdc51b87730f02 0x33243a687470e8a 0x256c240858d0982) (w 0x14bc2a081151222 0x248c05c80130a2e 0x224c04e8825011a 0x7dc072810700ea))))))) (q (q (q (q (q (q (w 0x2dba040c0d30f72 0x45943228a7b0306 0x56c0a980b9813a 0x81c7a940d981a6) (w 0x44ac53a843b06ba 0x41c26080d30ad2 0x1d444981051246 0x209406c8cbf1162)) (q (w 0x7dc2d9808d013a 0x167448840818102 0x23f2040c08101a7 0x3e445881430172) (w 0x224c33385692256 0x1f7c3dc81c500ea 0x130404e88250102 0x248c083859d1222))) (q (q (w 0x2140a940b9811a 0x2e42d985171836 0x1ee40e2859d1222 0x1f7c083808d1246) (w 0x2e604e88250102 0x3d347a881cb16dd 0x2c0465f80d9904a 0x29f48254109904a)) (q (w 0x32fc1ec80cd0822 0x274412808d0286 0x33f425488fc819b 0x71c46480cd0352) (w 0x1d1c37b8a370212 0x199c28b8c150e9a 0x224c05c809d104a 0x41c04087df00ea)))) (q (q (q (w 0x16fa05cc08d1246 0x17342c1895b0142 0x16cc4ae81e721f6 0x2e447e803f22ca) (w 0x248c00580130982 0x1d44498107011a 0x2e606980810fbe 0x3364588cbf16e9)) (q (w 0x274412860b11f9 0x11042e085ec8213 0x140c73d899f046e 0x1b544f8872b1d2e) (w 0x4c08486f312d6 0x13040668eb316de 0x23240fd87b906ca 0x199c05c81bb03fa))) (q (q (w 0x209408380751126 0x1f7c0468923013a 0x1d62ce89110102 0x200c49180ad0205) (w 0x3e440d186f1146e 0x274412808d00ea 0x634458408181a6 0xbac0c8831b12b6)) (q (w 0xfc4ae8f4d16de 0x42dc0df88c90f72 0x248c04081bb00f2 0x27441280751006) (w 0x4140694081811a 0x20604e88250102 0x1fcc3ef8c6f12b5 0x3e44ec80f70cd2))))) (q (q (q (q (w 0x15dc2ce89110982 0x3e44401892312ba 0x232403c808d104a 0x1d404088930182) (w 0x1d6083803f013a 0x1bfa046c4070da1 0x101c39d409d880e 0x2e620386c6815b)) (q (w 0x3142069c4070c41 0x101c77840f9880e 0x62038000820f 0x24a084c40704b5) (w 0x101c30c4093880e 0x4f6203867a822b 0x3d420aac40707b5 0x24fa0add0a507ea))) (q (q (w 0x3e4404440838106 0x3744af4089904a 0x5ce2cf82a482bb 0x1d220bfc1c30701) (w 0x174091418d8392 0x65e11781e28247 0x1ef20d4c0dd11a9 0x1c1c3dc41bf849a)) (q (w 0x78e46488b11006 0x7ae4ae859b22a5 0x1f9446784ef22a9 0x7240e786dd0f7e) (w 0x73649a882b039a 0x2720fdc36b02a9 0x79c2d942078172 0x8361c2885e83cf)))) (q (q (q (w 0xc341ab897b1ea5 0x243c05a420f8106 0x16f44c8892102c6 0x1f8442f827f0542) (w 0x83c1c383790706 0x71c0e087e50106 0x233c186819f11da 0xa144b440b58182)) (q (w 0x1f4c2dd894f19f2 0x2a8c7a94163916e 0x1cac4b581a500fa 0x21741e182a70802) (w 0x304467816310be 0x50c3c8826106ba 0x25a20b1c8b70ca2 0x1cdc0b289db048e))) (q (q (w 0x16ec4a781631056 0x19443c887d3061a 0x16ec79c4163916e 0x70645b91270fa6) (w 0x50c559807d0ca5 0x105c1e182a7076a 0xa141dc8c490106 0x23b40cf81c116de)) (q (w 0xd7445b830d0182 0x29540b14083a24e 0x449c041882b0e6e 0x20e45b830d0fa6) (w 0x21741578095215d 0x25ac373416384fe 0x1ebc1ae84010e56 0x7065b780c1119e)))))) (q (q (q (q (q (w 0x50c0e080950c7d 0xf8415082af07f6 0x304186822f0452 0x5cc0ab41c18786) (w 0x90c42f83dd03d6 0x832107c0c11032 0x3ce2106c0830666 0x67c0e0820d041e)) (q (w 0xd5a0e0c3a316de 0x83618687f90d56 0xe1442f885d0c7d 0x704106808306f6) (w 0x3bac0f841c18746 0xb3455185bd1536 0x24a451b872b0806 0x25e403286f112d6))) (q (q (w 0x2fe40a189db0346 0x3c44bd83c3127e 0x1fe41ab820d1c8e 0x70406088cf061a) (w 0x3dc06e8916841f 0x24fc1e1814312de 0x217c3f282770772 0x20c1bd8387070a)) (q (w 0xc341d1820f06ba 0x240c0e080c1119e 0x7bc5d589628383 0x16467787e514ce) (w 0x90c0d9810f0786 0x1fe41ab820d0196 0x233c18688ed1032 0x7ac06e80db0182)))) (q (q (q (w 0x1e4202cc59f126a 0x5a40b281b31f9a 0x20c72f8cef02c6 0x3740f580db00b2) (w 0x704415830d0746 0x167c0f0893480b3 0x233c328810f0fca 0x16405a882b0182)) (q (w 0x76c2cf89348107 0x20ac04181591012 0x3044678059016a 0x20e1b38b8480b3) (w 0xe3435380a102f1 0x166c02240b58292 0xac01687bd0197 0x13d43ef402b800a))) (q (q (w 0x256c0df849701e2 0x18dc0228b6f12ba 0x166c01f80051e9a 0x42940a9859d1db2) (w 0x54c2cd914b0bca 0x5cc0fb813e821f 0xd644ca89bd0fd6 0x31bc0888541105a)) (q (w 0x1406083870096 0xc0c1194111821e 0x34147b8847106b6 0x3a4a0b1c003048e) (w 0x2dbc4b381bf006a 0xac2cd800502c6 0x206c05281f882c7 0x36ac02f840b114a))))) (q (q (q (q (w 0x145c2d682f7065e 0x1d3c540882d0efa 0x9cc01a8e5f1e2e 0xb2c5458d05079a) (w 0x17b42f585b5055a 0xfc00280030182 0x3b642cf859b1f52 0x444087802b0b3a)) (q (w 0x58c018803301e2 0x38c71d8a448067 0xcbc02f840b014a 0x1df441685ad05ee) (w 0x3c5c3a7837b1502 0x3ea401f80050182 0x444087859f0b36 0x1c4a28044800b))) (q (q (w 0x353413982cd000a 0x166c00182cb1a0a 0x259c01880f10056 0x2ba002c1630066) (w 0xa345b781530c6e 0x16002802b8746 0x23c43e886ef1201 0x292c7b5890311de)) (q (w 0xd4a018c2b30182 0x1cac20083ab06ba 0x694378896b13aa 0x3fc2d28ed88067) (w 0x1b2c08380b9104a 0x214c49d88b1078a 0x3f8c37e80f2806b 0x2964738f730d02)))) (q (q (q (w 0x4fc07280390eb1 0x37201cc1f30276 0x10409c80eb0d12 0x7cc01c80670732) (w 0x1b2c12a8fe28083 0x13402f810701d2 0x24ec0f980410016 0x1b0c05280f110a6)) (q (w 0x41476c80f50fbe 0x842020c8251126 0x2adc1d783c5078e 0xbe40d286f113aa) (w 0x8fc14382c480bf 0x27142d0841e814b 0x2e6449895d0796 0x12e426c80eb02d9))) (q (q (w 0x16842b38ed9024a 0x5843ef80b90b0a 0x23f404281e309fa 0x23240058003202e) (w 0xbe421d87b9104a 0xb2a05cc8b11126 0x2e465f805f00fa 0x22c418c8e471126)) (q (w 0x13400586031276 0x8ac46482870566 0x99c166882504aa 0x26042dc82e90876) (w 0x17e11f80a504d6 0x264c08d80651349 0x294135898100be 0x17e143800b047e)))))))) (q (q (q (q (q (q (q (w 0x256c55e8afd134d 0x27a417b87df0a7e 0x251c11b85df0772 0x264c1668f0912e6) (w 0x2a6441280790112 0x5bc0368065109e 0xfd44d2813102be 0x2c473811b1126)) (q (w 0x2e02f88c9050e 0x1e4032cefb0805 0x22c44648069199e 0x29603882f480db) (w 0x32fc108847d0522 0x2adc1d4836306be 0x24ec0ba898b195a 0xa1c159804d0c06))) (q (q (w 0x2e645882f91192 0x24c423d803f0169 0x73c55e83a700e2 0x1cac20183ff0876) (w 0x17c14388e70172 0x232441289e90fbe 0x224c166802500da 0x3a487a40258016)) (q (w 0x40401a4071874e 0x1ee421d86971e6e 0x13403188fd00e2 0xf1c1e1806d05f2) (w 0x20944f487df1162 0x29201ac2cd1192 0x1c82052c2871e12 0x1cac3dc843b12d6)))) (q (q (q (w 0xd465f807111fa 0x1f7c052847d00c6 0x232401289e90786 0xb34036882500be) (w 0x332012c00b1126 0x457201ac36501ea 0x12a404687690cde 0x7417c86410116)) (q (w 0x23f40d180fd034a 0x1dd449188530526 0x2d1476c8a5d0e46 0x262c395840106be) (w 0x19455b87250dae 0x41a031ccbf1162 0x18c365841900fe 0x100415b836306be))) (q (q (w 0x1b5c39581a50346 0x2adc03287251316 0x32fc45888531276 0x1fc01c87b880c7) (w 0x3c40838535009a 0x6945a281a31db2 0x174c852403990a6 0xe437887731e02)) (q (w 0xd8c55e83670d96 0xd04429893b06ba 0xd43ef8cbf05f2 0xff403483c7078a) (w 0x22c430180630796 0x140400d81148073 0x1b5c3a5812f017a 0x3d44b8871b0dc6))))) (q (q (q (q (w 0x2f400b80008037 0x1eaa000c053025e 0x2da00bc1df14c2 0x6e406b81230046) (w 0x43945c78657106e 0x3c7c87488b90bca 0x8e04c82c715c6 0x4492029c23f1295)) (q (w 0x8c029817104f6 0x2640f081bb058e 0x200c31b8641002e 0x7840ea863703d2) (w 0x8ec1ce4023802e 0x24dc20a8ae304c2 0x22ec04c80c105d6 0x49c0dd80170046))) (q (q (w 0x285c0f4401783c2 0x8e04c82c905d6 0x5c01181df0f55 0x5c0118a6103c2) (w 0x7244e381e103be 0x9ec1f440179ea6 0x8e16482c7047e 0x4294011887502ed)) (q (w 0x18dc3ac40239ea2 0x331c7fc40539082 0x1b6469821880d3 0x602038c2871281) (w 0x224a03fc11f0c6e 0x464441408d9c3a 0x16840ab82f705f2 0x14a04cc59d0b4a)))) (q (q (q (w 0x29608c8ccb0026 0xfc461085930735 0xa1c19580a48173 0x2f64c18249215a) (w 0x395c11b83cb0185 0x268c2f58ba7081e 0x142c334886d0676 0x1aa435289c10a2e)) (q (w 0x16840ab86ad161a 0x22ea061c59d0b4a 0x35e1e581510586 0xf0c20780870192) (w 0x3767a68b6f1ea2 0x38e0c985df1455 0x144c13d80e70021 0x1943e888bb0a6a))) (q (q (w 0x12cc125828700a6 0x220c16482c70c9a 0xb0c03e80f111fa 0x3240a8852712ee) (w 0x17dc06e832101c6 0x2dbc85680c30bf2 0x16840ab8f511e9a 0x4294586859d0b4a)) (q (w 0x32fa061c5a12292 0xb0c4ae88030b5e 0x1fda06ec63702fe 0x12cc3b780c90b5e) (w 0x16ac3b286f70fa2 0x2c3428b853518b2 0x45247a68b6f1ea2 0x21a468440e58b42)))))) (q (q (q (q (q (w 0x1aa42fc8e6f04f6 0x37448180e5183e 0x42b47a880c3161a 0x16848a48f4d16de) (w 0x3d92061d0a513f6 0x220c45d87d10132 0xb2406480dd00fa 0x8fc55d8427050e)) (q (w 0xe147e18395190e 0x3d4458680c3214a 0x3d345b785a12292 0x39607a8b3481bb) (w 0x39e44187d105f2 0x21c06481510586 0xd741bd8333071a 0x3fe7a68b6f1ea2))) (q (q (w 0x2dbc11d80dd0161 0x30c8a480ff1e9a 0x16942d08157161a 0x450406440dd8b3a) (w 0x18a430b846f0d7a 0x260c163807d1e96 0x2c3485280dd04f6 0x3d442ce85a502ae)) (q (w 0x3d345b785a12292 0x200c1ef8cbe81bb 0x43e31b817f0586 0x22ec326814713e5) (w 0x1f40cb8a330fee 0x32b2088c27b058e 0x44406489a113f2 0x109c08788fd1106)))) (q (q (q (w 0xb1c50a823700fa 0x8a413d82c51306 0x3d345b791491ea2 0x35c29341118d5a) (w 0x2aec16480c900fa 0x44411d80b1047e 0x45245b780ff01ba 0xd748528f511e9a)) (q (w 0x16942d081570186 0x262061cb0d0b3a 0x27541d7808d0c6e 0x39e403e89a10de2) (w 0x172413982870592 0x55c2fc8c87047e 0x3d44852859d0b4a 0x16848a480c902a2))) (q (q (w 0x19c05c4099961a 0x234c5b387f700cf 0x265a05cc5690b42 0x18dc473895d00ce) (w 0x15c42b785690172 0x262033c5a12292 0x19c0588c87050a 0x30c2d090a51ea2)) (q (w 0x2e62df840c8133 0x2d9c8578641217d 0x15bc7a48b6681af 0x2f8c7a140dda292) (w 0x3d448a4857101ba 0x15a47a68b6f0132 0x2c5204cc5a10186 0x2c2061c26704d6))))) (q (q (q (q (w 0x15a403380dd18fe 0x3d345b780c30b42 0x43c45b74067a14a 0x3d45a440ff9e9a) (w 0x145c62c87d10b56 0x61c35386f50586 0x318c1dc8cf90286 0x2c47a889a3050a)) (q (w 0x2c348a4806701fe 0x3d345b780c30b42 0x24a07ac099214a 0x7402b84c5153e) (w 0x6940d18b650a9e 0x1d943ad86f7139e 0x39a088c83f02a2 0x307c8178f7306ba))) (q (q (w 0xbac45d8b371206 0x16ac69f86470a2e 0x54416188fd0222 0x39e7a68b6f059a) (w 0x145c1618a271175 0xf0c1ea86a70286 0xa1407a8cf918aa 0x2c407380c91346)) (q (w 0x2dbc061806701fe 0x42947a88f4d2292 0x16742d285a102ae 0x19e04c82cd161a) (w 0x26614f82a70779 0x19e2ce806719a5 0x3262061c36b01c9 0x2a841d740e58b2a)))) (q (q (q (w 0x1ae435982f9134e 0x5d44c581a500fa 0x279c65640e792d6 0x22ec6298883080a) (w 0x346c17580250c6e 0x8dc15d8c731532 0x429416681571bbe 0x24a012c22b1ea2)) (q (w 0x131408083af00aa 0x1cac02d8b351316 0x220c20289f305f2 0x54441f88bb18a6) (w 0x189c086804080ab 0x2cd455887df078e 0x3741f8803500c6 0x2340f48abd0ad2))) (q (q (w 0x18dc16189971126 0x55c05382eb00aa 0x3d3c15982cd0746 0x8bc8a481511ea2) (w 0x174c11583ed063a 0x457401285b5214a 0x16842ce8b0d00ce 0x968ae8d1b0b4a)) (q (w 0xd617382e30161 0x22ec62980e71771 0x2af404289f28083 0x10431b87b91192) (w 0xba417280b08083 0x55c01280350082 0xb34033859d0b4a 0x2c342d0914902a2))))))) (q (q (q (q (q (q (w 0x28fc03e89f2804b 0xb3476682c106ba 0x41aa020c249128a 0x10411780e51802) (w 0x25141248e0d0bca 0x45240a880250182 0x16840ab90a51ea2 0x19c586859d0b4a)) (q (w 0xbe406140258746 0x960128f528083 0x1f44815837500e5 0x15606088bb1202) (w 0x260c072827b02d5 0x2aac8528f510176 0x3d4c02a805b8226 0x156033915d004a))) (q (q (w 0x16e012805b1ea5 0xf141e384b10831 0xcc4f9893b10a6 0x95413782451922) (w 0x29340d080a500fa 0xd7456882870592 0x260c12485e5017a 0x3d4402d90a5215a)) (q (w 0x3d4c15980550c6e 0x2c34033915d004a 0x5448a440338182 0x1684586803300ab) (w 0x265c1f790128067 0x16e46487df01ba 0xeba031c1070279 0x1c6c39289a71cfe)))) (q (q (q (w 0x24ec429806280e7 0x1cc36b808b095a 0x10402d8367166a 0x4524161863705f2) (w 0x2c340128f5300aa 0x16842ce85a502ae 0x18dc449895b22ba 0x32b202dc0670066)) (q (w 0xb1c11b82730ea2 0x1b5c0d2807d0592 0x240462988bb00e6 0x81a031c88305f2) (w 0x120c02b84bf0a4a 0x2d9477980578b56 0x1b5c3aa8761034a 0x8dc1a140738ae2))) (q (q (w 0x9cc20782c506ba 0x1c9455b83af0786 0x8a045c2f90e36 0x1cc0d287f700fa) (w 0x40407e808b0dae 0x1043e880630402 0x23d441f89011106 0xcc02a805b2086)) (q (w 0x55c27d80251ea6 0x2c342ce85a50b42 0xeea011d15d00ce 0x967eb87f721fe) (w 0x15c42a880570a9d 0x2c40368305004a 0x8fc13b828321f2 0xb2416385c1133e))))) (q (q (q (q (w 0x1f408080fd1546 0x1d543b081a50346 0x16942d081570dae 0x410c8ae8b0d0b3a) (w 0x19c480883f11ea 0x9627d80231142 0x16940ab81931ea1 0xd0401188a10b3a)) (q (w 0x297445d40338b42 0x170404383c3032a 0x16942d081570066 0x228403389010b3a) (w 0x9601287310046 0x267a019cdf1190d 0x94019c0330172 0x16940ab80231142))) (q (q (w 0x44e2012c5a10b3a 0xeec87c80b1060a 0x17044cf8ce119be 0x51c3fb83df051e) (w 0x13ec82188d30286 0x16742d281570066 0x61c05240558b42 0x260c12482770506)) (q (w 0x16fc76a8d3680af 0x220c02b805b933e 0x55c0198055004a 0x2c342ce85a50b42) (w 0x967a980231142 0x156322810f16dd 0x1fec45f89991251 0x25cc5338055110e)))) (q (q (q (w 0x1a8c1ef8193032a 0x19145b78033010e 0x19c58680571ea2 0x19145b7803322ba) (w 0x16742d28157004a 0x16840ab805b0b42 0x19145b7859d0b4a 0x9601180c9004a)) (q (w 0x318c0eb8a7b124d 0x3d4440181670306 0x16742d28157214a 0x18dc2d080230192) (w 0x50c3228b6f02fe 0x2bc8ae8b0d0586 0x8c31b864516de 0x318c078844e8067))) (q (q (w 0x264c0a1821b00fa 0x2dbc1248117050a 0x42947a88f4d01fe 0x32416680c11176) (w 0x2c348ae8023004a 0x25cc48140558066 0x1eac50682e90e4e 0x240452e84b70e5a)) (q (w 0xd202bc3c31106 0x23f402b88bb07aa 0x3d447a68b6f0326 0x3d344388b6e806b) (w 0x24a02bd15d004a 0x18407e801d009a 0x2b3425b89f3166a 0xbdc02b8c531176)))))) (q (q (q (q (q (w 0xee445a8c890286 0x2dbc142803518c6 0x42947a88f4d11fa 0xb342ce85a502ae) (w 0x457401180250192 0x20fc2d08b0d00ce 0x452401980551106 0xf944bf401d8b42)) (q (w 0x3744cb80af050a 0x18dc3228b6f1ea2 0x3242ce85a502ae 0x15a42d0915d0046) (w 0x50c08b4025803a 0x3d441428c6312fe 0xf947a68b6f214a 0x15c40128b670fee))) (q (q (w 0x32400e85692292 0x16840ab915d0046 0x76586859d0b4a 0x344813838505d9) (w 0x22fc0a8889a8047 0xb941718740804b 0x323474683228067 0x104c019c2eb0066)) (q (w 0x3d4c03481bb21ba 0x748ae85a50b3a 0x13607580f2806b 0x2a9a02acffd1021) (w 0xb1411b805521be 0x5c41ae83eb0542 0xf0c18d8ae3082a 0x30462c81bb21ba)))) (q (q (q (w 0x3d4c0dd90dd0066 0x55c8ae803500d2 0x169400e859d0b42 0x45740e4811c8067) (w 0x1f0a01ac01d0066 0x45740198035002e 0x3a0200ec5a5003a 0xce7ed881f0386)) (q (w 0x38201ac1c31e5d 0xb02006c007001a 0x15616482cb04ce 0x14a02bc0171d51) (w 0x219a02dc63700ea 0x18e25e866d0a32 0x5d416e801f0691 0x103a00fc10512d6))) (q (q (w 0x19e51981950476 0x1b625084a51481 0x2dba039c01d1db1 0x18dc60640879466) (w 0x1a8a017c01d005e 0x148c08e408b8a46 0x812046c0730d46 0x9f458040a58526)) (q (w 0x130407b8637197e 0x166c8a4859b02a6 0xbc574802b014f 0x268c71e40af80e6) (w 0x3d447a980b9850a 0x27d40cb87288177 0xfc2cd8f510bf2 0xb8c03340bd8b3e))))) (q (q (q (q (w 0x1b4c0288397128e 0x28426080bd0d52 0x6dc5b7914911ce 0x2ec00e86370c8a) (w 0x166c2cf89c7014e 0xfc0468073015e 0xbc0a98517005e 0x30a44584051823a)) (q (w 0x22d2046c569197e 0x2c48a4808d07ae 0x1eec62c838b067a 0x71c46480c122a2) (w 0x166c095808b138e 0x7476c859f007e 0x145c02881bb0b66 0x27843ef802f13c2))) (q (q (w 0x32c0174051805e 0x3dac5b7402f80a2 0x22e00e85a680a3 0x23606b912d215d) (w 0x20a2048c0910115 0x33a053c901031a 0x741ba80af8c96 0x1cc04885a3014e)) (q (w 0x17bc65c40bd805e 0x1d343c485010d32 0x19145b782490836 0x23cc75a80f706ea) (w 0x179405e881d1266 0xbc03980910b46 0x22fc0128a22817b 0x20a40368900804b)))) (q (q (q (w 0x3461b58c448187 0x3b6404885a30186 0x35e017801d017a 0x16aa06ec06d1141) (w 0x1b8c3b0802102aa 0x20fc38d8719029a 0x396c17c804111ea 0x374622806d1d76)) (q (w 0x2442d180c30a92 0xbc00e80bd1db2 0x2bc061404181ae 0x7476c80910b46) (w 0x6a057c0d7005e 0x17ec0bd8b6b05ee 0x1b441f88bb030a 0x1041d180af188a))) (q (q (w 0x7405e8ed9005e 0x271c06b80910a96 0x1c6200dc0910b46 0x10675d82f90956) (w 0x1cac56b834f0861 0x72c379896b12fa 0x19145b78041114e 0x222475388f306d6)) (q (w 0x152400d881d1266 0x2f476c80910b46 0x334a00dc01d005e 0x6e00d8041802e) (w 0xb7c31482810129 0x7443989c30352 0x6c0ab40038006 0x2be2428052812b))))))))) (q (q (q (q (q (q (q (q (w 0x137c7a6800316de 0xdd4325808f214a 0x44b2001c02f1ea2 0x23e450890316ce) (w 0x2e42046c08d2181 0x92405ec01d0b76 0x3b9c035912681af 0x19145b7808d01ae)) (q (w 0x2dba046c003011e 0x91c3d9408f81ae 0x3d6c3c8865116de 0xc3439b85bb14aa) (w 0x267c0358ee681bb 0xc02c89df01ba 0x17941ba808d01b6 0xbc00e87a1012a))) (q (q (w 0x29c48a40038036 0x1cc0c688fc80b3 0x271c02c83750c96 0x7400185a30bca) (w 0x35c7554003805e 0xc00d8eb51d4e 0x3a9c0478eb48007 0xc2f281e100ae)) (q (w 0x16ec64740038036 0x17542ed898880b3 0x16ac00c81fa80d7 0x1c743ad812f068e) (w 0x1d343a2814d0dca 0x34200cc3d31672 0x117c00a408d8006 0x42cc2e28ad50652)))) (q (q (q (w 0x1e04096812f0b56 0x1d343a286e50eb6 0x429200ac0fb07a6 0x3ec00a844100b2) (w 0x31148a4801d1db2 0x6c01787a1011a 0x2dba00acf510006 0x23632285bb00f6)) (q (w 0xbcc38482371385 0x1d34322871d16de 0x164220837f11e6 0x7476c80fb1d6a) (w 0x23e753888906d6 0x3a9c75a808d11e5 0xbc00a8933011e 0x220a00ac0030036))) (q (q (w 0x271c00e8ed9031a 0x1ac47c408d8b46 0x1661b5844100b2 0x4b4000817d0b55) (w 0x1d1437b86e50eb6 0x2ce452080190e9a 0x74a000c36b07a6 0x1647a8401987c2)) (q (w 0x1b447a883f0002 0xbc4e380c3011a 0x15242a58ed90036 0xc00e80150b46) (w 0xe0e580508003 0x334c00b800119a5 0x5601288128003 0x6e1ba85e5188d))))) (q (q (q (q (w 0x1e2460a8ad71251 0x27dc45240258e9a 0x100423983cb00a3 0xc440b4015802a) (w 0xfc2cd801d0c8a 0x39ec2f240318b3e 0x540188b6f069a 0x6c01287330dee)) (q (w 0x167c03986a3007e 0x30401780010b36 0x1ccc73d8810802b 0x19143c483cb16de) (w 0x204c6078ad70f0e 0x3dc4158817102a 0x1a8c62c80c1002a 0x4039859f007e))) (q (q (w 0x5600080cb005e 0x396c06c805108e5 0xdac01286f70e3a 0xfc2cd86a313c2) (w 0x1cc00a80fb0b3e 0x166c022802f0002 0x27844ad40158002 0x71c41540258002)) (q (w 0x6c4fb4031919e 0x29ac5bf8c3e8037 0x19143c0844116de 0x3dc56b87151042) (w 0xc400d80f10252 0x89c02384c10c82 0x167c01f802f0182 0x42cd801d1db2)))) (q (q (q (w 0x313c8a4401b804a 0x9400d8c5900fe 0x3b64000803f0b36 0x166c00a8045003a) (w 0xf9c19b40018002 0x2b740fe8411026a 0x60008f50802b 0x1b544f8808309fd)) (q (w 0x408e401b92fa 0x21ec1818b4c8003 0x7401d81ab0cf2 0xc66bb80f2804b) (w 0x354090829f09e5 0x7464c90ad1c8e 0x16ec46b81b08077 0x391a023c01d0bf2))) (q (q (w 0x22a028c0e52152 0x8c4b34059833e 0x8e11583851216 0x1ae5b786bb1495) (w 0x1b686090612109 0x2c41bd806b00a2 0x8c02c803f000a 0x3dc0cf8001005e)) (q (w 0x3d4a011c01d1db2 0x39d201dc19f0076 0x9446848ccd20c2 0x3dc017803b0b7e) (w 0x8a4117801d1db2 0x238401d802280d7 0x8c117800100d6 0x293c32689228077)))))) (q (q (q (q (q (w 0x1543a6807d182a 0x8bc01782490836 0x3dc7a985e506ba 0xec036801d1db2) (w 0x7476c80f7005e 0x11402c40238046 0x422011c0230077 0x1b941b28b01029e)) (q (w 0x20cc45487330dee 0x41843a6887d1136 0x422035c0f7182a 0x53437186d70e56) (w 0x396c59a871b02ea 0x221c452836505f2 0x1ac423891b117e 0x3b64011803b01ee))) (q (q (w 0x162011c02f003a 0x772015c0230056 0x54c0408acd1c4a 0x64c2a980e30bbe) (w 0x3d444f08c59050a 0x3c54559823280d7 0x452445a8c1b00fa 0x8c017828500d6)) (q (w 0x3d4400e802b1db2 0x1ae7a9800100b2 0x1ac2df8f5b035d 0x8e011802b1ea2) (w 0x16f46248f450171 0x7418388550f8e 0x8e011803a8057 0x18441e58ee10409)))) (q (q (q (w 0x13cc27288a104e6 0x10942a38c3f0c6e 0x1447b0901d1e96 0x2a0428680cf1ea2) (w 0x3941bd874f1e2e 0x67c00085e50492 0x24a01dc01d0b36 0x5340a58a9f0042)) (q (w 0x3d941b28b331d76 0xbe441f88bb11e6 0x33c6228e570c6e 0xec028ced9033e) (w 0x3dc011859b005e 0xee159801d1db2 0xf41ae842900a9 0x179412480371d9a))) (q (q (w 0xacc01d8051003a 0x8c2cd8001005e 0x3d4c00e8ed901ee 0x28b42b28c548077) (w 0x8bc7a88631050a 0x924104845a80a3 0x72c4b6914e80d7 0x22ec035888306ca)) (q (w 0x18dc142834d11de 0x400e80cf1ea2 0x8c01d859b033e 0x3d4201dd0a51ea6) (w 0xec000806b8316 0x7c4018802880db 0x11e42b083171356 0x11c2dd8b730846))))) (q (q (q (q (w 0x3d442cd854b0d1e 0x3d4c0cf80010053 0x429401d802300da 0xc602e89c68047) (w 0x3d4a01dd0a50046 0x9400e80db042a 0x271c2d184df0012 0x48c5b740258002)) (q (w 0x94036cf511e9a 0xec0118001138e 0x7841274023a14a 0x2dba012c0230bca) (w 0x3a9c012812300ae 0x8c00b80011716 0x23240e389c6804b 0x8c012859f13c2))) (q (q (w 0x29140e390e8804b 0x9400b8eb50b3e 0xe2c29c40178046 0x22a011c001003a) (w 0x5c060800100da 0xf9c2718d1a804b 0x23cc5b780c10df2 0x1446e080ba8077)) (q (w 0x33c5b786370076 0x168c00080231e9a 0x8e00b801d004a 0x395c5b782e70311) (w 0x20c40c289c71e9a 0x742a480011ea2 0x19c450403b8182 0x18dc17188d30312)))) (q (q (q (w 0x271c7a680cf16de 0x8c01d83771ea2 0x942d185490002 0x8e00b80c1003a) (w 0x66201dc0471ea1 0x2dbc2b0827b05c6 0x137c7a68c4511b2 0x1ac01d83771ea2)) (q (w 0x942d18023138e 0x5c0608ed90002 0x1ee2011d0a5003a 0x306c5b7808506fa) (w 0xbc0a991491e9a 0x2ba400e80171db2 0x96011859b13c2 0x3d3444980870199))) (q (q (w 0x941ae838b066e 0x441888e715d2 0x15244f0803f0b36 0x30400e80230b3e) (w 0x166c02290a5002e 0x9602080238046 0x2b7400a838b066d 0x424c40d81bd0ff6)) (q (w 0x166c01180170002 0xf9c39440158b3e 0x5c060838b0822 0xfc2cd80230376) (w 0x1ee2017c0010b3e 0xbc19b872915ba 0x13044f08ae9038a 0x8c0008831002a))))))) (q (q (q (q (q (q (w 0x7400b80c11db2 0x942cf803f0b36 0x942cd8045214a 0x31c3594001823a) (w 0x68c0d380030286 0xde43824003850a 0x14a00ac00105fe 0xe9c4ac8097057a)) (q (w 0x740248001067e 0x3f7400a8d3f0492 0x30045cd40159ea6 0x9245268001045e) (w 0xb94038809e802f 0xf44a380551d8a 0x33cc2e080171d9a 0x741d180df092e))) (q (q (w 0x5e124805d0002 0x3d4c00b801519a5 0x5602e801d0b4e 0x162c4504023988a) (w 0x23f2012c1052146 0x4142c589010166 0xa017c01d1db2 0xbc45d8f1f05ae)) (q (w 0x8c0828f5305aa 0xbe00e80151db2 0xee00e82d51db1 0x53420280a90125) (w 0x2cd439780210296 0x314c2f1801b13d6 0x4142c5883f1202 0x22ea00dc2f91db2)))) (q (q (q (w 0x9401d801b0426 0x1747a982b3005e 0x5476c8023020a 0x25b41a74015803a) (w 0xe00e8ed90006 0x448a00ac01519a5 0x3b345268c910bfe 0xdc64c8e4708b6)) (q (w 0x741c382490096 0x2df44d2401b8002 0xddc45a804f054e 0x304402e80b9050a) (w 0x18dc89288e70002 0x393465181d08043 0xa141bb88b5054e 0x304400e8ed90172))) (q (q (w 0x8444188d30002 0x12e45dd40219ea2 0x1d6c66a84ff0fee 0x1bcc4b581eb13e2) (w 0x72c5a5915f08f2 0x162c46981491ea2 0x4010851718b2 0x3164082801d1db2)) (q (w 0x7400d8ed90192 0x169c00b8f528037 0x19200bc05d003a 0x12040a18701014a) (w 0xe8c07480b50442 0x1dfc1b1835f0796 0x7ac557835d0d4e 0x460888e7031e))))) (q (q (q (q (w 0x744648ed9020a 0x882010c05d009e 0x7440758f090aca 0x1dfc01083770d16) (w 0x7ac557835d0d4e 0x13c0ec8803031e 0x239c1d1805d1192 0x4140008c110c6e)) (q (w 0x6c17c801d1db2 0x146428d8893224a 0x18dc00e8ed90a2e 0x8410f88928043) (w 0x8600e8ed90c6e 0x1bec069844b1b2d 0xf2c557809d06c6 0x1a9c0f584810cd2))) (q (q (w 0xc741c68f73016a 0x8e17c85d30002 0x155c050804d0335 0x3c245d7856508f2) (w 0xddc0e882a70552 0x180c47e8023004b 0x414469883f11ea 0x304417c801d1db2)) (q (w 0x18c25a8f510002 0x1fdc0008f7303d6 0x3b6408282f903b2 0x234c01288fd003a) (w 0x41417c81d90fee 0x4608801d1db2 0x7c07c40239ea2 0xb645ea80650e56)))) (q (q (q (w 0xd7c05683cb05f2 0x189c0f58aaf00c6 0x34fc25a8077093a 0x20fc47a847911fa) (w 0x7643fb8543026e 0x120476c810505f2 0x742d380230292 0x44698f5300ba)) (q (w 0x8445d88831ea2 0x169c7a9801b002e 0x334c00a805d003a 0xe1c1b640158062) (w 0x1740348014802f 0x1747fc86371262 0x242a00ad0a5002a 0x79a00dc0010706))) (q (q (w 0xfc00085410142 0x260c78d8c00803f 0xa1c02f8249147e 0x54c7a6805b16de) (w 0x8600a89e1000a 0x54c2cd80030199 0x4147a68b6f1192 0x1cc00a89e11126)) (q (w 0x2240fb801e8007 0x224c0018abd0072 0x401088e71192 0x27842cf803f0b36) (w 0x1472c4003802a 0xc7a84021803a 0x27840814003a14a 0x2bbc00d8c008047)))))) (q (q (q (q (q (w 0x54c21d811b00b6 0xc4f0859f0492 0x167a98015000a 0x1704749802116dd) (w 0x168528015000a 0x1e12005c00b00c1 0x2c65f88b10796 0x232403c801f00fe)) (q (w 0x166c47380750876 0x1cc4f0859f007e 0x8c0028c590376 0x2dbc7a880150006) (w 0x444c76d40039e9a 0x19ac391894d0daa 0xf2c3c28ab70cd2 0x2dbc0c990c102a2))) (q (q (w 0x3d6c4cf90af21d2 0x166c00080030b7e 0x31640828015007e 0x166c8a48073000a) (w 0x542cf89c7002a 0x31146608e568007 0x7fc20a835d1e86 0x3b64000814105d6)) (q (w 0x1600e80030182 0x1e00382df19e5 0x14c40fa915921ba 0x2e000801d10ea) (w 0x146c290a707e5 0x1600180590016 0x405429880110019 0x40dd90dd017e)))) (q (q (q (w 0x229c54b8144801b 0x3d0c03e85650386 0x9ec6b68a69039a 0x2b8c0b885311d86) (w 0xbac75c808b0636 0x316486e8105001a 0x3b6400080050376 0x67c00e80030182)) (q (w 0x25745b488b0800b 0x27848a4807f1e86 0x3b645a8833b1da2 0xc000803f003a) (w 0x26bc02d40118b36 0xb14209802d055e 0xcdc13d82e30f5a 0x80c86e800b0022))) (q (q (w 0x1400181530002 0xafc1a68a328023 0x410190dd0b36 0xc002800b0022) (w 0x740034003833e 0x3d4c0018f50800b 0xdc415081708007 0x43741758eb915c6)) (q (w 0x3d4c06081bb001a 0xc85240078002 0x2442d1862a8007 0xe0018ae90006) (w 0x9241bc830306a9 0x1b0a008c0030002 0xc465867d0aaa 0x16dc2198454802b))))) (q (q (q (q (w 0x16ec38480150e7a 0x441178003003a 0x15200acf531ea2 0x12442708d9f0136) (w 0x35c1248599018a 0x270a00dc0030002 0x744db8709047e 0x5400d8f510006)) (q (w 0x568528f530116 0x3d4200dc3870b31 0x47a9801b0246 0x56852808b002a) (w 0x5400184df02b9 0x8940b286b08037 0xfb411a82770086 0x9e42e98003003a))) (q (q (w 0x547a9801b0266 0xc0ad401b8116 0x3d4c00d8017003f 0x11a200bc001002a) (w 0x874544833918ce 0x6b416583b90cca 0x268c0b281b50366 0x16f439b8c49050a)) (q (w 0x400e815d060e 0x59410e401b8006 0x36c1868ce9127e 0x860018001003a) (w 0x31a4165802709e1 0x5940da81b3035a 0x841cc865d0132 0x400e823504ee)))) (q (q (q (w 0x8e00d82790006 0x109c2de800f1e29 0x1ec7a8400f8006 0x8c0018279001e) (w 0x5400b808b0036 0x840ad401b9ea6 0x8d413b808b04f2 0x7400d80090056)) (q (w 0x5c00a8f530006 0xc1c1ee8be88037 0x1f82010c00302ba 0x4e00983110be2) (w 0xc00e80190469 0x8e76480008033 0x3c011801300a5 0x56413c80190012))) (q (q (w 0x6c010808b03ca 0x47a98003002e 0xe4c4114009802a 0xc0008e151466) (w 0x8d2007c01d030a 0x22c0f690dd201e 0x7400a8009001e 0x260008f530006)) (q (w 0x2dc5cc84d3015d 0x247a980030b76 0x1ac009cf51001f 0x35405540158006) (w 0x3bc105821703e2 0x15846b68a6f1a12 0x2e645c884850846 0x2dcc00282151186)))))))) (w 0x3d4c001801d0b76 0x5e00480010282 0x2c9470009 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,115),(2,127005674012840),(3,1035951072550830113),(4,1835226),(5,127006546452637),(6,8265010635967833440289),(7,1117021915708129461),(8,127005875413167),(9,136354945826997),(10,15503982773),(11,5030619483347809482751372743213212),(14,215),(15,12550848687),(20,616563963110740816115633733746),(25,67706487500997274711064609),(26,702620372251713567),(55,1581110),(81,74962071772216086003818610),(94,9150643533477708087410),(101,1843314),(118,542279700448223087761007190156),(155,995415927595483293),(160,1794192),(164,1121515617918664857),(184,810744701695393960),(200,1121502421832638609),(266,69823804974938738677637293),(270,124804368777350),(366,10551929453568162258958),(390,102816619585650),(466,115461405974642),(516,1058470169931014317),(613,10603995166),(728,606662256222175263997708968090),(733,129208120270962),(808,842273745968218226),(835,56524034345510701504708722),(838,1135043461982617780),(965,1017928977057505394),(982,869290946961080462),(1121,9003029023752843591794),(1180,107214867447922),(1183,842273747041992818),(1212,986391134678147211),(1249,8671010163816297185394),(1262,1121515066619011186),(1393,106115020226720),(1410,96218610016391),(1465,1058470170803470504),(1590,8633913992795529773222),(1594,106114214731921),(1619,1008923976825790611),(1652,824256600088977543),(1668,1139539913509036205),(1695,1835152),(1875,15705309280),(1900,1753174),(1941,10588822942266880737311),(1951,15704342625),(1960,234),(1961,174),(2130,230),(2158,869290946692645017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082778 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xa400a80171ea1 0x168c0018f53002a 0x270c63640158012 0x8a411f82e9160a) (w 0x5e7a98003003a 0x560048141002a 0x3b40ce85630749 0x4dc69f81f300ee)) (q (w 0x4c4ee85430292 0x24e400a80e90012 0xc0008f530022 0x155c2d8868c8023) (w 0x102468486150aca 0x2dcc13d82151186 0x3d4c001801d0b76 0x447a88009000a))) (q (q (w 0xa47a94005802a 0x1400880030b46 0xc05e40058012 0x34fa008cf53047e) (w 0x168528005002e 0x1a1c3c58563127d 0x1942009c003043a 0x33a4009810b194e)) (q (w 0xc00e830d12f2 0x4e00480011ea6 0x14009801f1ea5 0x132c79582dc800b) (w 0x1f4162806f046e 0x5c41ae87ad0542 0x7fc2098ae3082a 0x3d4c0a082eb18ea)))) (q (q (q (w 0x3b6400485a30002 0x5c2009c005003a 0x7fc00784130812 0x16ec008814105d6) (w 0x3d4c00180131d4e 0x3e00280090002 0x3d4c00781911a7d 0x3e85280050002)) (q (w 0x3a9c79f80350995 0x105457180330146 0x437417581910016 0x3c0dd800d000e) (w 0x3d4c00485a3000a 0xc06580030002 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h95 h103 h120 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2082778 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3956,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z821,(R (R Z1629 u31 31) u64 64),(R Z2699 u120 120)⟩,⟨⟨Z305,Z4037,Z305,Z305⟩,Z1059,Z1905,Z3003⟩,⟨⟨Z529,(R Z4112 u103 103),Z529,Z529⟩,Z1264,(R (R Z2195 u47 47) u59 59),Z3495⟩,⟨Z695,Z1427,Z2363,Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3975,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1689 65) 98),Z2767⟩,⟨⟨(R Z350 u103 103),(R Z4053 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u82 Z1107 82),(R u55 (R u40 Z1964 40) 55),Z3117⟩,⟨⟨Z560,Z4128,Z560,Z560⟩,(R u18 Z1297 18),Z2231,Z3591⟩,⟨(R Z746 u47 47),Z1446,(R u127 (R u111 Z2420 111) 127),Z3900⟩⟩,⟨⟨⟨Z184,(R Z3994 u103 103),Z184,Z184⟩,Z951,Z1746,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u1 Z417 1),Z4070,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1167,Z2076,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z617,Z4148,Z617,Z617⟩,Z1341,Z2268,Z3670⟩,⟨Z780,(R (R Z1499 u95 95) u125 125),Z2539,Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4017,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z998 82),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,Z1205,(R u34 Z2135 34),Z3418⟩,⟨⟨Z653,Z4166,Z653,Z653⟩,Z1398,(R u111 Z2313 111),Z3762⟩,⟨Z796,Z1534,Z2630,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,Z826,Z1644,Z2719⟩,⟨⟨Z314,Z4041,Z314,Z314⟩,Z1069,(R u34 Z1912 34),Z3015⟩,⟨⟨Z539,Z4116,Z539,Z539⟩,Z1271,Z2200,Z3525⟩,⟨Z705,Z1432,Z2368,Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z906 82),(R u34 Z1719 34),Z2788⟩,⟨⟨(R u40 Z363 40),Z4057,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u82 Z1114 82),(R u55 Z1974 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z571,Z4132,Z571,Z571⟩,(R u18 Z1308 18),Z2252,Z3613⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1469 u31 31) u61 61),Z2435,Z3905⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3998,(R Z190 u66 66),(R Z190 u66 66)⟩,Z961,Z1764,(R u55 Z2863 55)⟩,⟨⟨(R u1 Z426 1),(R Z4075 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1180 u95 95) u119 119),Z2093,Z3318⟩,⟨⟨Z628,Z4153,Z628,Z628⟩,(R (R Z1367 u31 31) u59 59),Z2275,Z3719⟩,⟨Z784,Z1503,(R u34 (R u18 Z2561 18) 34),Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4022 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1008 82),(R u98 Z1840 98),Z2965⟩,⟨⟨Z497,Z4098,Z497,Z497⟩,Z1214,(R u98 Z2151 98),Z3452⟩,⟨Z658,Z1403,Z2329,Z3774⟩,⟨Z806,Z1539,(R Z2643 u119 119),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3965,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1655 u95 95) u128 128),Z2745⟩,⟨⟨Z320,Z4045,Z320,Z320⟩,Z1076,(R u98 Z1936 98),Z3087⟩,⟨⟨Z546,(R Z4120 u120 120),Z546,Z546⟩,Z1280,(R u111 Z2209 111),Z3559⟩,⟨Z717,Z1438,Z2374,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z912 82),(R u98 Z1732 98),(R Z2805 u120 120)⟩,⟨⟨(R Z401 u104 104),(R Z4061 u120 120),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1121 82),(R u40 Z2020 40),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z593,(R Z4137 u120 120),Z593,Z593⟩,(R u82 Z1323 82),Z2257,Z3618⟩,⟨(R u111 Z759 111),Z1478,(R u111 Z2468 111),Z3909⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4008,(R u1 Z201 1),(R u1 Z201 1)⟩,Z966,Z1792,Z2922⟩,⟨⟨(R u65 Z441 65),(R Z4079 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1190,Z2106,Z3327⟩,⟨⟨Z634,(R Z4158 u120 120),Z634,Z634⟩,Z1381,(R (R Z2300 u47 47) u61 61),Z3735⟩,⟨Z788,Z1516,(R u98 (R u82 Z2587 82) 98),(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z244,Z4027,Z244,Z244⟩,(R u82 Z1012 82),Z1854,Z2990⟩,⟨⟨Z512,(R Z4104 u103 103),Z512,Z512⟩,(R Z1230 u120 120),(R u98 Z2158 98),Z3462⟩,⟨Z666,Z1411,Z2333,Z3833⟩,⟨Z813,Z1545,Z2664,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3970,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125)⟩,⟨⟨Z334,Z4049,Z334,Z334⟩,(R u18 Z1089 18),(R u98 Z1949 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,Z1286,Z2224,Z3575⟩,⟨Z721,Z1442,Z2380,Z3895⟩⟩,⟨⟨⟨Z172,Z3990,Z172,Z172⟩,Z940,(R u98 Z1739 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,(R u55 Z1145 55),Z2064,Z3221⟩,⟨⟨Z613,Z4144,Z613,Z613⟩,(R u82 Z1331 82),Z2262,Z3639⟩,⟨(R Z771 u95 95),(R (R Z1495 u95 95) u125 125),Z2511,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4012,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z981 18),Z1799,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4084,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1197,Z2114,Z3339⟩,⟨⟨Z647,(R Z4162 u120 120),Z647,Z647⟩,(R (R Z1392 u95 95) u123 123),(R u111 Z2306 111),Z3756⟩,⟨Z792,Z1529,(R u55 Z2606 55),Z3933⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4032,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1052,Z1886,Z2995⟩,⟨⟨Z521,(R Z4108 u103 103),Z521,Z521⟩,Z1248,Z2166,Z3488⟩,⟨Z670,Z1423,Z2345,Z3841⟩,⟨Z817,Z1551,Z2682,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3957 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z822,(R (R Z1630 u31 31) u64 64),Z2700⟩,⟨⟨Z308,(R Z4038 u103 103),Z308,Z308⟩,Z1063,(R u40 (R u34 Z1906 34) 40),Z3004⟩,⟨⟨Z530,(R Z4113 u103 103),Z530,Z530⟩,Z1265,(R (R Z2196 u47 47) u59 59),Z3496⟩,⟨Z700,Z1428,Z2364,Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3976,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z901 82),(R u98 (R u65 Z1692 65) 98),Z2768⟩,⟨⟨(R Z351 u103 103),Z4054,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u82 Z1108 82),(R u40 Z1965 40),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z562,(R Z4129 u120 120),Z562,Z562⟩,(R u18 Z1302 18),Z2233,Z3593⟩,⟨(R (R Z747 u31 31) u47 47),Z1447,(R u127 (R u111 Z2424 111) 127),Z3901⟩⟩,⟨⟨⟨Z185,Z3995,Z185,Z185⟩,Z952,Z1751,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u1 Z420 1),Z4072,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1176 u95 95),Z2077,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,(R (R Z1363 u31 31) u59 59),Z2269,Z3706⟩,⟨Z781,Z1500,(R u34 (R u18 Z2551 18) 34),Z3919⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4018,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z999 82),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z483 u2 2),Z4094,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1210,(R u34 Z2137 34),Z3437⟩,⟨⟨Z654,Z4167,Z654,Z654⟩,Z1399,(R u111 Z2315 111),Z3763⟩,⟨Z797,Z1535,Z2636,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3962,(R u65 Z28 65),(R u65 Z28 65)⟩,Z828,Z1646,Z2732⟩,⟨⟨Z315,Z4042,Z315,Z315⟩,Z1070,(R u40 (R u34 Z1916 34) 40),Z3016⟩,⟨⟨Z541,Z4117,Z541,Z541⟩,Z1273,(R u111 Z2201 111),Z3545⟩,⟨Z706,Z1433,Z2369,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3980,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),Z2789⟩,⟨⟨Z384,Z4058,Z384,Z384⟩,(R u82 Z1115 82),(R u55 Z1977 55),(R Z3123 u128 128)⟩,⟨⟨Z584,Z4134,Z584,Z584⟩,(R u82 Z1316 82),Z2253,Z3614⟩,⟨Z752,(R (R Z1470 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3999,(R Z191 u66 66),(R Z191 u66 66)⟩,Z962,Z1769,(R u55 (R u40 Z2865 40) 55)⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1181 u95 95) u119 119),Z2096,Z3321⟩,⟨⟨Z630,(R Z4154 u120 120),Z630,Z630⟩,Z1369,Z2276,Z3722⟩,⟨Z785,Z1504,(R u98 (R u82 Z2577 82) 98),Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4023,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1009 82),(R u98 Z1841 98),Z2966⟩,⟨⟨Z498,Z4100,Z498,Z498⟩,Z1216,(R u98 Z2152 98),Z3456⟩,⟨Z660,Z1404,Z2330,Z3800⟩,⟨Z808,Z1540,(R (R Z2645 u119 119) u123 123),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3966,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1656 u95 95) u128 128),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z323,(R Z4046 u120 120),Z323,Z323⟩,(R u18 Z1077 18),(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z548,Z4121,Z548,Z548⟩,Z1282,(R u111 Z2214 111),Z3561⟩,⟨Z718,Z1439,Z2375,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z914 82),(R u98 Z1735 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R Z403 u104 104),Z4062,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1129,(R u40 Z2021 40),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z594,Z4139,Z594,Z594⟩,(R u82 Z1325 82),Z2258,Z3619⟩,⟨(R u111 Z763 111),Z1479,(R (R Z2487 u104 104) u128 128),Z3911⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4009 u120 120),(R u1 Z205 1),(R u1 Z205 1)⟩,Z967,(R Z1793 u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),(R Z4080 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1191,Z2109,Z3328⟩,⟨⟨Z643,Z4159,Z643,Z643⟩,(R Z1388 u95 95),(R (R Z2302 u47 47) u61 61),Z3737⟩,⟨Z789,Z1520,Z2594,Z3929⟩⟩,⟨⟨⟨Z275,Z4028,Z275,Z275⟩,Z1023,Z1866,Z2991⟩,⟨⟨Z513,(R Z4105 u103 103),Z513,Z513⟩,(R Z1231 u120 120),(R u98 Z2160 98),Z3463⟩,⟨Z667,Z1412,Z2335,Z3835⟩,⟨Z814,Z1546,Z2665,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3971,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z340,Z4050,Z340,Z340⟩,(R u18 Z1094 18),(R u98 Z1950 98),Z3111⟩,⟨⟨Z555,Z4125,Z555,Z555⟩,Z1287,Z2228,Z3578⟩,⟨Z722,Z1443,(R u127 (R u111 Z2411 111) 127),Z3896⟩⟩,⟨⟨⟨Z174,Z3991,Z174,Z174⟩,Z948,(R u98 Z1740 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u1 Z408 1),(R Z4067 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1156,Z2065,Z3222⟩,⟨⟨Z614,(R Z4145 u120 120),Z614,Z614⟩,(R u82 Z1332 82),Z2265,Z3641⟩,⟨Z777,(R (R Z1496 u95 95) u125 125),Z2525,Z3915⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4013,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z982 18),(R u34 Z1801 34),Z2947⟩,⟨⟨(R u65 Z450 65),Z4085,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1199,(R u34 Z2119 34),Z3341⟩,⟨⟨Z650,(R Z4163 u120 120),Z650,Z650⟩,(R (R Z1393 u95 95) u123 123),Z2307,Z3758⟩,⟨Z793,Z1530,(R u55 Z2613 55),Z3934⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4033,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1053,Z1888,Z2997⟩,⟨⟨Z522,(R Z4109 u103 103),Z522,Z522⟩,Z1259,Z2170,Z3489⟩,⟨Z671,Z1424,Z2358,Z3848⟩,⟨Z818,Z1552,Z2683,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z823,(R (R Z1631 u31 31) u64 64),(R u55 Z2703 55)⟩,⟨⟨Z309,Z4039,Z309,Z309⟩,Z1064,(R u34 Z1910 34),Z3007⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,Z1267,(R u111 Z2197 111),Z3506⟩,⟨Z701,Z1429,Z2365,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3977 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z902 82),(R u98 (R u65 Z1694 65) 98),Z2776⟩,⟨⟨(R Z352 u103 103),Z4055,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1109 82),(R u55 (R u40 Z1968 40) 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z564,Z4130,Z564,Z564⟩,(R u18 Z1303 18),Z2240,Z3595⟩,⟨(R (R Z748 u31 31) u47 47),Z1452,(R u127 (R u111 Z2427 111) 127),Z3902⟩⟩,⟨⟨⟨Z186,Z3996,Z186,Z186⟩,Z953,Z1754,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R u1 Z421 1),Z4073,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1177 u95 95) u119 119),Z2083,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z621,Z4150,Z621,Z621⟩,(R (R Z1364 u31 31) u59 59),Z2270,Z3716⟩,⟨Z782,Z1501,(R u34 (R u18 Z2557 18) 34),Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4019,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1000 82),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z486,(R Z4095 u120 120),Z486,Z486⟩,Z1211,(R u98 Z2145 98),Z3439⟩,⟨Z656,Z1400,(R u111 Z2317 111),Z3764⟩,⟨Z804,Z1536,(R (R Z2641 u119 119) u123 123),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3963,(R u65 Z29 65),(R u65 Z29 65)⟩,Z830,Z1649,Z2733⟩,⟨⟨Z317,Z4043,Z317,Z317⟩,Z1072,(R u40 (R u34 Z1918 34) 40),Z3017⟩,⟨⟨Z543,Z4118,Z543,Z543⟩,Z1274,Z2205,Z3546⟩,⟨Z713,Z1436,Z2370,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z909 82),(R u98 Z1730 98),Z2799⟩,⟨⟨Z391,Z4059,Z391,Z391⟩,(R u82 Z1119 82),(R u40 Z2016 40),Z3177⟩,⟨⟨Z588,Z4135,Z588,Z588⟩,(R u82 Z1319 82),Z2255,Z3615⟩,⟨(R u111 Z754 111),(R (R Z1471 u31 31) u61 61),(R u111 Z2462 111),Z3907⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,Z963,Z1780,(R u55 (R u40 Z2869 40) 55)⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,Z2100,Z3324⟩,⟨⟨Z632,Z4156,Z632,Z632⟩,Z1370,(R (R Z2297 u47 47) u61 61),Z3724⟩,⟨Z786,Z1510,(R u98 (R u82 Z2583 82) 98),Z3925⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4024,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1010 82),(R Z1850 u104 104),Z2971⟩,⟨⟨(R Z509 u66 66),Z4102,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1222,(R u98 Z2154 98),Z3458⟩,⟨Z663,Z1406,Z2331,Z3813⟩,⟨Z809,Z1541,(R (R Z2646 u119 119) u123 123),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3968,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1657 u95 95) u128 128),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z329,Z4047,Z329,Z329⟩,(R u18 Z1081 18),(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z550,Z4122,Z550,Z550⟩,Z1283,(R Z2220 u123 123),Z3572⟩,⟨Z719,Z1440,Z2376,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1736 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R Z404 u104 104),Z4063,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u55 Z1133 55),(R u40 Z2028 40),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z611,Z4140,Z611,Z611⟩,(R u82 Z1328 82),Z2259,Z3620⟩,⟨(R u111 Z765 111),Z1481,Z2488,Z3912⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4010 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,Z970,(R Z1794 u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1192,Z2111,Z3333⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,(R (R Z1389 u95 95) u123 123),(R u111 Z2303 111),Z3739⟩,⟨Z790,Z1527,(R u55 Z2600 55),Z3930⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,Z1046,Z1867,Z2992⟩,⟨⟨Z518,(R Z4106 u103 103),Z518,Z518⟩,(R Z1234 u120 120),(R u98 Z2161 98),Z3465⟩,⟨Z668,Z1413,Z2337,Z3837⟩,⟨Z815,Z1547,Z2670,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3972,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),Z2753⟩,⟨⟨Z343,Z4051,Z343,Z343⟩,(R u18 Z1095 18),(R Z1955 u104 104),Z3112⟩,⟨⟨Z558,Z4126,Z558,Z558⟩,Z1288,Z2229,Z3579⟩,⟨Z723,Z1444,(R u127 (R u111 Z2414 111) 127),Z3897⟩⟩,⟨⟨⟨Z175,Z3992,Z175,Z175⟩,Z949,(R u98 Z1742 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u1 Z411 1),Z4068,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1158,Z2067,Z3223⟩,⟨⟨Z615,(R Z4146 u120 120),Z615,Z615⟩,(R u82 Z1334 82),Z2266,Z3651⟩,⟨Z778,(R (R Z1497 u95 95) u125 125),Z2537,Z3916⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4014,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z985 18),(R u40 (R u34 Z1810 34) 40),Z2948⟩,⟨⟨(R u65 Z452 65),Z4086,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1200,(R u34 Z2125 34),Z3385⟩,⟨⟨Z651,(R Z4164 u120 120),Z651,Z651⟩,Z1394,Z2309,Z3759⟩,⟨Z794,Z1532,Z2623,Z3935⟩⟩,⟨⟨⟨Z300,Z4034,Z300,Z300⟩,Z1057,Z1898,Z2998⟩,⟨⟨Z524,(R (R Z4110 u103 103) u120 120),Z524,Z524⟩,Z1260,(R (R Z2191 u47 47) u59 59),Z3491⟩,⟨Z678,Z1425,Z2361,Z3849⟩,⟨Z819,Z1606,Z2693,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,Z824,Z1643,(R u55 Z2712 55)⟩,⟨⟨Z310,Z4040,Z310,Z310⟩,Z1065,(R u34 Z1911 34),Z3013⟩,⟨⟨Z532,Z4115,Z532,Z532⟩,Z1268,Z2198,Z3521⟩,⟨Z704,Z1430,Z2367,Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z903 82),(R u98 (R u65 Z1695 65) 98),Z2787⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,(R u82 Z1113 82),(R u55 Z1970 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z565,Z4131,Z565,Z565⟩,(R u18 Z1305 18),Z2242,Z3596⟩,⟨(R (R Z749 u31 31) u47 47),Z1453,(R u111 (R Z2430 u103 103) 111),Z3903⟩⟩,⟨⟨⟨Z187,Z3997,Z187,Z187⟩,Z960,Z1763,(R u55 (R u40 Z2862 40) 55)⟩,⟨⟨(R u1 Z423 1),Z4074,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1179 u95 95) u119 119),Z2089,Z3317⟩,⟨⟨Z622,Z4152,Z622,Z622⟩,(R (R Z1366 u31 31) u59 59),Z2271,Z3718⟩,⟨Z783,Z1502,(R u34 (R u18 Z2560 18) 34),Z3922⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4021,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1007 82),(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z488,(R Z4096 u120 120),Z488,Z488⟩,Z1213,(R u98 Z2148 98),Z3445⟩,⟨Z657,Z1401,(R Z2327 u125 125),Z3765⟩,⟨Z805,Z1538,(R (R Z2642 u119 119) u123 123),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3964,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1654 u95 95) u128 128),Z2736⟩,⟨⟨Z318,Z4044,Z318,Z318⟩,Z1074,(R u34 Z1924 34),Z3071⟩,⟨⟨Z544,Z4119,Z544,Z544⟩,Z1277,(R u111 Z2207 111),Z3553⟩,⟨Z715,Z1437,Z2371,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z910 82),(R u98 Z1731 98),(R Z2802 u120 120)⟩,⟨⟨Z400,Z4060,Z400,Z400⟩,(R u82 Z1120 82),(R u40 Z2019 40),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z590,Z4136,Z590,Z590⟩,(R u82 Z1322 82),Z2256,Z3616⟩,⟨(R u111 Z757 111),(R (R Z1473 u31 31) u61 61),(R u111 Z2465 111),Z3908⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4006,(R u1 Z195 1),(R u1 Z195 1)⟩,Z964,Z1781,Z2912⟩,⟨⟨(R u65 Z440 65),Z4078,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1184,Z2102,Z3325⟩,⟨⟨Z633,Z4157,Z633,Z633⟩,Z1375,(R (R Z2299 u47 47) u61 61),Z3733⟩,⟨Z787,Z1513,(R u98 (R u82 Z2586 82) 98),Z3927⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4025,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1011 82),Z1852,Z2989⟩,⟨⟨(R Z510 u66 66),(R Z4103 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1225,(R u98 Z2157 98),Z3460⟩,⟨Z664,Z1407,Z2332,Z3816⟩,⟨Z811,Z1542,Z2647,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3969 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z859 65) 82),Z1659,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z332,Z4048,Z332,Z332⟩,(R u18 Z1087 18),(R u98 Z1948 98),(R Z3095 u59 59)⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,Z1285,Z2223,Z3574⟩,⟨Z720,Z1441,Z2377,Z3881⟩⟩,⟨⟨⟨Z139,Z3988,Z139,Z139⟩,Z917,(R u98 Z1737 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R Z405 u104 104),Z4064,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u55 Z1139 55),(R u40 Z2031 40),Z3220⟩,⟨⟨Z612,Z4142,Z612,Z612⟩,(R u82 Z1329 82),Z2261,Z3632⟩,⟨(R u111 Z768 111),Z1490,Z2499,Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4011,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z972 18),(R Z1798 u103 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4082,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1196,Z2112,Z3337⟩,⟨⟨Z646,Z4161,Z646,Z646⟩,(R (R Z1390 u95 95) u123 123),(R u111 Z2304 111),Z3741⟩,⟨Z791,Z1528,Z2604,Z3931⟩⟩,⟨⟨⟨Z288,(R Z4030 u120 120),Z288,Z288⟩,Z1051,Z1875,Z2994⟩,⟨⟨Z519,(R Z4107 u103 103),Z519,Z519⟩,Z1235,(R u98 Z2163 98),Z3467⟩,⟨Z669,Z1421,Z2339,Z3840⟩,⟨Z816,Z1548,Z2681,(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3974,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z891 18),(R u34 (R u1 Z1669 1) 34),Z2755⟩,⟨⟨(R Z348 u103 103),Z4052,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z1103 82),(R u55 (R u40 Z1961 40) 55),Z3113⟩,⟨⟨Z559,Z4127,Z559,Z559⟩,(R u18 Z1290 18),Z2230,Z3589⟩,⟨Z724,Z1445,(R u127 (R u111 Z2418 111) 127),Z3899⟩⟩,⟨⟨⟨Z176,(R Z3993 u103 103),Z176,Z176⟩,Z950,(R u98 (R Z1745 u66 66) 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u1 Z415 1),Z4069,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1161,Z2070,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z616,Z4147,Z616,Z616⟩,Z1337,Z2267,Z3661⟩,⟨Z779,(R Z1498 u125 125),Z2538,Z3917⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4016,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z997 82),(R u40 (R u34 Z1812 34) 40),Z2958⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,Z1202,(R u34 Z2128 34),Z3412⟩,⟨⟨Z652,Z4165,Z652,Z652⟩,Z1395,Z2311,Z3760⟩,⟨Z795,Z1533,Z2624,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z302,Z4035,Z302,Z302⟩,Z1058,(R Z1900 u103 103),Z3001⟩,⟨⟨Z528,(R Z4111 u103 103),Z528,Z528⟩,Z1262,(R (R Z2193 u47 47) u59 59),Z3493⟩,⟨Z694,Z1426,Z2362,Z3854⟩,⟨Z820,(R (R Z1628 u31 31) u64 64),(R Z2696 u120 120),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
