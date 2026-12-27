import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2199549 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8120639541) (lf 132506990739632) (lf 141838208024582)) (node (lf 792713258540826760) (lf 15638012041) (lf 8658067577) (lf 792713258540826760)) (node (lf 1286173) (lf 12617996333166656897046) (lf 3514795) (lf 1286173)) (node (lf 1417261) (lf 1612345848116297798) (lf 133054732320846) (lf 1417261))) (node (node (lf 84122371432583) (lf 172626681348122) (lf 66528306159669) (lf 84122371432583)) (node (lf 86321931657363) (lf 981897982156300426) (lf 3408159) (lf 86321931657363)) (node (lf 1288081172622163990) (lf 136903762043081) (lf 3342701) (lf 1288081172622163990)) (node (lf 166029477363726) (lf 132506789404841) (lf 2031736) (lf 166029477363726))) (node (node (lf 13624270987) (lf 1548465) (lf 1135041812513849524) (lf 13624270987)) (node (lf 118207768879239) (lf 113813011087502) (lf 3408183) (lf 118207768879239)) (node (lf 1482925) (lf 120960977617050) (lf 3219847) (lf 1482925)) (node (lf 1466419) (lf 1630361895557480490) (lf 1466419) (lf 1466419))) (node (node (lf 1171471) (lf 118211393167559) (lf 68727329366077) (lf 1171471)) (node (lf 7969822190145161576596) (lf 1744981) (lf 3211591) (lf 7969822190145161576596)) (node (lf 12416524455) (lf 1135028616360984732) (lf 128652524994576) (lf 12416524455)) (node (lf 12685058227) (lf 139104396091597) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 9799024774) (lf 12416622745) (lf 1666395641519685682) (lf 9799024774)) (node (lf 5570453523) (lf 50033081278475) (lf 3187075) (lf 5570453523)) (node (lf 121506572181645) (lf 119311441748119) (lf 3359079) (lf 121506572181645)) (node (lf 11879686315) (lf 128108608643271) (lf 1753174) (lf 11879686315))) (node (node (lf 110511187435657) (lf 4094009373) (lf 136905641320661) (lf 110511187435657)) (node (lf 810733705035423890) (lf 14832738507) (lf 3522847) (lf 810733705035423890)) (node (lf 1318945) (lf 136903761928345) (lf 3359091) (lf 1318945)) (node (lf 7583703085) (lf 136905372803241) (lf 138553901154406) (lf 7583703085))) (node (node (lf 7453250302387237781643) (lf 103366442483872) (lf 13872528070710125199416) (lf 7453250302387237781643)) (node (lf 31338296188951) (lf 12470404365078758055954) (lf 3522871) (lf 31338296188951)) (node (lf 6912548903) (lf 68725718605853) (lf 3539325) (lf 6912548903)) (node (lf 942131) (lf 129758144315562) (lf 942131) (lf 942131))) (node (node (lf 122887) (lf 127008023109831) (lf 14020102025498824769596) (lf 122887)) (node (lf 1269787) (lf 14564368595) (lf 3277139) (lf 1269787)) (node (lf 15637815465) (lf 778327) (lf 119856968712216) (lf 15637815465)) (node (lf 16443187381) (lf 1080994218401956012) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 11208302727) (lf 16711622809) (lf 134706483585203) (lf 11208302727)) (node (lf 14161191059) (lf 129206509478091) (lf 3293443) (lf 14161191059)) (node (lf 8117414157133615939732) (lf 972895731106496662) (lf 3539303) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 127558852591782) (lf 128657491050586) (lf 12685025453))) (node (node (lf 1812062219) (lf 12685058205) (lf 134706483601589) (lf 1812062219)) (node (lf 204823) (lf 14832738445) (lf 3309861) (lf 204823)) (node (lf 1297054836503805968) (lf 1794139) (lf 3539315) (lf 1297054836503805968)) (node (lf 11879686289) (lf 1080992019110232232) (lf 11879686289) (lf 11879686289))) (node (node (lf 95118293049483) (lf 1745097) (lf 136905641238713) (lf 95118293049483)) (node (lf 101715094462601) (lf 118211795902611) (lf 3473723) (lf 101715094462601)) (node (lf 15436406918) (lf 121510733389981) (lf 3441023) (lf 15436406918)) (node (lf 133052988022930) (lf 68727060930667) (lf 133052988022930) (lf 133052988022930))) (node (node (lf 79174434898054) (lf 1035941177416278150) (lf 139104664395965) (lf 79174434898054)) (node (lf 221195) (lf 14832836821) (lf 3473751) (lf 221195)) (node (lf 1400875) (lf 194620672491619) (lf 119857237147676) (lf 1400875)) (node (lf 9002857885867424759956) (lf 70926084186217) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 13355835527) (lf 3422904347) (lf 1099011914909499570) (lf 13355835527)) (node (lf 12013756563) (lf 129207314800843) (lf 3482023) (lf 12013756563)) (node (lf 2214813711) (lf 1777753) (lf 3441003) (lf 2214813711)) (node (lf 15906218125) (lf 66527500754985) (lf 1884262) (lf 15906218125))) (node (node (lf 11476770955) (lf 16980091037) (lf 139104664330421) (lf 11476770955)) (node (lf 5838659603) (lf 113813078204559) (lf 3457327) (lf 5838659603)) (node (lf 10805780625) (lf 121510733439179) (lf 3408249) (lf 10805780625)) (node (lf 16174686377) (lf 58830516477995) (lf 16174686377) (lf 16174686377))) (node (node (lf 112711552868493) (lf 56630151028807) (lf 136905574121656) (lf 112711552868493)) (node (lf 119309428007061) (lf 133605092909203) (lf 3350935) (lf 119309428007061)) (node (lf 3825606697) (lf 1135028616763703500) (lf 113259361976336) (lf 3825606697)) (node (lf 7852204085) (lf 132507057873101) (lf 7852204085) (lf 7852204085))) (node (node (lf 97316511015049) (lf 15638012103) (lf 139104597278908) (lf 97316511015049)) (node (lf 85772310036618) (lf 16443416725) (lf 3473755) (lf 85772310036618)) (node (lf 876587) (lf 15705358563) (lf 131951865233436) (lf 876587)) (node (lf 170428060811286) (lf 16175169768) (lf 170428060811286) (lf 170428060811286))))) (node (node (node (node (lf 1138823) (lf 3825541145) (lf 1990771) (lf 1138823)) (node (lf 792721505079378060) (lf 1044953874296258696) (lf 8658067569) (lf 792721505079378060)) (node (lf 51131384602653) (lf 12617996333166656798742) (lf 3162467) (lf 51131384602653)) (node (lf 4094009387) (lf 1612345848116297766) (lf 136353267253326) (lf 4094009387))) (node (node (lf 92919001325703) (lf 1548349) (lf 68727597867061) (lf 92919001325703)) (node (lf 117108257235091) (lf 1053962173263995018) (lf 3440927) (lf 117108257235091)) (node (lf 1288081172622163982) (lf 119311441666201) (lf 3285391) (lf 1288081172622163982)) (node (lf 166029477330958) (lf 136904835915977) (lf 2064508) (lf 166029477330958))) (node (node (lf 11476885643) (lf 1548449) (lf 1135043461982617780) (lf 11476885643)) (node (lf 83573018345606) (lf 7583948817) (lf 3424567) (lf 83573018345606)) (node (lf 12081004712) (lf 120960977551514) (lf 3375485) (lf 12081004712)) (node (lf 434227) (lf 130307900334283) (lf 434227) (lf 434227))) (node (node (lf 139279) (lf 127007486189767) (lf 68727329235005) (lf 139279)) (node (lf 7969822186296669536392) (lf 5973385299) (lf 3244363) (lf 7969822186296669536392)) (node (lf 11342766217) (lf 6376087639) (lf 131951059927056) (lf 11342766217)) (node (lf 12148170901) (lf 139104396091565) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 1105927) (lf 16711622837) (lf 1666395090623021106) (lf 1105927)) (node (lf 10134659219) (lf 58829174300683) (lf 3195139) (lf 10134659219)) (node (lf 121508719730837) (lf 119311441649815) (lf 3408231) (lf 121508719730837)) (node (lf 12684992683) (lf 127558852821190) (lf 136353804124246) (lf 12684992683))) (node (node (lf 110512261243017) (lf 8389107757) (lf 136905641320629) (lf 110512261243017)) (node (lf 954862087250813074) (lf 15906480331) (lf 3277089) (lf 954862087250813074)) (node (lf 2214830105) (lf 1117012018962530504) (lf 3391859) (lf 2214830105)) (node (lf 3288670225) (lf 132506789159081) (lf 131957099724906) (lf 3288670225))) (node (node (lf 86321394720907) (lf 630857) (lf 13872528070710125068344) (lf 86321394720907)) (node (lf 84122774184073) (lf 12470512453668838203410) (lf 3359035) (lf 84122774184073)) (node (lf 319495) (lf 139103053766869) (lf 3359103) (lf 319495)) (node (lf 133602810945683) (lf 1062978719843958954) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 647183) (lf 118211393151111) (lf 14020102025498287898684) (lf 647183)) (node (lf 237595) (lf 14832804051) (lf 3342675) (lf 237595)) (node (lf 15637881001) (lf 778319) (lf 1245208) (lf 15637881001)) (node (lf 12685058197) (lf 1135037413930401964) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 13355786375) (lf 1116994424494424216) (lf 134156727894226) (lf 13355786375)) (node (lf 10403111059) (lf 113813212455051) (lf 3326211) (lf 10403111059)) (node (lf 8117414157133615939724) (lf 118761685926038) (lf 3309929) (lf 8117414157133615939724)) (node (lf 11879686285) (lf 127008761233574) (lf 131956025983066) (lf 11879686285))) (node (node (lf 2885804043) (lf 16980091061) (lf 139104933028053) (lf 2885804043)) (node (lf 5838675991) (lf 15906480269) (lf 3326245) (lf 5838675991)) (node (lf 88521223381137) (lf 12765570287955625000986) (lf 3309941) (lf 88521223381137)) (node (lf 16174686381) (lf 1117020816129196200) (lf 16174686381) (lf 16174686381))) (node (node (lf 112710479093899) (lf 1745101) (lf 136905641107641) (lf 112710479093899)) (node (lf 119307280507017) (lf 133605361361107) (lf 3506491) (lf 119307280507017)) (node (lf 1384489) (lf 139103053766813) (lf 3473791) (lf 1384489)) (node (lf 16241811602) (lf 68727060930605) (lf 16241811602) (lf 16241811602))) (node (node (lf 113259362508938) (lf 1035945575462789254) (lf 139104127525053) (lf 113259362508938)) (node (lf 745499) (lf 16443449557) (lf 3490135) (lf 745499)) (node (lf 368683) (lf 194621209362531) (lf 1277980) (lf 368683)) (node (lf 3825623063) (lf 62129722695729) (lf 3825623063) (lf 3825623063)))) (node (node (node (lf 11208417415) (lf 172627352502314) (lf 133605831098546) (lf 11208417415)) (node (lf 14161240211) (lf 120410416439435) (lf 3514795) (lf 14161240211)) (node (lf 2214780943) (lf 66526426882073) (lf 3457387) (lf 2214780943)) (node (lf 3288686631) (lf 13282196226605859799080) (lf 1917034) (lf 3288686631))) (node (node (lf 13624254603) (lf 139100905971869) (lf 1135043461982863572) (lf 13624254603)) (node (lf 188423) (lf 13893189830) (lf 3522863) (lf 188423)) (node (lf 160532187676712) (lf 120410684874907) (lf 3449251) (lf 160532187676712)) (node (lf 132503030800529) (lf 1630362445917470794) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 112711552966797) (lf 56630687948871) (lf 136905573990584) (lf 112711552966797)) (node (lf 119309428007049) (lf 981902380739747986) (lf 3547567) (lf 119309428007049)) (node (lf 7046832169) (lf 995415378645057692) (lf 119856431841296) (lf 7046832169)) (node (lf 7852236853) (lf 132507057873069) (lf 7852236853) (lf 7852236853))) (node (node (lf 97316510998665) (lf 13490512009) (lf 139104060407996) (lf 97316510998665)) (node (lf 119857237680274) (lf 9003002018649834406036) (lf 3490139) (lf 119857237680274)) (node (lf 7181000715) (lf 16242229475) (lf 1687630) (lf 7181000715)) (node (lf 170428060712982) (lf 132506990739632) (lf 170428060712982) (lf 170428060712982))))) (node (node (node (node (lf 1204359) (lf 8120639529) (lf 1666395641519816786) (lf 1204359)) (node (lf 792721505079378056) (lf 1663051) (lf 8658034801) (lf 792721505079378056)) (node (lf 103914386186389) (lf 12617996332616565440534) (lf 3309923) (lf 103914386186389)) (node (lf 4094042157) (lf 1612345848116068390) (lf 138552290541646) (lf 4094042157))) (node (node (lf 110511187370119) (lf 4094074909) (lf 13724936101522781667380) (lf 110511187370119)) (node (lf 99516339658901) (lf 1679437) (lf 3473695) (lf 99516339658901)) (node (lf 1288081172622131214) (lf 136903762043033) (lf 3375473) (lf 1288081172622131214)) (node (lf 166029074677774) (lf 136904835915945) (lf 128658296356966) (lf 166029074677774))) (node (node (lf 13624369291) (lf 1515697) (lf 2039929) (lf 13624369291)) (node (lf 117657878806662) (lf 1728595) (lf 3473719) (lf 117657878806662)) (node (lf 1368103) (lf 120410617757850) (lf 3391869) (lf 1368103)) (node (lf 7717953587) (lf 129758144512202) (lf 7717953587) (lf 7717953587))) (node (node (lf 5301739535) (lf 127008023060679) (lf 14020102025498824900700) (lf 5301739535)) (node (lf 7969822190145161576584) (lf 7852433491) (lf 3490127) (lf 7969822190145161576584)) (node (lf 15637749927) (lf 6376087631) (lf 113259898847256) (lf 15637749927)) (node (lf 16443154611) (lf 132507057627309) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 2617368583) (lf 12416524441) (lf 134706483716307) (lf 2617368583)) (node (lf 10403094675) (lf 12175256455500821782538) (lf 3227907) (lf 10403094675)) (node (lf 6936696433977169445004) (lf 118211661586583) (lf 3424615) (lf 6936696433977169445004)) (node (lf 11611234445) (lf 127558852821158) (lf 1785946) (lf 11611234445))) (node (node (lf 900812294115631238) (lf 8389107741) (lf 139104664576213) (lf 900812294115631238)) (node (lf 954862087519248530) (lf 13758980237) (lf 3178789) (lf 954862087519248530)) (node (lf 2214830097) (lf 977398781112287384) (lf 3424627) (lf 2214830097)) (node (lf 7583703081) (lf 136904835670185) (lf 136355683172466) (lf 7583703081))) (node (node (lf 95117487743115) (lf 178126521466952) (lf 13872528070709319761976) (lf 95117487743115)) (node (lf 101715094462613) (lf 120410953392339) (lf 3391803) (lf 101715094462613)) (node (lf 843815) (lf 121510733455517) (lf 3383707) (lf 843815)) (node (lf 12081062034) (lf 129207784521898) (lf 12081062034) (lf 12081062034))) (node (node (lf 113809185431691) (lf 127008023044231) (lf 139104664527069) (lf 113809185431691)) (node (lf 6107144219) (lf 16443416787) (lf 3408215) (lf 6107144219)) (node (lf 15637749897) (lf 1859683) (lf 136349643374616) (lf 15637749897)) (node (lf 16443220149) (lf 1135039063399170220) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 10134610055) (lf 4094058523) (lf 134156727894194) (lf 10134610055)) (node (lf 12013723795) (lf 129207314784459) (lf 3350935) (lf 12013723795)) (node (lf 8117414157133615890572) (lf 118761685827734) (lf 3359083) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 1908841) (lf 136354072559706) (lf 15906250925))) (node (node (lf 9597722763) (lf 12684992669) (lf 139104933028021) (lf 9597722763)) (node (lf 5838675991) (lf 1062970472097464460) (lf 3408175) (lf 5838675991)) (node (lf 10805813401) (lf 12765570287955624935450) (lf 3252619) (lf 10805813401)) (node (lf 132503030833297) (lf 1117024664621220008) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 95118293082253) (lf 14228750536) (lf 136904835801273) (lf 95118293082253)) (node (lf 101715094446217) (lf 133605361377491) (lf 3522875) (lf 101715094446217)) (node (lf 3288670247) (lf 139103053717661) (lf 3506559) (lf 3288670247)) (node (lf 1482805) (lf 13429788193594314162220) (lf 1482805) (lf 1482805))) (node (node (lf 113259362508934) (lf 7047028807) (lf 139104597410012) (lf 113259362508934)) (node (lf 120407060603027) (lf 16443482325) (lf 3539287) (lf 120407060603027)) (node (lf 7181017131) (lf 194621209395299) (lf 126454307012636) (lf 7181017131)) (node (lf 3422871575) (lf 13577380161132188991536) (lf 3422871575) (lf 3422871575)))) (node (node (node (lf 13355901063) (lf 172627352502298) (lf 2007157) (lf 13355901063)) (node (lf 14161436819) (lf 129206509461643) (lf 3547567) (lf 14161436819)) (node (lf 1812127759) (lf 136903762043093) (lf 3506539) (lf 1812127759)) (node (lf 2886000655) (lf 136905372803303) (lf 1966192) (lf 2886000655))) (node (node (lf 10403045515) (lf 1135011022027194524) (lf 1135043461982863540) (lf 10403045515)) (node (lf 712727) (lf 13893189774) (lf 3424565) (lf 712727)) (node (lf 1417385) (lf 120960977617098) (lf 3539321) (lf 1417385)) (node (lf 16174686353) (lf 1630362445917470762) (lf 16174686353) (lf 16174686353))) (node (node (lf 918828891648401546) (lf 12027664488512367419398) (lf 136904768684216) (lf 918828891648401546)) (node (lf 6789122479188201341064) (lf 1089988771796639890) (lf 3195205) (lf 6789122479188201341064)) (node (lf 7046897705) (lf 1135028616763703452) (lf 1179664) (lf 7046897705)) (node (lf 93091568025198314593337364) (lf 139104127639757) (lf 93091568025198314593337364) (lf 93091568025198314593337364))) (node (node (lf 6493974569610265067656) (lf 15638143177) (lf 1056863) (lf 6493974569610265067656)) (node (lf 119857237680266) (lf 1761367) (lf 3539291) (lf 119857237680266)) (node (lf 129204227498123) (lf 16242262243) (lf 126457662455886) (lf 129204227498123)) (node (lf 170427658059798) (lf 16175169712) (lf 170427658059798) (lf 170427658059798))))) (node (node (node (node (lf 1204363) (lf 8120639513) (lf 1666395641519816754) (lf 1204363)) (node (lf 792721505079361672) (lf 58829979639883) (lf 3162371) (lf 792721505079361672)) (node (lf 103914386137229) (lf 119311441748167) (lf 3342691) (lf 103914386137229)) (node (lf 7315267629) (lf 1612345298024710182) (lf 119861129461846) (lf 7315267629))) (node (node (lf 92919001391241) (lf 8389107765) (lf 139104933028083) (lf 92919001391241)) (node (lf 117108525703317) (lf 7315497035) (lf 3490079) (lf 117108525703317)) (node (lf 1288081172219478030) (lf 136903762026649) (lf 3482023) (lf 1288081172219478030)) (node (lf 1450033) (lf 136905372803273) (lf 131956831289446) (lf 1450033))) (node (node (lf 13624500363) (lf 1450145) (lf 13872528070710125199448) (lf 13624500363)) (node (lf 1253401) (lf 63228026216531) (lf 3506487) (lf 1253401)) (node (lf 335911) (lf 1810525) (lf 3416479) (lf 335911)) (node (lf 417811) (lf 129758144512170) (lf 417811) (lf 417811))) (node (node (lf 122891) (lf 118210990497927) (lf 14020102025498824900668) (lf 122891)) (node (lf 7969822190145161560200) (lf 7852466261) (lf 3162451) (lf 7969822190145161560200)) (node (lf 11879653513) (lf 778331) (lf 117657945423896) (lf 11879653513)) (node (lf 12416622741) (lf 139104127393965) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 9597689991) (lf 16711622825) (lf 134706483716275) (lf 9597689991)) (node (lf 12013707411) (lf 120410416455883) (lf 3260675) (lf 12013707411)) (node (lf 8117288054694580748428) (lf 118761685926086) (lf 3457383) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 1044962122311188646) (lf 126458467762266) (lf 15906218155))) (node (node (lf 900812294652502150) (lf 11658900734476825231388) (lf 139104664576181) (lf 900812294652502150)) (node (lf 1237015) (lf 15906611405) (lf 3260709) (lf 1237015)) (node (lf 2214797329) (lf 1117012018828214424) (lf 3506547) (lf 2214797329)) (node (lf 7583703057) (lf 1117024664621465800) (lf 7583703057) (lf 7583703057))) (node (node (lf 112709673787531) (lf 1679561) (lf 136905641238745) (lf 112709673787531)) (node (lf 119307280507029) (lf 133605092925651) (lf 3440955) (lf 119307280507029)) (node (lf 11275657350) (lf 139103053766861) (lf 3408255) (lf 11275657350)) (node (lf 16241819827) (lf 1941613) (lf 16241819827) (lf 16241819827))) (node (node (lf 113809185431687) (lf 963883583378350214) (lf 139104664527037) (lf 113809185431687)) (node (lf 221203) (lf 14295916693) (lf 3424599) (lf 221203)) (node (lf 8560118009301034123400) (lf 63229100089443) (lf 113260167282716) (lf 8560118009301034123400)) (node (lf 16443154581) (lf 1974385) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 11208351879) (lf 4093992987) (lf 134156727763122) (lf 11208351879)) (node (lf 14161207443) (lf 129206375243915) (lf 3449251) (lf 14161207443)) (node (lf 2214813719) (lf 118211594469526) (lf 3391851) (lf 2214813719)) (node (lf 15906349229) (lf 66528037642343) (lf 138553095848026) (lf 15906349229))) (node (node (lf 10403029131) (lf 16980091053) (lf 136905641074869) (lf 10403029131)) (node (lf 188435) (lf 12322848423038629232654) (lf 3440943) (lf 188435)) (node (lf 10805813393) (lf 12765570287405265141786) (lf 3375481) (lf 10805813393)) (node (lf 11879653521) (lf 1925227) (lf 11879653521) (lf 11879653521))) (node (node (lf 112710479126669) (lf 1630279) (lf 136905574121688) (lf 112710479126669)) (node (lf 119307280490633) (lf 120410953375891) (lf 3309885) (lf 119307280490633)) (node (lf 3825541159) (lf 139103053652125) (lf 3539327) (lf 3825541159)) (node (lf 4094107701) (lf 139104396091627) (lf 4094107701) (lf 4094107701))) (node (node (lf 113259295359110) (lf 14564270279) (lf 139104597409980) (lf 113259295359110)) (node (lf 120407060603019) (lf 14832803989) (lf 3391835) (lf 120407060603019)) (node (lf 352267) (lf 133606435250403) (lf 128653330300956) (lf 352267)) (node (lf 170428060811302) (lf 132507057856689) (lf 170428060811302) (lf 170428060811302)))) (node (node (node (lf 13356032135) (lf 172627352436762) (lf 68727597867123) (lf 13356032135)) (node (lf 1220629) (lf 129207314768011) (lf 3383707) (lf 1220629)) (node (lf 1288047087359016974) (lf 119311441764505) (lf 3539307) (lf 1288047087359016974)) (node (lf 166029477363750) (lf 132506789404873) (lf 1982578) (lf 166029477363750))) (node (node (lf 11476787339) (lf 1548473) (lf 1117027414004367540) (lf 11476787339)) (node (lf 118207768879251) (lf 13893157006) (lf 3359031) (lf 118207768879251)) (node (lf 1482921) (lf 990912328639266970) (lf 3187075) (lf 1482921)) (node (lf 1080961228892078224) (lf 1630362445917274154) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 918828892453707914) (lf 12027736546106405347334) (lf 2072701) (lf 918828892453707914)) (node (lf 7969714099905612644488) (lf 1089990970819895442) (lf 3293509) (lf 7969714099905612644488)) (node (lf 11879653543) (lf 1135028616763637916) (lf 126453501706256) (lf 11879653543)) (node (lf 12416622771) (lf 139104127639725) (lf 12416622771) (lf 12416622771))) (node (node (lf 720655664502898824) (lf 14564270217) (lf 25636634718) (lf 720655664502898824)) (node (lf 119857170497674) (lf 12617996333166656897094) (lf 3318163) (lf 119857170497674)) (node (lf 11544125578) (lf 1892455) (lf 131955220676686) (lf 11544125578)) (node (lf 1515577) (lf 16175136944) (lf 1515577) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15722d7c2d5061d 0x18c0d045b1835e 0x14262a685088b67 0x14342dac53b096d) (w 0x16e601f82bc8b6f 0x16ee2cc83970b41 0x1c22dec0f30241 0x5415f45bf807e)) (q (w 0x170e1bb838a8b83 0x111a2e2c32304a9 0x3cc2c745c7872e 0x127c2a5847e8b93) (w 0x172e2a68536893f 0x152a2e6c0610579 0x1534265454b8a9a 0x173e24c850e8997))) (q (q (w 0x11fc2a5c54b0a6d 0x172c25f45c78b8e 0x174614c833c8b97 0xaea2e9c2570575) (w 0x5941da45d584d2 0x176602082be8baf 0xaf22edc29304a9 0xa4415e45dd807a)) (q (w 0x178624e84a88bbf 0x67a2f1c06f057d 0x155423f45e5829a 0x11fc24e85568aab) (w 0x149c25244a98952 0x30418a45e78972 0x17ae07981228bd3 0x16322f6c03d0685)))) (q (q (q (w 0x5e40d045ef86ce 0x161c134858e8be3 0x17d60f484428be7 0x7322fbc5e70245) (w 0xf5c1fc45f983be 0x17f611c81128bf7 0x105a2ffc32508b9 0xf5c1e24601884e)) (q (w 0x139628084e48c07 0x134a24bc4970985 0x151c26646058936 0x13ea304c4a10c0f) (w 0x154423f46058c0a 0xd3c14783428aa3 0x171618f85c48c17 0x3ea306c4990971))) (q (q (w 0x12fa07dc0fd000e 0x172c0fd40fd8a9a 0x183e0e0821c897f 0x13ba308c49b098d) (w 0x184e25184ef8a76 0x125c25146158606 0x12e429385528c2f 0x18660d184b988fe)) (q (w 0x68c25dc49d0975 0x18761a782548c37 0x129a2a2c5470a89 0xc9422d449b8936) (w 0x4ec24a84b2894f 0x12ce213845a892b 0x7f410e86070981 0x188621384148c3f))))) (q (q (q (q (w 0x13da311c377078d 0x13b627686258a8e 0xafa313c269057d 0x109c22b462984c2) (w 0x18b624085a08c57 0xff2317c4850b41 0x16d4261463187c2 0xbdc08580ac8987)) (q (w 0x104038410b83d6 0xcf20f5c2bf0576 0xda42c445b58536 0x167c1b7859a8c67) (w 0x18de0f180ac8c6b 0x18e60d185e70249 0xb4618f82d10625 0x18ee0af816507fd))) (q (q (w 0x167231ec4a90249 0x9f41ff462f8c5e 0x1141e4837c8c7f 0x168c1a4858c8c83) (w 0x65c1e446438ae6 0x153428a46458316 0x191e1ca83fe8a2b 0x19261168179043d)) (q (w 0x84e09e81410425 0x14a2325c53b0a59 0xf3c1fd45298a9a 0x193613582be8a9b) (w 0x163a327c2cd0621 0x14542a14651829a 0x151c26045158776 0x9ac16046538a56)))) (q (q (q (w 0x195e29b844c8cab 0x14e232cc01d057d 0x119622484650a8a 0x14e60d284c303ed) (w 0x121a32dc4c30349 0x4ec00084ad0a7e 0x197e2a3852a8cbb 0x194e203865303f1)) (q (w 0x692330c3fd0b39 0xf3c1fc466382f2 0x199e103856a8ccb 0x2334c27f0059) (w 0xaf2243c489090e 0x107c20444898536 0x7ec2e5844c8cd7 0x19b62a384b48b97))) (q (q (w 0x72411044cd899a 0x127624e84d48cdf 0x874265c4cb0a85 0x126624c84c489ab) (w 0xb0226ac4d508d1 0xa6415e46718532 0xfc02083cc8ce7 0x195e1cb86568ceb)) (q (w 0xf1a33bc3970899 0xdac2bd467987ae 0x19f62f782990cf7 0xcf41a5c34b0c39) (w 0x19fe13082ba8c3b 0xc462e280bf0621 0x4ec273853f0959 0x14ae336852a89cf)))))) (q (q (q (q (q (w 0x146a340c41d08f1 0x1a1626886838a4e 0x167c0bc866f0782 0x11ec0f684748cdf) (w 0x126624c850e8d0f 0x87a287c179077d 0x145a342c3bf0d0a 0x1a2e26086898a8e)) (q (w 0x1462346c263057d 0x86a296c52d0a76 0xe7c1fc468f893a 0x145e33685168d23) (w 0x11ea336c3c10342 0x107c2c2469385ea 0x1a5e1ca844c8d2b 0x19da34cc43308f1))) (q (q (w 0xf44235467788fa 0x1a7616a83448d37 0xc5a286c53b0a19 0x95234fc01b003e) (w 0x9dc18946a185e2 0xeca352c2710d47 0x1a9e1fc83fd02d2 0x1aa612a82f10681)) (q (w 0x952261c4c3033d 0xaa41a046ab84ee 0x11740f484408d5b 0x12640fd46af88ae) (w 0x5ac1d84499870a 0x11aa358c45708b6 0x197228ac47d0a2a 0x110a359c1c3038e)))) (q (q (q (w 0x43235ac47103da 0x116235bc051046a 0xbcc23a46b9872a 0x130e26181fc8d77) (w 0xd7a35ec27704dd 0xc4a1aec35d04a6 0x17142f4435f85aa 0x1afe17a84128bd3)) (q (w 0xaea360c2d30682 0x5ac22d46c38532 0x1a8c18b46c588ae 0x1ab635683448d47) (w 0x112a2a3c5470941 0x107c2a5c47f0a96 0x1b26312854e8d8f 0x87a365c3770825))) (q (q (w 0x185c09246cd8c12 0xabc1f546cf83f2 0x1b4e0dc83fa8da3 0x1b56009827b005d) (w 0x13da36bc39d07fd 0x69c32344f78a8e 0xfe40ca86d08a8f 0x14042aa46d987fe)) (q (w 0x149c27c46db89f6 0x3ac090451b8a36 0x20c007802e8a4f 0x9a418b400f810e) (w 0xafc00b81ea8dbb 0x177602285dc8dbf 0x13ca370c3dd0789 0x185c0fc46118c22))))) (q (q (q (q (w 0x185630a81208c2f 0x11fa371c4a90b79 0x8406e454f8a9e 0x13ce28084f28dcb) (w 0x155a2a9c55308fd 0x11fc11086e7893a 0x874265846a8dd3 0x136c26446eb845a)) (q (w 0x11fc0fc85570993 0xc3c00e831289b7 0xaf400c82ba8ddb 0x1bc626481fc8ddf) (w 0x9c63768271061d 0x1bce15d86ef04e5 0xe0237ac0bd0241 0x58422e4397872e))) (q (q (w 0x9ba37bc3a5071a 0x1be61c5838d003e 0x175e1c585d70725 0xf2237dc42708e9) (w 0x3cc11046fd8b72 0x1c0614886f28dff 0x932381c0f30669 0xa5419e44df89be)) (q (w 0x106c0f284428e0b 0x6241fe47078826 0x1c2e1ca83f88e13 0x11fa27dc50109f5) (w 0x1c241e445018dce 0x1c3605e81f88dcf 0x872387c0a705f5 0x11c15045018a02)))) (q (q (q (w 0x1bf2150c3c7078a 0xa6437946fd853a 0x11fc36483328e23 0x1c4e134830e8d93) (w 0x18da38ac39d07f1 0xbd435a4637811e 0xb4605f82d08d6b 0x22dec3670b79)) (q (w 0x124c00044918922 0x122e24580008927 0x2246c48d0001 0x12b409d4001891e) (w 0x12b6257813a891f 0x77209dc4b10275 0x137412641dd897a 0x11fe2ab847e849b))) (q (q (w 0x140a0eec53b03b9 0x150424544af8a7e 0x9362a0824c8917 0x2246c5350919) (w 0x148c25640018a46 0x124627f8490895b 0x124a258c4ff09bd 0xda437a449389b2)) (q (w 0x13660218640897b 0xb6e16d809d0829 0x1a9a26ec2af07f9 0x3ac10e44df87c2) (w 0x140e26481f889ff 0x106a291c2eb0d7d 0xa8a29ac41505da 0xafc15d82a38082))))))) (q (q (q (q (q (q (w 0xffc0ca83ea8a77 0x1b7c1c8453f87f2 0x12a625481208a83 0x7042abc2c5082d) (w 0x1afe265821e8c83 0xff236cc39d0db1 0x63c1f646df87b6 0x144e25885128deb)) (q (w 0x10fa38bc41d08b5 0x234055471983da 0xc5a055c1150226 0x1c6423d471b8032) (w 0xd5c12a471988ea 0xb3c387471d86aa 0x1254290470f885a 0x148617886ba892b))) (q (q (w 0xc54187809705bd 0xe7c1c546bb84ca 0x9e41fc471f84ca 0x1c8e13283148e43) (w 0x1c1a392c1bd07fd 0xddc1e2472786ee 0x11340ec84248e53 0x10b416784128e57)) (q (w 0x111e39584468e5b 0xb22395c42f0829 0x22620384050112 0xb261ec82950789) (w 0x922397c2310285 0x9941874731837a 0x13560e484d48e67 0xd2a39ac18b02fd)))) (q (q (q (w 0x3dc34e473784ca 0xe4c13c838c8e73 0x1cf61ca87248e77 0xddc39482a90541) (w 0x1d0613683148e7f 0x17ea390c721061d 0xf5c390874384fa 0xa8420684768e43)) (q (w 0xd0c04d82dc8543 0x105c074860e85bb 0x94435d460f8682 0x15361ca854c8d77) (w 0x1c623a2c2c50811 0x22c056471987c2 0x952045c0e501ce 0x1bd23a3c351069a))) (q (q (w 0x1bd61e283cd055e 0x53a3a4c1bd07f9 0x7e1c6838b003e 0xf641e2474b8dee) (w 0x1d3e1d382548e9b 0xc7412a47518d5e 0xc9c12a47538642 0xbd435743278652)) (q (w 0xb7616e833c8eab 0x11ea3abc21108b9 0xa5437047598472 0x1d6e03080808dc3) (w 0x11ea3aec02701c9 0xddc3a543e787ce 0x1d7e05881208e97 0x1d8615782ab0679))))) (q (q (q (q (w 0x11da3b1c05500f9 0xb6c209476587c6 0x174e14285d285b7 0x1bca3b3c41d08b1) (w 0x1742379c2bb04ee 0xa3c2ea476985d2 0x1db614782dc8ed7 0x5fa125c24b04bd)) (q (w 0xdbc1c0425f831e 0x10de21b845a8edf 0x170613585c10629 0x1ac612884330d61) (w 0xaea3b8c3df08ed 0xbb42e847738536 0x94c3b642ed85ea 0x1dd63a383428edb))) (q (q (w 0xa743bbc5b90799 0x1da617887688ef3 0x1d323bdc2630575 0x934270474d8522) (w 0x1df6128835a849b 0x5261cc81490705 0x53a3bfc0bd0249 0xaa43504781802e)) (q (w 0x1e1614e82bc8f07 0x1c023a5c39d0e95 0x148412a4701849e 0xafa290c3d70e86) (w 0xa8e13485d50546 0xcae12782530655 0xb023c3c1e10399 0xe843694789850a)))) (q (q (q (w 0x1e2e1eb83fc8da7 0x14fa258c4b10a65 0x95c1478381072a 0xf0229fc2bf057a) (w 0x25c389417b82f6 0x1b723c6c269062a 0x175a3c7c09b0126 0x14ba3c8c38b04fa)) (q (w 0x94c38c452f89e6 0x1e4e31d838c8e33 0xc023cac15f029d 0xb1c17f4797858e) (w 0x195e24f865685ff 0xc3a302c605043d 0x1e6e16a879984c2 0x11da3cec43508b5))) (q (q (w 0x2c4367479f886a 0x1e8621784788d9f 0x87a3d1c42f08ed 0xabc1fc47a5893a) (w 0x83c22e47a784aa 0x1eae0ca84768f53 0x1164220c2f30881 0xab6156805c8f5b)) (q (w 0x175a3d7c0ed0665 0x25c00445d786ee 0x8b423547b18036 0x3bc07884928f67) (w 0x1a661aa86988f6b 0x104a3cac0170f29 0xddc3dbc2f305d2 0xd0c04d833c8f73)))))) (q (q (q (q (q (w 0x111e25884468f77 0x236089808d0229 0x21c0b68281001d 0x6440ca847a8963) (w 0x1efe13e82548f7b 0x5fa3e0c26304a9 0xde422183c90282 0x13523e1c41b082e)) (q (w 0x8b43e1859f083e 0x1eec1a3834b0b46 0xc9414787610b42 0x1c23e85c5063e) (w 0x9843c7809901d2 0x24c189867b062e 0x3d42b9863305ae 0x173408f44d58bde))) (q (q (w 0x19ec10e84d30936 0x11a40b886be823f 0x17361bc841d0792 0x7242cf841b082e) (w 0xd2c2d1822d023e 0xa3c3b087bb068e 0x1e3c04c80e908fa 0xb5c049831704c2)) (q (w 0x3d42b986330cf6 0x18d4337411f8bde 0x1eec2cd8417050a 0x954178876905e6) (w 0x15ac058812b023e 0x264074857309aa 0x1e3c2cc831301ea 0xb5c049831704c2)))) (q (q (q (w 0x47e319867b0bde 0x13562ee80710579 0x1a6a337c0930011 0x132e11686490996) (w 0xd022f1c26b0bc5 0xa3c15d46498696 0x1afe3aa84568d37 0x223aac5dd067d)) (q (w 0x19ec319826b0ef2 0xb5c16a837b0d86 0x17bc33d86330f77 0x1b0c130861c8f87) (w 0x19ec319867d0f76 0xaec33d47bb8bde 0xc3c3d883148f8b 0xe540a285ca8f63))) (q (q (w 0x1a5a2e5c38b0726 0x1a7c07e83910a6e 0x70404a800903f2 0x81c2e5837d082e) (w 0xbcc18e856b0b42 0x2bc361847d063e 0x9a438987730632 0x19ec31986dd0bde)) (q (w 0x112c0a284be8b97 0x9f42d08391040e 0xa3c20e82550ea6 0x2bc23e869d082e) (w 0x15ac04a878f0632 0xafc00a8009017e 0x9a438987730b96 0x19ec31986dd0bde))))) (q (q (q (q (w 0x9f43b582548897 0x172c225837d0716 0x18cc13487130d86 0x7ea225c5ef0cf6) (w 0x14f426484bf829a 0x166423e8395089a 0x167229ec5a10632 0xeec33b83cf07f2)) (q (w 0x131407e86830a6e 0x166431a853d097e 0xc64361859b0896 0x16841038285015e) (w 0x17142b583170ea6 0x17bc33d87c5051e 0x2207ec633061e 0x106c15f8095002a))) (q (q (w 0xc5c1bc877301fa 0x17bc33d86330d86 0x8b42e640fd8896 0x2404c841b082e) (w 0xd1c3a385dd0ae6 0x187419e80e90b46 0x11f414786ad0ec2 0x3f4130826b0896)) (q (w 0x12fe2f786330cf6 0x10c1e483cf0dd5 0x15cc04981c10012 0xd34189841701d2) (w 0xbb434e85a3068e 0x19f43dd85d10ed2 0x17bc135844b08fa 0x3f413084bf04aa)))) (q (q (q (w 0x22176c6330cf6 0x148c18980950b6a 0xbb41bc87b70a6a 0x112c2f784bf04aa) (w 0x19ec07e826104d6 0x14fc2ce42ed8c66 0x145426883d10b9e 0x3ac0e4822d043a)) (q (w 0x166c2cf85ef0cf6 0xae42d185990c6a 0x15cc0498345050a 0xd2c178834d0626) (w 0x112c1768261068e 0x19ec07e826b0012 0xd0225fc6330bde 0x242f784bf023e))) (q (q (w 0x19ec31980fd04d6 0x11a41168572897f 0x1d5428ac347069a 0xa6c30e85a308fa) (w 0x18cc33d8261097e 0xe0428585450bde 0x95c1768635072a 0x1c5c225859901fa)) (q (w 0x14f6319831d08ba 0x3ac19f834d0ae5 0x118410f453f81d2 0x1a24288849d077a) (w 0xe541c081790a16 0x1afc3aa44618b32 0xa6c30e831d05da 0x18cc33d80fd04c2)))))))) (q (q (q (q (q (q (q (w 0x2a22dac4bf0bde 0xbec07b81e7019a 0x142c2a28515067e 0xe5422884610702) (w 0x11f429e853f0b6a 0xbb431a859b04ae 0x168c003844b0b32 0x98425f829b0c3a)) (q (w 0xc4c2f7867b01fa 0x139a054c633063a 0x2240ba81c50732 0x14a410f821d0702) (w 0x150c116849d0a12 0xd3428a85730a92 0x17bc198836908fa 0x16843aa841f05c2))) (q (q (w 0x18742d1853f0152 0x166c31a84bf0536 0x95c22585990bde 0x18cc33d80fd04c2) (w 0x19ba044c2ed0b3e 0xf341a283130086 0x17bc044867d0ed2 0x19ec31980fd04d6)) (q (w 0x22622582ed06f6 0xd142ee811f0011 0x22412a828f04d6 0x17bc31980fd04c2) (w 0xcec15d40898cf6 0x18cc18385ef0cf6 0x19f41a140a98112 0x1a6c3a940fd8bde)))) (q (q (q (w 0xc1c2f7867b0f22 0x47e1f780890c66 0x22418387730cf5 0x19b20bac6330bde) (w 0x16c415d828502f2 0x19ec0ba800900de 0x18d42cd830705ae 0xb541be811f0b32)) (q (w 0x3f431985ef0112 0x19ec15f80610152 0x2a60448633060e 0x11e207ec6650775) (w 0x107c2d1863f0482 0x14643258405083a 0x1d4c2d0859f058a 0x95438f85990c6a))) (q (q (w 0x1674166867b051e 0x22416a837d0152 0x3f433e86330bde 0x1c7c13e85990c6a) (w 0xa3c2cd837d04aa 0x167416a82850cfa 0x19ec2f782cd0152 0xc1c15d80890c66)) (q (w 0x2a631980890cf6 0x170415e85ed0011 0x17bc04482d70cf6 0x2207ec0a90c66) (w 0x2a407e829b0b82 0x17bc04482d70cf6 0x16c433040a98c66 0x144425d81a3034e))))) (q (q (q (q (w 0x954157814d070e 0x95c130806100da 0x1bbc15d82bd0012 0x17542cc82cd05ae) (w 0x22405483390cf6 0x1f0c31a86330bde 0x19ec2ea859905aa 0x17bc04480a90672)) (q (w 0x25400440898c66 0x104c0f281cc8153 0x1a9418b40fd8836 0x5d6161855c823f) (w 0x106a0e2c2d50835 0x87e16a841303ca 0x106a0c1c1830cb9 0x87e16a821f039a))) (q (q (w 0x53a161c6ad0d51 0x5961c5839302ca 0xb0e18986a30585 0xf12170c4cd0435) (w 0xe4a12fc3cd04be 0x95c1c342ed84d2 0xe6613282548677 0xd6a1ddc26902c9)) (q (w 0x101623c8477055e 0x67a126c24d04b9 0x7240fb425d8976 0x118618382be8897) (w 0xc5223ec2690721 0xdc225fc27d04f2 0x1a2428544cd829a 0xd0c15783ca89cf)))) (q (q (q (w 0xb840d243cb852a 0x5c00c839285c3 0x142e0a685988a13 0x145612a82d30c91) (w 0x14a60e182270435 0xfe2139c27704e5 0x17e422d453d874e 0x17e43df84588a7f)) (q (w 0x104c04e853f0a93 0x11da2dac427082a 0x16d22e5c3dd0f0e 0x2742e5853f0f6e) (w 0x16d621384150826 0x1054209809d0a91 0xaac1e645498f6e 0xc1c13745cb878e))) (q (q (w 0x5fc001877902ca 0x4fc12783d90762 0x2742e581cd0282 0xf1414b817e84df) (w 0x17e40a0845904de 0x2742a485cb039a 0x1562137c4150826 0x18f2183c06b00c6)) (q (w 0x2f4180454980d6 0x156602b80868603 0x15e22b7c0eb0add 0xf6c1e345cd81d6) (w 0x274137853e8bdb 0x11fa137c4150826 0xddc1c9453f8d1e 0x18761bb838c8bdf)))))) (q (q (q (q (q (w 0x10fa1c9c2570725 0x9406f46338d26 0x10f6319843c8c6b 0xeca02cc059010d) (w 0x141c1b944bf897e 0x47e16c811e8c67 0x1986105820f0285 0x1602332c4510801)) (q (w 0x109c23b45818d2a 0xfa615783e88cdb 0x16722abc41d0aad 0x11e20bac57b02ea) (w 0x1e4a1f4c47707d2 0xa406f466f8756 0x92233dc1390cef 0xfea33ec16102be))) (q (q (w 0x11407c468f873a 0x3e61eb8476808b 0xef2349c2870669 0x9dc2e1469582f2) (w 0xed400f469784fa 0xe8c12a469b827a 0x1a9631685a28d3f 0x15aa354c19707f9)) (q (w 0x74218dc5a10636 0x7460f28411013a 0x102a18dc31b0b11 0x104616387970a5e) (w 0x1d7a297c3a907fd 0x82c0a146bf8256 0xc3c13c845c8dd7 0x1d5613d802c8e2f)))) (q (q (q (w 0x39a3afc3dd08f5 0x10e412a4761814a 0xab601d82ac8ed3 0xc02381c3670e05) (w 0xd8c3cb430186d2 0x1c3e18f870e8ed7 0x1dfa1b3c3670bd5 0xc8438b436986d2)) (q (w 0x132e24184ca8bd7 0x1b1a242c4850b8d 0xc03a44818902 0xd54387407380e6) (w 0xbfe1b182fe80eb 0x171e29a84430829 0xe0a363c0150e35 0x96c1c2470f86de))) (q (q (w 0xe3439d83b48e2f 0xf14023817e8e37 0x6240bf477f878e 0x1e3e3118729008e) (w 0x1e461e385cb07d9 0x167c2c6876b0b11 0x1e5e04980c28f27 0xf0202fc2b300bd)) (q (w 0x10f43b2451b8a36 0x2cc3b5443d87c6 0x1eee16a86ec8167 0xc4c18b82770d41) (w 0x10cc178845a8f7f 0x1f161f283fc8f87 0x11a6199855708d1 0x155424f84fb0a86))))) (q (q (q (q (w 0x1f1e0dc83fe8aaf 0xffa3e4c1b907f9 0x1f360dc87cb8742 0xe9422c844108b9) (w 0x83c22c4441841e 0x1f460e481f88f9f 0x1f3e22c87cf0dd5 0x9323e9c14d0af9)) (q (w 0x6e4297424d85ca 0x10cc31882548fab 0xf843e182548faf 0xe9c3eb847708f2) (w 0xfdc22c47c387fe 0x3ac2b847d788ee 0x1f6e09183670fb3 0x101a3ebc7d70f85))) (q (q (w 0x7241b786950a5a 0x1f761ce801e8a5b 0x14ae203852b033d 0x1f543eb84350285) (w 0x1d9a3e1c7c30366 0x50a3b3c407072a 0x1f0c3eac233046e 0x101c32584a28faf)) (q (w 0x5e407585768fbf 0x1284303821b043a 0x11bc20047db8fb6 0x6e43e183a908b2) (w 0x109c22c47c38fae 0x1a160bc86848faf 0x1f862bd82870b19 0x11da3ecc0f30fb1)))) (q (q (q (w 0x1a2c0fb47e388a2 0x50a345c14d0d2a 0x1f0c105820f07c6 0x7241b7868a8fcb) (w 0xa9c17285128d17 0x101c13a815b0736 0xe0c1c383c10816 0xdbc0bc868b033e)) (q (w 0x131434185cf0c1a 0x7240fb84c10cbe 0x19843e1439b829a 0x19860d983fc8a27) (w 0x159e05e80b10acd 0x6cc3e1866508ed 0x144e3f28513046e 0x17224cc14d0931))) (q (q (w 0x17608a8111006e 0xd9a097c12f0ab9 0xefa332c1a10bce 0x1992345c3cf050a) (w 0x97423f466580c6 0xb0e16a82c284bb 0x7ea3e1c4830aa5 0xcc0c147e5817a)) (q (w 0x922019c1a3033e 0x3ac35f418383fe 0x1f9e0548312833f 0xfb23f4c1c703f9) (w 0x76409d43ed8566 0x30400447eb82ae 0x1ea23f7c0bf0fdb 0x1ac2bd47f1874a))))))) (q (q (q (q (q (q (w 0x1fd6179843a8fe7 0x444086805706b1 0x17c40a685a48fef 0xf4434a45a58346) (w 0x1fe600381cc8d2b 0xdca19ac6050669 0x57c00f46058a0a 0x1ff607884868ff7)) (q (w 0x11fa3ffc39d08b1 0xa441e447a58f4a 0x1894234480187b2 0x82c22d44698a8a) (w 0x2ec24348038856 0x201e1d583fe900b 0x952404c01d0189 0x1d7c12a480b900e))) (q (q (w 0x7840f28478901b 0x1d1620e8744901f 0x97a408c42708f1 0x9523bbc2990eee) (w 0x204e1fe863f055e 0x7da40ac3f7003d 0x7f240bc205028e 0x1ff240cc1a5023a)) (q (w 0x206e24787fd81de 0x2064115814b028e 0x12ec374821b0a52 0x14a623f849d0992) (w 0x1aca402c0b71009 0x5cc0bb814b028e 0x207e0d986de903b 0x16d229fc1790a7d)))) (q (q (q (w 0x1084203482186ee 0x1086282813b06e2 0x11e23e7c3a50f9d 0x19c24848238696) (w 0xbc4409482580d2 0x209e1be838c9027 0xf22414c5e70341 0x1d3a0cac189032a)) (q (w 0x1d3e1fe83ff07ca 0x1f5c408827d0e39 0x5a42fd482b8966 0x11341738424905b) (w 0x12541ea42e78892 0x109613b839087ab 0xe02226c43507d1 0x1ac1b3425984b2))) (q (q (w 0x1256143850e8703 0x143e09285e70349 0x14ba2f3c5e10979 0x64434741bb8376) (w 0xa04016468f832e 0x20c6241859c905f 0x1164178827d0659 0x1ac092483388b6)) (q (w 0x18660a68618906b 0x50a340c6810811 0x18da1d6c255075a 0x704280463785f2) (w 0x20e61ce845c906f 0x44a2c3c0bd0b0d 0x354043483b80aa 0x20fe0f28142907b))))) (q (q (q (q (w 0x2106001800501fd 0x8ee052823b0221 0x7f2421c01b01c9 0x724280465b8cb6) (w 0x211e0cc83fc908b 0x1c5a424c02701b9 0xb1c2054717829a 0x10ac22c484b8392)) (q (w 0x1bfe0bc86fe909b 0x146e0bc851b0e05 0x1c3a427c1890285 0x8dc21e4851829a) (w 0x214e0d98142887b 0x21560a0823307d1 0x20a38dc14f0e35 0x5e42d5407780ee))) (q (q (w 0xb860bc82e08b57 0x1b4a42bc12d0ae5 0x3cc2ca485987ae 0x21760d8814290b7) (w 0x217e09b81b10491 0x10f2430c2350e5d 0xf5c3bf443d8282 0xec619083b090c7)) (q (w 0x165a42fc23510bd 0x1b415f486581e6 0x18c079855a90cf 0x186a090c1250242) (w 0x6cc200461b834e 0x1eac1f4486987c6 0x1dc611b877087d3 0x1af23d5c1370221)))) (q (q (q (w 0x92200ec01d0616 0x15c235ec13510c2 0x6822dec5270b7a 0x1bd416e45f78bee) (w 0x17a435c253052a 0x6641f6405f8332 0x21760db885c87db 0x110221ec5130879)) (q (w 0xdac2a44441827e 0xd961b2869286d7 0x1d3a1b1c3630821 0xb2443541b5836a) (w 0x63e0c781428823 0xd2c23c87190ed1 0xf461e8859a8a93 0x1582349c6730af5))) (q (q (w 0x15860bc85ab035e 0x1e422d5c12b0a4d 0xaf40ba4769832e 0x215e42b855c8f23) (w 0x15ca435c5b10b39 0xb5419e486d8256 0x13fe11684fe90df 0x1bfa399c73304a9)) (q (w 0x3b41b248718382 0x21d617a841690e7 0x1dd23c2c06d0f09 0x182c12a487781ee) (w 0x4cc06e487984c2 0xb3c20b487b8142 0x21fe099810c90fb 0x372440c3530681)))))) (q (q (q (q (q (w 0x16e2334c0e10cd2 0x137c12a45b9808e 0x93c15586a689bf 0x17d2155c53b0576) (w 0x26c20d453b85ea 0x148c1ac45f58132 0x21f6216887c9107 0x176613085d90575)) (q (w 0x147a3c6c78d0011 0x440a745038a06 0xe7c1c882830c76 0x175415482a28023) (w 0x18ee2e080c28507 0x14ba442c3990b5d 0x1f741ce838d02be 0xfb61f683c88fbb))) (q (q (w 0xc52443c6db06c9 0xcca00cc019002a 0x15aa444c08901e6 0x1b6c3d7488b825e) (w 0x22441b8556911b 0xd6241bc0ed0aaf 0x2222447c24f04a2 0x3cc2ab48918db6)) (q (w 0x53425c81a48aaf 0xabc44148938112 0x166a441c73f06ee 0x224079857b110e) (w 0xabc3534887868e 0x13f42f08380912b 0xd1c2bd859b06ca 0x1942f8489781e6)))) (q (q (q (w 0x15ec0d381bd0aba 0x148c25d835909ba 0x1b64381837909fa 0x221c316859b0fc2) (w 0x65426e4899868e 0x186c26e489b8552 0x534444835909fa 0x9c416282eb00d6)) (q (w 0x2264441857b0b32 0x137230dc88f068e 0x186c2c64899837a 0x8b441b461b8b46) (w 0x227616c81cc906f 0x105244fc0950bf1 0x13f41b6849d10e2 0x3cc14383650a36))) (q (q (w 0x146e441888689fb 0x104c20a820b1139 0x224448487188b6 0x146c4478271058a) (w 0x163430d8831068e 0xf442ce451b8b46 0x2264445889687a3 0x120c316859d064a)) (q (w 0xbc41ac858d110e 0x194098461b8a36 0x12ac40286e3024e 0xdb40a484ad091e) (w 0x8ac14482c50e0e 0x3cc3818889044e 0x189424d850d0aae 0x16842a785550aa2))))) (q (q (q (q (w 0x31c2c6857b0b32 0x40419780890d4a 0x126c035812680cb 0x22407980b10aaa) (w 0x5c433241318ad6 0x222c1e481a70293 0x167444c88130aba 0x16342bd81310906)) (q (w 0x220c03283250552 0x223c1ac82af0c36 0xd1c28d82f106ba 0x4c61c0858c80cb) (w 0x17a2032c0650b45 0x22424f426784ce 0xcbe43985728513 0xd66044854f0c4a))) (q (q (w 0xd762cd87e10e05 0xc4c07e80950835 0x22436d835c8703 0x28405f80de8907) (w 0xabc396835a8957 0x1df2256c73f06ee 0xbac1ad451b849e 0x15ca2abc271112a)) (q (w 0x15ea2f4c089111a 0xd1c2cd858d09fa 0x1826304822089fb 0x18bc2cd83590af5) (w 0x186e399837886b3 0x1372316c1b910a5 0x95435386d310a6 0x13f4217846d085a)))) (q (q (q (w 0x1632332c51b00ca 0xd66332834706b2 0x166a30dc61b0701 0x22242c6466582f2) (w 0x19940d284b50c4a 0x16642bd806b029a 0x18bc44846a78e3e 0x1a9c36dc58d0112)) (q (w 0xd1c30d82c5081a 0xd6438e8357085a 0x155a1acc4fd00ca 0x13f61eb873f0a36) (w 0x1cec18a801b02c9 0x17a22abc37704ca 0x9c4162858d0c5e 0xd1c27e851b095a))) (q (q (w 0x95227ec06506b2 0xa861eb82a10e42 0x160c2bf83970af9 0x1434079812700d6) (w 0x2242aa85510936 0x2bc12b836d0b1a 0x18bc189830f0702 0x8e412a85570542)) (q (w 0x19427e835706aa 0x17e43b0439786b2 0xb1436d4557839a 0xd5411c82a1072e) (w 0xd641a384fd06ae 0x2c409342a180ca 0x2242b580f300d6 0xd66079821c86ab))))))))) (q (q (q (q (q (q (q (q (w 0xe2412a82eb061d 0x19b41bc82af0746 0x82c0a187d50ee2 0x12cc22b86c510e2) (w 0xa8603282a1084e 0xe5e28d84ad1129 0x50a241c3470905 0xf540a984fd8cc2)) (q (w 0x1014341842f092a 0x88c114822509f2 0xabc076833506ca 0x15cc33287e1054a) (w 0xd1c2bd859b06b6 0x19415082f108be 0xd52076c08907de 0xd1c2bd835d09ee))) (q (q (w 0xa8407683570b8a 0x18bc24140ed80ca 0xd5c1cb40ed81da 0xdb412c43358a42) (w 0x14dc2868413088e 0x127c2a8841d05ca 0x16ec15282c5090a 0x12b41ad85e90b32)) (q (w 0xc6422f8403068e 0x167431785a105e2 0xa84076857b066a 0x195a12cc08900ca) (w 0x1a5c2b58599040e 0x9641ab871d0b8a 0x168419a862f0b3a 0x194150831901da)))) (q (q (q (w 0x2222076c58d0112 0x181c31283590c82 0x15ec09581310942 0xc94213856b0ae6) (w 0xd1c202858d0446 0x3b4032842705e2 0x3b4190871d0542 0x157a032c0650542)) (q (w 0xbac43a40ed829a 0x22425c412b84aa 0xa861e885a284b3 0x168a152c14d0b4d) (w 0x2242a842e59062 0xd5604486c8866b 0x4921acc5810b05 0x22409141258112))) (q (q (w 0x49e04481268247 0xc0a199c0890665 0x22418243038112 0xcde0448336860b) (w 0x18f215bc089056d 0x22431c435b8112 0xd96044848086bb 0x136a1cbc0890a4d)) (q (w 0x2242a543d18112 0xfbe044847e87ab 0x1552223c0890a9d 0x2242a9447f8112) (w 0x120e04486e88903 0x1eba242c0890951 0x22435f44958112 0x12a60448500893f))))) (q (q (q (q (w 0x1f0a0cfc089033d 0x2243ed44ad8112 0x136e044853e8973 0x14a2234c08908d1) (w 0x22412e44f78112 0x13e6044861884bb 0x1b3a280c0890f49 0x224422451b8112)) (q (w 0x14a604485f68a4f 0x16f2287c0890a1d 0x224090453f8112 0x152e04485aa8243) (w 0x1b8a2a7c0890c29 0x22441a45518112 0x154e1d487a88113 0x154a21bc20b086d))) (q (q (w 0x4fc1d4820f0f5a 0x1bc428845558a26 0x18415f83068abf 0x169e0a6865a8b03) (w 0x1b9a2d5c1b30e9d 0x184c18245bd87b6 0x17de36f83788bd3 0x492309c0eb0245)) (q (w 0x1b72092c0631052 0x126c23f42d785ae 0x43230cc1270c2b 0x35c043461b907a) (w 0x4fc1da40d7821e 0xbe13f802e876b 0x16ca31cc1790905 0x173c3b745b3835e)))) (q (q (q (w 0x20401d805e8c7b 0x1c54380403b857a 0x14aa29ec53d04aa 0x7f2295c14d0392) (w 0xdbc29546418392 0x1a9e03181228caf 0x11ea35fc2a90ddd 0xf8c33c889b0316)) (q (w 0x1b3e1a488368d93 0xc121a4c34908d1 0x1ac093446989e6 0x42608480868db7) (w 0x120236fc20b1099 0x5c0a846e38d06 0x54619384b2802f 0x1f02373c67306f1))) (q (q (w 0x1ba615e82bf051e 0xafa226c1410899 0x6921c7c38f0f2a 0x1e0a2b0c1a30ac2) (w 0x1bbe15e82bf04ee 0x11619e80450681 0xc0a1a0c6e30781 0x164a17fc2ff0b0e)) (q (w 0x11cc368459381e6 0x1bc41f74473832e 0x120e0e484828da3 0xc0c18282e30595) (w 0xb8e1ec853c8597 0x19e443181890f15 0x11ec0c583c68a7b 0x6660cc847a8cf3)))))) (q (q (q (q (q (w 0x19da30ac6150245 0x20b43c546778266 0x99e12782668dc7 0x1a82294c0630a51) (w 0x1c1e06e80e104fe 0x116421986ab08b9 0x1c7e031835c8d57 0xda2390c139010d)) (q (w 0x22a2f4c0bd0bd2 0x222c38f473382da 0xfa238fc55d0b62 0x3ac294473f884e) (w 0x1d3e1a7876c8a53 0x17a238cc34f0e31 0x10cc41145e9858a 0xb34324476d84a2))) (q (q (w 0xb4c20b464984a2 0x834124476f885a 0x109c209477d836e 0x1df609c877c8f2b) (w 0x2252208c6e10821 0xf8423d47a5849e 0xbfe17e82fe8f53 0x1eb610682090285)) (q (w 0x1ebe23c82af0cd9 0x1f061df85170349 0x105a3d0c2330f41 0x21b42b547c3913e) (w 0x1f8640781428fb7 0xf422b4c0b10ad1 0x15ac2d082070162 0x3ec01b81149047)))) (q (q (q (w 0x4e401640fb81fe 0x442071c0e301c2 0x5fa414c223026a 0xf407f47f98ff2) (w 0x15ac058848481ff 0x20c6079858c905b 0x110a41ac08102e9 0x2fc43d483785e6)) (q (w 0x12ae2e284aa907b 0x442422c7cb06f1 0x63c1e640fb81f6 0xa6c43b418f878a) (w 0x20409986d4879b 0x184418240838106 0xf743a9461183fa 0xba402182dd0792))) (q (q (w 0x10e14f833d0686 0xf7423d87350791 0x10e1a78043052a 0x1e9a0cac7830329) (w 0xa7c39c42f185e2 0xd3e215826e867b 0x1b5638e87a904a9 0x119239ac09503a5)) (q (w 0xffc1fe8395079e 0x3940f380de88cb 0x1e9e21386c48e73 0x212a3d4c1790a01) (w 0x197c11083370772 0xb1c25086070c4a 0x15dc2b887d90a7e 0x1043c643378392))))) (q (q (q (q (w 0x1062e085d5057e 0xb1c3b584ed0929 0x47e002811e8773 0xe0a05cc0b90fd1) (w 0x19e20abc15d02ae 0x94c171415d87be 0x12561bb85f485c7 0x13b6167831f0625)) (q (w 0x99434b87b10e75 0x1edc3f3426586ee 0x1922b8c2cf0a6a 0x1f3442942a38546) (w 0x17060bc85e48aef 0x1402290c7190a41 0x20ca33cc4a9103a 0x20ba0a8c42702a2))) (q (q (w 0x1a5c12a471982da 0x18c2b1478d8f72 0x196600a86588ac7 0x16b42ca80b30ad9) (w 0x109c3d740b38b16 0x162e148825e8adb 0x1222cac2af0801 0x1774149804f0b72)) (q (w 0x1da41e3404f80da 0x179441286048527 0xdca2d6c1790be2 0x4ec25788251126) (w 0x16b40d481ad091e 0x105a257c1790d2a 0xe322d6c7870d6a 0x1cdc15146058ff6)))) (q (q (q (w 0xa8e15783f70722 0xbb41dd87810c99 0xa0c34b878285db 0x19413482bb0082) (w 0xc4c3e1845a8507 0x9541ddc2cf0852 0x1d4c14e867f0853 0xa442de817e8c9b)) (q (w 0x8d40a145bd9002 0xc3c1c483808cff 0xe2404a83168d2f 0x1a5a35ac413082e) (w 0x185a34bc6b5089e 0x127e058849f040e 0x49a06bc13301ad 0xb54307412781e6))) (q (q (w 0x9a402041338b3e 0x183e1a388888083 0x10a22f7c5ef0b3d 0xd4c2fe44298ea6) (w 0x185e0bc84f68bfb 0x7240e181c7095d 0x120430b84bb0d06 0x1d4c44244af87de)) (q (w 0x167a35ac351069a 0x75c2474737838a 0x1c7e285871e8ed3 0x1c7c2b182a50cb5) (w 0x196e10581f08ac7 0x1e4a38fc1250ab9 0x214205ac56b016a 0x1ae42dbc5e50b6e))))))) (q (q (q (q (q (q (w 0x129c058856a8d73 0x125c0fe80bd0b12 0x16642f2814d096e 0x50c10581e50ffe) (w 0x6e40d381c10d4a 0x1c1c2b547818366 0x1f8423b83e10162 0x2bc0d981b9048e)) (q (w 0x19943c081e303ca 0x6e40d9814303be 0x1c1c0e588088f27 0xe341c8888b06fa) (w 0x11dc1fb83e10e3e 0x7940ef82470fc2 0x5342cc814503c6 0x50c3c981c10986))) (q (q (w 0x19943c081b90366 0x209a38fc1a7037a 0x1f8423b83f70546 0x5140a685990e3e) (w 0x50c0f287930986 0x69c0e086650f02 0xb94151c1b30372 0x4b609685288987)) (q (w 0x7940e7873f0c5d 0xa8e15184c307d2 0x8441de85670a05 0x104c0a8836d03fe) (w 0x25404e83cf0f7e 0x109c408856d0cda 0x18bc22681cf039a 0xde20a8c59b0382)))) (q (q (q (w 0x1d9420981430f9a 0x20fa1f4c1cd013a 0x9541fe83e3100e 0x54415183e9085a) (w 0x179c2c443e98cca 0xde41de82830a3e 0x1c7429187d906da 0x192141c2550696)) (q (w 0x15ea155c5af0556 0x184419c825b0576 0xaac2c482db017a 0x1664209814d058a) (w 0xffc1cf827906f2 0x4a41e7828304a2 0x203c12484771026 0x18c41f481df03ca))) (q (q (w 0x144c2cd82a30382 0x21420f2c66502a2 0x16641ca814d0abe 0x2ca13cc73b07fe) (w 0xc6c251849f09de 0x14fc19b87d90ad6 0x9e41a5871d01c6 0x1efc0948589017a)) (q (w 0x92426e8813029e 0x78c4078005013a 0x74c39a813f03be 0x7942cf837d039e) (w 0x19942cd81510a26 0x1e22059c2a30382 0x166424c83bf04ae 0x1a0c36b8395079e))))) (q (q (q (q (w 0x1574262872507fa 0x1ac03181f90af6 0xb9428d80b100c2 0x1b643d540e38d4a) (w 0x38c2cc812f0fb6 0x264047856b029a 0x7fc2fc82110a72 0x1a942cd81c10cca)) (q (w 0x38e15180b305ca 0x1f743ff840f06f9 0x129c0e8831282a3 0x2f42b58589064a) (w 0x16642d380af0162 0x70433280e302a2 0x38e05986a505ca 0x5341c284e7077d))) (q (q (w 0xe542cc8257050a 0x1b5c15f82bd079e 0x15ec2ae83fd0e4a 0x38c030806b00c6) (w 0x1994172859b0d4a 0x50a059c0b30546 0x9cc2c040e38372 0x137c04082fb0e5a)) (q (w 0x5b4239846f00be 0xde41ff83fd0756 0x27404780e30f96 0x73c0a18005000e) (w 0x8e411b85130f0e 0x1603080b303c2 0x6ec1fe81970285 0x1a94031855d037a)))) (q (q (q (w 0x2cc0f0800500bf 0xb0c1b48588800b 0x86c269849b0972 0x70405982230cca) (w 0x215c10688488103 0x23c04081290fb6 0x73c0a180950132 0x78411c82370f0e)) (q (w 0x1662040c0050166 0xb8411e814d0d1e 0x50a047c6a50446 0x53411a85990f9a) (w 0x1404082e1011e 0x2cc0f082230382 0x1f3c0a140058b36 0x109c3ca808186f2))) (q (q (w 0x8dc3c381cf013a 0x140f0862f05ca 0x1b7c1be40058166 0xffa047c39d0fba) (w 0x2064110409d8aee 0x2ce25d84c9093a 0x147c387854d0779 0xdbc0e480b30a22)) (q (w 0x5342cd86650b3e 0x5462d5814281c7 0x105429a852f0856 0xdfc1bc86a5000a) (w 0xd72071c0e30377 0x73e2b5888b0162 0x107421586570b3d 0x15cc0e780a50cb6)))))) (q (q (q (q (q (w 0x15740a18063025a 0x69c0dc81bd0366 0x14332814d01c6 0x272071c6a50b36) (w 0x50a047c39d011e 0x143c3ed82350a5e 0x1664071814d00be 0x2c433286a5011e)) (q (w 0x1b340cf409d8ad6 0x88c118857301d6 0x143c0de888a825b 0x2c4096805f013a) (w 0x1664071814d0ad6 0x27633286a5011e 0x187c0e481bb0b3d 0x15cc2c480eb017a))) (q (q (w 0x5340f68231094e 0x90404e82110446 0x1a94047859901c6 0x167c1ca870e813b) (w 0x143412081bb07fe 0x27402f81a5096e 0x23c2cc814d01c6 0x17e332859b0d4a)) (q (w 0x11e2047c41b0b3d 0x50c12a82330872 0x50a04ec3e307c2 0x11ec1fe86870322) (w 0xffc1be838e81c7 0x50c1cf82630f42 0x1f3407183e3013a 0xef41b7859e825b)))) (q (q (q (w 0x38c0a183cf0f42 0x1f02071c1b90366 0xe541e783850ba6 0x143407183ff07fa) (w 0x69425a84b70d12 0x19940968599029a 0x38e2bd805f0b36 0x64636986870285)) (q (w 0x6ee2ae806301c5 0x16620c8c09d0321 0x167c20e852d025a 0xf3c2cd87a108f2) (w 0x8cc2bd81bd07fa 0xea096c1bb00be 0x38c0308085026e 0xf8c096814302da))) (q (q (w 0x6ec0de872507fa 0x214201dc57b00be 0x18c288855d0e7a 0x7240a685a70166) (w 0xb1c27d888881c7 0xbb437f858909a6 0xe3c1ff412d8b1a 0x4b41a5839f04c6)) (q (w 0x932096c1c9068e 0x101c2058275054e 0x21441c383bd0782 0x2ec288851f0a62) (w 0xdbc07180b3017a 0x7240968599029a 0x1994201837d0af6 0x2ce02f803b0b36))))) (q (q (q (q (w 0x1054395846d09f9 0x98c392854081c7 0xf841758255073e 0x13f2096c477082e) (w 0xde4096846d085e 0x1f54059859f01c6 0xec02f857b000a 0x11cc236812c8167)) (q (w 0x11b41fe40e38da6 0x6e40718379082a 0x4b6031855c81c7 0x69442883950e4a) (w 0x147c28c84bb0a1a 0x16640a6836f077a 0x167c2cd83cf0f9a 0x15ec01d80b301c6))) (q (q (w 0x1f24332800500be 0x14d4405403b8166 0x1f241f081b9000a 0x2ce1bf837900be) (w 0x2ce05987cd0b31 0xef2071c7cb0b31 0x5341b781a50a2e 0x167c03580e30377)) (q (w 0x6e43e483cf0166 0x2ce2cd803b0cca 0x106416280bd0609 0xe544348143085e) (w 0x7142c4825b0e2e 0xa1c277850d0b1a 0x6943e0859f096e 0xde42cc814d0376)))) (q (q (q (w 0x166c01d80050cca 0x7a071c05f0166 0x12d434483bd06da 0xe7c1ff81a70342) (w 0x38c059859b0cca 0x13941c982b68377 0xefc3e0851d028a 0x10f40c841c5850e)) (q (w 0xdf40e2858d0696 0x166c01d86650806 0x38c0dd80b300be 0x50c0d9863081c7) (w 0x64629a872b04aa 0xff4318812b0139 0x147c25d81a1034e 0x167c0c8836d077a))) (q (q (w 0x1433281bb01c6 0x27602f80b30b36 0x11ec1a3871d065d 0x144c3d185490b1a) (w 0x6cc0a1859b0d22 0x1c2c2db40e38faa 0x18942cd80e30b32 0x19940d381a1096a)) (q (w 0x6cc0a187a30b3e 0xec035809d079e 0xff402f80b30faa 0xec035809d079e) (w 0x17e359821a8077 0x1ae204ec2330899 0xe6c29581ff083a 0x12d434483bd07e2)))))))) (q (q (q (q (q (q (q (w 0x11142f2836f0b6e 0x9541f381428167 0xe3439d83a50e3a 0x4b42b1850f028a) (w 0x2743328699026e 0x1822071c1290076 0x38c2b9819f01d6 0xdf433280c70162)) (q (w 0x184a063c59f0392 0x15cc09680eb0c12 0x31c2b581350272 0x167c0e486650252) (w 0x38e1a98572818f 0x1bfc3de80eb0b1a 0xe9430381430442 0x16640d08605096a))) (q (q (w 0x69c42e80b3025a 0x7241be809d0cca 0x17f2059c03b0b3e 0x3a42c683530332) (w 0x67c11086ff0ae6 0x131c260849b0c0e 0x50c2b580b10fa2 0x9240ff820f0422)) (q (w 0x167c0e480c70166 0x27601d809d0cca 0xc6419083010b11 0xe8c28c845709de) (w 0xb141758255077a 0x15b41b68379079e 0x19b421386011022 0x14332809d0c42)))) (q (q (q (w 0x109c040409d8b36 0x1d3c17f40818c42 0xe2c37c858904ae 0xc641948325064e) (w 0x2ce2cf86f7074a 0x16641b7876710a1 0x192c0cf856b0166 0x133c2e7849b09e6)) (q (w 0x72410d84d109a6 0x83c040859f06fa 0x19942cd81430ae6 0x8cc11b8223000a) (w 0x2152002c09d0472 0x143174081885e 0x1601d82e50076 0x173c0d185470e2d))) (q (q (w 0x53427a84f10976 0x2761bb877e8077 0xf1c154869f06f5 0x9240b4884f0792) (w 0x10d4259846d08e2 0x116c17a800505ca 0x50c401837a8167 0xf64154889b078a)) (q (w 0x154c41c83a704aa 0x116c00282f50166 0x200c1bd877e8167 0x1427e80c78282) (w 0x952095c8390aa6 0xf640a0c143086e 0x154c1d3812b07b6 0x5a4124412b800a))))) (q (q (q (q (w 0x141ef846f0286 0x1ccc0a1419185ca 0x64423d82370472 0x4ac17284350866) (w 0x8443ab845b0166 0x1c0439081748257 0xe940b684750562 0xf74192844f02d2)) (q (w 0x5a61728005064e 0x10c0e483630b19 0xdb40b487d70b3e 0xc6410881430efe) (w 0xf741928589017a 0x10e1728005064e 0x8dc23d81950491 0x10c119879e82d3))) (q (q (w 0xb9419383dd02d2 0x4ac1948211000a 0x96c01d83028087 0xec38a85988077) (w 0xf64171857b00d6 0x16240218327017a 0x140958319064a 0x15ec12d85988087)) (q (w 0x3ac17186d70a9e 0x142b980bd064e 0x10c09a82470252 0x4ae19285890632) (w 0xd2c2cf83b90b19 0x2f43af856d068e 0x4ac1728573064e 0xc6419483250b12)))) (q (q (q (w 0x10c09a8243000a 0x172c1ef83ac8257 0x101c0b8836d078e 0x724303865f0442) (w 0x3ac309859f0942 0x15cc3ce84b30866 0x4a400282e5025a 0x1d5c02181350272)) (q (w 0x844095845b083a 0x172c2f6814082d3 0xe0c0d2836d02e2 0x128c252850d0c1a) (w 0x16640318613029a 0x20e41d3855d0ae6 0x1d5c1ca81690aa6 0x4a409c81350256))) (q (q (w 0x10e00282110086 0x144c40184370ea1 0x4ac40f81428257 0x542095c553000a) (w 0x94c2a9837f018e 0x31e002812b07b2 0x16643a5839d0d5d 0x144c0958253018e)) (q (w 0xdb432940c7800a 0x117400f841d03fe 0x1f8a095c7f108ae 0xdb43ef4141847e) (w 0xaa409483c50a7e 0x1d7c059871d0696 0x1e7420e8143046e 0x93c1ee814108b6)))))) (q (q (q (q (q (w 0x167c0e4812b0fe2 0x2c417280051042 0x2ce06380430ad6 0x10cc21b87710285) (w 0x4ac05983a304aa 0x20843f8859f0392 0x31c05882e5000a 0x1baa059c0430ad6)) (q (w 0x143b8845b0d8a 0x5741d6412b85ca 0xb1c2c683530822 0x1024162830f0b12) (w 0x95c2b985b50b3e 0xe0c1c2819f06da 0x13042e7849b0cbe 0x140fe84c5098e))) (q (q (w 0x1ac4021856b0162 0x10740598599029a 0x31c172812b086a 0x1c0c2c64141872a) (w 0xa140ae834706a6 0x67c0c781430ae6 0x117424d84fb041e 0x7240fe8141098e)) (q (w 0x10d4213859f06f6 0x2cc2cc814d0256 0x1406382e50162 0x158a059c0430ad6) (w 0x63413f85a70eb6 0xf1c3c18171109e 0x2c41bf837b031e 0x141ef847b0ad6)))) (q (q (q (w 0x31e1728143046e 0x217c1a9812f0241 0x14c42f0819f0ae6 0x166400f836d080e) (w 0x11ec2cf81c9018e 0x1074229844f084e 0x50c11b877107be 0x2c417280b3000a)) (q (w 0x1a82063c0430ad6 0x11dc23c827d07ba 0x82c119843508b2 0x5fc37e80648257) (w 0xf741e283c906f6 0xe943a987830696 0x4f422c883304fa 0x514212871c825f))) (q (q (w 0x13240cf81fd0ae6 0xdec20385310bc2 0x167c3bf81c906da 0x1074227842708da) (w 0x10c2b580b1025e 0x4ac063820f027a 0x4be00280b305ca 0x15cc29885e10a95)) (q (w 0x11ec1b68239080e 0x2c417280050efe 0xb742c641418392 0x141b683c306c6) (w 0x15ea0a8c5890b3e 0x163412d82c50ba2 0x13cc3b583030602 0x16640a681fd098e))))) (q (q (q (q (w 0x1aac2c481510716 0x7240a083dd0ea6 0xbcc22784270b3e 0x15ac0588319083a) (w 0x31c107813d0086 0x1405982e50256 0x18042cf4141825e 0xba430f81c10392)) (q (w 0x15cc12a814d01d6 0x88c11c83dd0b32 0x11e423a827d074a 0x83c097814108b2) (w 0xb94058812b018e 0x2cc021856b000a 0x15ec38880b4818f 0x131c2e784f30e2e))) (q (q (w 0x9f40a681fd098a 0x1ffc22c8599072a 0x15540e481430416 0x15ac05883190b3e) (w 0x1d4c2c483db0086 0x1406380b307b2 0x15ec035803a816b 0x9bc2cc83c30de6)) (q (w 0x1d4c2c480b50f1a 0x14059831907b2 0x10c2b580c70162 0x4a4398888a8077) (w 0x4863a48120816b 0x222c05a81b50e5d 0xba419682d50242 0x7f42b981c1082e)))) (q (q (q (w 0x14442f084c9033e 0x115413e83a90706 0x15ac05880b3072a 0x5341b6803b0086) (w 0x1413783770b32 0x9141fd4121818e 0x1c243bf412b88b2 0xe74090837b078e)) (q (w 0x31c002803b0256 0x5341c885988077 0x2d42c0835d028a 0x69c12081bd04ee) (w 0xfe41ec83ff04aa 0xec22982f3089e 0x15ac05980c70162 0x1bea01dc0050086))) (q (q (w 0x215c0a4404380ca 0x1b543c1858d0792 0xbd40d387430a42 0x6f42ae847b01f2) (w 0x1e2c0d981430f46 0x18bc42c87d507ae 0x2ce01d86a5000a 0x2bc05e83150b11)) (q (w 0x15740d38857024a 0x1b54059878b037a 0x5c42fd86030712 0xbd412a82a90792) (w 0x21643ea847b01f2 0xec352862f07ae 0x1a941eb8691000a 0x2ce01d862f000a))))))) (q (q (q (q (q (q (w 0xec352853d0c5d 0x1b8c3ea40b5800a 0xec31780050d4a 0x1e2c3d1862c818f) (w 0x2cc05a837b018e 0xec31786a507ae 0x47c2cf4005800a 0x1403586148077)) (q (w 0x2d6002836a8167 0x31e39384310d95 0x120c0e4819d0da1 0x188c2cf40f9800a) (w 0x4861bb834e823f 0x167a092c2d50b3d 0x10bc2cf412b8396 0x50620a859e825f))) (q (q (w 0x167a0a4c4170b3d 0x100c21d415186ee 0x5fe201843e82d3 0x167a0c6c40306f9) (w 0x100c16f418f881a 0x65600284488323 0x167a0ccc2cf0b3d 0xb642cf419d85a6)) (q (w 0x6d6002846a833f 0x119a0ddc00507e9 0x100c0e941c5800a 0x73e002835a8397) (w 0x167a0e8c40309b1 0x100c1bd41d38d3a 0x796360859e83c7 0x167a0fcc00507a1)))) (q (q (q (w 0x1cb42cf42218e4e 0x9162e1859e8487 0xf52123c0050511 0x1d42cf424d800a) (w 0x94e00283ee80eb 0x111a12dc0050669 0x1423f4273800a 0x9de002848084eb)) (q (w 0x121213cc5350b3d 0x1ca42cf427d800a 0xa0e20186ba84ff 0x167a143c5af0b3d) (w 0x1e6c2cf42898bae 0x87e10f859e8547 0x167a137c26f0b3d 0x18842cf42a78a2a))) (q (q (w 0xade2e3859e8557 0x1102163c7bb0b3d 0x3f42cf42cf8806 0xb4e00284a881fb) (w 0x136a161c2c30b3d 0x20ac2cf42d5800a 0xb6e3c7859e85b3 0xb9a16ec8210b3d)) (q (w 0x1427b42df800a 0x976002825c85c3 0x1402171c00509f1 0x1429342e5800a) (w 0xba6365859e85cf 0x167a176c0050f65 0x142a842f390fa 0xbee2fa859e85eb))))) (q (q (q (q (w 0x224a032c0650b3d 0xe042cf42ff800a 0xc16437859e8607 0xd52190c8850b3d) (w 0x143674327800a 0x100c1ac43298b3e 0xcbe315859e865b 0x96219ac8030b3d)) (q (w 0x142414259800a 0xce630e859e866f 0xd021a5c6df0b3d 0x1430c4341800a) (w 0xd6620187f486ab 0xd262cf80050691 0x167a1adc76f0b3d 0xd3c2cf435d8f42))) (q (q (w 0xd8e0028464869f 0x208a1b5c0050c71 0x1e9c2cf436f800a 0xcf619e859e86ef) (w 0x167a1bdc0051059 0x143d4426584ca 0xe06002867886fb 0x167a1c2c4950b3d)) (q (w 0x16b42cf43878f1a 0xe2e326859e8713 0x167a1c7c3bb0b3d 0xd7c2cf43938ae2) (w 0xe6e276859e86bf 0x167a1cec6970b3d 0x1430b43a38852 0x1600284ae874f)))) (q (q (q (w 0x167a1d6c6b50b3d 0x2042cf43b98f46 0x27604e859e8103 0x167a021c0430b3d) (w 0x4842cf40c7818e 0x65632381948243 0x16442f9863d04ed 0x7240fc43bb84ae)) (q (w 0xf060e4836a877f 0x94a1e1c1c10291 0xf8c33043d18bc2 0xf5e03182e287ab) (w 0x53a1edc20d0285 0xe640b243df8cfa 0x3e41aa43e18006 0x94a1f1c0f301f3))) (q (q (w 0x6b40d143e78992 0x46c402848f028e 0x8940bb80f90237 0xb9c19b84bb0452) (w 0x8962ce80eb04a6 0x75c11781850341 0x1fac2034229842e 0x86c16a817306e2)) (q (w 0x124428284d70452 0x464077814d0296 0x3e40fc81fd01e2 0x127426484bb0392) (w 0x8a612d864b04a6 0x76c22584cd080d 0x124408d850503ae 0xb9c19b817302ee)))))) (q (q (q (q (q (w 0x2ec05b811706d6 0x12ec264864b0452 0x76e0e4825304b6 0x89622f82250af2) (w 0x18dc0568091011d 0xb0a048c2f903de 0x87c39b82fb012a 0x7be20e83c2815b)) (q (w 0x372048c09101c1 0x151413940238046 0x6be0d783d68453 0x8be2ec85db0575) (w 0x31217cc46904e9 0xf0e04b82fb8cb2 0x25c2f188670011 0x3040f583c3061a))) (q (q (w 0x25c31d83c3061a 0x43a04bc3c30612 0x1f6419941eb826a 0x3dc1a243098c86) (w 0x25c3cc43338536 0xf5e04b830e8787 0xe541dd80f306a9 0x12ec2d281a707fe)) (q (w 0x1840f1867504a6 0x7ac1c4810c8777 0x200412a838b014e 0xd41dd830306f2) (w 0x4d417e803f007a 0x165a01ac7130666 0x126c2a181c5024e 0x190201fc275048e)))) (q (q (q (w 0x125c2cc8127829a 0xd415e42fd84b6 0x49c1f1858e806b 0x1c4c057825b092e) (w 0xc06280970666 0x110c2ab8148824f 0x43417b80cb014a 0xf3c01f42f78226)) (q (w 0x16e402483c900c2 0x52420e82390446 0xe41f6403f8f0e 0xe242ee803e8713) (w 0xabc37e403f8472 0x177417b81130746 0x1c4c18183790712 0x1d440642f7812e))) (q (q (w 0xde401f82f70e3a 0x2bc01a81270606 0xccc1e18713026a 0x31406183d7012e) (w 0x49c18140358006 0x1c4c01a829d06f2 0xd600180c5012e 0xd4185831f045d)) (q (w 0xd600180c3018a 0x5d401e805300fd 0x1c8201fc5c5026a 0x50c0ba8075836e) (w 0xfc0868231046a 0x33c06985c500a6 0xc0618135018a 0x9c0ba403f806a))))) (q (q (q (q (w 0x1fe00180c3006a 0x72c1a9816903e1 0x64403240cf850e 0x14402581be81a7) (w 0x1fc35e8861021a 0xc061813501a2 0x39c35b87ac80ff 0xc061813500fe)) (q (w 0xa0c17e407f807e 0x9642d2412780ca 0xde20b4c18d07c2 0xa7c0b4821f0642) (w 0x1241548255024e 0x217c0398113060e 0x9240d380510312 0x1df40ba4049826a))) (q (q (w 0x31405780490286 0x294066803f006a 0xc061807f014e 0xa940cd85b2807f) (w 0x1d401a81748093 0x32c01f8861020e 0xfe00180c300fe 0xd52039c0af06a9)) (q (w 0xfc07480758fe6 0x17fa01fc0af006a 0xbbc073407f8752 0x32e2e2825504e2) (w 0x1e941ec82970569 0xbf415b411380a6 0x5b4065811306f2 0x1fc3e383a10756)))) (q (q (q (w 0x6e40e682490472 0x32e09a813f041a 0x4540e880f700c9 0xecc0298165021a) (w 0x7419285c50646 0xc38c83f70ec2 0x14c08a401d814a 0xb43b085c505e2)) (q (w 0x34a089c0a50006 0x39c13d830f019e 0x93c128832300ba 0x29400e85ff0226) (w 0x1af40de81b30286 0x1ca00ec861026a 0x3a401e807d060e 0x1eb40d98051021a))) (w 0x218400e80cd01a2 0x4d401a803f0196 0x2bc00180c50186 0x1ac7ed003b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(2,8389533803),(7,60452784991338113027678348),(8,1085494518286459078),(11,15436406927),(12,118761685377159),(14,86321797415051),(15,127558852821160),(17,55616823422429918951276679),(23,977373488317800582),(25,747734221765796387574675292166),(26,968360241816330386),(29,8486470661086043594866),(32,127008090284239),(33,76473745632143375913828466),(34,990912328638890130),(36,11142914410878263943185),(39,113813211979915),(44,7563957798873827778696),(47,94902890647218711393550342),(50,995415378846400626),(58,13824638998),(59,62266173684723012628201606),(63,9187564034427402395801),(64,1139542662825025650),(65,60150553536432805996773516),(68,157235464634390),(69,534854176828936409132123234440),(70,8117414157133615882380),(71,124258908258418),(72,4969749967081199627422144073482354),(75,14161666199),(78,1062978720179257458),(84,98416425255046),(85,544757697290793403921059741836),(86,124259512541298),(89,5301862426),(90,5301862422),(92,170430141087763),(99,76171477279255118063509618),(107,544759208005242478348265988236),(113,139103053766684),(118,126453501190160),(124,7717732374),(125,66498963705985443386523794),(126,124258907996274),(127,119857170497679),(132,66799645508284469707153544),(133,121508719665298),(141,91278068579276533142839306),(143,1062978720179241074),(144,1121525515335147634),(145,157232310468622),(146,120410953375858),(149,99517816004722),(150,1179663),(151,139104664068210),(152,157244793151520),(153,94909679841768689449713724),(157,222104838832168),(160,134155586650226),(164,134154512908402),(168,129208120270962),(171,1612345298024603689),(174,1139539913509404845),(178,127008761233542),(186,16107815056),(189,1630361895557480459),(191,1117027411990839411),(193,103365905481785),(198,15705333875),(199,134705409843314),(202,13873037007704923471928),(204,118211795902578),(206,120410819158130),(207,118211661160562),(215,7584145425),(218,1711436585126035516),(221,1657386792527921200),(226,1711436585663037500),(229,12013682803),(231,2147663886),(233,986406529451376754),(237,558509583296110620),(238,127243722429311588778786836),(241,15436898419),(242,1017933926604423282),(245,8117274542246364086412),(247,115456573587507),(252,3758506006),(265,136351858401432),(272,76171477279255118197964914),(274,1139542657589993505),(276,381),(285,76472675473257231524511897),(289,1139534964968824946),(290,1058473471284658290),(291,413),(293,12027736546106740891654),(294,66528238829624),(297,432),(300,303),(301,420),(302,3221569574),(303,129207784521866),(306,8671010164368401842290),(307,118210990121095),(311,1121530463406276722),(313,416),(314,428),(315,424),(316,124259109585010),(318,2147696662),(319,1062978720179503218),(324,74962256311735308865028210),(329,9298240006267967348906),(336,138554573144173),(337,8080646800015688802418),(339,9335038901779036323954),(341,1139547610090455154),(342,111611974123661),(347,9298276030114096889970),(353,986406526230118514),(355,986407080079450226),(356,1085496717980950733),(357,846853145309220564801958363154),(359,1135044010798555251),(360,118211795427475),(361,4026941466),(362,7181140018),(363,8523382168583599734931),(364,9335174000970690699378),(365,1062978720179298418),(366,1139547610694869106),(367,931043344219167655751412285492),(368,8389017642),(369,6912606222),(370,4026875930),(371,7718010906),(372,1099007517198532722),(374,1711436585126035485),(377,1139528917520367730),(378,6107168790),(380,47834259308566),(381,117661636944018),(383,6912557070),(384,188022394642514),(386,990912328974811250),(387,13825605647),(388,12766281925970344239186),(392,7933045819780329840787),(397,136353804386393),(403,50583642456090),(404,68727127891997),(405,136354006221005),(406,9298276019114752237646),(407,1139547610493419634),(410,136903694655602),(411,7717863450),(412,1058473471284396146),(413,1612398074918617126),(414,8670956121169920614514),(416,58830449360938),(420,1032495794575179479080858001434),(421,136904768397426),(423,1121525514999603314),(426,1745010702),(428,1135043461982658675),(429,1139531116543623282),(430,139102986346610),(431,986407080079573106),(433,72844274448711835198390328),(434,563016481593032760),(435,157236269940750),(436,157236001505294),(437,7181058074),(439,16644243506),(443,1139547609419292786),(445,10200809498),(446,7181139994),(448,4026851354),(450,1058472916428152946),(451,1058472920589369458),(455,1121515068901204082),(457,8338896712343852466290),(459,157232310493206),(460,1040449725651321031),(461,968391028141899890),(462,75264229494198740293148786),(465,1121514518407086194),(467,8389484594),(470,75264155662188648540119154),(472,75264487757631218289139880),(474,1117024664621220021),(476,1139540460714762354),(479,7717978134),(480,7718395930),(485,8670987648569556943002),(486,986402131270672523),(488,287),(490,16980517037),(493,101716906573977),(495,103365301502086),(499,311),(514,9335151499467107565724),(528,8195009592078595304595239553302568),(549,170432020283430),(550,9335174029561348718773),(560,977399330801049742),(574,1044962121573064870),(579,213856219643910),(580,120410415939723),(581,216055242899462),(582,218254266155014),(583,213308745809960),(585,224851335921670),(587,3449143),(589,3514655),(590,3547451),(595,1121530462063755417),(597,64987289796530653948436616),(598,28455182449),(600,8596975459854200217740),(605,3547439),(606,157236001505306),(607,9150634525731381903510),(612,3547447),(613,4612194984015327109146),(618,932356183943151750),(622,132505983885488),(633,3514711),(637,3514715),(639,172631714578461),(644,127008760782983),(645,1884199),(646,3449191),(663,136905372336297),(669,1135043461982691513),(670,139104396075234),(684,7563957791726800871560),(688,11142914413083662532622),(692,119856968712215),(695,113260167282715),(707,119861129461783),(709,1058470171139219594),(713,131956025983003),(714,1085495068377850032),(722,1360215745761771534),(728,9664602161),(733,136354877808745),(734,1085496716705767562),(735,94017909022854),(736,166033437286448),(738,119311441690777),(740,126458467762203),(741,129207784546474),(742,131951865233435),(743,3481959),(746,127008023109834),(750,13892804747),(751,129206509478030),(753,118211392708743),(754,166033168400426),(756,950307354828865550),(757,1121514518809747640),(759,1058472919313989746),(760,166033436835854),(763,1085493969268637869),(764,12416606354),(773,1139531116141191322),(775,190230343409746),(777,157232310493198),(781,3813551096499689358700880822673548),(787,127008023109774),(788,118211393167502),(790,16174710961),(792,139104395829424),(793,224308023312483),(794,65289410570967669760229511),(799,132505715417264),(800,170432020135958),(801,138553096110173),(802,129206173802669),(804,1139531116678127770),(805,3449203),(807,8080646800016091431062),(808,126458467663911),(810,968387732895285383),(814,1918659564040838266886),(817,166033436753934),(819,10201538617),(820,455612715245090992391564951686),(821,13651153631026661179442),(823,1085494518957547689),(824,1058466322848465038),(825,129207314800782),(826,129207784038539),(827,65289410557456870878118033),(829,7969898747490334834833),(831,103915929796765),(832,111834973357749775526150194),(833,3481963),(834,486447588594647066),(836,3416427),(837,1630433370859986986),(838,127007486189710),(841,129207314268238),(842,1630371792169033826),(845,9150666051479267770541),(849,118211594494102),(851,157232310468625),(852,132503836164269),(854,120410617782426),(857,229707772936142854),(863,121509928083591),(865,129207314800838),(867,118211594018951),(868,9335137998015013953709),(877,157235464585238),(878,1040449725517127830),(880,1139539913509396685),(882,55616491349509745386070151),(883,1035952723563503758),(884,1040451924674601102),(886,118761685926023),(887,121510599188622),(888,238047623168022),(890,9298240006267967611082),(894,129758144356491),(895,172630506954802),(898,1058466873409683661),(899,66800678634040638034854036),(902,170430141235250),(908,128102769434758),(909,9150666051479267508358),(910,139103053611165),(913,1040450275608436886),(914,16175136913),(919,103915392925853),(923,1017933926738837618),(924,7969808679346279465096),(925,127008761258150),(928,1040450275608019079),(930,1666466566462398514),(931,121510733349021),(934,1085496717980852429),(937,136903762043084),(938,896308694488260742),(939,136904768684185),(940,139104060407965),(942,65288783422205408773849233),(945,53199119357155448965939336),(948,1747430194349965352),(950,1139547609620979900),(953,120410416398475),(954,986399382491603098),(955,129207784661199),(956,129207784562827),(957,127007486197961),(958,103365435662481),(959,129758144512172),(961,121510599155912),(962,129206508986507),(963,12685041810),(968,131954952503438),(971,85222352937094),(982,12416549017),(986,27447746566),(994,132504909906093),(1001,126457662259239),(1004,14631010331),(1005,10470228001),(1010,170430141235238),(1014,968358042658816138),(1015,118207768879242),(1017,1687567),(1019,5111707026057354508643886771110033),(1020,98968060395691),(1022,26105569286),(1026,26105536522),(1034,8892398123648451748008),(1035,170432422887465),(1036,11438341440277997469723),(1037,234211372563652614),(1042,27179237391),(1044,8117274542246364086333),(1048,1785883),(1050,8855364993670376947848),(1051,1135043461982658740),(1053,66497856833787026402918545),(1054,64986551913254707258335368),(1056,14631002247),(1057,65288783413198209518993543),(1058,1085496168291893417),(1059,132502963724429),(1065,132503232192680),(1067,10470162465),(1069,136354072559643),(1070,12081045649),(1071,101166680875153),(1072,12684951709),(1074,138553095847963),(1077,16107307057),(1084,76472638732920062094139546),(1087,56825306493165181198278796),(1088,1139531116342124698),(1093,10201727009),(1095,138553297944777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2199549,get4 s2199549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2199549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x211c08680e906a9 0x1eb411a8763060e 0x2bc01a80c5002a 0x214c06880cd026a) (w 0xf9c0fd40158412 0x543f682fa807f 0x6cc3e24015803a 0x17607582e680a3)) (q (w 0x4e42b980eb06f5 0xd02039c129026e 0x1d4c020407d82f2 0x1d1c07a81108187) (w 0x32e0a88776818b 0x7a066c7970d59 0x33e0e68151027e 0x74a069c39f0721))) (q (q (w 0xe9419c41138532 0xd7c3708386824f 0xe1c391413782a2 0x14404e416984aa) (w 0x9ba028c28907b2 0xe1c1228051089e 0xc3a0826d04ca 0x1b2434d400382a2)) (q (w 0xa44021877f049e 0x4dc0b483dd04fe 0x882021c1510486 0x544003819f0726) (w 0x7341da80ce80a3 0xadc09f871a819f 0x6640b4824f019e 0xc028815101fa)))) (q (q (q (w 0x5a40cc8312819f 0xf640674137870e 0x24023827f026e 0x4dc2e5800300a2) (w 0x58c41a404782a2 0x19d40a1812702be 0xf141ec834f02a2 0xe414b817d0c4e)) (q (w 0x54409b85cb0cea 0x1fe201cc043008e 0xce4095814f027a 0x240cf839d011e) (w 0x172c00180470072 0xe60218151026e 0x10e063812f05d1 0x544122830d011d))) (q (q (w 0x9b42f740478072 0xea001c0030036 0x26404987370dce 0xee12c85f08037) (w 0x7e2028c2230435 0x72049c24d03de 0xf4244401d800e 0x1840368560807b)) (q (w 0x33e0d78598818f 0xa842d182ed0ae5 0x33e067855c824f 0x1de41238543024d) (w 0x49e14d81d303c6 0x12ec2d281a709b9 0xf3412a812704a6 0x1de43b9887904c2))))) (q (q (q (q (w 0xd0c1a385d503c6 0xa6c0e9848900c2 0x1240764127859a 0xd12024c06d018e) (w 0xbe2036c29b024e 0xaec12b8589017a 0xa6c1a282c500da 0x1bbc032403d807a)) (q (w 0xf6437e85bc80db 0x3b6145817a818f 0x49e2c182070ac9 0x4ae0a8881505b5) (w 0x3f2008c2630021 0x8439c40fd82a2 0xc741c741378182 0x112c06481fc82bf))) (q (q (w 0x1da064c4c90392 0xde43a9833d058e 0x19405683ad06a2 0x46a03bc15f0156) (w 0xcdc25d822702ee 0x76c07c825305ce 0x46c11582e68237 0x84c42f411b83b6)) (q (w 0x7a40ef814882c7 0x5cc0bb865c82d3 0x5cc0bb86b282db 0x94c24e821d05ca) (w 0x5f628581fa82f7 0x4942c6860f01f5 0x5a427d82c5033e 0x5a60f383bf04ea)))) (q (q (q (w 0x9220bec15102f9 0x81c0a1823102d2 0x15ac05885a102c6 0x92442f872e82c7) (w 0xcbc151888e82d3 0x21c258800f005e 0x1dc0af85e30156 0x8fc0a18055077e)) (q (w 0x58c0b481ff0416 0x3e2b580b10252 0x6840c3821500bd 0x1fcc1de86db01da) (w 0xe3423e836d0af6 0x1a0c0fd850b0296 0x126c25d84c9093a 0xdbc13a825304ee))) (q (q (w 0x166c2b580b102f2 0x7fc0b58161041e 0x211415b402f82a6 0xdbc00281c10b3a) (w 0x1de2d1859b027e 0x166c29780050b39 0x72403b40ab8b46 0x92411c80ab06de)) (q (w 0xbe0078129005e 0x724264817d056d 0xdbc12982070382 0x4ea03bc0b10b42) (w 0xfcc1e982e3104a 0x11642ce841d038a 0x2ae2d1839507fe 0x5041e7841d0389)))))) (q (q (q (q (q (w 0x2ac1c140ed8efe 0xdb40a885990a16 0x96c2a1850d01da 0x11a055c5a3048e) (w 0x70c0554047874a 0x4f40e081c9038e 0x1bc412940ab82a6 0x7405440ed8a16)) (q (w 0xb3c0018039008e 0x2c403b80ab01da 0x8e4111813f0ad6 0xbc00781290492) (w 0xfe285803e808f 0x5ac0b083bf0672 0x3c017804703fe 0x168a007c56b0162))) (q (q (w 0x166c040802f800a 0xefc01f8003008f 0x6dc0a181bd0b3a 0x113401740778362) (w 0x123a054c59d0b36 0x46c17087fd02e6 0xec2055c1db0392 0x2ac19a834b0006)) (q (w 0x81c10185a10152 0x1674080800b00ee 0x50c11881d50162 0x3c0de81b70362) (w 0x4841d840038ad6 0x322005c3350696 0x2c05582530296 0x81c10185a10152)))) (q (q (q (w 0x1de0ea859d0ad6 0x2c16c802f0b35 0xbe118859d0416 0x17ba023c0470b39) (w 0x11c0218039061a 0x1dc1df802f007e 0x2c41188003029e 0x6f40db81b10286)) (q (w 0xe2b58101001e 0x1f6a007c151003d 0x22001c88b0006 0x20141aa401f803a) (w 0x42c08380d6805f 0xd406e810501ca 0x1df4013820d107a 0xfe0948003036e))) (q (q (w 0x92407d80d50109 0x45406c8018808f 0x218200cc0550012 0xfc0a14077807e) (w 0x4a403b82490412 0x1d1c00c40a98006 0x2401082670ec6 0x6407b861a8033)) (q (w 0x92400180a900aa 0x19ea00cc12900ee 0x2fc05080c50646 0x4a400180770032) (w 0x26c06d83128033 0x50c02a887f010e 0x20a010c0bf0142 0x1c7402b87f701fe))))) (q (q (q (q (w 0xc5433b82eb04aa 0x156202ac0fb0626 0x15602a85c501b6 0x11c07f883b0285) (w 0x8402a80d50212 0x8401a82490412 0x4a400182490412 0xfc4308019007e)) (q (w 0x8606086e48033 0x2640f8835900d9 0x314046810d06ae 0x1e403d83250b8a) (w 0x2fc41e80e10052 0x17740324029814a 0x72c1ac81f0808f 0xc8c07b871d008e))) (q (q (w 0x3840868115064a 0xa4004801d0096 0x217410480a50042 0x218400c81290006) (w 0x67c0a44019807e 0x110c16981c10392 0x76075845f045a 0x862e280db00b1)) (q (w 0xf54112819f0626 0xb4405f801d0b46 0x4a40d882490422 0x134043401d8006) (w 0x1bb4189800901a2 0xfe1be859a8053 0x63c1a3810302ba 0x4942c68405064e)))) (q (q (q (w 0xbcc0108029058a 0x3ac00183d5044a 0x4a40d882490bf2 0x11429d81488043) (w 0x724194858d024a 0x842d1822d05a6 0x844075801d0bf2 0x1df40a181b10492)) (q (w 0x7600181290032 0x8609283090b19 0x7600e80190ae5 0x1e1a014c32506ed) (w 0x22c07382f30146 0x11e02e8572808b 0x12e00e82230032 0xebc0b780170109))) (q (q (w 0xfc1ee809c802f 0xa419185c5002e 0x50c11e8027008a 0x12c2b980eb0446) (w 0x8fc09480030032 0xc1200bc01d0482 0x1a141a38643050a 0x15cc2cd82a10996)) (q (w 0xe8a014c5a30b3a 0x49414a85bb0bd6 0xca42e7858d0706 0xdb42cc850b095a) (w 0xa43228293023e 0x8dc0c581970b46 0x1674075823f002e 0x7411180190ae6))))))) (q (q (q (q (q (q (w 0x1aa400e40178096 0x11201fc017037a 0x9c10686310b8a 0x6f401f8143047a) (w 0x4a400e804b002e 0x6d200bc0190006 0x190c1fe83cf0452 0x168c0238149024a)) (q (w 0x6411181ed03c2 0x8240de82490466 0x7600b81290006 0xd240a481250b19) (w 0x15cc075827305ce 0x7b40f085a30446 0x6409482490466 0x9e00180170412))) (q (q (w 0x16ea010c2c50041 0x14940dd83950672 0x171409b824707be 0x20415784a7079e) (w 0x8941ae812f0772 0xc10481290466 0x195400d8008807f 0xf414c81130086)) (q (w 0x163401080610fe6 0xca427d84bb0346 0x2c13a82530702 0x168c11682e70052) (w 0x4fc2b980eb007e 0x742ce81a7002e 0xba005c0270032 0x51c0a5848f0ffa)))) (q (q (q (w 0x6840d1817702e6 0x18c00bc2530976 0x9240d381d50aba 0x215c09482090462) (w 0x50a00cc0030016 0x6e06087ad0046 0x215c00180bf003d 0x59c124401d8016)) (q (w 0xc4200fc20d01ba 0x50c02d84ab0eaa 0x74004809b003e 0x44408a80371082) (w 0x2c42b80030252 0x10043c8401f8032 0x522010c2ad0566 0x3a404d809905ce))) (q (q (w 0x171441b8021021e 0x8340b380e1064a 0x88c003886100e2 0x6c38c801d0472) (w 0x2c42b801f046a 0x1e09480030032 0x5ec03180bb06a9 0x43c07480218aba)) (q (w 0x54c07085c500a6 0x1c00488610f5a 0x8d400d801d0446 0x640058857003e) (w 0x372003c1290006 0x6c00e8007047e 0xc094801f046a 0x1e00c800b10ae))))) (q (q (q (q (w 0x215c07b80f50011 0x7ac1568774803f 0x19a406e802b003e 0x8d400d801d047e) (w 0x2c42b80030252 0x952011c0070032 0x37c01280130c9e 0x30400d805b0b8a)) (q (w 0x8c0888115003e 0x215c0018129000e 0x18d2003c0190016 0xc5200fc3230182) (w 0x7406f802384f6 0x4a43a38323003e 0x1c00588570006 0x8e1918022804b))) (q (q (w 0x1c41e480490b49 0xaf42ea80610b7e 0x165412984bb02ea 0x3843838783055e) (w 0x8c016820d02ce 0x2c00181290e32 0x1352011c01d000e 0xac408683230f06)) (q (w 0x215c00380df0b8a 0x7401180dd047e 0x9e09480030016 0x9c03283650b45) (w 0x1c7418c81ff004a 0x37c10885a10646 0x8c06e8857000e 0xc0058129003a)))) (q (q (q (w 0x64c420810c8047 0x6400d8235004a 0x8c00588570252 0x171418a40278006) (w 0xa6060826b0d7e 0xc011800702ea 0x19420f83630016 0x7fc10885a10052)) (q (w 0x1c742d180270492 0x8c00d801f046a 0x4a40038347004a 0x6400588570006) (w 0x91c29b8194800f 0x8200dc0190c5a 0x12740d581331062 0x15740318253002e))) (q (q (w 0x2c1a38463003f 0xc541f283988047 0x5406c81430bee 0x6d41118249041a) (w 0x150c15b83fd079e 0x18b40e680a7048e 0xc00380a10252 0x111400c800b10ae)) (q (w 0x107c211802308be 0x29c22f84430036 0x2c42b8003000e 0x7f200ac019088a) (w 0xb8426481170336 0x18c1298021002e 0x42c00f81c90aba 0x81410082490446)))))) (q (q (q (q (q (w 0x117c221801503fe 0x4a400380a1014e 0x2c42b80190c5a 0x92200ac4450006) (w 0x4a411c83d507b6 0x92200dc62d10ae 0x1684108807f0cfe 0x18b400d85a3002a)) (q (w 0x215c00180190252 0x4c38c40158016 0x1d5c01a80e5062a 0x28409483250422) (w 0x2c42b8003000e 0xc060801c8027 0x108c11381dc8007 0x5c12d82010386))) (q (q (w 0x1684435855d00c6 0x1c04f80150026 0x76c01c40078016 0x167400188570202) (w 0xe0058007002a 0x18c003c03b0b35 0x33a009c55d0b62 0x167400580130006)) (q (w 0x118418b4003802a 0x2f4320400b862a 0x126c41884bc8027 0x71200ac58904ea) (w 0x124c283401783b2 0x164200dc3750033 0x95c165401d800a 0x86027858a803f)))) (q (q (q (w 0x7940ce838501f9 0x1842f4402382a2 0xaec15e833f04ae 0x1622012c28f06a2) (w 0x8640fe40278586 0x2bc05e80268053 0xae3148254804f 0xaa016c5df04a9)) (q (w 0xe6c016402b8736 0xd0a005c00b04c2 0xc942b5402d8dea 0x9d424d8130805f) (w 0xbd42c640358af6 0x116c108856a806f 0xc4c1628409083a 0x2bc12d864b005e))) (q (q (w 0x166a01cc1c90162 0x1d1c2e28705074e 0xb142b983130d46 0xee0e4866b09fe) (w 0x220411c82c50d01 0x184c074857301c6 0xec2d1806b0166 0x72405780bd0b12)) (q (w 0x126c325849d0112 0x9d412d825306de 0xee01a85a10392 0x101c1b881770031) (w 0x161419683a705c2 0x6612d864b0392 0xf040b988250841 0x9d424d83370246))))) (q (q (q (q (w 0x96c24b88170c96 0x8ec0bf403f8392 0x8e409a835308f2 0xfc074856f0c92) (w 0x2c42c485650032 0xdfc05e80b70176 0xfe01d8583006a 0xd4c3be823b0285)) (q (w 0x60400c83070472 0x342438135091e 0x15bc1028201024e 0x7f401880e901de) (w 0xfc0e7827d03f2 0x160c0e4825b092e 0x3601a837f0076 0xd416180e90165))) (q (q (w 0x2bc05e8589001a 0x362bd80b50af6 0xc9425387450625 0x15ac0e480198422) (w 0x2bc05e80b10b12 0x2d4006825b0c96 0x162400c85648063 0x72405780bd0162)) (q (w 0x643f981ce8033 0x3412d864b0062 0x1624017835e8033 0xd405780bd0162) (w 0x1ac0e78019001a 0x20c4091400d8af6 0x189c03082750936 0x3405e85890033)))) (q (q (q (w 0x1424361818c805f 0xbc01e82d70012 0x2f42c482690c4e 0xdc004c00d015e) (w 0xd340538828805f 0x1ba416a836f0ae6 0x19cc2cd81c901d6 0x73c13e806101d2)) (q (w 0xc6004802f001a 0xc9403083670ad1 0x2f42c480410c4e 0x88c3b686e8806b) (w 0x7241d382d50b46 0x18433980610b36 0xc40178009039e 0xdcc03e4009801a))) (q (q (w 0x19cc14285070b36 0x18403482bd0f6a 0xdfc1e88369097a 0x1624017c009001a) (w 0x1fbc33380928063 0x10418c803d0b42 0x2409286dd015e 0xdc018c031001a)) (q (w 0xc400c8589017a 0x124c3194019801a 0x332018c1790682 0xc9431386dd0d8e) (w 0x162402080c3024a 0x64004800d005e 0xd200ac0150013 0x18413a81cf0936)))))))) (q (q (q (q (q (q (q (w 0x540048269057e 0x3a004c00d0032 0xe1a006c39f0cde 0x25407e400f8656) (w 0xc943ab4015812e 0x12ec0b681a08033 0x144124402f84a6 0x101a01ac1a70336)) (q (w 0x17c4017837103b2 0x51c3da8507006a 0x12740ff80130296 0x3bc24b864b0976) (w 0x96c12981f90232 0xdfc0e4802f81f2 0xc2c480bd0252 0x4a401740378012))) (q (q (w 0x7240018589017a 0x1ff43b4870c805f 0x6a40a586b300be 0x3c40d0866302aa) (w 0x12ec12d84970232 0xc2c48253093a 0x1a542d1403b82f2 0x1ba413c835b06da)) (q (w 0xd541b580610382 0x2f42ce859b0076 0xdc06582730d12 0xf600480030b12) (w 0x71c15e82850061 0x164c00e8864807f 0x7fc386401d81e6 0x6a40a582490d66)))) (q (q (q (w 0x198c11c81a7035a 0x3c42c9801d000e 0x96c24b81290232 0xc2c482530976) (w 0x19c01f401d8b36 0xdac01fc06100d2 0xdfc00e804186aa 0xf40018589017a)) (q (w 0x10e004859b006e 0x1f6437f803f06a9 0xdfc2cd80430b1a 0x127401b803d017a) (w 0x24001858904a6 0x1bc15c8164807f 0x1e1412a825f0d1a 0x6ec2ce40438042))) (q (q (w 0x54442f877f079e 0x1f6c04882e8808b 0x95c17c8045058a 0xd419c85ef072a) (w 0x1c340fe81ff028a 0x10c13c81c1002a 0xfc0a88021070e 0x94c2928497093a)) (q (w 0x2f4094824704b6 0xdc00480030b12 0x2f40968354802b 0x20c400480030b12) (w 0x167200ac03d002a 0x2f403a80218076 0xc2c4859b002a 0x743ec40358012))))) (q (q (q (q (w 0x7f410c81a4803b 0xa5412a873b028a 0x2f40748119005a 0x94c25d825b092e) (w 0x2f403a80030b12 0xb6001858902a2 0x9140b282811085 0xbe418082570636)) (q (w 0x7040ff808f058a 0x1cec0a281fd03f6 0xb74370800f04aa 0x96c2798497005a) (w 0x162405e812904ea 0x2401181510006 0x3e01b8035002a 0x2f4016c83100e9))) (q (q (w 0x5400480030b12 0x13741b0400f801e 0xd141a18775033a 0x52c01882850ef6) (w 0x3bc0038663034e 0xdfc074811901e2 0x5612984bb0b36 0xa14274801f0581)) (q (w 0x19c0e380310002 0xd541b5806100d2 0x7e13a84f3017a 0xa9c0d3863f0021) (w 0x46400a860b000e 0xdfc198801f01d2 0x16242cd800f006e 0x102008c0090006)))) (q (q (q (w 0x4441880bd06fe 0x166c01b80030b12 0x34c12a40118012 0xb2c0ce84dd04ae) (w 0xa1427583450686 0x5140a580310f6a 0x3bc0038663034e 0xdfc074811901e2)) (q (w 0x9d4279859b017a 0xc2c482530976 0xdc05e80750662 0x240018589001e) (w 0x2f4008802d0022 0x1e00480030b12 0x952006c1510019 0x460a880230592))) (q (q (w 0x924079822305a5 0xce41d0812b0b1a 0x7e40fe81ff028a 0x1d3412a82790382) (w 0x96c24b80bd0252 0xdc0a8800d0022 0xc2c48007001e 0x34008802d0012)) (q (w 0xc2c480bd000e 0x1e00780370012 0x2062004c3530eb1 0x5e40e483c10a16) (w 0x94c25d825b092e 0x4a006c0070b36 0xc2c4802f029a 0x4600285a8801f)))))) (q (q (q (q (q (w 0x6b40d486b303f9 0x3c400885c1029a 0x96c24b859b0b3a 0x12f405e82530976) (w 0x9d424d836900d2 0x2434583428023 0x6a4359400986a6 0x7f42e68015835a)) (q (w 0x242ba85c1029a 0x3a407880690022 0x2f425e8369072e 0x2b42c4859b02f2) (w 0x125c13a849b001a 0x1a2412984bb04b6 0x46003837904e6 0x5340d3818303f5))) (q (q (w 0x92c146401f8b82 0x138c27080310596 0x1234245801f09d2 0x19c0e382230002) (w 0xd541b5837d00d2 0x4a405e80210db6 0x13cc24b84bb0022 0x9d412d82530936)) (q (w 0xde419880ad0b12 0x6006859b000e 0x162c9800510c9 0x16740bc801504b9) (w 0x48c05d81f500ce 0x126c002827d06d6 0x1a400a400584ea 0x17040a682ff1032)))) (q (q (q (w 0x5e42e480f10b26 0x94c25d825b092e 0xb7c0ad86b28023 0x97429981850b42) (w 0x7cc03388250556 0x2ec0e081c303ea 0xdac1be8123016e 0x1422f801104fa)) (q (w 0x91c13a85370936 0x166c0bc800706f2 0x1662002c001001a 0x88c24b84bb003e) (w 0x2f41be825b04a6 0x4a40018589003a 0x166c0038001000a 0x1603086928003))) (q (q (w 0x4605a87d303f9 0x69c12482390525 0x5c40ff813905c6 0x112c2ad811d0ad2) (w 0x19440d781fd1032 0x3cc2e485930fb2 0x94c25d825b092e 0x760e4800703c6)) (q (w 0x8610c80150bc9 0x19cc008857d0afe 0x73c05a806100d2 0x125c07480f1004e) (w 0x4612984bb04b6 0xe0c42d83950031 0x7dc40d83750402 0x8640b981ad0a0e))))) (q (q (q (q (w 0x15a417f82e30f6a 0x125c08e80bb0b0e 0x19442e4825b0a1a 0x8200cc0f3000e) (w 0x640e781fd00d2 0x3c42e485930ca2 0x12ec12d849701e6 0x5a200cc00704a6)) (q (w 0xf2c0d385c50eba 0x4742b9817105c6 0x3a4075801d1032 0x1cc12984bb0002) (w 0x16642ce81af0aba 0x2bc22581ff03c6 0x72407680b10ad6 0x125c28580130b12))) (q (q (w 0x168200ec00704b6 0x201401c848f102e 0xcdc03381d702e6 0x162400e812305ce) (w 0x724009844b01da 0x96c24b82750936 0x62009c0070a16 0x461db80070022)) (q (w 0x2bc030800b0b11 0x48c25e837b0af6 0x4c00880b304fa 0x2e00082750936) (w 0xbfa007c3e7001d 0x2f408c814d0052 0x19c2008c0030b12 0x19c3f9801b0676)))) (q (q (q (w 0x441aa806100d2 0x3c076850b038e 0x166412d84970a1a 0x2f40038001076e) (w 0x4e00580030b12 0xca007c00f0015 0x55c3594019830a 0x7ec12e801b02e6)) (q (w 0x1a40338015038e 0x125c28680ed0a16 0x20c412d800f06aa 0xedc00985990b3a) (w 0x162405e80070002 0x5a000c00b0006 0x5641e3848f079e 0x5c410b81730896))) (q (q (w 0xb842a1849705c6 0x91c12d87f3100a 0x1ddc076850b0b46 0x166407888310a7a) (w 0x340e4800703c6 0x1df40b4400b8002 0x15740ff8135037a 0x8b4353844b0ae6)) (q (w 0xdec24d84970446 0x168c13a825b05a6 0x34005853d0a16 0x1c00081e30392) (w 0xff442f83ea8017 0x15740ff81a7004a 0x142c3f285c10012 0x1a243f9806302f2))))))) (q (q (q (q (w 0x73c2c484970976 0x2b412d825304e6 0x166400083790b36 0x9c0758573000e) (w 0x26074800b1062 0x2405a8005039d 0x2c0748831004e 0x12fc2288248800b)) (q (w 0x1df403987250282 0x704111855d034e 0xdf435385c10b12 0x12ec05780bd06d6) (w 0x94c1bd827d0936 0x41bc859b04ea 0x1400580070b32 0x1624030802a8013))) (q (q (w 0x2bc05e80c70246 0xdec13e857b0936 0x1400480b304ea 0x5ea000c0010016) (w 0x55c412813b0032 0x7f40fd801b0386 0x19c2cc814d0172 0x125c28684bb00d2)) (q (w 0x2f412d825306aa 0xb92002c0030b12 0x5e4008801f0446 0x96c12984970976) (w 0x162405e81290b36 0x42004c5990006 0x1c000859907ce 0x3b40e480048017)))) (q (w 0x2f400483b70016 0x1c00080030b12 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h40 h48 h55 h59 h61 h95 h97 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4070 u32 32) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u23 := (R (R (R Z4025 u48 48) u87 87) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have good : Claims4 f s2199549 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u27 Z1398 27),(R (R Z2911 u104 104) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z402 u104 104),(R u98 Z1841 98),(R u63 Z3265 63),(R Z402 u104 104)⟩,⟨Z671,(R Z2193 u59 59),Z3763,Z671⟩,⟨Z1076,(R (R Z2615 u55 55) u59 59),Z4111,Z1076⟩⟩,⟨⟨Z172,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2969,Z172⟩,⟨Z486,(R Z1900 u97 97),Z3462,Z486⟩,⟨(R (R u15 Z747 15) u31 31),Z2257,Z3817,(R (R u15 Z747 15) u31 31)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2680,(R (R Z4139 u48 48) u112 112),(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u95 Z1634 95) 96),(R Z3016 u114 114),(R u65 Z233 65)⟩,⟨Z547,(R (R Z2010 u111 111) u119 119),Z3574,Z547⟩,⟨(R u82 Z910 82),(R (R Z2325 u111 111) u125 125),Z3868,(R u82 Z910 82)⟩,⟨Z1235,(R (R Z2726 u55 55) u61 61),Z1235,Z1235⟩⟩,⟨⟨Z300,Z1777,Z3195,Z300⟩,⟨Z614,Z2117,Z3644,Z614⟩,⟨(R u82 Z998 82),(R Z2381 u112 112),Z3913,(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),Z2793,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z1432 96),(R (R Z2935 u59 59) u61 61),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z426 1),Z1867,Z3318,(R u1 Z426 1)⟩,⟨Z715,Z2200,Z3784,Z715⟩,⟨(R u82 Z1103 82),Z2623,(R (R Z4115 u48 48) u112 112),(R u82 Z1103 82)⟩⟩,⟨⟨Z185,(R u29 Z1508 29),Z2994,Z185⟩,⟨(R Z506 u66 66),(R u98 Z1936 98),Z3467,(R Z506 u66 66)⟩,⟨Z777,Z2269,Z3833,Z777⟩,⟨(R u23 Z1186 23),Z2691,Z4157,(R u23 Z1186 23)⟩⟩,⟨⟨Z244,(R (R u96 Z1658 96) u128 128),(R Z3093 u59 59),Z244⟩,⟨Z571,(R Z2086 u33 33),Z3579,Z571⟩,⟨(R u27 Z926 27),Z2339,Z3879,(R u27 Z926 27)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R (R Z2750 u119 119) u125 125),(R u29 (R u27 Z1248 27) 29),(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z1789,(R Z3200 u61 61),(R u23 (R u15 Z317 15) 23)⟩,⟨Z618,(R u98 Z2145 98),Z3703,Z618⟩,⟨(R u82 Z1009 82),(R u63 (R u15 Z2401 15) 63),Z3930,(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),(R Z2802 u114 114),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1439 96),Z2948,(R u65 Z117 65)⟩,⟨(R u65 Z441 65),Z1881,Z3325,(R u65 Z441 65)⟩,⟨Z720,(R Z2218 u111 111),Z3792,Z720⟩,⟨(R u82 Z1113 82),(R (R Z2645 u119 119) u123 123),Z4128,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1538 96),Z3001,(R u1 Z205 1)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u98 Z1949 98),Z3495,(R u27 (R u15 Z518 15) 27)⟩,⟨(R (R Z803 u32 32) u48 48),Z2276,Z3841,(R (R Z803 u32 32) u48 48)⟩,⟨(R u96 Z1222 96),(R Z2696 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z281,(R u98 Z1736 98),Z3112,Z281⟩,⟨Z599,Z2094,Z3594,Z599⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),Z2364,Z3883,(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R (R Z1286 u81 81) u93 93),Z2755,(R (R Z1286 u81 81) u93 93),(R (R Z1286 u81 81) u93 93)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z1795 u97 97),Z3222,(R (R Z347 u79 79) u87 87)⟩,⟨(R u29 (R u15 Z632 15) 29),(R u98 Z2154 98),Z3721,(R u29 (R u15 Z632 15) 29)⟩,⟨Z1023,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3951,Z1023⟩,⟨Z1337,Z2870,Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u29 Z1464 29),(R Z2963 u125 125),(R u65 Z127 65)⟩,⟨(R u65 Z449 65),Z1892,Z3335,(R u65 Z449 65)⟩,⟨(R u15 Z726 15),Z2223,Z3805,(R u15 Z726 15)⟩,⟨(R u82 Z1121 82),Z2656,(R (R Z4135 u48 48) u112 112),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1542 96),Z3010,(R u65 Z226 65)⟩,⟨(R u27 Z528 27),Z1997,Z3540,(R u27 Z528 27)⟩,⟨(R u96 Z820 96),Z2307,Z3859,(R u96 Z820 96)⟩,⟨(R u96 Z1226 96),Z2719,(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨Z289,Z1752,(R (R Z3119 u123 123) u128 128),Z289⟩,⟨Z607,Z2106,Z3613,Z607⟩,⟨(R u18 Z981 18),(R Z2376 u112 112),Z3906,(R u18 Z981 18)⟩,⟨(R u18 Z1303 18),Z2782,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z385,(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),Z385⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z2163 98),Z3738,(R (R Z665 u79 79) u93 93)⟩,⟨(R u29 (R u23 Z1038 23) 29),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3957,(R u29 (R u23 Z1038 23) 29)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u27 Z1402 27),Z2912,(R u65 Z24 65)⟩,⟨(R Z403 u104 104),(R Z1850 u104 104),(R u63 Z3266 63),(R Z403 u104 104)⟩,⟨Z687,(R Z2195 u59 59),Z3765,Z687⟩,⟨(R u18 Z1081 18),(R (R Z2616 u55 55) u59 59),Z4112,(R u18 Z1081 18)⟩⟩,⟨⟨Z175,Z1500,Z2978,Z175⟩,⟨Z489,(R Z1903 u97 97),Z3463,Z489⟩,⟨(R (R u15 Z748 15) u31 31),Z2258,Z3823,(R (R u15 Z748 15) u31 31)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2681,(R (R Z4140 u48 48) u112 112),(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u95 Z1635 95) 96),(R Z3017 u114 114),(R u65 Z237 65)⟩,⟨(R (R Z559 u79 79) u91 91),(R u40 Z2021 40),Z3575,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2326 u111 111) u125 125),Z3873,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2732,(R u29 (R u27 Z1236 27) 29),(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z1778,Z3196,(R u23 (R u15 Z308 15) 23)⟩,⟨Z615,(R u34 Z2119 34),Z3665,Z615⟩,⟨(R u82 Z999 82),(R u63 Z2394 63),Z3914,(R u82 Z999 82)⟩,⟨(R u82 Z1322 82),Z2794,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1433 96),(R (R Z2938 u59 59) u61 61),Z88⟩,⟨(R u65 Z434 65),Z1868,Z3319,(R u65 Z434 65)⟩,⟨Z716,Z2205,Z3786,Z716⟩,⟨(R u82 Z1107 82),(R (R Z2641 u119 119) u123 123),Z4122,(R u82 Z1107 82)⟩⟩,⟨⟨Z187,(R u29 Z1509 29),Z2995,Z187⟩,⟨(R Z509 u66 66),(R u98 Z1937 98),Z3472,(R Z509 u66 66)⟩,⟨(R u15 Z778 15),(R Z2270 u112 112),Z3835,(R u15 Z778 15)⟩,⟨(R u23 Z1188 23),Z2692,Z4158,(R u23 Z1188 23)⟩⟩,⟨⟨Z275,(R u34 Z1719 34),(R Z3094 u59 59),Z275⟩,⟨Z593,(R Z2089 u33 33),Z3589,Z593⟩,⟨(R u27 (R u23 Z934 23) 27),Z2361,Z3880,(R u27 (R u23 Z934 23) 27)⟩,⟨Z1271,(R Z2751 u125 125),Z1271,Z1271⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z1790,(R Z3201 u61 61),(R u23 (R u15 Z320 15) 23)⟩,⟨(R u29 (R u15 Z621 15) 29),(R u98 Z2148 98),Z3706,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1011 82),(R u63 (R u15 Z2402 15) 63),(R (R Z3931 u48 48) u112 112),(R u82 Z1011 82)⟩,⟨(R u82 Z1331 82),(R Z2804 u114 114),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1444 u91 91),(R (R Z2959 u123 123) u125 125),(R u65 Z118 65)⟩,⟨(R u65 Z443 65),Z1882,Z3327,(R u65 Z443 65)⟩,⟨Z721,(R (R Z2219 u111 111) u123 123),Z3799,Z721⟩,⟨(R u82 Z1114 82),(R (R Z2646 u119 119) u123 123),Z4129,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1539 96),Z3003,(R u1 Z206 1)⟩,⟨(R u15 Z519 15),(R u98 Z1950 98),Z3496,(R u15 Z519 15)⟩,⟨Z814,(R Z2299 u61 61),Z3848,Z814⟩,⟨(R u96 Z1223 96),(R Z2697 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨Z282,(R u98 Z1739 98),Z3113,Z282⟩,⟨Z600,Z2096,Z3595,Z600⟩,⟨Z970,Z2365,Z3884,Z970⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z2768,(R (R (R Z1287 u81 81) u91 91) u93 93),(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z1796 u97 97),Z3223,(R (R Z350 u79 79) u87 87)⟩,⟨(R u29 (R u15 Z634 15) 29),(R u98 Z2157 98),Z3722,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u29 (R u23 Z1025 23) 29),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3952 u48 48) u112 112),(R u29 (R u23 Z1025 23) 29)⟩,⟨(R u27 Z1344 27),Z2872,(R u27 Z1344 27),(R u27 Z1344 27)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2964 u123 123) u125 125),(R u65 Z128 65)⟩,⟨(R u65 Z450 65),Z1893,Z3337,(R u65 Z450 65)⟩,⟨(R u15 Z729 15),Z2233,Z3806,(R u15 Z729 15)⟩,⟨(R u23 Z1130 23),(R Z2673 u50 50),(R (R Z4136 u48 48) u112 112),(R u23 Z1130 23)⟩⟩,⟨⟨(R u65 Z227 65),Z1545,(R Z3012 u114 114),(R u65 Z227 65)⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3543,(R u27 (R u15 Z529 15) 27)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2320,Z3861,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1227,(R (R Z2721 u55 55) u61 61),Z1227,Z1227⟩⟩,⟨⟨Z293,Z1763,(R (R Z3120 u123 123) u128 128),Z293⟩,⟨Z611,(R Z2112 u97 97),Z3620,Z611⟩,⟨(R u18 Z983 18),(R Z2377 u112 112),Z3908,(R u18 Z983 18)⟩,⟨(R u18 Z1306 18),Z2783,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z391,(R u98 Z1829 98),(R (R Z3227 u125 125) u128 128),Z391⟩,⟨(R (R Z667 u79 79) u93 93),Z2166,Z3739,(R (R Z667 u79 79) u93 93)⟩,⟨(R u29 Z1043 29),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4105 u48 48) u112 112),(R u29 Z1043 29)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z2907 u119 119) u128 128),(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u27 Z1403 27),(R (R Z2933 u59 59) u61 61),(R u65 Z25 65)⟩,⟨(R Z404 u104 104),Z1852,(R u63 Z3269 63),(R Z404 u104 104)⟩,⟨Z703,(R Z2196 u59 59),Z3773,Z703⟩,⟨(R u18 Z1087 18),(R (R Z2619 u55 55) u59 59),Z4113,(R u18 Z1087 18)⟩⟩,⟨⟨Z176,(R u29 Z1506 29),(R Z2990 u50 50),Z176⟩,⟨Z497,Z1905,Z3464,Z497⟩,⟨(R (R u15 Z749 15) u31 31),Z2259,Z3826,(R (R u15 Z749 15) u31 31)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2682,Z4153,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u95 Z1637 95) 96),Z3071,(R u65 Z238 65)⟩,⟨(R (R Z564 u79 79) u91 91),Z2064,Z3577,(R (R Z564 u79 79) u91 91)⟩,⟨Z917,(R (R Z2328 u111 111) u125 125),Z3874,Z917⟩,⟨(R u29 Z1242 29),(R (R Z2747 u119 119) u125 125),(R u29 Z1242 29),(R u29 Z1242 29)⟩⟩,⟨⟨(R u15 Z309 15),Z1780,(R Z3198 u61 61),(R u15 Z309 15)⟩,⟨Z616,(R u34 Z2125 34),Z3686,Z616⟩,⟨(R u82 Z1000 82),(R u63 Z2396 63),Z3928,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),Z2795,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1437 96),Z2946,(R u1 Z100 1)⟩,⟨(R u65 Z437 65),(R Z1874 u33 33),Z3321,(R u65 Z437 65)⟩,⟨Z718,Z2211,Z3787,Z718⟩,⟨(R u82 Z1108 82),(R (R Z2642 u119 119) u123 123),(R (R Z4124 u48 48) u112 112),(R u82 Z1108 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u29 Z1510 29),Z2997,(R Z190 u66 66)⟩,⟨(R Z510 u66 66),(R u98 Z1938 98),Z3488,(R Z510 u66 66)⟩,⟨(R u15 Z779 15),(R Z2271 u112 112),Z3837,(R u15 Z779 15)⟩,⟨(R u23 Z1189 23),Z2693,Z4165,(R u23 Z1189 23)⟩⟩,⟨⟨Z276,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3096 u59 59),Z276⟩,⟨Z594,Z2091,Z3591,Z594⟩,⟨(R u27 (R u23 Z935 23) 27),Z2362,Z3881,(R u27 (R u23 Z935 23) 27)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R Z2752 u119 119) u125 125),(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z330,Z1792,Z3220,Z330⟩,⟨(R u29 Z628 29),(R u98 Z2151 98),Z3718,(R u29 Z628 29)⟩,⟨(R u82 Z1012 82),Z2488,Z3938,(R u82 Z1012 82)⟩,⟨(R u82 Z1332 82),(R Z2805 u114 114),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u29 Z1453 29),(R (R Z2960 u123 123) u125 125),(R u65 Z125 65)⟩,⟨(R u65 Z446 65),Z1886,Z3328,(R u65 Z446 65)⟩,⟨Z723,(R (R Z2221 u111 111) u123 123),Z3801,Z723⟩,⟨(R u82 Z1115 82),Z2647,Z4131,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1540 96),Z3004,(R u65 Z221 65)⟩,⟨(R u27 Z522 27),(R Z1955 u104 104),Z3538,(R u27 Z522 27)⟩,⟨(R u96 Z815 96),(R Z2300 u61 61),Z3854,(R u96 Z815 96)⟩,⟨Z1224,(R Z2699 u114 114),Z1224,Z1224⟩⟩,⟨⟨Z287,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3117,Z287⟩,⟨Z605,Z2102,Z3596,Z605⟩,⟨(R u18 Z971 18),Z2374,Z3885,(R u18 Z971 18)⟩,⟨Z1288,(R Z2779 u50 50),Z1288,Z1288⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R u34 Z1802 34),(R (R Z3224 u125 125) u128 128),(R (R Z351 u79 79) u87 87)⟩,⟨Z651,(R u98 Z2160 98),Z3724,Z651⟩,⟨(R u29 Z1032 29),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3955,(R u29 Z1032 29)⟩,⟨(R u27 Z1355 27),(R Z2881 u55 55),(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2965,(R u65 Z129 65)⟩,⟨(R u65 Z452 65),Z1894,Z3339,(R u65 Z452 65)⟩,⟨(R u15 Z735 15),Z2252,Z3808,(R u15 Z735 15)⟩,⟨(R u23 Z1141 23),Z2678,(R (R Z4137 u48 48) u112 112),(R u23 Z1141 23)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1551 u93 93),(R Z3013 u114 114),(R u65 Z231 65)⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3566,(R u27 (R u15 Z531 15) 27)⟩,⟨(R u82 Z906 82),(R (R Z2323 u111 111) u125 125),Z3864,(R u82 Z906 82)⟩,⟨(R u96 Z1228 96),(R (R Z2722 u55 55) u61 61),(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1768 u33 33),(R (R Z3122 u123 123) u128 128),(R Z296 u66 66)⟩,⟨Z612,(R Z2114 u97 97),Z3633,Z612⟩,⟨(R u18 Z985 18),(R Z2378 u112 112),(R (R Z3909 u48 48) u112 112),(R u18 Z985 18)⟩,⟨Z1311,Z2787,Z1311,Z1311⟩⟩,⟨⟨Z400,(R u98 Z1839 98),(R u63 Z3235 63),Z400⟩,⟨(R (R Z668 u79 79) u93 93),Z2170,Z3741,(R (R Z668 u79 79) u93 93)⟩,⟨Z1059,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4108,Z1059⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u27 Z1404 27),(R (R Z2934 u59 59) u61 61),(R u65 Z28 65)⟩,⟨(R Z405 u104 104),Z1866,Z3317,(R Z405 u104 104)⟩,⟨Z714,Z2198,Z3774,Z714⟩,⟨(R u18 Z1089 18),(R (R Z2620 u55 55) u59 59),Z4114,(R u18 Z1089 18)⟩⟩,⟨⟨Z184,(R u29 Z1507 29),Z2992,Z184⟩,⟨Z498,(R u34 Z1911 34),Z3465,Z498⟩,⟨(R (R u15 Z750 15) u31 31),Z2265,Z3830,(R (R u15 Z750 15) u31 31)⟩,⟨Z1182,Z2690,Z4154,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u95 Z1640 95) 96),(R Z3092 u59 59),(R u65 Z239 65)⟩,⟨Z565,Z2076,Z3578,Z565⟩,⟨(R u27 (R u23 Z922 23) 27),Z2329,Z3875,(R u27 (R u23 Z922 23) 27)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R (R Z2748 u119 119) u125 125),(R u29 (R u27 Z1247 27) 29),(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z1781,(R Z3199 u61 61),(R u23 (R u15 Z314 15) 23)⟩,⟨Z617,(R u34 Z2131 34),Z3697,Z617⟩,⟨(R u82 Z1008 82),(R u63 (R u15 Z2398 15) 63),Z3929,(R u82 Z1008 82)⟩,⟨(R u82 Z1328 82),Z2799,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1438 96),Z2947,(R u65 Z115 65)⟩,⟨(R u65 Z440 65),Z1880,Z3323,(R u65 Z440 65)⟩,⟨Z719,(R (R Z2217 u111 111) u123 123),Z3789,Z719⟩,⟨(R u82 Z1109 82),(R Z2643 u119 119),Z4127,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1526 u32 32),Z2998,(R Z191 u66 66)⟩,⟨Z512,(R u98 Z1948 98),Z3493,Z512⟩,⟨(R u15 Z782 15),(R Z2275 u112 112),Z3840,(R u15 Z782 15)⟩,⟨(R u23 Z1192 23),(R Z2694 u114 114),(R u23 Z1192 23),(R u23 Z1192 23)⟩⟩,⟨⟨Z277,(R u98 Z1735 98),Z3111,Z277⟩,⟨Z595,Z2093,Z3593,Z595⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),Z2363,Z3882,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),Z2753,(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R (R Z1283 u81 81) u91 91) u93 93)⟩⟩,⟨⟨Z333,(R Z1794 u97 97),Z3221,Z333⟩,⟨(R u29 (R u15 Z630 15) 29),(R u98 Z2152 98),Z3719,(R u29 (R u15 Z630 15) 29)⟩,⟨Z1021,Z2499,Z3949,Z1021⟩,⟨(R u82 Z1334 82),Z2859,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u29 Z1455 29),(R (R Z2961 u123 123) u125 125),(R u65 Z126 65)⟩,⟨(R u65 Z447 65),Z1888,Z3333,(R u65 Z447 65)⟩,⟨(R u15 Z725 15),(R (R Z2222 u111 111) u123 123),Z3803,(R u15 Z725 15)⟩,⟨(R u82 Z1120 82),Z2652,Z4132,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1541 96),Z3007,(R u65 Z225 65)⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1984 u55 55),Z3539,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u96 Z817 96),(R Z2302 u61 61),Z3858,(R u96 Z817 96)⟩,⟨(R u96 Z1225 96),Z2700,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z288,Z1746,(R (R Z3118 u123 123) u128 128),Z288⟩,⟨Z606,Z2103,Z3603,Z606⟩,⟨(R u18 Z972 18),Z2375,Z3886,(R u18 Z972 18)⟩,⟨(R u18 Z1299 18),Z2781,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R u98 Z1827 98),(R (R Z3225 u125 125) u128 128),(R (R Z352 u79 79) u87 87)⟩,⟨Z653,(R u98 Z2161 98),Z3735,Z653⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2525,Z3956,(R u29 (R u23 Z1037 23) 29)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2898,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2966,(R u65 Z130 65)⟩,⟨Z459,Z1898,Z3341,Z459⟩,⟨(R (R u15 Z745 15) u31 31),Z2253,Z3809,(R (R u15 Z745 15) u31 31)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2679,(R (R Z4138 u48 48) u112 112),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 (R u95 Z1633 95) 96),(R Z3015 u114 114),(R u65 Z232 65)⟩,⟨Z542,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3572,Z542⟩,⟨(R u82 Z907 82),(R Z2324 u111 111),Z3866,(R u82 Z907 82)⟩,⟨(R Z1231 u87 87),(R (R Z2724 u55 55) u61 61),(R Z1231 u87 87),(R Z1231 u87 87)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1769 u33 33),Z3177,(R Z298 u66 66)⟩,⟨Z613,(R Z2115 u97 97),Z3639,Z613⟩,⟨(R u82 Z997 82),(R Z2379 u112 112),Z3912,(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),Z2788,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z401 u104 104),(R u98 Z1840 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z401 u104 104)⟩,⟨(R (R Z670 u79 79) u93 93),(R Z2191 u59 59),Z3756,(R (R Z670 u79 79) u93 93)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2594,Z4110,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨Z1394,(R (R (R Z2910 u104 104) u119 119) u128 128),Z1394,Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
