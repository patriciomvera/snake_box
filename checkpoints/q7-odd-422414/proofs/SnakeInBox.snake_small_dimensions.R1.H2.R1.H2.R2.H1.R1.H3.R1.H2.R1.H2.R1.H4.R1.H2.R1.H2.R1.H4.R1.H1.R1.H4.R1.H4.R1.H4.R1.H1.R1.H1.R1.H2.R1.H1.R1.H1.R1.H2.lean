import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (lf 32438747488267) (lf 5033746447) (lf 68726792233005)) (node (node (lf 96216999387275) (lf 128655075131446) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849705) (lf 14832804051) (lf 2039929)) (node (lf 819742003801768070) (lf 66524279021593) (lf 1810525) (lf 3522847)) (node (lf 53328528777233) (lf 56630687883271) (lf 133606435250403) (lf 3490135))) (node (node (node (lf 1368199) (lf 119856431841296) (lf 1368199) (lf 1368199)) (lf 837765199746654346) (lf 62127843418129) (lf 1657386792527921232)) (node (node (lf 82209907429036952849072136) (lf 1917034) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 100617462112403) (lf 14564384967) (lf 68727329235005)) (node (lf 32437673631771) (lf 33539064487963) (lf 105181121517887267174711324) (lf 3457325)) (node (lf 1417385) (lf 14564270279) (lf 127558852821190) (lf 3539297))) (node (node (node (lf 2885902347) (lf 128653061865496) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 50033618231379) (lf 1666395641519685682)) (node (node (lf 1812111379) (lf 133055537627226) (lf 1812111379) (lf 1812111379)) (lf 4094107701) (lf 66526963769369) (lf 25636356158)) (node (lf 51129505521691) (lf 68723570860061) (lf 9298167940976811278492) (lf 3506487)) (node (lf 127005875314855) (lf 58829979607051) (lf 132506789404873) (lf 3441003))) (node (node (node (lf 918828891648401546) (lf 117658348077086) (lf 918828891648401546) (lf 918828891648401546)) (lf 96218744414351) (lf 120410953375891) (lf 68727597867093)) (node (node (lf 10671562899) (lf 138554169589866) (lf 10671562899) (lf 10671562899)) (lf 11437260579666835947558) (lf 9150593986187708924056) (lf 3449251)) (node (lf 10551960966121102983182) (lf 4228309023) (lf 53332555735073) (lf 3162439)) (node (lf 7046897705) (lf 7315628109) (lf 130307900137643) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 10994520702001000833034) (lf 1504253957554880526) (lf 139104396091627)) (node (node (lf 96217938911371) (lf 117660227125306) (lf 96217938911371) (lf 96217938911371)) (lf 1080961229026328744) (lf 16443449557) (lf 66527500640313)) (node (lf 1253401) (lf 136901614297269) (lf 53332555816989) (lf 3178789)) (node (lf 88521357631641) (lf 127008023044231) (lf 1892455) (lf 3391835))) (node (node (node (lf 40133852274697) (lf 131951059927056) (lf 40133852274697) (lf 40133852274697)) (lf 4094009387) (lf 123709085556881) (lf 16175177961)) (node (node (lf 97317584773263) (lf 2064508) (lf 97317584773263) (lf 97317584773263)) (lf 133602810945683) (lf 53332287348821) (lf 1711436585662906428)) (node (lf 50031738724379) (lf 11584834534455804051482) (lf 123709890977949) (lf 3457327)) (node (lf 1368103) (lf 15638077641) (lf 127008761233574) (lf 3309923))) (node (node (node (lf 13624254603) (lf 1277980) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 63228026216531) (lf 133605898215603)) (node (node (lf 1220755) (lf 128657893703776) (lf 1220755) (lf 1220755)) (lf 12416622771) (lf 136903762043093) (lf 2040049)) (node (lf 121508719763613) (lf 139100906021045) (lf 6510338135) (lf 3359035)) (node (lf 127005338427527) (lf 129206375243915) (lf 128108608430249) (lf 3244397))) (node (node (node (lf 1140973575) (lf 128653464518686) (lf 1140973575) (lf 1140973575)) (lf 96768768655502) (lf 1089988771796639890) (lf 13724936103172250435636)) (node (node (lf 12282224793) (lf 138555109113976) (lf 12282224793) (lf 12282224793)) (lf 101717107957927) (lf 51133398212635) (lf 3383707)) (node (lf 10551960982613777399822) (lf 178126521466952) (lf 12986944728738600452128) (lf 3359055)) (node (lf 15637749927) (lf 15906480331) (lf 1062978719843958954) (lf 3309941)))) (node (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (lf 96218878664843) (lf 5436448785) (lf 139104127639725)) (node (node (lf 783713206245908618) (lf 128655343566906) (lf 783713206245908618) (lf 783713206245908618)) (lf 1466419) (lf 9003002018649834406036) (lf 1693419987324829752)) (node (lf 10268876937) (lf 136901614280857) (lf 68725718605853) (lf 3309861)) (node (lf 123705863954585) (lf 5436416071) (lf 56631493189671) (lf 3244381))) (node (node (node (lf 92919001391241) (lf 86871619387416) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 132505178546321) (lf 16175145137)) (node (node (lf 114910844690577) (lf 128657222615126) (lf 114910844690577) (lf 114910844690577)) (lf 133603213598867) (lf 53332287348761) (lf 16980549821)) (node (lf 50029859659787) (lf 103366643826858) (lf 123709890928797) (lf 3244337)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 62129454243881) (lf 3457383))) (node (node (node (lf 909820592747806859) (lf 126454307012636) (lf 909820592747806859) (lf 909820592747806859)) (lf 34637770711055) (lf 12470512451469814947858) (lf 1099011914909499570)) (node (node (lf 1728659) (lf 138553498501216) (lf 1728659) (lf 1728659)) (lf 12685090997) (lf 136903762043081) (lf 3162371)) (node (lf 990879889489035404) (lf 139100905971869) (lf 778331) (lf 3350935)) (node (lf 1035927981128999046) (lf 128656552321162) (lf 1117024664621220008) (lf 3408241))) (node (node (node (lf 25840603750411) (lf 100067235512366) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688745) (lf 6241820755) (lf 139104664576213)) (node (lf 14429905049) (lf 101167352135846) (lf 12765570287405265141786) (lf 3522841)) (node (lf 18144022470681) (lf 14228750536) (lf 15101304993) (lf 3490127)) (node (lf 12416524425) (lf 14027432077) (lf 68727060930667) (lf 3424633)))) (node (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 7584096337) (lf 1135039063399170220)) (node (node (lf 44531361898509) (lf 1753174) (lf 44531361898509) (lf 44531361898509)) (lf 63225878470707) (lf 1540282755513507922) (lf 1121530463204868280)) (node (lf 12416393353) (lf 1116994424628641944) (lf 53332555702301) (lf 3162411)) (node (lf 123705863938193) (lf 5436416009) (lf 1612345298024710182) (lf 3408225))) (node (node (node (lf 900812294652502150) (lf 117657945423896) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 1080978823225868432) (lf 64329148424243)) (node (node (lf 7674638256168252850316) (lf 123159932829786) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 53332287332377) (lf 139104664395965)) (node (lf 85231410240267290920763402) (lf 12550815914) (lf 139103053652125) (lf 3359031)) (node (lf 100617059377319) (lf 58829979623499) (lf 66528037642281) (lf 3309929))) (node (node (node (lf 112710479093899) (lf 138548935098396) (lf 112710479093899) (lf 112710479093899)) (lf 11142112669538808283150) (lf 133605361361107) (lf 66528306159701)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 16443220149) (lf 136903762026649) (lf 3285391)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 778271) (lf 3227973)) (node (lf 3825541159) (lf 6241755211) (lf 1630362445917470794) (lf 3506545))) (node (node (node (lf 2080497671) (lf 1490998) (lf 2080497671) (lf 2080497671)) (lf 11215841098488869093392) (lf 7852499029) (lf 1135043461982863540)) (node (lf 12282224775) (lf 31339772715033) (lf 14765744338) (lf 3408159)) (node (lf 53328528793625) (lf 56630687899719) (lf 63229100089443) (lf 3359063)) (node (lf 1400875) (lf 8707854109071898132620) (lf 68726792478765) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (lf 58827831894059) (lf 1504253957957566534) (lf 13429734148749316948012)) (node (node (lf 87420906365063) (lf 136351656640566) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849681) (lf 16443416787) (lf 66528306077785)) (node (lf 963857191877623942) (lf 11511025036863824265240) (lf 53332555817045) (lf 3178785)) (node (lf 53328528744465) (lf 12027736550504451858438) (lf 15705358563) (lf 3539287))) (node (node (node (lf 1630343) (lf 123154966773776) (lf 1630343) (lf 1630343)) (lf 1053937981860438154) (lf 62128917192777) (lf 1657386792527921200)) (node (node (lf 97316511015053) (lf 1966192) (lf 97316511015053) (lf 97316511015053)) (lf 133602945179827) (lf 14430134471) (lf 68726792364093)) (node (lf 50029859676187) (lf 33539064422427) (lf 123709890978005) (lf 3359023)) (node (lf 1482921) (lf 15638012103) (lf 127558852821158) (lf 3162467))) (node (node (node (lf 5033385995) (lf 131951596797976) (lf 5033385995) (lf 5033385995)) (lf 12684992653) (lf 63227757764691) (lf 1666395090623021106)) (node (node (lf 3422773267) (lf 136354072559706) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 66526426767385) (lf 2072825)) (node (lf 51131384569883) (lf 68723570810909) (lf 9298154428528259072156) (lf 3522871)) (node (lf 127004935774343) (lf 12175328519691929477130) (lf 132506789404841) (lf 3457387))) (node (node (node (lf 918828892453707914) (lf 119857371365406) (lf 918828892453707914) (lf 918828892453707914)) (lf 792729753094504590) (lf 133605092909203) (lf 68727597867061)) (node (node (lf 12282175635) (lf 136355548954736) (lf 12282175635) (lf 12282175635)) (lf 1396149973103861810) (lf 1794139) (lf 3482023)) (node (lf 10551960982613844549658) (lf 4228243487) (lf 53332287299617) (lf 3162443)) (node (lf 11879653543) (lf 7315496973) (lf 129207851638955) (lf 3506547)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (lf 10994736874783114616842) (lf 1712209) (lf 132507057873101)) (node (node (lf 96217938911367) (lf 119859250413626) (lf 96217938911367) (lf 96217938911367)) (lf 1080961229026328720) (lf 16443482325) (lf 1693419988130267224)) (node (lf 48932092911641) (lf 101717107875993) (lf 68725718605909) (lf 3195173)) (node (lf 88521357631633) (lf 117661167575174) (lf 57731273482311) (lf 3473755))) (node (node (node (lf 84122371432583) (lf 136349106503696) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 132505178579089) (lf 132507057856689)) (node (node (lf 97317584773261) (lf 119861129461846) (lf 97317584773261) (lf 97317584773261)) (lf 102816619585683) (lf 66526426882133) (lf 1711436585126035516)) (node (lf 32437673615379) (lf 11584834534455803985946) (lf 121510733455517) (lf 3506479)) (node (lf 30239724216359) (lf 14027399305) (lf 1908841) (lf 3342691))) (node (node (node (lf 11476787339) (lf 117658213859356) (lf 11476787339) (lf 11476787339)) (lf 26941189349415) (lf 50033618214931) (lf 134156727894226)) (node (node (lf 12013707411) (lf 131956428636256) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 119311441764505) (lf 2040033)) (node (lf 121508719730837) (lf 103916399599773) (lf 794719) (lf 3391803)) (node (lf 127005875298439) (lf 129207314768011) (lf 132506789159081) (lf 3309933))) (node (node (node (lf 25840603766799) (lf 131951999451166) (lf 25840603766799) (lf 25840603766799)) (lf 96218677297294) (lf 1089990970819895442) (lf 139104933028083)) (node (lf 14429708441) (lf 12416639155) (lf 12765570287955625001034) (lf 3375377)) (node (lf 10805829775) (lf 1679561) (lf 12986944728738332016672) (lf 3408207)) (node (lf 12416589993) (lf 13758980237) (lf 129758144315562) (lf 3342709)))) (node (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 6510223433) (lf 130307900154029)) (node (node (lf 783713206245908614) (lf 131953878499386) (lf 783713206245908614) (lf 783713206245908614)) (lf 32439284441139) (lf 1761367) (lf 16712114393)) (node (lf 14563877013) (lf 136901614182553) (lf 68725987057749) (lf 3326245)) (node (lf 123705863954577) (lf 5973286983) (lf 1612345848116297798) (lf 3342685))) (node (node (node (lf 110511187435657) (lf 100065759117336) (lf 110511187435657) (lf 110511187435657)) (lf 90673421238059478307651596) (lf 132506252353681) (lf 1085497268139327664)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 837769598330101906) (lf 66526426882121) (lf 16980484317)) (node (lf 50031738740763) (lf 103366643826858) (lf 123709890863261) (lf 3162419)) (node (lf 56628540137479) (lf 1663051) (lf 66527500755017) (lf 3506535))) (node (node (node (lf 86321394720907) (lf 128653330300956) (lf 86321394720907) (lf 86321394720907)) (lf 11142112670088899674150) (lf 12470512453668838203410) (lf 133605831098546)) (node (node (lf 14161436819) (lf 128658296356966) (lf 14161436819) (lf 14161436819)) (lf 12416622741) (lf 119311441666201) (lf 3187075)) (node (lf 990895282853224596) (lf 139100905906333) (lf 6376087583) (lf 3547567)) (node (lf 1035927981531652230) (lf 128657491845258) (lf 1925227) (lf 3441009))) (node (node (node (lf 2080497675) (lf 1425454) (lf 2080497675) (lf 2080497675)) (lf 62125695688721) (lf 7852433491) (lf 139104664576181)) (node (lf 12282224787) (lf 1515577) (lf 121510733439179) (lf 3244315)) (node (lf 18144022470673) (lf 1630279) (lf 15101272273) (lf 3539279)) (node (lf 15637881001) (lf 15906611405) (lf 62129722712141) (lf 3449251)))) (node (node (node (node (lf 1171591) (lf 100065222246416) (lf 1171591) (lf 1171591)) (lf 129205167055019) (lf 6510223377) (lf 1974385)) (node (node (lf 44532435656719) (lf 1785946) (lf 44532435656719) (lf 44532435656719)) (lf 11289920813158069854226) (lf 1540282755513507910) (lf 2072701)) (node (lf 14563877001) (lf 1116994424494424216) (lf 68725987057693) (lf 3244331)) (node (lf 1008894837821505688) (lf 7047159881) (lf 128108608643271) (lf 3440993))) (node (node (node (lf 1138699) (lf 119856968712216) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 1080987069898653840) (lf 63228563054643)) (node (node (lf 7674638256168252850312) (lf 126458467762266) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3825639475) (lf 66526426865689) (lf 139104127525053)) (node (lf 85232590957988797898440714) (lf 1548349) (lf 9298167940976811344076) (lf 3408183)) (node (lf 96218610196615) (lf 7181393995) (lf 13282160193960348811304) (lf 3342697))) (node (node (node (lf 95118293082253) (lf 100066161770526) (lf 95118293082253) (lf 95118293082253)) (lf 97318524510375) (lf 120410819158163) (lf 66528306159669)) (node (node (lf 117108525703317) (lf 138553901154406) (lf 117108525703317) (lf 117108525703317)) (lf 9002857885867424759956) (lf 123709622395033) (lf 3293443)) (node (lf 1302559) (lf 4228341807) (lf 1843297) (lf 3260741)) (node (lf 7046766631) (lf 7315497035) (lf 1630362445917470762) (lf 3539313))) (node (node (node (lf 3154239495) (lf 117659958689846) (lf 3154239495) (lf 3154239495)) (lf 97318524526737) (lf 6241820693) (lf 1117027414004367540)) (node (lf 14429708423) (lf 66524279136297) (lf 14765744330) (lf 3440927)) (node (lf 53328528793617) (lf 6912925767) (lf 194620672491619) (lf 3408215)) (node (lf 32438747504683) (lf 5436432455) (lf 59930564993069) (lf 3375485))))) (node (node (node (node (node (lf 141838208024582) (lf 3506557) (lf 141838208024582) (lf 141838208024582)) (lf 58827026554891) (lf 1504253957957566478) (lf 13429788191944845393964)) (node (node (lf 96216999387271) (lf 138550679928886) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 14295916693) (lf 66528306077753)) (node (lf 963870386017157254) (lf 11511308765289616048152) (lf 53332555817037) (lf 3244321)) (node (lf 10625473221738958618640) (lf 127008023060679) (lf 16242229475) (lf 3211609))) (node (node (node (lf 13356032135) (lf 126453501706256) (lf 13356032135) (lf 13356032135)) (lf 1053944578930204810) (lf 62127843385361) (lf 1657386792527724592)) (node (node (lf 88520417992841) (lf 1982578) (lf 88520417992841) (lf 88520417992841)) (lf 102816485367955) (lf 118761685926086) (lf 1711436585663037532)) (node (lf 32437539397651) (lf 32439015923739) (lf 123709890977997) (lf 3408175)) (node (lf 1482925) (lf 13490512009) (lf 1044962122311188646) (lf 3228003))) (node (node (node (lf 9597722763) (lf 136349643374616) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 63228026200147) (lf 134706483716275)) (node (node (lf 5570256915) (lf 138553095848026) (lf 5570256915) (lf 5570256915)) (lf 7852236853) (lf 103972048106303450790821912) (lf 2072817)) (node (lf 51131384602653) (lf 68723570745373) (lf 9298167940976408625308) (lf 3211577)) (node (lf 100617059360903) (lf 129207314784459) (lf 136904835915977) (lf 3506539))) (node (node (node (lf 918828892453732493) (lf 123155906297886) (lf 918828892453732493) (lf 918828892453732493)) (lf 96768768688294) (lf 133605361344659) (lf 13724918087124272185396)) (node (node (lf 14429659283) (lf 138554572243056) (lf 14429659283) (lf 14429659283)) (lf 1396149973103861798) (lf 51133398278219) (lf 3514795)) (node (lf 86441664369572614550798350) (lf 630857) (lf 12986944728738600517712) (lf 3244363)) (node (lf 12416524455) (lf 14027432139) (lf 129758144512202) (lf 3539315)))) (node (node (node (node (lf 9799024774) (lf 3441023) (lf 9799024774) (lf 9799024774)) (lf 10994736881380184383498) (lf 6510223437) (lf 132507057873069)) (node (node (lf 711647915559436422) (lf 123157785346106) (lf 711647915559436422) (lf 711647915559436422)) (lf 1080961229026295952) (lf 14832803989) (lf 1693419988130267192)) (node (lf 10330573028833030774804) (lf 136901614297257) (lf 51133398294557) (lf 3227941)) (node (lf 123705863954589) (lf 126457260597382) (lf 57731273482279) (lf 3490139))) (node (node (node (lf 92918464454791) (lf 138548129792016) (lf 92918464454791) (lf 92918464454791)) (lf 4094042157) (lf 132506252353737) (lf 16175177905)) (node (node (lf 114910844559501) (lf 123159664394326) (lf 114910844559501) (lf 114910844559501)) (lf 133603213631667) (lf 53332287348809) (lf 16980549869)) (node (lf 50029859659795) (lf 11584834533905444192282) (lf 121510733389981) (lf 3522863)) (node (lf 56628540153895) (lf 15638143177) (lf 66528037642343) (lf 3359079))) (node (node (node (lf 13624270987) (lf 119857237147676) (lf 13624270987) (lf 13624270987)) (lf 26941189316623) (lf 63227757748243) (lf 134156727894194)) (node (node (lf 14161191059) (lf 133055940280416) (lf 14161191059) (lf 14161191059)) (lf 12148170901) (lf 123709622509769) (lf 1974497)) (node (lf 121508719730829) (lf 139100906021037) (lf 6510338079) (lf 3506491)) (node (lf 819750800968704134) (lf 128657491853515) (lf 136904835670185) (lf 3285391))) (node (node (node (lf 2080514063) (lf 136350046027806) (lf 2080514063) (lf 2080514063)) (lf 1450033) (lf 1744981) (lf 136905641320661)) (node (lf 12282175623) (lf 12416639143) (lf 12765570287955625000986) (lf 3490065)) (node (lf 10738720910) (lf 1745097) (lf 15101305049) (lf 3440975)) (node (lf 11879653513) (lf 14832771277) (lf 129207784521898) (lf 3252619)))) (node (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (lf 102815948431499) (lf 7583965257) (lf 1135039063399415980)) (node (node (lf 783713206178758790) (lf 136351925076026) (lf 783713206178758790) (lf 783713206178758790)) (lf 63225878454323) (lf 48934106587207) (lf 16712114361)) (node (lf 12416458905) (lf 1116994424628740264) (lf 53332555767837) (lf 3211559)) (node (lf 88521223381137) (lf 7047028807) (lf 1612345848116297766) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 102264782405656) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 1080987069898653896) (lf 1990771)) (node (node (lf 7674566190327676371080) (lf 136353804124246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1089971177462849682) (lf 66526426882073) (lf 16980484285)) (node (lf 50031738707987) (lf 12617998514) (lf 139103322218653) (lf 3277107)) (node (lf 10847144907794660253702) (lf 6107537483) (lf 66527500754985) (lf 3539303))) (node (node (node (lf 95117487743115) (lf 131951865233436) (lf 95117487743115) (lf 95117487743115)) (lf 11142112670088899674126) (lf 120410953392339) (lf 2007157)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 136903762043033) (lf 3195139)) (node (lf 990895282853224588) (lf 1135011022429913260) (lf 778327) (lf 3178821)) (node (lf 1384489) (lf 1679437) (lf 59930565173323) (lf 3457393))) (node (node (node (lf 3154239499) (lf 138550143057966) (lf 3154239499) (lf 3154239499)) (lf 62125695672337) (lf 6241853525) (lf 134706483601589)) (node (lf 14429708435) (lf 31339772813337) (lf 120960977617098) (lf 3326235)) (node (lf 53328528793629) (lf 5839069255) (lf 1013430876934635680) (lf 3162451)) (node (lf 15637749897) (lf 14832738445) (lf 62129722712109) (lf 3539321)))) (node (node (node (node (lf 11208351879) (lf 102264245534736) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 7583965201) (lf 62129722695729)) (node (node (lf 44533509529617) (lf 1835104) (lf 44533509529617) (lf 44533509529617)) (lf 11289920815357093109778) (lf 1540282755446358086) (lf 68727329366109)) (node (lf 119307280490633) (lf 1531963) (lf 68725718556701) (lf 3309867)) (node (lf 1008894837821472912) (lf 7047028745) (lf 128108608643239) (lf 3490145))) (node (node (node (lf 1812062219) (lf 123155503644696) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 1080987069898621072) (lf 1666395641519816786)) (node (node (lf 7674638256168252833928) (lf 128657491050586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074931) (lf 66526963769417) (lf 1139544861982818492)) (node (lf 1286173) (lf 68723570860085) (lf 8265136760400524181660) (lf 3424567)) (node (lf 127005338443943) (lf 6107521035) (lf 13282196222757367775272) (lf 3359083))) (node (node (node (lf 112710479126669) (lf 102265185058846) (lf 112710479126669) (lf 112710479126669)) (lf 97318524510351) (lf 133604958691475) (lf 68727329415253)) (node (node (lf 954862087250813074) (lf 131957099724906) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 136903761928345) (lf 3326211)) (node (lf 18144022454287) (lf 4228341791) (lf 53332555800657) (lf 3293509)) (node (lf 3825606697) (lf 6241787981) (lf 1630362445917274154) (lf 3359091))) (node (node (node (lf 3154370575) (lf 119858981978166) (lf 3154370575) (lf 3154370575)) (lf 132503030849709) (lf 7852433429) (lf 1135041812513849524)) (node (lf 14429905055) (lf 66524279136281) (lf 120960977617098) (lf 3473695)) (node (lf 18143888220177) (lf 5839052807) (lf 194621209362531) (lf 3424599)) (node (lf 58827026571307) (lf 5436432399) (lf 68727060930637) (lf 3391869))))) (node (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 1504253957957533710) (lf 13429788193594314162220)) (node (node (lf 96217938927759) (lf 1523770) (lf 96217938927759) (lf 96217938927759)) (lf 132503030800529) (lf 14832836821) (lf 66528305946681)) (node (lf 963870386419810438) (lf 101717107974297) (lf 68725987057755) (lf 3293473)) (node (lf 10625756950164750401552) (lf 118210990497927) (lf 16242262243) (lf 3359067))) (node (node (node (lf 13745036271623) (lf 128652524994576) (lf 13745036271623) (lf 13745036271623)) (lf 3288703019) (lf 62128917192721) (lf 1657386792259289136)) (node (node (lf 114908697059465) (lf 2031736) (lf 114908697059465) (lf 114908697059465)) (lf 133603213615283) (lf 1777753) (lf 1711436585663037500)) (node (lf 50029725442067) (lf 11584834534455804051498) (lf 139103322218715) (lf 3440943)) (node (lf 12081004712) (lf 14564335817) (lf 127558852591782) (lf 3260771))) (node (node (node (lf 11476770955) (lf 138548666662936) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 50033483997203) (lf 134706483585203)) (node (node (lf 5570453523) (lf 126458870415456) (lf 5570453523) (lf 5570453523)) (lf 7852171285) (lf 123709622509781) (lf 2072801)) (node (lf 121506840682637) (lf 103916399665309) (lf 6510338139) (lf 3277113)) (node (lf 127005875364007) (lf 120410282221707) (lf 136904835915945) (lf 3539307))) (node (node (node (lf 1171471) (lf 126454441230366) (lf 1171471) (lf 1171471)) (lf 96768768688270) (lf 981902380739747986) (lf 13724936101522781667380)) (node (node (lf 10671562887) (lf 138554706460786) (lf 10671562887) (lf 10671562887)) (lf 1396149973036711974) (lf 51133398278171) (lf 3547567)) (node (lf 10551960982613844549646) (lf 696397) (lf 12986944728738600517664) (lf 3342667)) (node (lf 11342766217) (lf 14832738507) (lf 129758144512170) (lf 3277173)))) (node (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 7583965261) (lf 139104127639757)) (node (node (lf 783705509597364358) (lf 126456320278586) (lf 783705509597364358) (lf 783705509597364358)) (lf 1080961228892078224) (lf 16443416725) (lf 1693419988130136120)) (node (lf 10330573028833030774792) (lf 136901614297241) (lf 68725718605901) (lf 3260709)) (node (lf 88521357598865) (lf 1646665) (lf 57731273252903) (lf 3539291))) (node (node (node (lf 110510650499207) (lf 85772107743256) (lf 110510650499207) (lf 110510650499207)) (lf 7315267629) (lf 123709085524113) (lf 16175145169)) (node (node (lf 114910844559497) (lf 126458199326806) (lf 114910844559497) (lf 114910844559497)) (lf 133602945163411) (lf 66526963769431) (lf 16980549853)) (node (lf 32437673615371) (lf 103916399648939) (lf 139103053766813) (lf 3211569)) (node (lf 30239724199943) (lf 15638012041) (lf 62129454243913) (lf 3424615))) (node (node (node (lf 13624500363) (lf 123155772080156) (lf 13624500363) (lf 13624500363)) (lf 25841409253391) (lf 63228026183699) (lf 134156727763122)) (node (node (lf 1466515) (lf 136354475212896) (lf 1466515) (lf 1466515)) (lf 16443154611) (lf 123709622509721) (lf 138555110064352)) (node (lf 846764701413179532) (lf 139100906021021) (lf 6376087639) (lf 3522875)) (node (lf 1035923583082487942) (lf 119860459298954) (lf 1117020816129196200) (lf 3375473))) (node (node (node (lf 3154255887) (lf 138549069316126) (lf 3154255887) (lf 3154255887)) (lf 62125695688749) (lf 5973385299) (lf 136905641320629)) (node (lf 14429659271) (lf 12282388647) (lf 12765570287955624935450) (lf 3522833)) (node (lf 1318945) (lf 1745101) (lf 15101305041) (lf 3457359)) (node (lf 15637815465) (lf 15906513101) (lf 1941613) (lf 3375481)))) (node (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 5436416017) (lf 1135037413930401964)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 12617996333166656897094) (lf 16712016089)) (node (lf 14563942553) (lf 1116994424628740248) (lf 68725987057741) (lf 3326247)) (node (lf 123705863938201) (lf 5973352521) (lf 1612345848116068390) (lf 3375457))) (node (node (node (lf 900803498022609030) (lf 1245208) (lf 900803498022609030) (lf 900803498022609030)) (lf 12684992683) (lf 1008921229187940496) (lf 64329148555347)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1089973376486105234) (lf 66526963769429) (lf 16980353213)) (node (lf 50031738707979) (lf 12617998506) (lf 139103053717661) (lf 3309875)) (node (lf 10847144912192706764806) (lf 7181279307) (lf 66528037642313) (lf 3211625))) (node (node (node (lf 112709673787531) (lf 136349911810076) (lf 112709673787531) (lf 112709673787531)) (lf 11142112670088899641358) (lf 133605092925651) (lf 68727597867123)) (node (node (lf 117108525670547) (lf 133056342933606) (lf 117108525670547) (lf 117108525670547)) (lf 12685058197) (lf 123709622493337) (lf 3227907)) (node (lf 990895282651824268) (lf 1135011022027194524) (lf 6376054815) (lf 3195205)) (node (lf 3288670247) (lf 5436448843) (lf 59930564976683) (lf 3482023))) (node (node (node (lf 25840603750407) (lf 102266795671606) (lf 25840603750407) (lf 25840603750407)) (lf 62125695639569) (lf 7852466261) (lf 136905641074869)) (node (lf 14429905043) (lf 66524279136309) (lf 120960977617098) (lf 3359007)) (node (lf 18144022437905) (lf 6912811079) (lf 1859683) (lf 3342675)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 68726792478797) (lf 3187075)))) (node (node (node (node (lf 13355835527) (lf 1179664) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 62128917192781) (lf 62129722499121)) (node (node (lf 82209907429036952849072140) (lf 1884262) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 102816619602099) (lf 14564384979) (lf 68727329366077)) (node (lf 7969822190145161560200) (lf 33539064487979) (lf 105180088500219139439820828) (lf 3326251)) (node (lf 160532187676712) (lf 14027399367) (lf 127008828350631) (lf 3514795))) (node (node (node (lf 5033287691) (lf 126454038577176) (lf 5033287691) (lf 5033287691)) (lf 11879686285) (lf 1728595) (lf 1666395641519816754)) (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 53332287234073) (lf 778303)) (node (lf 33537319477275) (lf 68723570860077) (lf 9298167940976811344028) (lf 3473719)) (node (lf 100616656707719) (lf 7181262859) (lf 136905372803303) (lf 3391851))) (node (node (node (lf 774704907479523466) (lf 1294366) (lf 774704907479523466) (lf 774704907479523466)) (lf 97318524477583) (lf 133605361377491) (lf 68727329415221)) (node (node (lf 954862087519248530) (lf 136355146301546) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772796967) (lf 9150562459341049888920) (lf 3350935)) (node (lf 34636696870927) (lf 4228309039) (lf 53332555800609) (lf 3342661)) (node (lf 7046832169) (lf 7315529805) (lf 1630361895557480490) (lf 3391859))) (node (node (node (lf 87420906365067) (lf 123157516910646) (lf 87420906365067) (lf 87420906365067)) (lf 97318524493969) (lf 14564368595) (lf 1135043461982617780)) (node (lf 14429905031) (lf 66524279119897) (lf 14698561738) (lf 3490079)) (node (lf 53328528777241) (lf 6912794631) (lf 194621209395299) (lf 3473751)) (node (lf 58827831877675) (lf 5436399631) (lf 68727060930605) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ca475c45f0949 0x100a476c81f04e6 0xdc2477c4190a96 0x1ac12a48f1874e) (w 0x1eb640487ac91e7 0x1c9a37bc8090ded 0x130441f48f58fe6 0x232c260884291ef)) (q (w 0x23dc46348f991c6 0x1fcc3f848f791b2 0x1fc43f987d291f7 0x223247ec6270fa7) (w 0x16042d048ff8266 0x240e26983709203 0x1e6a391c8090e45 0x241e3f889058fe6))) (q (q (w 0x16b434549098ad6 0x243637b87969217 0x201c360490f82ce 0x20243f749118dd2) (w 0x245640487969227 0x1e5c48bc809100d 0x15ac48dc6c11233 0x1d264048748923b)) (q (w 0x166448fc6e30f61 0x245e48b87ee9243 0x1fbc34649238d82 0x244c39c49258dd2) (w 0x249e0f485d09227 0x201c494c8090f9d 0x24b61fc83709257 0x1f22497c6e70e01)))) (q (q (q (w 0xda430287590fda 0x1bb63cf86ec8c0b 0x94a498c21b04d5 0x23f448549338362) (w 0x1c8e39187ce91fb 0x215249ac2ad0665 0x1b0249bc8bf0a12 0x1b9c40949399022)) (q (w 0x1bf2380c7010d82 0xcd249dc7290fae 0x60c2b5493d8562 0xd6c439493f884e) (w 0x250e1b0885e9283 0x4cc0b2494590f2 0x169c0f982f0928f 0x80c12a49498382))) (q (q (w 0x25360e485a69297 0x1cca4a7c2b10019 0x67c14d87090fee 0x1cce16a867e8537) (w 0x2546331833d0d4d 0x254e13885b90c45 0x25561b0817902cd 0x22724abc2c90565)) (q (w 0x149c4544959832e 0x168a4adc89b113a 0x227c2df895d838e 0x229c451887310f2) (w 0x22a41a7888692bf 0x1ff43ff879892c3 0x25961a7833492c7 0x1fea4b3c0890019))))) (q (q (q (q (w 0x1e7c3ce49698dd2 0x1dbe3eb876e92d7 0x1cac3b8c79f0ee1 0x25b6370873c8e57) (w 0x1e1a4b7c90d0ad1 0x25ce3cb89719012 0x1d2a4bac6e50e99 0x25e637c89778ffe)) (q (w 0x1fea4bac9750f19 0x1b7c3af497b92e2 0x1b024bec71306d2 0x132c481480d901a) (w 0x25fe37187289207 0x1d024c0c8090e71 0x260e37f82e50dca 0x1bec4c2c7f30ef9))) (q (q (w 0x1de24c4c49b130f 0x26363f7898b9012 0x263e31386e70fb5 0x203a4c8c35d10bd) (w 0x1ca636087290fae 0x1b9c396499384ae 0x265e4c2876c932b 0x220a4ccc21104cd)) (q (w 0x266e43f887b095e 0x1ff24cec98b0f2d 0x1b9437f499f8ffe 0x1d143fc870a8dcb) (w 0x1b6439a46ff833e 0xda236cc70f053a 0x1b7c38947358eaa 0x1de424d46df833e)))) (q (q (q (w 0x1de6044816c8e27 0x341af89a190e6 0x324d1c0e110f2 0x86400649a581c2) (w 0x26a610d8264934f 0x17aa4d5c35f10e5 0x3d44b349ad8436 0x16042f3496782da)) (q (w 0x26c62a48568935f 0x1e5c4d9c8090ed1 0x26de3ff8788936b 0x160432949b98ef6) (w 0x26f63b786fc9377 0x26fe0de85c30b4d 0x165c4e0c91f0efd 0x23d439e49c38936))) (q (q (w 0x23d617282570e7b 0xb5c246814b01bd 0x26264c4816681bf 0x169a4e2c3e700a1) (w 0x71c13549c7838e 0x235c22488ba9393 0x229c2d688a291af 0x22924e5c6cb0d9a)) (q (w 0x21ca4e6c89b0892 0x165a4e7c85f06c6 0x15e446449d18b5a 0x2756296815093a7) (w 0x59a4ebc21904cd 0x27661b182571276 0x59a408c79f1021 0x1b8c3ea49db8e02)))))) (q (q (q (q (q (w 0x234428888b88fab 0x9142f549dd909e 0x20243de49df846e 0x1a424f1c7ef13c3) (w 0x68c18b47d38fa6 0x10fc27f43178632 0x1f863f987e08633 0x2796023804b0165)) (q (w 0xc524f3c8090fb9 0x1fea4f4c1a1034a 0x1ffc39d49eb93c2 0x25a43ee49ed8fbe) (w 0xa641a0863f0d52 0x25a63f786908fbb 0x1fc435486e11001 0x1fc607a800c8dc3))) (q (q (w 0xb4419a480181f6 0x1cf417049ef8592 0x1afc14c820304b2 0x27c63fb86d08e7b) (w 0x27ce0cf80050e12 0x1f7a4fac4c10d1d 0x27b417147df8ffe 0x9624f6c6bf0c7e)) (q (w 0x6a42cc49f78406 0x1b4c368800493f3 0x1b4e3de85dc8da3 0x1b4a3dec99f0fa1) (w 0x195c32046d38dd2 0xb9448986908fa3 0x27f611a822493f7 0x1d3a4ffc7ff0e49)))) (q (q (q (w 0xbf44fa46e78dce 0x27d60d885988e9f 0x1cfa3a4c7490ff5 0x1342f646e38dc6) (w 0x18242f3473f8096 0x1da649487688c13 0x22723e9c7d30c4d 0x16ac1d849298a96)) (q (w 0x1cf60d8873c9403 0x99a501c7d70f85 0x99a502c237047a 0x1b8c3d84a0783c6) (w 0x1ec610185dc8dc7 0xc9a504c7ff0f7d 0x1c8c12a4a0b8dce 0x1efe4ff87be941b))) (q (q (w 0x1dd63aa87f70ee9 0xb923b1c7f70ec5 0x17c435549ff8352 0x284606884f8941f) (w 0x2262509c2fd114d 0x3f442f4a158aaa 0x286650a8559142f 0x189250dc45f09fd)) (q (w 0x1fcc3d74a1d8be2 0x1fce29283708f5f 0xdc250fc3411091 0x15e44904a21890e) (w 0x154427f889a9447 0x289e2a8889a944b 0x28a65128a1508aa 0x23d24b3c57112cd))))) (q (q (q (q (w 0x207c17e88ed00de 0x10bc41b88a71146 0xec40758699085a 0x7940f481e70cfa) (w 0x74c0e683850346 0xdc4266896710e6 0x1afc27d85250a4e 0x28a450c88790352)) (q (w 0x226c22f855910be 0x10b650a8a250aa2 0x10b247ac6c71151 0x742216c9290042) (w 0x74e0e98967940e 0xdc4512c52309f1 0x13c1e381d3070a 0x227444d84a31002))) (q (q (w 0x15642a5855110be 0x942168a19142a 0x28ae1f384f89453 0x28b62ac880110bd) (w 0x10b450a8a29009a 0x3d42ac885e9453 0x134517c00d142a 0x195c4924a31885a)) (q (w 0x1b1c17288a90e72 0x16ac2e288a705fa 0x6a435f81d30b42 0x2294075883710f2) (w 0x217c252845f0b0e 0x2864518804f0ab2 0x152c44e84cd1452 0x154444d83cb142a)))) (q (q (q (w 0x12920e9ca2f085a 0xf1c1b88455098e 0x28a450a85511136 0x28bc2a5889d03a6) (w 0xdc20e9c021085a 0xc6a216c4c7099a 0x17ac45047398342 0x28662408370924b)) (q (w 0x229a514c5230fe5 0xcd44434a2f8d96 0x28ce25a868e9463 0xa2e14681a10515) (w 0x221c146c2910671 0x1f763ee89ed146b 0x28de44f85791141 0x1f742bb85a90bda))) (q (q (w 0x1b2c45382fd0cae 0x1f7645281d30096 0x1f7451cc57102d9 0x140425184f308be) (w 0x21242ad84e312b6 0x3f443c89290a52 0x217c07588371002 0x13451c47dd8ab2)) (q (w 0x217c40087dd09fe 0x13e23eec9290ab2 0x28f63ee8a3b88be 0x28d251fc7dd09f1) (w 0x1bc2bc89ed0e7a 0x21cc44f82fd0cae 0x9ac2d488a71152 0x64c40f86cb0d8e))))))) (q (q (q (q (q (q (w 0x3ac43c883702da 0x161c2ac885f01fa 0x13c02683cb1142 0x1f7449481d309f6) (w 0x28fc2518a3d114a 0x26043e741d3945a 0x1f7610e826a8e7b 0x1a420e9c1d3144d)) (q (w 0x280c2ee498193c6 0x74e0e98a1493c7 0x1cb24f6ca0d0c49 0x1fec355472d931e) (w 0x27c43aa46e98dd2 0x27ca4c7c369000a 0x19fa4f8c293052e 0x285635c8a0d85b2))) (q (q (w 0xce2513c07f02d9 0x25f40cf4a2d855a 0x1fc0c9816c92fb 0x28f61d0838a946b) (w 0x14fe29f836f0a81 0x1f622a0c4270ad5 0xf1427d4a3f8f3e 0x290e245864a9483)) (q (w 0x13e2522c45909f2 0x1b640cf4a478a52 0xfb41fa80b68db3 0x292e07f800c9493) (w 0x28ac27f4a4d81ee 0x293e15686529457 0x1a3a528c7ff0df1 0x195c48bc6c1122e)))) (q (q (q (w 0x295648d856694a7 0x13ac52bc9b71015 0x151c2838a598d82 0xed41de898e94b7) (w 0xea41cf85a694bb 0xb3c323867a94bf 0x29861f986168c8f 0x298e2ef83250c85)) (q (w 0x1ba627586e90f0d 0x1e1e27f85e30671 0x106420289b50ac9 0x299e2f885d894cb) (w 0x6600c83a50071 0x267624d899d0ad5 0x29a6099835d02c5 0x263a3c4ca510f11))) (q (q (w 0xdc2528c44b0882 0x13ba26bc4db09ae 0x1e2a26dc3bb0246 0x177c27587c30fae) (w 0x8440d347c38776 0x7240de8a6b801a 0xb3c16c833294db 0xd74090816294df)) (q (w 0x1304484869094e3 0x1b0c46749098b5a 0x62c0b64a7391a2 0x2e400a803894eb) (w 0x141c2774015817a 0x281e503826a94ef 0x159a53cc6c706ad 0x179253dc4ed12e6))))) (q (q (q (q (w 0x28fc3ce4a7d8c1e 0x29fe156864c947f 0x2a062d784230c41 0x159a541c4190ad1) (w 0x18823bec77d120a 0x142452a49058832 0x2a1e0298050950b 0x15aa544c21f1459)) (q (w 0x13042b34a8b8826 0x2a3e0f181ce951b 0x204636088110f01 0x202c3604a918936) (w 0x2a5628d8a549527 0x2952389c8090e25 0x1ffc40548098a0e 0x202e36087fd8ffa))) (q (q (w 0x1d7c1b44a978d4a 0x2a663fd86a68ebf 0x159254dc5770bd9 0x1e02403c807122a) (w 0xd8454847818f3e 0x1b043fe86aa922b 0x2a4610f894e8ffb 0x1b0419686e71025)) (q (w 0x2a7e1c684a4953b 0x204c3a1c7530e85 0x5b2550c6c105c6 0xbf45504aa3809a) (w 0x2a9e01184a4954b 0x1e743cf88050d55 0xd04194479d8ace 0x2aa63a182e6900b)))) (q (q (q (w 0x242a54fcaa7153d 0x840e749239246 0x2a72556c2f11557 0x68c5554aaf8266) (w 0x25cc2b44aab85e2 0x2ace1bd84969563 0x1d52495c92b0d81 0x1d561b487a30fee)) (q (w 0x126255ac5ad0b25 0x17b23cdc79b130a 0x7042d14ab78766 0x193255dc5c71573) (w 0xda255ec66f0546 0x70c00647598eb2 0x168c012838a957f 0x16a2561c5a11583))) (q (q (w 0x2a4a493c5a1124e 0xcac3a5c74b0ffe 0x2b1616c83348fff 0x2d2196c1330659) (w 0x149427a4ac78056 0x1c4c3cb4ac9878a 0x10641bd85490aca 0x2b362bb85929597)) (q (w 0x1382567c13309dd 0x3c42704ad181d6 0x1d741b44ad3894a 0x2b562a986c08ebb) (w 0x19fa56bc5770c95 0x2b663258653059e 0x1a2a56dc22f0c09 0x201c3604907920e)))))) (q (q (q (q (q (w 0x10144da8568900f 0x297256fc06d15bb 0xda2570c44b0882 0x1e7c3c647758eea) (w 0x1e7e40786c08f1b 0x2a7a407c0db0921 0x13c1e74ae3898e 0xca2572c5e70bca)) (q (w 0x24642b4474b8e96 0x13b248cc50715aa 0x4a452bc6c114ae 0x2b9e1bd840295ab) (w 0x2852574c0cf0019 0x15344aa4a158916 0x29a62a98a6892ab 0x29da3eec0890fb9))) (q (q (w 0xd840b14a778a8e 0x268e4d1894495d7 0x20224cec5491339 0x151c53d48098a8e) (w 0x24662a6891894f7 0x1236dc6db0009 0x1b5400246dd8dba 0x1636b80048dab)) (q (w 0x67a36bc709033d 0x1c340cf47098e16 0x1c36387819e8e17 0x8ca0cfc711033d) (w 0x1d5c1b442338e42 0xda63ad83688e1f 0x8ca360c8130d81 0x1d4c37742338fae)))) (q (q (q (w 0x1bc63a986f08ddf 0x1d82388c7f70f45 0x1fdc38c47218fee 0x1b563fc86d48e33) (w 0x1c3a384c7f90e11 0x1fb43d2470f8ff2 0x163f680048ea7 0x1d62385c7ed0e15)) (q (w 0x1f343d347578fda 0x1c363e6870c8eb3 0x1c1a1b4c7cd06d1 0x1e5436d47078f2a) (w 0x1d6e3ca875c8db7 0x1c5a37ac7510de9 0x1d4438f47178ea2 0x1b763a886dc8e3f))) (q (q (w 0x2baa323c4830c8d 0x152c53247518aae 0x1d861fa89c48ebb 0x1d6a3cac5571229) (w 0x12723d1c4b30956 0x2b9a3d2c80d130a 0x4a440247a78776 0x1f5e17589568f9b)) (q (w 0x13c200bc017039d 0x26dc54947ed8776 0x1fe61dd8a588fef 0x25f2402c39712f9) (w 0x4122d9c5b30b6a 0x8dc11148138036 0x2c48ac339066a 0x2716495862492af))))) (q (q (q (q (w 0x1cda52cc3230bb9 0x263424c47378db6 0x12045214a658d1e 0x193424186529487) (w 0x1aac4bd84ee8907 0x2b9e1a085110252 0x2bae1be8375131d 0x3e4576c0f30019)) (q (w 0x2bc6495862095df 0x2b5a579c51109b5 0x1fdc26d4ad7887e 0x2bde068846695eb) (w 0x37257cc5770ca5 0x5440aa80c905ae 0x2bf6025822295f7 0x193a57fc6dd0eed))) (q (q (w 0x6a42d34b01887e 0x2c161b985ab1607 0x1ff2380c70102c5 0x17c44e247fd8be2) (w 0x2c1e21f84f8938b 0x1262584c44f14b9 0x112425a84ed1372 0x17c41dd86e89617)) (q (w 0x18f42ea86a4961b 0x13b2587c99f09d6 0x2c4635487cd0c72 0x1862589c98702c1) (w 0x2c5e2f68b158476 0x1a3a532c2fd14c9 0xdd452e46e18dc2 0x1ee258dc37d1633)))) (q (q (q (w 0x1f7c31e47b98eb6 0x180c3ad87ca963b 0x17f44be47cb8462 0xa4431f4b1f8bfe) (w 0x2c8e2f886209643 0x2c42592c3b309f5 0x13b2588c5110252 0x1142593c1230a22)) (q (w 0x4c1c144518eea 0x1dd620c88068707 0xdc2594c1e10b75 0x13aa595c5370a72) (w 0x115c4074b2d887e 0x7743464b2f8ce2 0x1a92598c5b90c4e 0x10fc2524b338be2))) (q (q (w 0x23bc2758b3586e6 0x1294068846a966f 0xe142e085a09673 0x2cf61c285a09677) (w 0x100a59dc5811675 0x2b621c1c4050706 0x16042f24b3f8b02 0x1a4416186669683)) (q (w 0x19c422b864a9687 0x2d0e5a1868a8ce3 0x19325a2c3850b4d 0xf642014b478ce6) (w 0xfa41e84b4987ba 0x2d361e584fa9697 0x2ca63458b290d1d 0x14863ab87910a41)))))))) (q (q (q (q (q (q (q (w 0x17923c8c7a90af5 0xf0a5a7c60b078a 0x2d462038403007e 0x2b6a5a9c4610019) (w 0x16b4310862707c2 0xf841ec85d896ab 0x2d6636f87ba96af 0x159a5adc3850949)) (q (w 0x2d76354896392c6 0x2cca5afc2911541 0xc40fb4b618cae 0x2d9600d800c96c7) (w 0x2d9e2d483a30b45 0x2aaa3cdc79b0acd 0x2b92555c67f0e66 0x2da62c08b4107ce))) (q (q (w 0xcdc5b5c2cb0569 0x58a5b7c33916db 0xa44171496f92de 0x2dce4a7833896e3) (w 0x2dd633982a70c99 0x29025bbc21f066d 0x202c35445258a4a 0x2cb61d98b2c96f3)) (q (w 0x15d24abc0d312ad 0x17f43104b7b8752 0x2ce25bfc40f16fb 0x13ea5c0c36d070a) (w 0xab41784b8387a2 0x2e1e1a681a6970b 0x2e26296852b06e1 0x17942f683f31629)))) (q (q (q (w 0x1c2c38d820a962b 0x246e48d85688417 0x1d8e5a887630e69 0x7323dcc7b90b79) (w 0x962d185a1004a 0xdc25c5c44d0939 0x16825c6c4d10992 0x171459e4b8f8b8a)) (q (w 0x144c2548564967b 0x16841d08ac29723 0x137426c83709587 0x121c1f688f09727) (w 0x29f61e28a7c91e3 0x1cc03c86dd0ecd 0xdec5c5840716a2 0x20343f0863c9717))) (q (q (w 0x2e5e2d585a0972b 0x2c225ccc2d90cf9 0x25cc2774b09888a 0x11245594b9b8ace) (w 0x14344c748119022 0x2ace23286528a1b 0x2cde4d98971166d 0x2e761f983e909e9)) (q (w 0xdc23e2c96b0f89 0xab419a4b9f87da 0x2c8e20c8b229743 0x2e8e33782a70c9d) (w 0x2ab25d2c05b0165 0x160459e4ba7855a 0x2c461a08b109753 0x1cba5d5c23b0441))))) (q (q (q (q (w 0x16c0a7472f8e12 0x2ebe2588498975b 0x1af25d8cb8909f5 0x195c35446478c8e) (w 0x2ed61b6853c9767 0x16d62da81ad0b29 0x19925dbc01d0399 0x28825dcc75b0fd2)) (q (w 0x16ac2d34a2187ce 0x2ef64978a689777 0xb1616284771771 0x115c5dfc66d0c95) (w 0x1aac16286a49783 0x2f0e23284fe858b 0x28625e2c2b10671 0xdcc24d4a1987ce))) (q (q (w 0x2f263ad87e8978f 0x28fe3108a3f0ad5 0x13e25e5c4af0ad5 0x11fc2354bcd88ca) (w 0x16841d68926979f 0x241e483856a97a3 0x7325e9c7810fc5 0x112424c4bd583c6)) (q (w 0x2f66224849697af 0xcd25edc5ad0c4d 0x11245324bdd929e 0x26e424e4a658cae) (w 0x25d419549b989d6 0x2c7658e877a92eb 0x2d723cec51b0f39 0x16b447e4bdf8a36)))) (q (q (q (w 0x1b8632b86e091fb 0x2f863318661163d 0x249a5f1c12909d9 0x69430c49278b02) (w 0x32356c6ad0cfe 0x2f9e0108be581a2 0x86c13481c90b05 0x2fae10c833697d3)) (q (w 0x17bc2f885eb1101 0x2fbe10d888097db 0x20ca047c249011d 0x86c19c4bf181d6) (w 0x266c2608bf097e7 0x17b25f8c55b1106 0xd043554bf58b02 0x2fe61dd84ee97ef))) (q (q (w 0x21c42f88bef17d9 0x2fb620d856890e3 0x16e62db85b9163d 0x29525f7c21f0671) (w 0xd1c0d34bfb8982 0x1b725ffc34b17fb 0x1aa2600c12b025e 0x14c41b84c038586)) (q (w 0xb2c19c4c058a66 0x18f2604c337180f 0x97c5ea4c0b8cae 0x142453d4bd5803a) (w 0x30362bb8b9694f7 0x303e244847f0c95 0x9a2608c34f066d 0xa0c1334c13810a)))))) (q (q (q (q (q (w 0x305e10d8336982b 0x99a607c581181d 0x121c3f94c1984fa 0x9a44fe826a8fe7) (w 0x307614182689837 0x5b260fc1bd0b45 0x86c1e84c21831a 0x34419c8a2b09fe)) (q (w 0x11fe23f8af69847 0x13aa57bc3bb0bbd 0xf3a4b9c56712e6 0x17b4612c5e707d2) (w 0x2f265e48b42984f 0x2d405c81ed0031 0x2d042c08b168033 0x2b0c1d68370962f))) (q (q (w 0x1932614c581181e 0x299a615c2a70cde 0x6f41324ad795ae 0x54c1218060985b) (w 0x154c0b2406182a2 0x1ebc2ca4c2f8246 0x30ce5f384a49863 0x16a42d581a913f5)) (q (w 0x33c5b249fb8b42 0x30de24384f8986b 0x95a61cc99504a9 0x30dc1b8472d8e5a) (w 0xb2c1ab4c379456 0xce261ec23d1877 0x12045cf4c3f85de 0xaca5cfc4ff09f6)))) (q (q (q (w 0x3106329864b059e 0x194a621c5f90d4d 0xb3c3294c4588be 0x194a623c45f0c96) (w 0x312622f8c470566 0x192625c21916dd 0x7a40e64065828e 0x1512626c5a10b52)) (q (w 0xfcc30c4c4f87e6 0x17b45d585e498a3 0x1efe3df85dc9757 0xdc2629c7f11071) (w 0xa643204c55870a 0x31663ef864098af 0xb8262dc99504a5 0x51c0284c5d8532))) (q (q (w 0x2e6635c8b9898bf 0x1862630cb1509f5 0x7c2d44c63848a 0x14bc27d4c65803a) (w 0x31a601185a898cf 0x13fc234848109f5 0x1c005810498d7 0xbc407c8ae898db)) (q (w 0x31c60d888c698df 0xc9a639c0d10c9d 0x31d61ac8293067a 0x31de36a8715036d) (w 0x17b263cc66b14fd 0x20621f4c5e707d2 0x101a63dc06f00fa 0x10743134c7d86f6))))) (q (q (q (q (w 0x26ae4d5887898ff 0x276a51fc419147d 0x202444d4c8180fa 0x31c6638887e9907) (w 0x207a642c41d1045 0x321e44e885f02f6 0x179a644c51b0acd 0x10642024c8b8c1a)) (q (w 0x179c6318336991b 0x282c3604c6387d2 0x323e03e885e9417 0x1afc2848ab109dd) (w 0x82436d871c9563 0x3246388857e8e3b 0x69a649c41d1031 0x325e19b8c95841e))) (q (q (w 0x273c4a283070616 0xcda64cc991110e 0x327664a8c9b869a 0x1cce32684830e65) (w 0x8f413282e90671 0x221c64a81a71932 0x273c4a283070616 0x22c0064c999322)) (q (w 0x32861328872993f 0x2692651c0e91931 0x99410c82690116 0x7ac0f28355194b) (w 0x328c4d5831513d2 0x27a6168869b1932 0x992653c08b1409 0x8dc11e8ca703a2)))) (q (q (q (w 0xc3c18989ab034e 0x27a664c82d113d2 0xd644438c971355 0x329464c4c9790f2) (w 0x21e41ac88871356 0x106c5584ca583d6 0x22464f4ab18776 0x325c1648334994f)) (q (w 0x21e41ac8887194a 0x1b3444e49e993d2 0x27a665189e8992f 0x9941348211193d) (w 0x39c0e84ca584fa 0x27a64f481e51932 0x2262654c1c510e5 0x3a44f44cab895e))) (q (q (w 0x60455849e99932 0xb241688a309563 0xc54656c3591463 0x8dc19a4caf90f2) (w 0x21cc1ad88870672 0xc1c17481c7034e 0x268a174c1e5195e 0x27a408a89ab0392)) (q (w 0x106c1dd8adc822b 0xc3c1744add8d7e 0x221a08ac9e9022a 0x2d9c1c542e99282) (w 0x26ac04589a293d3 0x32c665389aa9347 0x32ce64c80e901c2 0x9ac1ac8219110d))))))) (q (q (q (q (q (q (w 0x3844d58879001a 0x45465980e901ce 0x16042d441159932 0x227c1bd88989967) (w 0x281419b8886996b 0x21e40d383590426 0x32de18783110626 0x21e265cc5810b45)) (q (w 0x221c0d38359060e 0x9a410d821303d6 0x32dc6574cbb84d6 0x32ec0f28c9901d2) (w 0x32de1688332995f 0x329a65dc6c51145 0x32646578cbd81c2 0x7ac0f28264995f))) (q (q (w 0x326a660c1a7197f 0xc2c44381a7042e 0x21cc4d5835b060e 0xd6e08a88a9195e) (w 0x1652657c3730b51 0x19c56e4cc38f5a 0x328c6568878998b 0x9a40f58c94995b)) (q (w 0x32740d34cc784d6 0x32b464eccc703ca 0x207c44e8509198a 0x6240c781911092) (w 0xd6c4508c9902de 0x21e41ac88871356 0x331608a88a91946 0x331465689a31939)))) (q (q (q (w 0x26ac08a88a91932 0x328c43c8359110e 0x7943618314995b 0x12042334315998e) (w 0x32b6656889a998b 0xb241588ca70629 0xb4465e83149993 0x22a44d58cc9066a)) (q (w 0xd644438c99022a 0x327218acca310f2 0x45445482d1197a 0xd644438c991356) (w 0xf4208acca310f2 0x34c64cc4ff1456 0xcd410c82c9056a 0x32b418a8115066e))) (q (q (w 0x26ac43c8359110e 0x306a08ac35b1946 0x2b7218ac26b0426 0x18442f3435b8a12) (w 0xcda651c213193b 0x32da502c20f140a 0x142442c4cad8592 0x7141354cb78a0e)) (q (w 0x10de1b78436997b 0x332642b84c1105d 0x332e46184c11075 0xa3a666c6c31151) (w 0xd6443c4ccf8d92 0x1012669c88719a3 0x1eac2be4cd59366 0x100a66cc6df19af))))) (q (q (q (q (w 0x329c0b64cdb8776 0x326266fc0f519bb 0x141c56e4ce188c2 0x339620d856a99c7) (w 0x338e44d8ce31151 0x69a673c30d034d 0x146c4624ce993de 0xcda426ccb7109a)) (q (w 0x2992675c16d0096 0xcd2532c4b50d7e 0x267261ac16d186a 0x1df45eb4ced86f6) (w 0xbf425a86e08efb 0x1e6e35f879a99df 0x286a61acceb1869 0xe543134ceb809a))) (q (q (w 0x1bb44d987d9080e 0x1afc01480a10dd6 0xd241994029883a 0x1bb64d1816c8dd7) (w 0xd6a3ecc18115b9 0x1bb441b435b8302 0x33744d546ed928a 0x2b7610d8c269347)) (q (w 0x2272613c6531149 0x33ce4548cf18d8e 0x226a580c6551601 0x1b2c26f4cf58a0e) (w 0xdbc1f8857509bf 0x544030889d06d6 0x33d6005850119ea 0x15d41b5836f09bd)))) (q (q (q (w 0x193c45244df80c2 0x285444c8cef19ef 0xcec43c86cb114e 0x137e08484df19df) (w 0x33bc0a883f100c1 0x60c671406189be 0x326467a8061113a 0x86c45080d10192)) (q (w 0x1bb408483350672 0x19c4d180f50016 0x26ac0b68087103e 0x259445440618d36) (w 0x29e444e406180c2 0x137e424850907e3 0x2c376c0d11931 0x137c3ec83f099c7))) (q (q (w 0x86c4508ce31136 0xcd419c834d0692 0x21c40f80671346 0x18442489ab02da) (w 0xdac1b6854287e3 0x18dc32888a489bf 0x177c35486378aee 0x26dc504899f09d6)) (q (w 0x1b3445146518d7e 0x19443b58405083a 0xeec28887d9113a 0xd5c44d82d901a2) (w 0x86c10788a119c6 0xcd419c833b03f2 0x207c03389a30d7e 0x21244d5816d010e)))))) (q (q (q (q (q (w 0x33c1f888a900c2 0x21344ee40619346 0x1946258875c87e3 0x25123aec5f110d1) (w 0x2a9c080406180c2 0x31940e482688fb3 0x27760dd8c129347 0x33be04280810019)) (q (w 0x9fc0dd808504c5 0x10a4217837099eb 0x6c010826899f3 0x8ee11d81a699f7) (w 0xa0467ec27d034d 0x34061098c8a99ff 0x77416083dd1009 0x1a9c3528621045a))) (q (q (w 0x13c2f248058c46 0xdb421b4d038bce 0x10ec1b5843c886f 0x9a402582248877) (w 0x7940d08cbf087b 0x16b431141e583d6 0x125c4cb84029a0b 0x2a4c4db8bf8932f)) (q (w 0x342621883709a0f 0x11ac59c80090719 0x2bc62f88af09a17 0x218a686c2030bb5) (w 0xe844804d0f8a0e 0x171c2d143a1875a 0x344e2e186329a23 0x34561c5800908cd)))) (q (q (q (w 0x95a68bc3cb0019 0x17041b84d198e56 0x11c031460b8c16 0x15e4490879e9a37) (w 0x220c25a88329243 0x12bc25a883c9067 0x211425888ce9107 0x130441c48459106)) (q (w 0xdec2cb4839915a 0xdb41b784389107 0x211441c88b49a3b 0x12941d18a9e9073) (w 0x347e0258264916b 0x348617880cf056d 0x12c4691c0fd1131 0x348a692c837113a))) (q (q (w 0x1b2c41b88a7096a 0x33441ae885f1a4a 0x349407488789a4b 0x12bc430435986b2) (w 0xd741ac885e9a4b 0x347e68f826886b3 0x11245eb8bd30c85 0x7bc0f482689a4f)) (q (w 0x34ae04489d69a53 0xcd419b821915d1 0x140427c83f09a5b 0x1ee61ba87b89a5f) (w 0x18a698c3eb02a9 0x36408f40638092 0x34d603e81669a67 0x11fa3f9c4cd0fe5))))) (q (q (q (q (w 0x122c5cc447f893e 0x2b3e2a98ace9733 0x2f5a69bc5570931 0x154426d4bd78a9e) (w 0x2cbe2658b2e89b7 0x2c9a3d3c5510f4d 0x15445794b278aa6 0x2e462a48b9095e7)) (q (w 0x59a4a3c553128d 0x152c51f4d398aae 0x2c2e2a78b0a947f 0x1ee2408c5511021) (w 0x15443e147b986f6 0x26e62a789b88f87 0x265a2abc5571311 0x15643d249898aaa))) (q (q (w 0x265e2ac8b8a8f4b 0x24604880070125 0x2cba049ccb11289 0x15245d74b2f8a6e) (w 0xd761ae89469717 0x34e24a3c54f17b1 0x152c6464baf86c2 0x2a0e2a58a8297b3)) (q (w 0x1dd2625c00b1895 0x15443fc47758a96 0x106c03784068ff3 0x1932646c54906f6) (w 0x169a658c4830cfe 0x112453d4d3b8046 0x34f628084f894f7 0x2b0648085811581)))) (q (q (q (w 0x1e7269fc5790b29 0x106c416479d8d7e 0x205e20d88169a83 0x2b9a3cec3410f39) (w 0x106c40f4ae78776 0x8e40c58d1a9a87 0xebc05d80b706d6 0x207c04382670b9e)) (q (w 0x102c0e381b90836 0x9a40438d428b9f 0x26446688c970b9e 0x322e7c31d05d2) (w 0x9a413381c5043a 0x5bc3ce4d1b994e 0x21c53a816d1092 0x22a444e841b103e))) (q (q (w 0x18cc36286cd0bde 0xc74174840b06b2 0x1b242e7479d9322 0x6a413445cf8f3a) (w 0xf941e7479d80ce 0x26440798cd094eb 0x1b344ce889c9a87 0xd641bd816d02de)) (q (w 0x22640e3889f0b9e 0x329c668826901fa 0x264418e82e91a86 0x350e1bd88da8b9f) (w 0x283a5efc6bf17bd 0x329a6a2c799133e 0x35261348d4781e6 0x19342c180f31a35))))))))) (q (q (q (q (q (q (q (q (w 0x326a5cd49038e 0xabc5354d4d8422 0x3cc6a64a6b8546 0x29ac6a5866f034e) (w 0x35240dc81c504ce 0xc744c882e91a8e 0x1b2c44e466f99a2 0x26446a38cd09a93)) (q (w 0x176a6a5c31d05d2 0x69a6a6c8a90be2 0x288c4504d4f8426 0x3cc24d8d1b0efe) (w 0x26441ac86bf06f6 0x227c0d4866f114a 0x33446a58269038e 0x2644691831d05d2))) (q (q (w 0x64c40f466f99a2 0x5fc4244a23883a 0xdec35f89c29a37 0x6a40e3889f0b5a) (w 0x3cc44c8ca704d2 0x2644668835901fa 0x228c453831d05d2 0x17422e7c66f0b9e)) (q (w 0x271a337c5a316ce 0x33b24e1c5ab06e6 0x1d141814d4b8832 0x16b447443038e12) (w 0x1424410474591b6 0x354e32485849aa3 0x8826aac3bb10d1 0x355e2f385e5009e)))) (q (q (q (w 0x29422decb590b79 0x7140064b5986f2 0x14245cd4d5998de 0x356e20e881e9737) (w 0x1de26aecaef19a1 0x250420c889d1446 0x2ba41784a239aba 0x288e51189909abf)) (q (w 0x2eca6b0c2a30b0d 0xfa430c4d638682 0xd6447e4d658bce 0x23f651185cf04da) (w 0x173c13683590fa5 0xbb413547d39446 0x8d4653894119a2 0x334418481a71282))) (q (q (w 0x359e4c885cf03d6 0x24924f4c9e90b51 0x359a6b4c3b30776 0x264466888a701e6) (w 0x264407e8cd09acf 0x22a42838aca9ad7 0xd6436586c3113a 0x96c10e8c6e9597)) (q (w 0x35ac56588989adb 0x2f1c4e34acb9136 0x29ac3e081ef130a 0x27a42bb85870bbe) (w 0x173c1ac86bf0776 0x22644a08cd1038e 0x1f744e481f91142 0x31bc07c80fd0112))))) (q (q (q (q (w 0x2b2c44f81c705e2 0x26444a08cd11136 0x161c32484fe8f83 0x227c6768d489597) (w 0x22640b78acb13d2 0xbc400380fd02da 0x97412d89fd009e 0x1f045118359063a)) (q (w 0x33442e789411322 0x100c2ea859893fb 0x1f543b7891f0c4a 0x9ac0d4849b0efe) (w 0x9b41ac86bf0112 0x264451189410b9e 0x246ac45d586f6 0x175444f4bc795da))) (q (q (w 0x3f444c89fd1392 0x25046688bc70112 0x1922eac8a11322 0x13ec11f80ab07ea) (w 0x17541e58d6d00a2 0x1f045e3808902da 0x25042e78cd1114e 0x22b2032cd671322)) (q (w 0x2122055c8b917ae 0x26740b7817f029e 0x28d44e3889d06e6 0x16b41478047113e) (w 0xb44169826b0b56 0xc6c17687d3034a 0x173c1ac82f303d6 0x1943408a230c36)))) (q (q (q (w 0x250465380e9106e 0x226407980f9001a 0xc6e4c88cd101fa 0x175653585870cdd) (w 0x1e5c50e893f19e5 0x126c3bf898b0faa 0x7bc40f89c706e6 0xd6435f85d504fe)) (q (w 0x288c30d85cf04da 0x3f444c80e9106e 0x1a04135831b05e2 0x1f744508ca700ca) (w 0x264407980f9001a 0x1f3a18dc94119a2 0x16b4313837b0e26 0xd6435f831b113e))) (q (q (w 0x19451185cf04da 0x264466880fd1132 0x165421f86368637 0x1f3c4c587ad0932) (w 0x23f42d686550c4e 0x6a40e382ef113e 0xd6435f88990636 0x288c4a085cf04da)) (q (w 0x264466880fd00ca 0x22740b7879a80cb 0x1b340b6843f0a02 0xeec44d84ff09f6) (w 0x126c3bf8a030bbe 0x228c1ac86bf06e6 0x334407e889900ca 0xc6c31889c68637)))))) (q (q (q (q (q (w 0x15dc0fc87dd1142 0x9ac07e804f13d2 0x71c6ae80070112 0x173c4a080651146) (w 0x106c676431b99a2 0x1b340b6889d02de 0x228c141881f06b2 0x22642e7894100ca)) (q (w 0xc6c44f8cd101fa 0xc6e35f8b9a80cb 0x1921acc6c51151 0x26444a08cd11a8e) (w 0x173e180897c80cb 0x160a2eac2ad0e65 0xab45c28cb10382 0x1afe299842c8c6f))) (q (q (w 0x2e12389c41d1439 0x69a3cdcba703c6 0x20cc43d47c1853e 0x20ce2d6868c8fa7) (w 0x192a397c72f04f1 0x3514541487b88be 0x24fe1e584fe91fb 0x1ef650787bd1439)) (q (w 0xce419b834b0f81 0xd1c14f83309283 0x27f6042826a9323 0x273a511c0211709) (w 0x12d45eb4b9b997e 0x160c1c485a6974f 0x19065e98640978f 0x19f6156829f0cf9)))) (q (q (q (w 0x24c25c3c349170d 0xa7c1ab4bd38e7e 0x334612085e698df 0x9cc40c4ced9aca) (w 0x324e649862699e7 0xbc26a2c3b309fd 0x10fc69e4d5d838e 0x35ae0e089e89acf)) (q (w 0x1aa2405c80b1765 0x1fec580c4ed1602 0x35b649c89110f1a 0x126a6b7c5ad0b29) (w 0x12cc3454d7186f6 0xb8a6b9cb1f0b72 0x32b46604d758532 0x339e1848ce69983))) (q (q (w 0x29fa6bbc3490669 0x1dc42044ac5958a 0x13c50d4d799272 0x124c07d8c529af7) (w 0x35f615082f098a7 0x19410187bf1295 0x18fc3f086fa8f7f 0x36062bc88ba9aff)) (q (w 0xdc26c1c3bb1171 0x2fec41a4d858856 0x3172494c929111a 0x154466d4bfb80ca) (w 0x336e2a887ec98bb 0x361e0bb81791045 0x27626c4c4c10ac9 0x1cac2024d8b8362))))) (q (q (q (q (w 0x316c360472b84aa 0xe8c1d688ea98b7 0xe7c1d388ea8747 0x23ac2cd88b4875b) (w 0xe8c1b88a211486 0x117c27c8a2b1436 0x3636032879e916b 0x363e1bd807d0811)) (q (w 0xce23a5c0650e95 0x13fc10f85ed1aa6 0x327610b8c9c9aa7 0x36462ea869514fd) (w 0x16526c9c6950c9d 0xecc54d46e38dc6 0x365600d816c9537 0x33b62f3862d19d9))) (q (q (w 0x31ca6cbc29705cd 0xfdc30c4c7395d2 0x394077800c87ef 0xc4418481009b33) (w 0x27626cdc00b000e 0x17429d49d980fa 0x315a6cec153029e 0xd8c42f4c578892)) (q (w 0x368647688a29b3f 0x252c44081b111a5 0x7ac1444da384ae 0x369e2f88d0c9b4b) (w 0x2e405a81ed0511 0x36ae156864e9b53 0x271239cc1a50e71 0x25d42774dad883a)))) (q (q (q (w 0x91c12080b892eb 0x36c60dd82689b5f 0x1aaa6d9c5130eb5 0x86c60846018c02) (w 0x2df620f8b7c9b6b 0x69a6dbc2b11565 0x1d7a6dcc27b04fe 0x17b26ddc5170a26)) (q (w 0x87c5374dbd8796 0x293c5c28cb117ce 0x29be2ea8a7f055a 0x36ca545c4bd1515) (w 0x18d46904db38a2e 0x37063d4857c9b7f 0xcd26e1c5c3183d 0x34a43374dc5854a))) (q (q (w 0xbdc36f4dc78b46 0x86419c4dc985f6 0xbc400f8ae89b97 0x7bc0f98d291a3e) (w 0x25740e385a90cde 0x373e0c68c349b9b 0x18f26e8c69f0c45 0x21c0b64dd3887e)) (q (w 0x375e10e82669bab 0x31941c54dd98e7e 0x246a6edcb670b52 0x2044eb4ddd8a12) (w 0x2666040899893af 0x15a26efca030bb5 0xf2c6a94de18a0e 0x6c0e282689aa7))))))) (q (q (q (q (q (q (w 0x1ce410c8cc09bc7 0x379e2f184fe9bcb 0x24726f4c12f0da1 0x6f46884deb8832) (w 0x17c46ef8d8c9a23 0x194c24184669bdb 0x37c620d891a9bdf 0x37ce35585d709dd)) (q (w 0x2c064cf89b71601 0x37826fac1a904c5 0x1b940b14de1884e 0xd0409083290e9a) (w 0x25ba3a6c54d00ca 0x153403281330a0e 0x136e3c484da8a9b 0x19a23c4c50917c5))) (q (q (w 0x1946ee466988e6 0xbec0d582e092df 0x37a60958de89bbb 0x1b5a6fbc5f10c45) (w 0xcfc0d781ab1bd2 0x2a741938c7505ce 0x19436086e70e86 0x37ee2bf85949bf3)) (q (w 0x282a6fec4bd0ac9 0x15ea505c0650406 0x190a6ffc6d70e22 0x1fac2bd863f0cd2) (w 0x1fae2fa8d0c8cd3 0x380603b80710db5 0x952334c7ab0cd1 0x16044f44e039276)))) (q (q (q (w 0x381e1dd8ace9c0b 0x131638787850989 0x1e1611a82410bd5 0xc9a684c42b1a11) (w 0x104c2014e098406 0x1d9c3af83c306ee 0x347c67d8ae89c17 0x190a706c1c705e2)) (q (w 0x38c0064e0f8af2 0x2ae60f98ab89c23 0x177a709c2a3168d 0x38562bc8a931412) (w 0xb4616582d105e1 0x244270bc3770b25 0xabc5594e1980ca 0x1ec61dd87b09567))) (q (q (w 0x34ca70dc1b91a41 0x3641aa4e1d860e 0x388602687849c3f 0xa72641cc831151) (w 0x141c461429d8e6e 0x243c2b5473791d2 0xce411b8356921f 0x2a0c4714e23866a)) (q (w 0x14379813a9c4b 0x59c49d82589c4f 0x38a621f8d369277 0x114c09d86f50eed) (w 0x9a4439413b818a 0x19c0d4824d0deb 0x30c14e424d84da 0xa7661c86c08187))))) (q (q (q (q (w 0x17aa715c5070d51 0xdec4fa46138c26 0x27f610d89fc93eb 0x2672716c1a91261) (w 0x38be1ba84ad0826 0x276a309c2170c25 0x38c642f8873191e 0x159c719c4af1055)) (q (w 0x205c5e54bed97da 0x35045e54e3590ae 0x2fb471a851b11d2 0x106c20c88289797) (w 0x38d62e385a697db 0x276a71bc48b0cf9 0x141c5bc4e3980da 0x83c13d826696f3))) (q (q (w 0x216e03e885a9c77 0x189a509ca13106d 0x6c44c94e3d9256 0x330e66187969327) (w 0x69a71fc1c316cd 0x1262720c285050e 0x2954380878109ce 0x17845a54e439272)) (q (w 0x10644514b4b809e 0x391e037881e9c8b 0x20b641685071041 0x2462687cd0f10dd) (w 0x136c6174e498836 0x146428a875e9c97 0x14664978c2e8a2b 0x34660d88d1918f9)))) (q (q (q (w 0x3482726c2910e95 0xeec4134e4f8382 0x394e096898e9ca3 0x1f2a72ac1c11709) (w 0x1f2e35286a907be 0x35da72bc215066d 0x69a72cc1a70f82 0x1740a84e5b859e)) (q (w 0x55470f81509cbb 0x14ac06d81509c3f 0x37ee3888dfa9cbf 0xcd2730c72904b1) (w 0x14c05a4e638556 0x399e14c874a9ccb 0x31400286f30271 0x1bce1bd8ab48273))) (q (q (w 0x13b26fec4131bf9 0x220a584c4ef1612 0x1f2430348838362 0xa6422486428c0f) (w 0x5e0f380169cd3 0x39ae47085071179 0x90e1aa824302a1 0x39b609a81370db5)) (q (w 0x2e5e1b98b971209 0xc12737c9611091 0x140427e46ff8dfe 0x221c1018aae89fb) (w 0x126a557c291055a 0x21225acc49916b2 0x80c1964e7182ea 0x39ce1db87b8865b)))))) (q (q (q (q (q (w 0x13c273ac5091091 0x69a1e0c1310782 0x6c469f4e77846a 0x146628c878e9a7f) (w 0x234c46e883311bd 0x224c41988948f1f 0x33cc4354893911e 0x39e621f87f899e7)) (q (w 0x217228cc51915e5 0x5d45384af380fa 0xf9401984349cf7 0x27b273ec0b90166) (w 0x283a4f6c1f90bde 0x5e441b4e7f8ff6 0x390e2588e429d03 0x2352741c351034d))) (q (q (w 0x130444a4e8586f6 0x20ac26088149d0f 0x3a262b385690836 0x205e20d8d51102d) (w 0x354642384c111d1 0x350241ace871069 0x35062b585670a0e 0x354674485071aa1)) (q (w 0x3a1e42384b1116d 0x30ba6a0cd511a81 0x23e2617c85900fa 0x156c2b385690832) (w 0x5ec0c188309aa3 0x20640bc88149d17 0x12c441f4e8b9d16 0x55424680dc9d1b)))) (q (q (q (w 0x11e45e4448d829e 0x29be2c08a6e9d1f 0x35044168ccb19c9 0x4cc4624ce59d12) (w 0x39ec6644e89912e 0xfb429d4cc9906a 0x393e0d18e4e9cf7 0x3352487c419121d)) (q (w 0x17b266ac7970836 0x24444b44e91843e 0xada749c5ad12d3 0x106443542cf859e) (w 0x107c2118e8e9d2b 0x247452a89230fde 0x28f2747c5ad1222 0x1dd274bc0230942))) (q (q (w 0x24ac63f4e998a02 0x9cc313492b84e6 0x95274dc5ad084e 0x16b471e4e9d98f6) (w 0x3a7e2f88d049c7b 0x389a750c5f1152d 0x7bc2d14ea3889a 0xf146304ea58382)) (q (w 0x210c25888b29d4f 0x20bc258884a9167 0x3aa649488949097 0x2cc05c83ab0071) (w 0x3aae03288088757 0x3682123c24707ed 0x3ac62943f78492 0x36861a38dc498a7))))) (q (q (q (q (w 0xca24ccc27b1331 0x194195432980ca 0xc9e03283268657 0x252a3e6c0650f99) (w 0x155463e494b80ca 0x1e262a3878898fb 0x289a1e0c5530781 0x33c19a4dc58316)) (q (w 0x363e2aa8d8e9d5b 0x2b124ecc55913b1 0x152c5454ac5853e 0x31ce0048c729517) (w 0x25d26f0c5471bc1 0x155469a497580ca 0x264e1af89929d5f 0x368a54ec0651539))) (q (q (w 0x5d43a64da380ca 0x15662ac8c808e9b 0x1df23ffc0650ffd 0x194588477d8a8e) (w 0x18de0d186369623 0x2f2a640c5511af1 0x153c5ac45498a92 0x2f2e2c0864a96b3)) (q (w 0x35d26bcc36105c9 0xd7c6ee4d7580ca 0x37f62a58dfc9bbb 0x2fe2758c36105c5) (w 0x1947044bf98aa2 0x3abe1b18eae9c13 0x349a196c0650659 0x151c5bc454f8a9e)))) (q (q (q (w 0x15661b185588a8f 0x3a9a5bcc35f1a31 0x15445844d19969e 0x152e2a58e0a8aa3) (w 0x35c22a9c553155d 0x13463545558aaa 0x12041b78b82955f 0x209a584cc9908d2)) (q (w 0x2fb44034b8396c2 0x349e2f888c8900f 0x2aba58ecb1d092d 0x1f7c5874d718016) (w 0x1bc4a54b0f936e 0x3a9e6e2800c9c17 0x126c5eb837b1175 0x254c4a88cd89d67))) (q (q (w 0x31f24a9c5f11b4e 0x9146b24cd9883a 0x2c4e0918b129d6b 0x324d4c1b91351) (w 0x71c3374eb78556 0x2224257888c9d73 0x3aee20085dc9113 0x1a9275ec57911c1)) (q (w 0x386a75fc6610a3a 0x4841944e1b8346 0xeec3df4ec18682 0x3b0e4ca894a8f7f) (w 0x358a5adcb5b06e1 0x40db4d638a22 0x75c384829b0e2a 0xcac12c822d057a)))))))) (q (q (q (q (q (q (q (w 0x25fc101894b065a 0x4cc37c86fd12ee 0x6de2bc86f28003 0x2e9a116c43d04c9) (w 0x222444a429b9626 0x10f628488c2857b 0x99a379c1b91a3d 0x375a384cd7b19d6)) (q (w 0x106463e48898102 0x3b16740885e9627 0x207a0e7c1e7039d 0x323c12c4ec78306) (w 0x3b140b78cdc9d93 0x32c266ecec501e6 0x2a242c18ecb958a 0x3c444c4ecd855a))) (q (q (w 0x3b340064ecf895e 0x3c424d88989da3 0x141c4b18e2a9da7 0x3b562838a0e92c7) (w 0x226276bc55b0d9d 0x227c07e8d4b9a96 0x3276dc9cf1db3 0x3cc0b6881f00fe)) (q (w 0x273c76d816f0306 0x3b6e4e780e9106e 0x226476ec0f1106d 0x3b6c76fc4af0982) (w 0x37bc35c84fa9db7 0xce42c1804f14fe 0x1d7a35cca89066a 0x196436f87ad1c2e)))) (q (q (q (w 0x17cc2fa87970586 0x28fc2b58909120e 0x75445085790832 0xd3417787c117a6) (w 0x8642d68d2d0672 0x1eb61dd88a08587 0x241e00680f71a95 0xd3472c42c38586)) (q (w 0xb0c41b4a3f866e 0x14243be42c399ba 0xce46bb8c9497a7 0xb0e161889e9c2f) (w 0x352e44f80f11a95 0x2fac731ce630019 0xb0a771c34f1dc3 0x5d442f4d4b9a96))) (q (q (w 0xb0c6a58ee581d2 0x229477188491dbe 0xab46e542c38b0a 0x34b43588c729a97) (w 0x227c6a589069dcf 0x241c7728cdc920f 0x3b8c16188491dbe 0x1944438ed71db6)) (q (w 0xab435c42c39146 0x20dc2608dea8d73 0x33761a78c34920f 0x5bc0bf8ec51092) (w 0x39620bfc837120e 0x37aa483ca3f042a 0x3a640aa4a3f9d9e 0xcd4155800d00a6))))) (q (q (q (q (w 0x321c0ba8849069e 0x5bc2ad80e910be 0x3b5c0bf8a3f1d9e 0x2c35c417f8586) (w 0x39662f786bc8d73 0x3b620bfc17f1145 0x3a662ad80fd1072 0x217c2608c8f121d)) (q (w 0xb0c4398e99106e 0x5a2487c2c3147e 0x289c42f8133191e 0x1f3c3728e9b103e) (w 0x221c44d89111272 0x28fe0b78873113e 0x289c74ccec7106d 0x38f274dc16f01d2))) (q (q (w 0x13473e841904da 0x2124297805309f6 0x3b14643885f02ea 0x5bc2ad889f1d36) (w 0xb0c76b890f147e 0x3b7c6f5417582fe 0x3cc0718ec482ff 0xb0c006817f121f)) (q (w 0x39c442f417582ea 0x5d60ba88a2947f 0x38f619c82ef04d5 0x33260788cc91061) (w 0x20c441a8a691995 0x8746de483581e2 0x5fe161817e9997 0xce26dec195029d)))) (q (q (q (w 0x39f610d8e718556 0x1262763ce751135 0x13e24e6c4af139a 0x273421f8ecf8a5e) (w 0x22642578a3f0932 0x15945ab8b54939b 0x2f24325841f0aee 0x12641bc843f08e6)) (q (w 0x195425785ad1da6 0x3b1434d89cd0c6a 0x1f3c3cb816f0ef2 0x24e43c089110fde) (w 0x12bc4918a931412 0x1de476280f11132 0xde6006889f02de 0xde24e6c34f1cc5))) (q (q (w 0x5d41618ed7121e 0x1fb444d417582fe 0x5d4451417f9142 0xb0e35c8ecc82eb) (w 0x22920bac175114d 0x26221bcc89b17a6 0x112465a841b0776 0x1fb66e2881f1132)) (q (w 0x25841d985070dd1 0x2ddc2f685ef0676 0x1ba618e821f0bce 0x212437487ed1141) (w 0x226422484af06f2 0xb0c2c288a51136 0x31ba1bcca1710be 0x182419c83371916)))))) (q (q (q (q (q (w 0x48c53d46e9843e 0x229444c8849095e 0x21242578a848fdb 0xb0c3f6490f9132) (w 0x22642578bd68fdb 0x239a50bc781114a 0x1e045eb8a7b8d8a 0x22da542c9391012)) (q (w 0x32ac4048a850d8a 0x302a45bc15b139e 0x11242bc88a90fc6 0x22644508ee3142e) (w 0x5d445b889f114a 0x285c49c47e38586 0x99a45bc15b139e 0x26440d388b70502))) (q (q (w 0x1f8c10f873f1916 0x16141bc81750fda 0x3b72161c89b0586 0x48c1dd831b0982) (w 0x161437488491142 0x48c078882e8637 0x39d452a87010982 0xb0c1bc81750636)) (q (w 0x1d5c0fe86068587 0xeec54585d90bbe 0x24e44b5861b0af2 0x39aa18dca931412) (w 0x1b1446d46078d8a 0x14143038a7b0636 0x21cc52a88090a06 0x5d476f815b139e)))) (q (q (q (w 0x2c84198431b86f2 0x258c3cb833b13ce 0x195c76f85070ace 0x228477185791152) (w 0x3052303c89f114a 0x86430346e98102 0x320a161c2c30636 0x33b413389cf1dbe)) (q (w 0x161439f821f0c12 0xde40ad81750586 0xc6e2ac88728587 0xb0c15683390432) (w 0x33b413342c386f2 0xb0c44d43798e7e 0x159c58787988587 0x22a476f84490cae))) (q (q (w 0x181e45288991142 0x323f1caed139d 0x3b7c40447ed81ee 0x1124707482f9152) (w 0x243c4e6882e916f 0x20be16187e30fda 0x1b1445485070c0d 0x1ce4674460782ea)) (q (w 0xb0c3f68606921f 0x264673e800c8c0f 0x181e41782c30c0e 0x86c2c186c51d95) (w 0x21ba417c2ad0672 0x12bc4b188471c86 0x226407180f30caa 0x1f8c362800d18e6))))) (q (q (q (q (w 0xcd419d882f0fda 0xb0c0ba8607055a 0x19444342c39136 0x1f8e07e88348c0f) (w 0x12bc41aceab1151 0x24e437287e2939b 0x226441a84c100ca 0x5d43628887139a)) (q (w 0xa0437942c38586 0xde610e83788de7 0x9923f1c3e7079d 0x226a41ac2810372) (w 0x2c63542c38586 0xcdc731804f139b 0x10fc1bd8b1c93cf 0xcec5ae850109f2))) (q (q (w 0x2294450857913ce 0x359c5ca4a179132 0x3f44e74a7b94aa 0x69c379800c950b) (w 0x13e41a5834708c2 0x2f7c5ae88490a02 0x285c5428ee10676 0x5d4450857914f6)) (q (w 0x2f9250bc8a5113e 0x2d7428084f9169a 0x31aa53dc9e70676 0x195c53d4a858796) (w 0x354c3f64a7b914a 0x195c1618a1714f6 0x285e4548edf114a 0x31ac026804f1c79)))) (q (q (q (w 0x2c5424a7b8016 0x2c3e32b8b5c950b 0x285e0ba86c5142d 0x125c1e58b531131) (w 0x2e542bc858b1142 0x140427c84fb087e 0x1fbc32b8a550d16 0x24e43c088871c32)) (q (w 0x3dc68b84fe8b17 0x227a58ec4af1132 0x22a444380650b16 0xb0c50b88a51dbe) (w 0x125a2c5c1750d8a 0x181c49c8781196a 0x22642578ed11132 0x13e421f846508be))) (q (q (w 0x36aa50bc2c30b16 0x3b4419a8465142a 0x14ac56c4b21855a 0x2c7407e8cc90b06) (w 0x1304372889908be 0x2c8452a8939095e 0x285c28082c30b16 0xb0c5908606963b)) (q (w 0x1b142c58a17163a 0x146c42442c382ea 0x121c54f458b9152 0x3cc74d800c942f) (w 0x12bc65a849a963b 0x3c440689851132 0xb0c58e8ec5139e 0x2d4e2bc8af69643))))))) (q (q (q (q (q (q (w 0x2f7e452889b1142 0x387c5f2ca430a75 0x2a4c5048bdf0d8a 0x2e42c186070856) (w 0x22240fc82110432 0x5bc37480530102 0xa0c44f8a3f1d8a 0x3b14708855b190e)) (q (w 0x5d459082c3163a 0x21240c0881e8857 0x29dc1eb85b28303 0x26dc33186610aca) (w 0x2a4c48b89690f2e 0x3612444c5071222 0x279472f80b90066 0xa0c37480530102))) (q (q (w 0x5bc0ba8e1117bf 0x156c6438ec51642 0xb0c2158b1d147e 0x288a215c8a70587) (w 0x9ac43945d58baa 0xabc2318652963b 0x2a8e55184fa855f 0x393a590c46109f1)) (q (w 0x7e43694c0b9572 0x31be5f988728da7 0x290c56c8a191629 0x32ae22c84f89433) (w 0x129262acc5511d5 0x28a46554cc9873e 0x33b607d800c99d3 0x5b26c2c0cd01b9)))) (q (q (q (w 0x74c4884e0f8e7e 0x38f650988789c3f 0x390e4708bf91189 0x21e2727c3e70799) (w 0x217c647889f1b16 0x17c45734d8b83a6 0x212444d88a11152 0x21a2573c1d31146)) (q (w 0x13b2731c8630ff2 0x1fdc276c1d30266 0x10de21b8e7a9ceb 0x20dc44e84c112d1) (w 0x39ee0e98e3d114e 0x3a2c41e8d8710c9 0x3a2e0e987f69b0f 0x5c442f4e9b97f2))) (q (q (w 0x25d20b8c849106e 0xeec0e981290682 0x39fe19d8e7e92eb 0x17745fc8323141d) (w 0x2444501878d0ff6 0x17c40328d8d1272 0x1caa191c3bb03a6 0x381c4354eab80de)) (q (w 0x29645fc4e07917e 0x29664f089710776 0x35b2765c0fb15d1 0x35b60e980651c9a) (w 0x16041f98a430a85 0xdb429d4e4d96d2 0x33542b44ecd86d6 0x33560e9841b00de))))) (q (q (q (q (w 0x60c769c0eb106d 0x74c6c48ed29daf 0x3b6e6ca800c9db3 0x106c40f818b1b8a) (w 0x229c49c896b1db2 0x194280889d0d92 0x74c07a86cd0a7e 0x22746f8881e9dbb)) (q (w 0x6c47304df183a6 0x4cc6834e6183a6 0x2f92683c85f1142 0x2f965b4858107e6) (w 0x74c03285011a0d 0x10fc73a885e9a0f 0x14046838be5153e 0x1b3476e8ecd00ca))) (q (q (w 0x2282683c89b03a6 0x19454989b717f2 0xc8c4504e7583a6 0x3b762808d071146) (w 0x226a586c1d31619 0xdcc62e4edf9dba 0x10fc3fd84a51366 0x2c3620c8b0d141e)) (q (w 0x3b8e1a081291ad9 0x228a731c4ed1cc5 0x3b8c4244ee59a0e 0x32442da4ee98a02) (w 0xe3c5f087351dd7 0x2da443c889f180a 0x1aa42f785fd0cc2 0x174c31a85010d56)))) (q (q (q (w 0x20343d78a93133e 0x2c5a776c1d300ca 0x2cb60e98b3f165a 0x1b7a777c0eb1c79) (w 0x11dc3af87351dd6 0x2dfc7778e930d1a 0xe3c596889f0b5a 0xcf419f8879180a)) (q (w 0x174c31a85011dda 0x1f3c54989b71dbe 0x20343d789110fde 0x14c477280651a0e) (w 0x3f40e98ee90a66 0x3bb6099885e9dd7 0x15dc55a4ef19ada 0x10fc2528ad906e6))) (q (q (w 0x217c59684ed113e 0x3ba429885331dd6 0x26dc76f85011dca 0x341c40687af1526) (w 0x2cb645381d300ca 0x227442f84191db1 0x25ac6b681331146 0x35b60e980651272)) (q (w 0x12dc58f869f1661 0x10643ba8dfd120a 0x228c44f889d0b5a 0x1f3c3f78d6d067a) (w 0x19449c891112d6 0x2cb45f288a703a6 0x226c76f8d070a02 0x39346028be4965b)))))) (q (q (q (q (q (w 0x2ea65968edd1752 0x36540b6804b0019 0x22746f0881e9adb 0x35b40b7818b1146) (w 0xecc49c896b0bd6 0x26dc54f843f09d6 0xfcc0e980651526 0x3d454f84810a76)) (q (w 0x3b3429f8edd0a02 0x341c5968ba90d96 0x10fc276885e9a0f 0x3b346838a9f0a02) (w 0x2ea454989b70d96 0x2cb60e98b2d00ca 0x11425d4c39b0b79 0x341e237840d0826))) (q (q (w 0x159459181df1751 0x10643cb87cf143a 0x228444e85f114b2 0x74c19e833f1146) (w 0x2c8c1b98c0c94b3 0x27843ea8c5d0bb2 0x10643fd88031366 0x200e1dd8a0f0be2)) (q (w 0x2fe23ebc0cf0fad 0x13aa4bdca0f12f6 0x1d744354ba99aaa 0x2cb6596889a8ebb) (w 0x2cda563c01b158d 0x2cb44544b3783a6 0x246e0e9891a965b 0x39d2606c56d1659)))) (q (q (q (w 0x2f9428080eb1dda 0x3034766848709c2 0x232a6aac89b165a 0x200c4514d279a4e) (w 0x226c52c889d1142 0x2f946aa86810d92 0x200e60685010b12 0x29662c1847f15b1)) (q (w 0x1662568c48715a1 0x3c41fd887905be 0x25ac3d78acf0aca 0x24e44068a9d136e) (w 0x227c09988891526 0x3bc419f889d10be 0x15dc0fc81d300ca 0x2b4445385e50bd6))) (q (q (w 0xf9c1f984a70a02 0x296444d848709c2 0x2cb4243853b1d9a 0x228a401c803181a) (w 0x140436488898eea 0x200c44e84a700ca 0x1ec2401cb2d181a 0x106445f4a598be2)) (q (w 0x210c0bc886a965b 0x210e0e98a550eea 0x299a606ce0711b9 0x39e456c4d558776) (w 0x22a26f0c8e10b06 0x2f8c42948039006 0x214e0e980650ff2 0x381e07a80fd1881))))) (q (q (q (q (w 0x19454989b710a5 0x1b1c401485383a6 0x38f455088789ceb 0x2a344204e7983a6) (w 0x1fe44b588c911be 0x2282420c1d31272 0x140444d8a8d8ff2 0x3b762808a8c9db3)) (q (w 0x213a76fc6c51005 0x4a41b9885511de 0x1dc421f8bf9094a 0x2a4c49c8853136e) (w 0x22840e983bb00ca 0x3b7c73a85011136 0x2a0c59b879690a7 0x3b7621f8edc9dcb))) (q (q (w 0x14e429b8ee996b6 0x200c429889b00ca 0x10fc0328ed89dd7 0xc7477585831c0e) (w 0x3b6651f889c9c0f 0x23246c18acf10c9 0x310406786529dd7 0x398e0328e629de3)) (q (w 0x3bce21f80f11de1 0x2d6c07885831de1 0x3bac6a88e63087e 0x2a4c49c89b712d6) (w 0x3bd60e9831d00ca 0x2ea60e984ed1751 0x14dc29c85011de9 0x1fdc5d44ef59006)))) (q (q (q (w 0x1942808b5b087e 0x1fde0e985370a72 0x3bac7318ef31d89 0xc740328a93136e) (w 0x3bd43fb858303a6 0x381c73a88030a02 0x1fde44d8edf10a6 0x2272429c6b316d1)) (q (w 0x19c429e4ba98a6a 0x19c65b4858107e6 0x2ed25b4c6c71171 0x106465d4bb586d6) (w 0x19456a884e9977 0x2a7c21f86c703a6 0x1b1c5da484f8a02 0x1fdc4018853109e))) (q (q (w 0x200c5b488031752 0x241456d8626909f 0x10643ba85ad096e 0x215c42a88511bfa) (w 0x1e5c3e7878d17c6 0x74c03289111272 0x120429e83d51136 0x214c5da8a9f087e)) (q (w 0x174c34d85010d8a 0x213c2ad88030fee 0x16b40758e7a90a3 0x3f444f88a71146) (w 0x1b14429855b00ca 0x215640187f7109e 0x2b3c11783b50c09 0x1e3425b89050c4e)))))))))) (q (q (q (q (q (q (w 0x10643ba85ad0f9e 0x229c45189111272 0x227c0e9806510be 0x174c34d850110aa) (w 0x1b145958853071e 0x200c3fb884f10a2 0x3a6444e46059136 0x200c36186048fef)) (q (w 0x2d9c0108c4c8c0b 0x213e2c08803870a 0x214628088891139 0x15b476f84a700ca) (w 0x39142b246058c0a 0xba43fc485383a6 0x29fc1568aaa85d3 0x212457a885e90ab))) (q (q (w 0x14fa555c1d31142 0x1ff44504acf8d9a 0x1ff60e988a91146 0x238443784db185d) (w 0x48c4bd44db90b2 0x228c450884910be 0xcec61a44db89b6 0x1ff607e80610ffa)) (q (w 0x216628080611555 0x372c43989cf09b5 0xab400683350676 0x1ff442c80f701fe) (w 0x14043028acf110e 0x5c226dc53f0ae2 0x14fc2b884db0ffa 0x14043028acf110e)))) (q (q (q (w 0x1ff62b8853e89b7 0x1ff407580f110b1 0x136e302888709b6 0x1fe4504865515ad) (w 0x21661dd8a931d42 0x2b8a4bdc605110d 0x87c6764acf8902 0xfcc1f380f50bd6)) (q (w 0xfdc14e4ad58a86 0x3400d8da918f6 0x17ac30981f9043e 0xfb43668a9f08c6) (w 0x273c3fe887307ea 0xfcc1f3897b135a 0x14fc7268acf0a86 0x15b40e984db09be))) (q (q (w 0x3934567897b15aa 0x226c26f853f09b6 0x14fe0e9885889b7 0x3aaa146c28d05c5) (w 0x228c40f83bb083a 0x150e0e983f71142 0x184e41281b11035 0x323c44f8e6110f1)) (q (w 0x22402847fd9b3e 0x24a242cc00d104b 0x86407e889519a6 0x21663648859001a) (w 0x207444683bb19a9 0x2a82494c89110e6 0x21e44d582911426 0x24a407e86c9066a))))) (q (q (q (q (w 0x74c07a80fb10b2 0x121c36484e090b3 0x216444d44879d9a 0x181428081890316) (w 0x51c0a4816f1c9e 0x22320a3c4db0d9a 0x207642e881d1c92 0x2b7a42cc2a71929)) (q (w 0x33c3ec485d8836 0x2b563038ea8959f 0x207256bcbeb1b31 0x5bc0ce8ad70c0e) (w 0x20765f58bdc8c0f 0x6541418cfb15aa 0x5bc30285010c0e 0x51c26d86cd0292))) (q (q (w 0xe244df81a68c0f 0xcd440e820f054e 0x181c4458ad5866e 0x136c36481490c0a) (w 0x21cc136829c8c0f 0x344c0d3429d83a6 0xa746cc821514c2 0xcdc19a81f9054e)) (q (w 0x10dc0ce8c7b1252 0x5240b786050a02 0x273c43984db0d9a 0x10fc420419d828e) (w 0x221c19a82ad159e 0x1814280819d032a 0x1b34364814902de 0x181c0a389cf09b6)))) (q (q (q (w 0x45c243419d9136 0x1ca208bc19d0d9a 0x156443a419d83a6 0x45c44b886f15aa) (w 0x18140b78149028e 0x1a409c411789b6 0x10142758bf9007a 0x15a43cb89b312e2)) (q (w 0x4e60e983bb0836 0x320a3c1d310b9 0x4e440c429d8ef2 0x25146f8413990d2) (w 0xcdc42c8334886f 0x337c2808436890f 0x32303c6cd022e 0x2e1407b80f11bca))) (q (q (w 0x181c394c1c701fe 0x304a303c6c912f6 0x118c32748198392 0x30b468f832f001a) (w 0xd1c50a81a7037a 0x2064364881d0696 0x25ec30388418506 0x2104643460789b6)) (q (w 0x45c4bd8cdf0c0e 0x24a2303c4db0d9a 0xce2420c5010d9a 0x26ac5098afd16be) (w 0x3f4075834b10f2 0x21660e9816d186a 0x24443cb80f11a81 0x273c44e843703a6)))))) (q (q (q (q (w 0x210436686c910b2 0x45c26d86050a02 0x253c48a44378c0e 0x21666ca8dc51083) (w 0x88a42ec4b708a1 0x159a43ac05300b6 0x1e5c27584051a0e 0x1bf437b89b70ede)) (q (w 0x38c237cc1d30df2 0x10dc4bd8859139e 0x74c30384db022e 0x3b5c40f44379136) (w 0x45c303843710b2 0xcec6ce485989b6 0x11b433081131c56 0x10341b98451094a))) (q (q (w 0x37f42028409018a 0x1e5c3b7843f17f2 0x1e7c3fc89b7133e 0x323c1dd8a931222) (w 0x3b1445488a71142 0x21cc64b8859190e 0x18d428084931356 0x10dc30286cd110e)) (q (w 0x74c26d81170c0e 0x321c0f889e488a3 0x69c07e863703d6 0xd1c1a589150672) (w 0x221c22882ad1742 0x181c3668437022e 0x1b2444d860509b6 0x22c1408db0822f)))) (q (q (w 0x337c0a4881d090e 0x11464a28a8c886f 0x14044438437105e 0x2b6421f84db0c0a) (w 0x10de08b85831486 0x2a32174c2e91121 0x26ac5464607887e 0x10fc21b82e910aa)) (w 0x290c302850115b2 0x226c36481170b06 0x14cc35f8b5a822f 0x2e98a62)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,390663100894647685971235939760735902752782),(2,218254266155014),(10,515043509127709532471063355532),(11,126455515504777),(12,62871485144761566481203340),(18,8560329705972183711912),(20,279796514099209852773021655054),(48,102816552321087),(49,918845935957803149),(50,516155),(71,648596970684858415),(72,95668115996815),(73,100065357193279),(85,103371422700298190545748056),(97,34456525915544701768908806),(111,121508719665298),(138,12416393279),(139,76171292838837628738158807),(156,38883123853982217406289283123970818076),(157,282277532887434866873424109578),(163,3579082722149449064465),(184,86871888822305),(186,74962256289190918019096670),(191,12766200861172890746906),(192,85771571437601),(206,2482238),(207,222104838832168),(219,108203325485551235583762519),(231,1035923583015133318),(233,95),(242,1053944579802652841),(261,32038452888361113923944458),(278,8633913992795529773222),(281,128452353101016640017219596),(285,130304208887976),(289,623988277693617491513454076052),(291,138554573168781),(294,3288653839),(325,131953275027600),(326,11437823592292889854007),(333,20106906146111506177694161273312452622),(334,788217906391564422),(343,1094498968694874259),(350,9150593984536695742522),(353,74961887142613322434355294),(354,7707625170669437038695704552898632),(359,1103514962096447634),(360,103916131229862),(372,8523409193480436203677),(385,2103172047373022330904),(394,6862977020473640075402),(395,136351858475160),(396,14698496083),(397,11677204511),(401,4612194984015327617083),(403,1414163272303001642),(404,1414163272303001626),(405,1414163272302936090),(406,94904624852840169098043423),(428,1974396),(429,32342344752903832729690126),(430,10551947470165694996494),(436,220457719136328),(444,1135036313881665675),(449,827042477460491792596444201032),(464,1094503917571219657),(465,1094502817254269129),(469,435805674616520401644369838214),(470,1094495120404390089),(480,12765628834200420605963),(500,129207784546474),(504,1135030266030686301),(507,131951059410991),(533,9150620989088540139614),(534,123709622509772),(541,131956429430928),(542,9150566911255912357917),(552,8633895968495844941906),(575,14631510227),(577,133605831123122),(579,1094478076094832808),(582,56826155070416368893575308),(610,36271058496239748084465688),(619,123709622419609),(621,9298253509369731408028),(623,1135028616763613340),(630,12765561280206010277919),(638,120410617757789),(646,230284353173706338266110836742),(650,1837521980522823709),(652,309517351944606422241506467854),(656,37480131907821365445066780),(658,129207717552333),(671,73446855736572737691017278),(672,106389641527148872540094481),(673,72544182901672624834076714),(675,4612208489316584243260),(676,871585959133831136440144814112),(677,8276050094276458852959615952977930),(678,37782510941179011878092831),(679,4243192539750364536882),(680,104576326562183575138156550),(681,601694174053358496465805500447),(682,188023401283671),(683,26599578080276728229650446),(684,3154378783),(709,138548934877277),(729,36573880323514957748928556),(730,13208413748962376736809),(732,37783396483989687744757812),(734,36271648864101102147436584),(743,299606879753503323454850826265),(746,76171477315281164759916679),(768,14020088496555383291949),(770,1094496220117393467),(771,1053958317456187454),(772,1139543212648317098),(773,8892398125847945208020),(777,8486322008206566809616),(795,623996742166819330510323900585),(800,1544798451580682290),(803,76473708738656327737770163),(808,34155733486842573278617614),(820,8276139231400080858977336694308914),(823,9150666051479267508390),(824,5132051339615880619121600573923484),(830,9298262511619103187123),(854,9150688574425945243852),(860,76473524244190692732493963),(863,1013431426757615773),(864,28991799358),(872,213856219643910),(873,1860080661596823626),(874,216055242899462),(875,213308745809960),(876,34456525915544702910005266),(877,222652312666118),(878,224851335921670),(879,224853617901608),(880,37783396492987540009615416),(881,1400676665629884454),(882,3514655),(883,3547451),(884,1085463728873414795),(885,1139513522210095274),(886,128657558495370),(887,3547409),(888,3547417),(889,1085468127255666827),(890,96768164479022),(891,3383583),(892,47688366783666849503762089742822424590),(895,4427475311459307946008),(896,423372451981025306),(899,3318049),(900,8966104026350548803723),(901,218256548134952),(902,220455571390504),(903,216059672625224),(904,3187043),(905,13577366650333239312401),(907,3350823),(908,3186987),(910,17531121683048928624328710),(911,3350827),(912,3187015),(913,3023151),(916,74962366974176555647295663),(917,232756908632441156741873614862),(918,279805883901564223847603159054),(919,1918682085339255078928),(921,9298276039463032791218),(922,213310893555784),(923,9298276025712023183453),(924,136351858401432),(926,3023159),(927,129207784038539),(929,3547447),(930,9298276032309361516649),(932,3121467),(933,423371354281492506),(934,4612122900030191558685),(935,13872496542762679066649),(936,10551929453568162258970),(937,3252579),(938,195168951697480),(939,218258695880776),(940,3285347),(941,222656742391880),(942,8855491084563197567006),(943,224306009833544),(944,995408229000396939),(945,6774587279321063975440068133847110),(948,3023183),(951,3481935),(952,3514703),(954,508960090381549630),(956,96218006151307),(958,34760196396652087829258272),(960,3514711),(962,129206173704365),(963,8670992152169519997106),(964,12765583798204147130397),(966,3514715),(967,931005871798913197877985361976),(968,222108463186019),(970,396364600662482975),(973,73450729886136926427553966),(974,96768767614991),(975,28454928446),(977,1824024375511933004),(978,391858252256100383),(979,12322906983029065572432),(982,15704219723),(983,3449191),(984,13355929156955450859567),(988,36271648796553706417479720),(990,37783101309053563100954672),(991,32644945142686766466457614),(992,842273747646120104),(993,3948044635120968810538),(994,2974049),(997,7707625169460437423097580949741640),(998,11585118278274758623261),(1000,13651153631026661179442),(1001,9150548930945954291766),(1002,3481969),(1003,12483764403),(1004,65289927304997658451706002),(1006,1058442130840871051),(1007,3416435),(1008,3449203),(1009,121510666264714),(1013,109411956121223638827786285),(1014,118209782038662),(1016,118208171425926),(1017,1013431426891849943),(1019,123155504037921),(1020,481935743771099198),(1022,1035927980456927274),(1023,423371354281426970),(1024,14429708426),(1025,8523413693780588937390),(1026,63145794036037720617211347521329856569),(1027,72540862276071825909415998),(1028,4612122917624927993888),(1029,37783396492988639789695036),(1030,28186492990),(1031,73752592536779443454320793),(1032,4243215057748501389374),(1033,963870386017157263),(1035,8043483056850581823569),(1036,1040428282691068039),(1038,1094478076094832774),(1042,7453272829182608507019),(1046,9298140877039728304144),(1049,13872496542763753201720),(1050,1085468127255675049),(1052,1117015867252736089),(1056,8966171564951662051462),(1057,72541379032605518549680190),(1058,1117015863091470423),(1061,7895909108658951888924),(1062,1135026963334570077),(1063,73450914551753090765602990),(1064,1080987070703009854),(1065,1585399016740061272),(1069,819741997224288271),(1070,2454453841690544221455374980022290),(1080,500184299868538469886584078382),(1082,8633859946850014077069),(1085,1099011914909573335),(1089,13208337187767973240879),(1092,1080917243057602622),(1097,931005871798895159290219675704),(1113,8855401009271242760281),(1114,133606300934359),(1115,111829881547431942942285874),(1131,8929260079443331440723),(1141,1094495120471548102),(1142,95667176218673),(1143,1504264404458881094),(1144,14832836817),(1145,91276186993368266130579473),(1146,1843324),(1147,9150621011629736509529),(1148,9150666047626010296409),(1149,3449209),(1150,37783101309056312685330464),(1151,8264979067335235330075),(1152,1094503917638443206),(1153,119311441690777),(1154,1657386792527921249),(1155,1139513522344231051),(1156,2454451367624149564049094705676313),(1157,13872496542763753201752),(1158,2892063),(1159,1116995524341596312),(1161,3088695),(1162,1053945129088696458),(1163,4464634535077439062072),(1164,37782510941179012079419423),(1165,436899746759032864),(1166,3579091737048506679328),(1167,3481959),(1168,34760565381074805980643366),(1169,36574286196931022201487422),(1170,129755929460842),(1171,74962367014719950362837190),(1173,4169432586700812836881),(1174,71334740879533037279838348),(1175,3547423),(1176,1058448728514674830),(1177,91277699689437103546294314),(1178,1094478076094898346),(1179,8855419025868775497821),(1180,28723363902),(1181,232751467470038633439159377934),(1182,133603280773267),(1183,129207314825355),(1184,842273747042107549),(1185,10603716663),(1186,12215107647),(1187,12618090910408166268998),(1188,1040440377856114857),(1189,11142315338119512449038),(1190,1044962120431952007),(1191,1094477525801844870),(1192,14020088512500382261301),(1193,4237642543515028428393852329292736487647207468),(1194,10551974489564368805902),(1195,1053958323832209555),(1196,88521223381088),(1197,121504357154906),(1198,1044962122311065775),(1199,8338468814851498491950),(1200,103914385932346),(1201,309520072249205631669158510624),(1202,139100771729565),(1203,69519950030907412308934790),(1204,4464580491881910616120),(1205,3514721),(1206,3449143),(1207,29319919523412165397839901),(1208,3383643),(1209,240188780772735502628699062304),(1210,37782879880570133010530333),(1211,3416379),(1212,2580767),(1213,1094496220117393594),(1214,3099395317540793450536),(1215,3481903),(1216,1634873192169013304),(1217,1292567181674340390),(1218,3449175),(1219,2810143),(1220,3247018815225808371782),(1221,3383639),(1222,3088727),(1223,3099395317538511470598),(1224,8670811988390866665606),(1225,3800452647788931833870),(1226,3547439),(1227,56831271429371022594851252093598662687),(1228,96218878451851),(1229,9150593984536427307062),(1230,3579064714900986708000),(1231,3416445),(1232,87971601670190),(1233,1040455770549117063),(1234,87421443195014),(1235,842269349062525062),(1236,8670811988390934077609),(1237,12215238719),(1238,1062978718233223343),(1239,1094504467595583658),(1240,12986944727638753280032),(1241,3383631),(1242,2892111),(1243,3416411),(1244,3394610784962907553862),(1245,1094503917571162290),(1246,2744607),(1247,1085494517078286505),(1248,2941271),(1249,1040432130981437511),(1250,37783101309054662612598832),(1251,1044962120432017583),(1252,1040432130981970062),(1253,15100354663),(1254,1089991520709853323),(1255,11678236735),(1256,13208413754460270542886),(1257,8634085096041432768608),(1258,8080597230179862085772),(1259,842269899086766219),(1260,216198623187435551),(1261,423372451981025294),(1262,792729753027223687),(1263,129206173802669),(1264,3383659),(1265,1914089222441615402),(1266,6494024117452704669832),(1267,73148092724463036754485382),(1268,1040455773099180166),(1269,3121515),(1270,586835264369383258416033947662),(1271,12550873269),(1272,17833685210871661313736710),(1273,1918659564040838266886),(1274,13208332681419566800943),(1275,91277847263391892178780174),(1276,1612380482732572742),(1277,571996609764109550678333390903),(1278,8670811983992216232071),(1279,1396207697866981431),(1280,7969930299079226622057),(1281,3481963),(1282,102816082665614),(1283,96218677321870),(1284,3416427),(1285,3948026603128125538351),(1286,1135043461982617789),(1287,14020088508102268911676),(1288,14765744275),(1289,136349642858551),(1290,136355885326525),(1291,8486497687635838517448),(1292,623996742166846378499186073800),(1293,133605361377482),(1294,13577366650333239574576),(1295,85770296074299),(1296,121510599155912),(1297,1094477526137757831),(1298,123709756711122),(1299,87971601719435),(1300,123709890977992),(1301,14698561741),(1302,133603213631658),(1303,1843320),(1304,12416622650),(1305,13872496542762007986201),(1306,123705729622155),(1307,128658296430691),(1308,123709890486414),(1309,133605428519127),(1310,119311374540934),(1311,86871888371745),(1312,129207382008013),(1313,133605831188693),(1314,133605831172309),(1315,123709756686493),(1316,8154384215269987958920),(1317,118209782104202),(1318,14429905034),(1319,1094498968359362743),(1320,27506272503542194532073478),(1321,37783396492988639521259576),(1322,3579091739248066805792),(1323,3468402267056396288026),(1324,109412398870107955571154991),(1325,4612122917624525439038),(1326,3357685765020355543046),(1327,127007620407462),(1329,7505387856700126030729720984199195),(1330,309521584070549423609587621913),(1331,13356005721448725102666),(1332,1288079525166710815),(1333,73448995856160252103032966),(1334,8523206506205483950226),(1335,76171477315286115515064503),(1336,10551960980964577107997),(1337,123153624793184),(1338,119860794843274),(1339,12765709902292852490266),(1340,1013413832088191132),(1341,73148092724462486730170507),(1342,1139539913509396685),(1343,1099011914909311159),(1344,13577312604388663763017),(1345,1585329197751697440),(1346,1090000317138518155),(1347,7453250304036706566283),(1348,1094503914618151051),(1349,1585333595798052896),(1351,1035925232752582790),(1352,8966176068551625236614),(1353,27918057534),(1354,37782510954694209008042013),(1355,4612208495364099768382),(1356,1855551773738893372),(1357,129204025581643),(1358,423370803921633306),(1359,1035946675981140168),(1360,423372453591834674),(1361,990912325283471499),(1362,4464535438291236175897),(1363,118761685926023),(1364,1950092727203282982),(1365,8633787881005276422206),(1366,8486331036855090659496),(1367,8929210537651360358539),(1368,32342344752903832729763857),(1369,1094498968963309715),(1370,13208413754460270772294),(1371,129207784259659),(1372,1040455771153162409),(1373,1121523315976364201),(1374,1121529913046130869),(1375,1040424433863508106),(1376,8966176093294126874824),(1377,1044962122311344342),(1378,1094498966815826101),(1379,7674566194725924208775),(1380,1058469622188753101),(1381,1053967122072944819),(1382,1612413468148555846),(1383,65289927304997659861041304),(1384,74961665952866859801444511),(1385,614085967264501865862003212471),(1388,9298276039463033012434),(1390,8670987648018593210506),(1392,3357699280217485934598),(1394,1062978719844090060),(1395,9298240005717674393659),(1396,12013617286),(1397,3210111812980367835146),(1398,100615985381510),(1399,12282224778),(1400,37783101309060161110409278),(1401,837756396002205711),(1403,1630361895557619754),(1404,133604757094499),(1405,8117522243524672815244),(1407,186368428949510),(1408,8458366497383650343857979038072858),(1409,127558852591655),(1410,127000640020519),(1411,14765744211),(1412,8929278094399113412746),(1413,36574249208860685067567129),(1414,4381532826388754834147125586780220),(1415,2535600816706162270679768838406176),(1416,7708172398800109287982643586490397),(1417,12322934004627232448526),(1418,9298240006267967611082),(1419,76171292834334579537576138),(1420,27506272508045244336586758),(1421,3357699280767241740306),(1422,93469629595694),(1423,37783101318056363772248104),(1424,120960977658003),(1425,13577366650333239771233),(1426,14765744203),(1427,12765709898993713274909),(1428,931039717331005828323848421448),(1429,139103053611165),(1430,1080983763846643793),(1431,9335146994218279608473),(1432,113652604392412726822567977),(1433,14020088509751939129436),(1434,118761684885575),(1435,1022603762376592208827599511626),(1436,8929206035155875692742),(1437,8966203116541158547657),(1438,1121523315976626377),(1439,76171477315286115515269330),(1440,1094504467595583690),(1441,931043344219167655751412547668),(1442,1044962121573015718),(1443,1139544311555596466),(1444,1504253958830006342),(1445,15906463915),(1446,129207382007947),(1447,1085496717980950733),(1448,827043686533885362014318592070),(1449,13355960682153648021546),(1450,61147003124512628533347499552801423432),(1451,1630361895557636173),(1452,846782120068758970748452814854),(1453,8523368657785053659340),(1454,309520072249205632218914324512),(1456,114852565094406983399596124),(1457,70124486732194071539032209),(1458,9799065738),(1459,127008761258150),(1461,1089975025887764626),(1462,8929066404873313271954),(1463,1089973926376063122),(1464,1396214294936748087),(1465,1094477525197865094),(1466,1139544311555645621),(1467,129205234262155),(1468,255044061059643067450268180494),(1469,8597196169225585631392),(1470,13577366650333038387277),(1471,1657393389933232205),(1472,8929264583050610270409),(1473,7707895048851962056212470370631696),(1474,1094477526137757862),(1475,139100906021032),(1476,121510733349021),(1477,1540284404713799705),(1478,136903762043084),(1479,1121523315976511686),(1480,12987070831177098764368),(1481,136903761952921),(1482,4280162592940142247998),(1483,111229698818183583327068231),(1484,134706416558269),(1485,833259400894595135),(1486,130306826453197),(1487,120410550649032),(1488,133603280773303),(1489,1121529911972421813),(1490,53199119357155448965939336),(1491,12618117945200271351833),(1493,8670987639222433071242),(1494,6936754982421794029713),(1495,10551929453568162258958),(1496,120410080870557),(1497,14020088512500852293692),(1498,1008927827197239452),(1499,819750800968704143),(1500,36272091640008665385730100),(1501,127006881923177),(1502,1950108670390173727),(1503,1121529913046376658),(1504,1121529913046393045),(1505,133605361270931),(1506,133603213525139),(1507,8634121186418619629703),(1508,7626493056676983223126425174900808),(1509,1099011915513651410),(1510,133605428519059),(1511,1089990971155439762),(1512,9150666051479267909830),(1513,34760196392146838866886685),(1514,100067437764751),(1515,1540294300586934359),(1516,1504264404458881038),(1517,13577348635934461657136),(1518,1094478076094529670),(1519,596753294081258281509347008651),(1520,37783396502006285545832488),(1522,76171292811814381907845338),(1523,14161338506),(1524,68613440138143526198296711),(1525,103366643802251),(1526,131951059804241),(1527,129205167079563),(1528,9150404803109803728950),(1529,129205167079599),(1530,1094503917571096746),(1531,14020088505352482938909),(1532,1558304301117038618),(1533,11437499272096421175334),(1534,851283145454321821),(1535,103916399558813),(1536,1842004685268148230),(1537,14020088496554242416693),(1538,123709890822301),(1539,103916399665322),(1540,12550840490),(1541,8929264587446643253417),(1542,856727051368718126064448798779),(1543,1094503917571219669),(1544,139100771664029),(1546,1085463728873414798),(1547,129205234262191),(1548,1085463729074946190),(1549,8633913992245169733770),(1550,1085463728604979342),(1551,1044962122311000233),(1552,123705729720462),(1553,8080516175283382018186),(1554,8670987648019666911370),(1555,124258908258418),(1556,8966176092743431536844),(1557,1121529913046163637),(1558,1040428282691272873),(1560,1896072624640639014),(1561,972895730300936330),(1562,103366643679391),(1563,120411087585480),(1564,15975159617400802197518),(1565,1135011021960085660),(1566,1135011021960126620),(1567,102816619511975),(1568,8966135548799832473746),(1569,14020088509751536091181),(1570,1094498968963571890),(1571,1094498968963571893),(1572,73450582456316567458594962),(1573,1089973926376104075),(1574,8523413684433464967302),(1575,9298226489421435928732),(1576,1135039063399309484),(1577,118208171425816),(1578,73450766923757856256327884),(1579,111829918476942290041921591),(1580,1878064824006098994),(1581,3468267135425726201894),(1582,1504261105521393734),(1583,66800604784014498437644427),(1584,9298240006267967594698),(1585,9298240006267967332522),(1586,127008760782983),(1587,139102919409821),(1588,127008760971399),(1589,1089991520709853330),(1590,117659959230603),(1591,129205167079470),(1592,8486511180284925698087),(1593,134156727246986),(1594,11585118260682304167978),(1595,30829600828698431366184966),(1596,9335174031210079281335),(1597,86871082655759),(1598,1504258906229702670),(1599,1657386792259026961),(1600,409868252719071246),(1601,9298140851200600817696),(1602,1008885488952279121),(1603,123155906691105),(1604,106390084249006641569333277),(1605,1085496717980573866),(1606,12322888965331752443921),(1607,10603585551),(1608,213862662881379),(1609,111227005224253652019314718),(1610,842272098110234792),(1611,1974368),(1612,128657559011466),(1613,139100771688618),(1614,1139539913509134509),(1615,788217355763310730),(1616,96768433111086),(1617,1139539913509036205),(1618,8892118868581690892434),(1619,96217938935951),(1620,100616522227758),(1621,133605428519125),(1622,102816753819818),(1623,127008760971335),(1624,9298276039463032750258),(1625,1094503917571063974),(1626,15436791879),(1627,1134992874514653275),(1628,1094503917638443174),(1629,16979337297),(1630,824254950485901447),(1631,101716571013289),(1632,842274846889312426),(1633,1589827849979445286),(1634,995415378779332754),(1635,6899915548466227757198),(1636,972895731106586825),(1637,1058470171944280203),(1638,2039932),(1639,1121493625538412688),(1640,1058470169125691562),(1641,12483739711),(1643,224308023312483),(1644,12322934004626560786446),(1645,1558304301049856026),(1646,1139513520800653469),(1648,1053962723757547658),(1649,15705268371),(1650,7140032177226632102037442515419168),(1651,136901614297260),(1652,1094498419207741640),(1653,1094495120403849355),(1655,96217066512527),(1656,2072672),(1657,8855148803289835233310),(1658,788223404620783751),(1659,134154512908402),(1660,123709286916241),(1661,11812593799),(1662,1085466478122492072),(1663,132503232192687),(1664,1085496717980590253),(1665,129758144512139),(1666,13577348635934797389872),(1668,132505379938449),(1669,599232500292505206097327055048),(1670,13355929156955920621615),(1671,9298140884736309698590),(1672,1121523315976298665),(1674,8043744303020015943879),(1675,1058466322579603590),(1676,1135036313882026189),(1677,85768416796697),(1678,131955691233424),(1679,96768768655499),(1680,8929061902373466046630),(1681,12282224726),(1682,7895918098815776399390),(1683,8855491120847081283680),(1684,128104850071694),(1685,842269899086880907),(1686,103366643802246),(1687,1135030265493815389),(1688,8117490741968861659293),(1689,65288783476248604570755208),(1690,10551960982614851190815),(1691,1540279456911474719),(1692,10551929457416452956174),(1693,127558852329607),(1694,14698561629),(1695,108203104088588605979025455),(1697,1135033558256771143),(1698,14698561611),(1699,100617059295375),(1700,2039904),(1701,1094477526070583435),(1702,13356577678601401155626),(1703,1058444880224018600),(1704,871584749912845576394383261728),(1705,1058472370967634059),(1706,13356005721448725102683),(1707,8707921672960638042284),(1708,6789226074074862731402),(1709,9664602193),(1710,1040432681274720431),(1711,828762947891314822),(1712,1053967119656853683),(1713,114852565094406981922807837),(1714,9298240006267967209642),(1715,14697603155),(1716,129753781329995),(1717,8523413693229625057414),(1718,94018982895762),(1719,13208413754460270772262),(1720,1089991520709369995),(1721,62476251402708055010567876863376916520),(1722,1396179110363332663),(1723,139100771754162),(1724,1396146674501730335),(1725,1094495120404078731),(1726,828762948898177171),(1727,1292596872448065586),(1728,8486484121854260568154),(1729,1008926170479853643),(1730,954879131560116373),(1731,1008893188151312417),(1732,106389936675054052161749017),(1733,8486322015903215378464),(1734,28454928443),(1735,12322888959833321889823),(1736,9298253512116429856951),(1737,1121529911972405426),(1738,10738720903),(1739,11437260581316103290899),(1740,14429659274),(1741,1121498024188821643),(1742,5111721883152100232447106416279697),(1743,10603716655),(1744,102816485187731),(1745,747786514375139103323181146126),(1746,1080965627274182828),(1747,109412398870107956040917039),(1749,1099011913835569335),(1750,37783101309054661404524561),(1751,8744693534779314937998),(1752,792729753027199111),(1753,1824026575072108616),(1754,1139539910891790493),(1755,1094498968963342483),(1756,98967926202513),(1757,1837537373954220104),(1758,6936682920978861400204),(1759,6863017558368784269427),(1760,222109000056931),(1761,1085494518957334697),(1762,87421711687819),(1763,74962256293718159898493070),(1764,1842038771873669164),(1765,102816284008587),(1766,9150666051479267631279),(1767,1013413282802032797),(1768,111225787617547597250011184),(1769,1666447868389384290),(1770,96218006151313),(1771,1058442681200525451),(1772,1058470169058599051),(1773,1040455773099180175),(1774,11437526291494759424041),(1775,1914089222441812010),(1776,41875712506516145350334435928136441918),(1777,100617126535303),(1779,1058470721700380843),(1780,1751932692720738310),(1781,4169401061505166196768),(1782,37783101309056862575353898),(1783,8966135553199758000274),(1785,63145347823023719496319548222385512474),(1786,792729753094307879),(1787,13577366650333239771184),(1788,309513421755069538678564274207),(1789,117581244339748101895807014),(1790,1585333595798208585),(1791,3911169165217732329512),(1792,1823983689688825871),(1793,10588710347877613125646),(1794,8966176092743229816966),(1796,11585037196439035723823),(1797,11142315338119512449041),(1798,1040432681274704047),(1799,1058470167984726155),(1800,100615582728326),(1801,1139544311555612853),(1802,34760565381074806249078826),(1803,1139513522008744104),(1804,27716730939),(1805,8929061902373466005673),(1806,65288746582760457151651976),(1807,3383358),(1808,1058443230822129803),(1809,1135009922515615900),(1810,106394622792077815088644128),(1811,27202970889757340920266758),(1812,1540347076943732767),(1813,14020088509750865256508),(1814,1058448728514478119),(1815,53332153016352),(1816,783713202889801760),(1817,9150233632238566301712),(1818,1121523314097201318),(1819,9298262516566905512115),(1820,423372451981025297),(1821,842269349196734606),(1822,136351656902713),(1823,1040455772226789511),(1824,132503232192657),(1825,104581381609640741120475162),(1826,16106922065),(1827,9664061455),(1829,264946977058509177485732847630),(1831,128657693294795),(1832,1053921483749416976),(1833,225330477396380492665574211590),(1834,8966158054153451397289),(1835,103366643785867),(1836,1139544860908814445),(1837,134702188298408),(1838,8117490718327281189009),(1839,8080633258976881090700),(1840,3800308532600788828174),(1842,62870046285209169762017416),(1843,4243174508307478405146),(1844,111829881506892948957519927),(1845,9298212975316300472413),(1846,1824007880823758854),(1847,103912170799132),(1848,102816619511955),(1849,297137952068374072137322389544),(1851,98967926169768),(1852,1116992773347065906),(1854,1058448729051619475),(1855,15200968365793304469596),(1856,83569393541151),(1857,1139514621117661341),(1858,1080990361923018823),(1859,9298122867041077305433),(1860,9298140900131283918875),(1861,2842686),(1862,8486186877131357364311),(1863,20605488388512722794067303033911885856),(1864,1058470170803527819),(1865,36574175471425635465281592),(1866,1080950778497736734),(1867,1777863),(1869,481935743770935322),(1870,91279729200584229332049962),(1871,111225787635561995961163824),(1872,37783212016547850399481918),(1873,2332699959924212464562009437978630),(1874,1040455771018895529),(1875,716158662213771398),(1878,12617998483),(1879,1288077325338148895),(1880,1396146674501828639),(1881,103371644061172647825440855),(1882,76171182140359338062487722),(1883,842273747645841542),(1884,74962256293718160435437736),(1885,13355929156954108542991),(1886,9298212923639857995875),(1887,14020088512500382474269),(1888,11585118260681968443421),(1889,15975362285431414972430),(1890,86871619936289),(1891,119857237205085),(1892,11142545023349708636198),(1893,118209513775242),(1894,1135030266232520905),(1895,139102919475357),(1896,623996742166801316111747006598),(1897,14429708312),(1898,114852565058373787260248124),(1900,123155906789409),(1901,87971601727626),(1902,1053963823000281150),(1904,846779546565206150),(1905,8965680620359905665053),(1906,534855080903489625480418115616),(1907,76473524050514465594097798),(1908,4746655842353762220429246433288254),(1910,86867525984283),(1911,1117010917302984761),(1912,1094498968359354550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ba214ec0fb0539 0x1ca42b8856d00c2 0x3b7221bc5330a62 0x27942a1456d9356) (w 0x7e431b8da503e2 0x5244398339034e 0x2e844e783470696 0x19242b680fd149a)) (q (w 0x30120f8c43705d2 0xba60f884371006 0xba453f8a151741 0x14fc45141f183e2) (w 0x10de45488a105d3 0x45c44381f10d9d 0x23720f8c60509b6 0x52440e453f8832))) (q (q (w 0xa7607a80fb053a 0x232c6aa89eb141d 0x59a2b6c8d11192 0x3403380bf0df2) (w 0x20a413f89d704d2 0x3b940e9886b028e 0x1a6237cc6350926 0x38ac0338655198e)) (q (w 0x1e64497899f02ce 0x21a446e8a830f42 0x74c37c83bb11c2 0xc4c018811e8df3) (w 0x15b437c8c871d8a 0x52c1a58149034e 0x20742cf859b0676 0x14045d18aa7094a)))) (q (q (q (w 0x1be614e85770d96 0x32394c6490669 0x86453685c7178e 0xd1c1a58339034e) (w 0x200e23186490e52 0x200c14e89450df1 0xe244a6429d910e 0xcbc41281008df3)) (q (w 0xac437c881d001a 0x1a4c34b83f50c9e 0x200c14e84d5171a 0x1a545c2429d910e) (w 0x200c14e8dab038e 0x6f471a429d910e 0xe240e485a88d2b 0xd2c68881a69007))) (q (q (w 0xa746158803103a 0x45c7278605110e 0x150a14ec4db03e2 0x1a6418987d91b8a) (w 0x3ab411183350c8a 0x26ac4398ba3034e 0x8545ee482983f2 0x2a9c5d083371052)) (q (w 0xa7444384a50b36 0x7c4302811709b6 0x278457b88a09053 0x5bc44e85670f2e) (w 0x15dc19b848d03f2 0x123649e81d3094e 0x102420383bb0a7d 0x1404246453f83a6))))) (q (q (q (q (w 0xfd426a8ba30d96 0x7c44438829171a 0x2342246c60509b6 0x1ca424648299a4e) (w 0x228a246c605110e 0x1ca645488a1161a 0x20be28085770ada 0xab467381c105e1)) (q (w 0x346e2880690ab 0x2382403c1d301ea 0x7e432a8af716ba 0x1e5c4f083390c9e) (w 0x40242cc1d30ace 0x216619d88590562 0x216421f87ad12e5 0x74c2bb88071d8a))) (q (q (w 0x20bc25384d50ada 0x69c42a89ab0676 0x221c246834b068e 0x45c26d86cb0aee) (w 0xa740f885010c0a 0xe240e185a68adb 0xd2c0d385c70ada 0x1814443848d068e)) (q (w 0x150a246c4db03e2 0x62c19b854383f2 0x4e22b6c873186a 0x29241fb8c8713b2) (w 0x168c0d481e303ce 0x12c10a81a70b8e 0x140419a8337129e 0x227461586cb027a)))) (q (q (q (w 0x21cc36588870ada 0x30cc2d441399356 0x2e8409c80070712 0x1ca444e4139910e) (w 0x140436581390676 0x74c69a886a8273 0x26ac421889c8e53 0x15b426a8ba1094e)) (q (w 0x1b2c2808ba11356 0x267c35488a88adb 0x16940d482570e4a 0x192c1fb85c70caa) (w 0x128423f8dc5034e 0x30ac0b6884100ce 0x283c45044a190e6 0x24bc4cf88a90e52))) (q (q (w 0x3b142b387a10f32 0x26ac43984a1113a 0x12860e984d5094e 0x169223fc47f149d) (w 0xe240d385c70386 0xd2c0a4847f0942 0x30ac09c856d0676 0x1234521853b110e)) (q (w 0x14040f886cb053a 0x226c08b84db0c0a 0x51e0bd81468273 0x17546e78945086d) (w 0x160c4438501103a 0x181426d81170272 0x237c5f088dc83e3 0xe3c0ea86ab0d52)))))) (q (q (q (q (q (w 0x30140d3899f0ff2 0x29fc0308a931bc2 0xd1c1a58149142a 0x2b6421f85010676) (w 0xa760e985831486 0x14040f889cf086d 0x4e4443829d1b9e 0x7c626d8605022e)) (q (w 0x226c0f881170d9d 0x1fe459a840883e3 0x7c214ec1d30776 0x86441244378d96) (w 0xcda23fc0fb0fe2 0xeec35287fb0da6 0x2514174448d8be2 0x128642188c885d3))) (q (q (w 0xba4472877511a1 0x251425384d50942 0x2a7c21f845085d3 0x3b34727847f05d2) (w 0x160c521853b07ea 0x7c43028887086e 0xba628081170272 0x192a228c607153d)) (q (w 0x160c22886930c0e 0x7c428082e91356 0x7c609c84371d9a 0xab407f89a70671) (w 0x2f42a1833885d3 0x1e6c5d081cf0292 0xab46c880ff170a 0xabc17489cf10e6)))) (q (q (q (w 0x221c0f880fd0b06 0xfb430284db022e 0x290c21b853b07ea 0x45e44d81390b06) (w 0x2dca09cc481142d 0x2b720e7c0fb0ef2 0x2fac1998aa70c92 0x47a0f8c21b103a)) (q (w 0xba43248acf006a 0x2f1419c81a71982 0xd1c0a5834b18c6 0xdc42b881cf03e2) (w 0x14c429986cd085a 0xd608b821b09b6 0x52e1f983e71359 0x2f940a581390a75))) (q (q (w 0x25ec08b80351d9a 0x16044278a18806b 0x284c6b6828c839f 0xa3607580f510f2) (w 0x6c42ca857718c5 0x227c43c89cb03f2 0x1ebc2b8828d0ffa 0x73c4bd880d12da)) (q (w 0x26ac43981170d9a 0x3b420e7c1d3006a 0x73c53780f701fe 0x1ff20e7c97b022e) (w 0x2a7c231800d01f6 0x138407587fc851b 0x7e410f8139051a 0x14ec1f983e70bd6))))) (q (q (q (q (w 0x21cc766897b0272 0x45c0e78be5006a 0xabe10f8a4c806b 0x14ec1f983e70bd6) (w 0x45c5f28ecd0272 0xd64bd81cf006a 0x26ac42841cf8d96 0xa3443942e9894e)) (q (w 0x17ac174821f03f2 0xd44bd814b0d92 0x4e429d83e707e6 0x73c766811717ca) (w 0x17ac157897a806b 0x4e429d83f307ce 0x45c0e78be51d9a 0x45e3638035806a))) (q (q (w 0xa720e7c1390a79 0x34d2146c79f0ede 0x228214ec1d31306 0x2dc2157c8491c96) (w 0x10fc36086530e86 0xba60e985010ff2 0x3b4a1f9c6c50069 0x228c3ba83f58982)) (q (w 0x45c28088a7113a 0x2aac44d43f387e6 0x2cda1f9c50107e6 0xeec541879715a2) (w 0x227428086c51146 0x226c030816f128a 0x45c5da83f31142 0x19c21f9c97b006a)))) (q (q (q (w 0x1cb221bc0350d8e 0x207c1fb841d00de 0x1d4c3e444519146 0x3b246c48c5288ff) (w 0x1ed43d9899512d6 0x6c42d684190b2a 0x229c43c889d1146 0x7e410f8577113e)) (q (w 0x52c2f585e510e6 0x1acc09c853d07ce 0x25ec01a85010d8a 0x45c5da83f3086e) (w 0x52c0e743e783a6 0x45c5da83e71356 0x45e4bd83f3086e 0x10fc52a84a716b5))) (q (q (w 0x52e0e988a10ff2 0x52c1d081f1109d 0x2074718414b9136 0xba450980eb01de) (w 0x73e0e985831142 0x2fac35983cf1359 0x330a0f8c34f0a72 0x2b9454185ad0aee)) (q (w 0x6c436286b31146 0x227c0e781f110e6 0x14dc29c85010296 0x229c44d897b069e) (w 0x2cac29a889d10f2 0xa320a5c035022e 0x2ddc45041cf83a6 0x21cc0068c8f039e))))))) (q (q (q (q (q (q (w 0x134c077881d01ca 0x52c0b78c351d8a 0x140444d889d1656 0x45c29a897b069e) (w 0x3ec40e414b806a 0xd3c0a589ab128a 0x45e4bd8035022e 0x45a0a5c1d314ad)) (q (w 0xcd208bc0350d86 0xd44bd82ad0d6e 0x4e46854035822e 0x1f3208bc035153e) (w 0x2e020e7cd630e92 0x58a0f8cc050d7e 0x74c0b3416383a6 0xa360e9849682cf))) (q (q (w 0x159a174c1d30ad5 0x74c0b243e783a6 0x5860e9816082cb 0x13ba0b4c1d302d1) (w 0x74c27543f383a6 0x125e0e98568886f 0x126a250c1d30ac9 0x74c24e449b83a6)) (q (w 0x12660e98498893b 0x101226dc1d309e1 0x74c203440583a6 0x100e0e98402880f) (w 0x276a204c1d30811 0x74c52a44e183a6 0x13be0e9854089d7 0x29c2278c1d314a5)))) (q (q (q (w 0x74c484453783a6 0x14ee0e98aa08a73 0x245a29ec1d31549 0x74c360454183a6) (w 0x15960e9880c8a87 0x24e22b3c1d31525 0x74c3cf456983a6 0x15b60e98b508ad7)) (q (w 0x2a721c1c1d30705 0x74c38045a583a6 0x181e0e98b108c0b 0x1d8a338c1d31691) (w 0x74c70c469383a6 0x1ace0e9891c8d4b 0x2482360c1d315e1 0x74c5ca46d383a6))) (q (q (w 0x1ca60e989228e03 0x2a5a395c1d30e55 0x74c405474983a6 0x1d2e0e9874a8ea7) (w 0x36323b1c1d31b59 0x74c6f6479983a6 0x1e7e0e98df28f37 0x27123d6c1d31415)) (q (w 0x74c58047b383a6 0x201e0e98df88f93 0x3852405c1d312dd 0x74c62d480d83a6) (w 0x20be0e98992904b 0x1ffa421c1d316f1 0x74c71c47ff83a6 0x21460e98d50909f))))) (q (q (q (q (w 0x3a3a42ac1d31ccd 0x74c749485983a6 0x225e0e98ea09117 0x24ea484c1d31255) (w 0x74c759491183a6 0x24760e98c88922f 0x25a2490c1d319c9 0x74c54a492383a6)) (q (w 0x24ae0e98b0e9253 0x5fa161c1d30585 0x74c4b1417f83a6 0x5d60e981749273) (w 0x37aa14dc1d30535 0x74c69a493b83a6 0x74e0e9842a92c7 0xbbc006801b04d5))) (q (q (w 0x6c65e442b8556 0x25be514811692d3 0x21224b9c7810935 0x1dbc204497b831a) (w 0x155e0bb85569307 0x212444383411c11 0x12724c9c8a91142 0xdec24e49c5930e)) (q (w 0x276e00e81d093b3 0x5424f5c06d02cd 0x14a40f84a0b80a6 0x12e425f875e83e3) (w 0x12fe1b984068973 0x284e1dd82030e55 0x125a50bc07d080d 0x10d250cc40d0a0a)))) (q (q (q (w 0x4840b24a4987ca 0x29560f58e1a94a7 0x40a52bce0302cd 0xba2530c0070016) (w 0x1e5c1744a6d8832 0x3144c74a6f8dee 0x3044c74a7188e2 0xc2c5b1447b88f6)) (q (w 0x125a546c1c10b86 0x3040b14a93936a 0x25ac25040c1821a 0x5a254ac4af0ad2) (w 0x23c408f4a9780fa 0x1b942b44a9d82a2 0x126a552c1691543 0x53405e4aab86e6))) (q (q (w 0x2b60568158959f 0x17aa568c0891831 0x267c2b34ad587de 0x91c122815895af) (w 0x47405e41598c32 0x281a123c05d02a2 0x80c2d24adb8436 0x2b8e2798b1495bf)) (q (w 0x56c6cf827311e5 0x2bc63648d6491e7 0x86c0dc842b05e1 0x2124284889c8857) (w 0x10240af817e95eb 0x1dfc3bd876f136e 0x62c57a415f893a 0x57c42f816d0326)))))) (q (q (q (q (q (w 0x1dbc20480671372 0xdec24e83bb0efe 0x143257ac5d309c6 0x22746108849024e) (w 0x207c20d841700d2 0x5fc033803d15ea 0x26dc62e84090ce2 0x26e43bf877b0ede)) (q (w 0xeec0af885f093a 0x14361bd84e30ba6 0x153a4dcc6c3114d 0x2a245f788a50522) (w 0x12c46a488a68a9f 0x15dc2a78af5896a 0x226c07488371132 0x3cc0068a89150a))) (q (q (w 0x20da2a7c0fd01f2 0x226457ec0e915ea 0x1b1c6314b0181fa 0x3e4006821f0d9a) (w 0x10da586c54f01e6 0x1ad41d988a90a0e 0x2c3444e8d030bda 0x2c045eb877b136e)) (q (w 0x2a1444d84490a9e 0x2a2410f88a5066e 0x3cc07c8899001a 0x106c24b454f81fa) (w 0x331a586c89d1603 0x19444389cf13de 0x2c465eb889a961f 0x32d2518c0651461)))) (q (q (q (w 0x228a59ac373138e 0x26a441a827f1ab6 0x101c1dd88a10436 0x273c03288870812) (w 0x261424e4b37928a 0x22942248b370eda 0x25144e781b9170a 0x383259bc065110e)) (q (w 0x2d2665a8b3503de 0x24c445083bb02bd 0x217c5a48b3700ce 0x229444c844909c6) (w 0x25144e781b9170a 0x2c220afc065110e 0x8641788b378556 0x25144e781b9170a))) (q (q (w 0x57c44d8065110e 0x273c4b489449693 0x34557826a96a3 0x6e45c28e7116a2) (w 0x194443815f1136 0x2d264e789451692 0x17bc4d683cb0855 0x101c4d987cf0c4a)) (q (w 0x228c59a881f083a 0x19c13681ef04fe 0x86c49889a9106a 0x221c0af889b1692) (w 0x25144e781b900ca 0x18943b4840682bf 0x271c2f7841d06e6 0x7bc2c289ad103e))))) (q (q (q (q (w 0x19c026808104da 0x6e449889a90e7e 0x221c10c88351146 0x10ae4a289cf00ca) (w 0x9c0628473131d 0x190c31f862507c6 0x1f3c0b0809f0142 0x26cc49786ef0fbe)) (q (w 0x9e0bb87730ed6 0xcec04fc7bd1151 0x13ec77085010d6e 0x9c20283bb1136) (w 0x10740bb85790052 0x19c026881f113e 0x9ac136827f1d4a 0xec0dc885f04ca))) (q (q (w 0x221c10c88351146 0x161c4a289cf00ca 0x3441b842b1142 0xbc414880ff01e2) (w 0x2e14452815f01ee 0x273c03288870372 0x30f41324027928a 0x241c4a08ee105de)) (q (w 0x1c01389450672 0x273c03288870432 0x994710826a804f 0xa610c82ef0f82) (w 0x160a050c6c9114d 0x71c5f38a4f1cfa 0x57e5118b85001a 0x22841f1c4490a19)))) (q (q (q (w 0x161407b8add1132 0x7140e3800d113e 0x25144e78065110e 0x10ae45284e3004e) (w 0x161c1f185a9113d 0x8c49888a10ddf 0x273c03288870036 0x293444c8d5f114a)) (q (w 0x194443815f0856 0x10ae0138945139e 0x2cda376ce7d0dd9 0x71400d87bd9262) (w 0x273c4a286ed001a 0x7141788065110e 0x57c52686ed001a 0x221c013842b1136))) (q (q (w 0x9e4a289cf00ca 0x1944438c951462 0x10ae4c68a3282bf 0x11242868add1141) (w 0x1bb6032888709c6 0x69a4c6c6571151 0x8f40d349a9995a 0xccc5cd82651463)) (q (w 0x194443821b195a 0x251417582ed139e 0xce44434b35804e 0x9c4a282eb00ca) (w 0x57e0af89ce966f 0x10ae5d386570855 0x2d263f7898b0935 0x19544a48a3306e6)))))))) (q (q (q (q (q (q (q (w 0x22943998c730b06 0x2cd4179869b0856 0x229c08a8837096a 0x293444c815f061a) (w 0x221c59b821905d6 0x9c4a289cf00ca 0x5c414d88a48e67 0x22a44b08ee71092)) (q (w 0x19c41b885f0e66 0x57c18688a71a5a 0x293408a8899001a 0x2cdc10c8945004e) (w 0x6c4e78065110e 0x22a437088a48537 0x140450a86b718e6 0xcec14d889b09f2))) (q (q (w 0xc3445384b51a5a 0x6c00680d102be 0x226408a883705e6 0x8644a28027149a) (w 0x273c0328887166e 0x9c4a282ed161e 0x26ac376889e804f 0x37dc45141159136)) (q (w 0x168c13685ab0b7e 0x14444bd415f84d2 0x2c611429b913a 0x221c07989ab019e) (w 0x10da176c02700ca 0x11243bd89b70776 0x22742588bd28b7f 0x69c6d086cb1092)))) (q (q (q (w 0x22942c381151a22 0x1840b789ab0016 0x1ade44d8065110e 0x1b2c44e84b11271) (w 0x193c32a866b1152 0x226c030816f0d6e 0x26ac19c820f17e6 0x2bda35bc065110e)) (q (w 0x1a3c3f789e115f2 0x228444d864f0caa 0x34a460f46e1914e 0x10ac08a88a91c2e) (w 0x12d437088a50b0e 0x7e435b88a71c7a 0x226c41b800b0672 0x19444389ab17e6))) (q (q (w 0x141c14d41158676 0xbb408a83348537 0x344070806102d6 0x19444380f3019e) (w 0x1f540af4115804e 0x10dc44f88a70f16 0x11241f18a650b0e 0x57e45083bb0c6a)) (q (w 0x16a40fc85770f85 0xbb6286889f04d6 0x27842438e7f1145 0x169c57b8d290c62) (w 0x160c67d826b03f2 0x8c01088a10aee 0x228a215c065110e 0x69c1978281091a))))) (q (q (q (q (w 0x26ac5028cfb04d6 0x221c030829b0042 0xa9c32a802700ca 0xbb421f86530c96) (w 0x19444380610536 0x8c08a8093004e 0x229421589ab0042 0x24c43c829b02be)) (q (w 0x2284032888700c2 0x39c41b80211136 0x26ac0138115001a 0x12d45a4868e82bf) (w 0x195433588a71c7a 0x124c2d48cb50c96 0x8c07388370042 0x22a40138115001a))) (q (q (w 0x1bbc45242ed82be 0x10fc286442b9142 0x22842d482ed113e 0x3401080230856) (w 0x2602176c1151136 0x16ac4538e3d108a 0x169c36186c70bbe 0x15dc2c1826b03f2)) (q (w 0xeec0af88a905da 0x34010802301ce 0x9c08a80931356 0x8220afc89b1142) (w 0x294457b85d90bf6 0x27843d384370afa 0x1c6c3d489b312e2 0x26c400286db0f2e)))) (q (q (q (w 0x106c7178069024e 0x1941dd835b1562 0x312c01d86350a12 0x64440f8849113a) (w 0x57c636818f0312 0xd7c4d584931136 0x221c030816f10f2 0x16450802700ca)) (q (w 0x4542498c4b1611 0x19444380051356 0x207c14188a280d3 0x1e5c174841b0832) (w 0x12c45c5898b19f6 0x221c030816f1356 0x9c073883700ca 0x227450e88f4824f))) (q (q (w 0x12744a68cb482bf 0x34a40af87cf1316 0x1b34451828f083a 0x124c5028cfb04da) (w 0x8c45080931356 0x49c44e8193103e 0x340028c99087e 0x1944438061022a)) (q (w 0x281c0d34005804e 0xa9c093c219140a 0x1a400282190672 0x221c08a80931356) (w 0xa9c0d3400580ca 0x2fcc5028a0716d6 0x24c002821b182e 0x45403288871356)))))) (q (q (q (q (q (w 0xd5c0a484fa800b 0xab42c186b91bde 0x17fc2dd40699742 0x1f9c3db819f0cce) (w 0x11f41b4870f0eb6 0x1a3c163839d07b6 0x43c2ef85db0d22 0x1bc450187ef021a)) (q (w 0x126c3c1877f1316 0x2ae44538577096a 0xdcc5c282f3061a 0x1a42c489490382) (w 0x20dc24981a703aa 0x5bc2a788a101d2 0x13c0fc82ad0c6a 0x28b411b8115001a))) (q (q (w 0x221c01380f91742 0x13ea034c00500ca 0x247444d889d1472 0x262c501879715ee) (w 0x153c45084990efe 0x5bc0328887000a 0x229a049c02702d6 0x24c25384b50d32)) (q (w 0x21246d588a9087e 0xd2455685770b3a 0x27bc562834705b2 0x13c03481a305a2) (w 0x28b45d081f90432 0x340328887055a 0x3a441b811501f2 0x12034c027000a)))) (q (q (q (w 0x226a049c02715fa 0x3424983e3139a 0x153c450811501f2 0x9c0328887000a) (w 0xa6c2df415f914a 0x142a788a117ae 0x7560138065110e 0x227c4548d6b120d)) (q (w 0x161c452815f03aa 0x273444d80930a9e 0x1407c800d00d2 0x221c2498115004e) (w 0x30fc4f4409380ca 0x228424983e3113e 0x153c0348587114a 0x24c0278065110e))) (q (q (w 0x9c00280f9001a 0x9442cc41d5822a 0x1dfc3b7891f0812 0x32d42bc8af50936) (w 0x21cc17789e9113e 0x75444d8a7b0672 0x161c04983b3009e 0x342498069114a)) (q (w 0x3a441b811501f2 0x221c002854f1142 0x227a034c02700ca 0x161c0af82ef13d2) (w 0x1340258a2d0672 0x221c2a7849302da 0x1407c800d00ca 0x160348115004e))))) (q (q (q (q (w 0x182034c1c70b51 0x14691406181fa 0x2240934093804e 0x179c3068c62822b) (w 0x2264400802682bf 0x24c4d58dcb000a 0x99a0eac065110e 0xb2c0934251987a)) (q (w 0x3ec0b58ecb1a5a 0x221c002889900c2 0x24c4d5802700ca 0x11240a5400583aa) (w 0x1864e28168804f 0x24e09981231cdd 0x1012093c40b0805 0x15e446f416b80da))) (q (q (w 0xb1e12b887283ab 0xbb61898311034d 0xcaa1a4c9870931 0xf3a1adc2310456) (w 0x20bc43b439d8016 0xcaa1edcda3111e 0x112424e43e392f2 0x17941f28ae48857)) (q (w 0x18fc3f0856488fb 0x14263ea856a891b 0x3b8a286c4b50931 0x31642b3454f8a22) (w 0x136c1e08e528b3b 0xdd44db850f0a16 0x1e942b387f906fa 0x12721e0c4490776)))) (q (q (q (w 0x142e26d81690802 0x2ea2dfcad7141d 0x15aa2fdc0850056 0x14cc72e460d93c6) (w 0x1ade68e8afa8cd7 0x51a35cc50707cd 0xa220a3c5070776 0x15aa144c1a3034a)) (q (w 0x387c54c46e19406 0x10643d946ed8be2 0x12fe25f85a68ddf 0x30b413581ef00ce) (w 0x276c1324733837a 0x34c15a477b84ce 0x182610d86088f17 0x18323e1c7710ad1))) (q (q (w 0xecc202460d8776 0x223e55a889e90ef 0x23d625484ad0ebd 0x1d7a3d3c7c30f4d) (w 0x246a20ac415081e 0x259c13549078a36 0x25164b985689273 0x194359496786f6)) (q (w 0x25ee32b874892e3 0x26061a183450dad 0xa3a4c3cc651391 0x262e68f826b0102) (w 0x177a4d5c0050acd 0x135c2ba46e18dc2 0x26ce740889c9363 0x27365f7821f16d9))))))) (q (q (q (q (q (q (w 0x18fa4e7caa90a85 0xa642d249db8cae 0x9540b38cf293c3 0x30b24f1c995125e) (w 0x25e40b44a078502 0x114a4bccec10242 0x28ce24d849d08de 0x255e00589571931)) (q (w 0x38424dac9b505d1 0x13453a4a6581da 0x29ee3f185e494eb 0x2b229cc4190a71) (w 0x1f420440ad8162 0x27164e28bae8163 0x217a54ccc310ac9 0x2aa6002806709c2))) (q (q (w 0x2ab60448081190e 0xa7c41a8cfd04c9 0x2ab63658aac906b 0x1262246c5790919) (w 0xfdc74e46418c82 0x324c4354ab1800a 0x3b144d9886495af 0x274e4e988c695f3)) (q (w 0x26140388ea30931 0x24a42b284e10c0a 0x218c45588b90962 0x219257ecd9f1076) (w 0x2c8c4374b0f8ab2 0x205259ac86910d6 0x12c449d48158962 0x367c418886b166f)))) (q (q (q (w 0x13ac6b384989063 0x20c2435c565130a 0x1b2444c8ec50ab2 0x3adc07c80ff01da) (w 0x21944d98b0e9693 0x2d2475b80ed01f2 0x2d243de88729693 0x3fc00d82ef055a)) (q (w 0x17c474347bd9d6e 0x2a0c35986251cd6 0x15ac3ea8ec50832 0x2d26002856912d6) (w 0x22e446483c114e5 0x9b45a48865119a 0x144988de31146 0x1b7447a48cd9132))) (q (q (w 0x2302539c12d0d72 0x107c53948c195fa 0x230448c86b91166 0x1c42b4896b0c0a) (w 0x23060028ec509c2 0x239c4628e8717ad 0x142b289851182 0x21cc44e8ec51062)) (q (w 0x1b243618899119a 0x3c177831d0d02 0x1ef407f80ed0036 0x1b2c75b80f9055a) (w 0x10ae1bd842a8f7b 0x2262031c3eb00c5 0x20c645283eb9622 0x1262460c3e515a9))))) (q (q (q (q (w 0x15a2466c96711ae 0x22cc46548d7800a 0x24664b988d691cf 0x235c3c088cd1131) (w 0x2bd441848cd800a 0x20dc44c88d70f02 0x25ce07480fd055a 0x1441b8b371139)) (q (w 0x2354473896694e7 0x1b2c44c89e914e6 0x161c07482ef000a 0x2abc0b6816f000e) (w 0x25cc54286c90556 0x25ce3de80fd055a 0x1c4f3849f09fd 0x279e2ac885e893f))) (q (q (w 0x279a542cd0f10c9 0x282c6434ad592e6 0x9aa57ec16f1db2 0x1ef41778219155a) (w 0x2c460fb81a6955b 0x2ab459bc9e710e5 0x19f434c4b4992e6 0x2d4617580db0226)) (q (w 0x37424784c90d31 0xa7c1558b510206 0x25cc3de800705d6 0x1dc463e889e96a3) (w 0xdbc59c889911ae 0xe3405e840b086a 0x17342e381f503de 0x2bf45a886971282)))) (q (q (q (w 0x1b0c00382ad09f6 0x11402680670d92 0x5bc55680910f7a 0x25cc3658b491db2) (w 0x47c08b81028123 0x17342e381f51762 0xcdc06f86971282 0x2abe55788cc96a3)) (q (w 0x169c55780f115f1 0x2d4434c84a71d2e 0x5bc76c80911732 0xab402683371692) (w 0x1c17782eb0556 0x24636589730f7a 0x2bf40a68a2100a1 0x37419b89e71db2))) (q (q (w 0x1b2c07884d10992 0x11a461b88cc955f 0x2abc08184d909ba 0x1c2538e970b4e) (w 0x123c57e44d990e6 0x1ef471b867d15aa 0x2ab443986c30d96 0x7bc059448f92e6)) (q (w 0x321c4a0805303ea 0x1b2c59b816f1db2 0x2fb464288ca8cfb 0x29261d48a48955f) (w 0x25cc0488aad0cf9 0x136434c467d8f7a 0xaac15680910cfa 0x1ef417782eb053e)))))) (q (q (q (q (q (w 0x2462478aad12e6 0xde14580371621 0x279c0b78d9d1db1 0x134426480dd006e) (w 0x129c24f88cd01e2 0x21cc00386990b46 0x2cc64340378b0e 0x213448d428b82de)) (q (w 0x2ce40818b0f032a 0x102c5cf843506de 0x11c02589e5016e 0x2de003838d009e) (w 0x278c52b87db15ad 0xa2c05b83f718f6 0x17342e381f503de 0xdc2d58697034e))) (q (q (w 0x85410f8047009e 0x2440fc804b065e 0x145568873091e 0xaac15686cb0d86) (w 0x1ef417782eb053e 0xeaa01bc9730d92 0x179a023c00700aa 0x1df445f40558436)) (q (w 0x2de20c88e68123 0x3952081caa106b9 0x1074203429f861a 0xd76036881a85d7) (w 0x1882247c3b314cd 0x2a9224fc391072a 0x126a264c15b1286 0x6e411644d18962)))) (q (q (q (w 0x26142b2422d834e 0x229445b889a89b3 0x19f6450889f1132 0x228444f848d1149) (w 0x1df6257890a891b 0x255a3dec1c916cd 0x12bc1f347db8492 0x22de01b82f09037)) (q (w 0x20aa0dfc1bf061a 0x3b3c76c482b80da 0x1e0c4978168919b 0x17402983d091cf) (w 0x217c0b9881e9217 0x2c63941739092 0x255e08489b29287 0x258a4b9c2171915))) (q (q (w 0xa1c546496386c6 0x8461088ad09367 0x19aa499c35f1265 0x19452941998332) (w 0x25d628889748cd7 0x2442023c1a1008d 0x29f468c436386c6 0x4e61b681389223)) (q (w 0x25e24f1c0651425 0x14764497980ca 0xa761b0829c9427 0x59a123c195048d) (w 0x2c4e6436186c2 0x1236002848c939b 0x2529c19517bd 0x14228400180ca))))) (q (q (q (q (w 0xabe00282ae80cb 0xb0a228c0050aa5 0xd7c73042c38d02 0x295e0028e788aa7) (w 0x185a0afc21b02bd 0x1b44e24617848a 0x24bc4b149c586f6 0x2a865928404951b)) (q (w 0x49a552c33f1885 0x4841f141278766 0x19542a043e38cd6 0x3a1c483884a955b) (w 0x1f0c66c484b8d66 0x2b563b8840495a3 0x1e5a1e6c3e50799 0x1f5c3274ad79c3e))) (q (q (w 0x3a1c283883a961f 0x124c17484970962 0x227476382ae9623 0x186457242af9136) (w 0x5bc0a981709693 0x21bc7448e4296a3 0x90e121815296b7 0x20725aec2fd0a81)) (q (w 0x7bc6164b5f869e 0x4cc66d4b63983e 0x118c158865296d3 0x2db61d8892c96d7) (w 0x2dc6004800b0119 0x22e446488290c19 0x2de620d891a96e7 0x3b62061c2bb0185)))) (q (q (q (w 0x228a15dc16f02aa 0x227c45388370a72 0x24ec4714539913a 0x1226244867e972b) (w 0x55a5cccbbd0f8d 0xdec1464157808a 0x179411d85ec9737 0x130c17f85ce8477)) (q (w 0x340c53d42ff8976 0x74c44e44bb8aea 0x173e36486cd0987 0x7da53dc4af0141) (w 0x22725cfc1bd0502 0x2b8c32541818302 0x100c1ec869295c7 0x262e10e898a9747))) (q (q (w 0x36ea5d3c18902d9 0x2ea61f382e90826 0x9aa146c3730519 0x3540a74bb58392) (w 0x73e14c81ce977b 0x2f1e03782731085 0x228c44f8bdb114d 0x260e4c1856a97a7)) (q (w 0x1f8a5edc3bb0809 0x1b940b447e3809a 0x2f7e10187fe97bb 0x2f861b989271969) (w 0xdcc65a85c91201 0x22ac0db88ba8b93 0x2e025f1c8c3117a 0xfdc3894be5885a))))))))) (q (q (q (q (q (q (q (q (w 0x233a389c8a3103e 0x286c01a4b95972a 0x13ac40b86b297d7 0x80403a8552902f) (w 0xf5c1ef85d880eb 0x2fb657484828403 0x24ca609c4af0d65 0x38b44434c198406)) (q (w 0x29a41728c1f80ce 0x14497874312aa 0x255c71e80050a86 0x308e41b88790ab6) (w 0x35d4008803d1c4d 0x25540b180c105ca 0x1fd449786f10e86 0x22a432b891d0d1e))) (q (q (w 0x255c26080050d8a 0x35d460f40c18ab6 0x24bc3a1895505ca 0x304722468f800a) (w 0x308c34787a105d2 0x38f443c88a70982 0x30641b855b12ae 0x1d3c32b8cbb1151)) (q (w 0xe6423d468f8fea 0x434172801100e2 0x1d0c4aa8163021e 0xf74347892f0de2) (w 0x130400282e907ce 0x21cc56b855b12ae 0x229c41b80050182 0x2692060ce3d10f2)))) (q (q (q (w 0x1dc4204410d944e 0x1465a8982821f 0xdc42e4898282c7 0x27a45228ab3176e) (w 0xecc40081630b02 0x342328a2b09fe 0x14041807f010e 0x2ba4329439980ce)) (q (w 0xecc033816318ca 0x11945b2447b89e6 0x2b4445145c989fe 0x1722347c81f000a) (w 0x29ec44e447b88f6 0x1db44c28b9b0d9a 0x227c65a868f0812 0x7400f80830b52))) (q (q (w 0xecc21f8465001a 0x19c23d84fb09f2 0x272c44e447b9132 0x1dc43d78c8d0b26) (w 0x227c65a85690aca 0x1c23d85770b02 0x207c045800510e6 0x11ea2e4c8990106)) (q (w 0xb1223dc5810e7e 0x17bc42487571d7e 0xf0c2f585290eca 0xec025889d12b6) (w 0x3420d8411082e 0x119428084071736 0x1fec3b88781087e 0x387c2b484ff09f6))))) (q (q (q (q (w 0x227c65a81630766 0x19c44c85c908f6 0x138c00285d30c6a 0x20021ccc399103e) (w 0x12bc4da43c399d6 0xe661e183988823 0x14e21e1c4d90939 0xecc0b144179c7a)) (q (w 0x19aa23dc06709fe 0x13622e4c543125e 0xc1c0d3466b800a 0x1bc64a78bf28d1f) (w 0x31f45cd85631a71 0x15a449787710f02 0x217c00280670a86 0x345a68529113a))) (q (q (w 0x6c23d843f08ca 0x1d5e2c484930732 0x217c002812100c1 0x354c44340619092) (w 0x13fc21f8cb500c2 0x124c1cc8067009a 0x11ea030c7570b12 0x6c030800d08ca)) (q (w 0x1722030c5890926 0x6a44e7447b800a 0x194c43c89e90522 0x1cfc00684651566) (w 0x124c030889f0b02 0x5c2030c01b000a 0x36642708af90a52 0x19c50d84f9009a)))) (q (q (q (w 0x117c1cc885f000a 0x58a030c0611132 0xe6644d88a10776 0x2bdc020837f131d) (w 0x8041c8844f088a 0x1fe42bc8bf90812 0x280c3b783bb17b6 0x17262b4878d0ad6)) (q (w 0x15fc3d58dc905c9 0x1d0c2b5891f0b2a 0x27b42f646538a86 0xecc58b47578bca) (w 0x1dbc5ed84051142 0x14036841d0ad6 0x32d41754765903e 0x15ac3b7806d006a))) (q (q (w 0x228c002881f0eca 0x226c29a85330d9a 0x14d60b98c870a52 0x16862d0869717a1) (w 0xe8660783a106e1 0x387a34bc5071529 0x1fd63cb8765800a 0x39c006495785d2)) (q (w 0x263e25789569307 0x26d622d8b8909f1 0x27b600285071235 0x37453dc2d702a9) (w 0x1aca56bc00b00a6 0x28725b2c41b0306 0x189a5dbc8a307ee 0x17c446d4c0f8a12)))))) (q (q (q (q (q (w 0x308e3c08498983f 0x227440f84ef1145 0x293c0688dee89df 0x3c40b84c2f855a) (w 0x2fcc61d8c169863 0x140427d884c986f 0x26bc35a8336909b 0x30fe3248b6e9877)) (q (w 0x319413486310b45 0x1abc56c4c438392 0x1194522864b09f2 0x314e0108c688d5f) (w 0x316663281c91b8d 0x316e2d181f30cdd 0x7d61d781f50ba1 0x37021d7ceb50bcd))) (q (q (w 0x80c4a589331c02 0x38042a9857c8bcf 0x9c436b819f0e22 0x80c6d385e704de) (w 0x31342518c408bcf 0x45410c8c0698e7 0x332454f4c079a5a 0x32166e287f098fb)) (q (w 0x1c02587cb0f0d31 0x29743d4865d0af6 0x32261de83bb0db6 0x27a2649ce8d118d) (w 0x32b60e380690046 0x39f43ee8c9f1261 0x32ee0c98dd4993f 0x12fa65ec2a31bdd)))) (q (q (q (w 0x31fa12fc06704be 0xebc60b44bf8ed2 0x12bc48e47698436 0xa760d8829c923b) (w 0x1812555caab0b4d 0x12bc24d4cc3825a 0x2a4c2024cc786f6 0x13fc27c83b30a02)) (q (w 0x332617e82e49527 0x126a66ac419120d 0xc4416d4cdb896a 0x142e225850a85b7) (w 0x337e0e281c70585 0x33960f781e30b4d 0x28ca675c23d1981 0x26a46ae47778eee))) (q (q (w 0x99441a8a0704fa 0x33ac19949a9838e 0x28ce0e382651aba 0x22dc660823d182d) (w 0x1f7c31f8657114e 0x15dc51982910ace 0x994002869b0ed2 0x330610d89a9038e)) (q (w 0x10744f589bd0e65 0x22a41a7881f02e6 0x330460b80810052 0x229442f801b001a) (w 0x1415582ad194e 0x26a445181c71262 0xa610d8a330436 0x17ac3c2862d051d))))) (q (q (q (q (w 0x357465f81c704ca 0x18b64e4804d0102 0x3212fc5ab04bd 0x9ec046462d8c5a) (w 0x4cc47347338016 0x1e16002889b1062 0x2a40a7817109c1 0x69c168808d0146)) (q (w 0x38c064885f0e66 0x19c316800b01e6 0x144e48265197e 0x27a2051cd5d038e) (w 0x3440e38a4d1bce 0x2a6051821d001a 0x1e12316caf51131 0x221c054862d1376))) (q (q (w 0x217c0688a4d0052 0x34071883715de 0x18b603380a3043a 0x24bc2808b5114d1) (w 0x20c409987831616 0x20dc25a885f1136 0x2f2c05488a51132 0xc2416a82d1114e)) (q (w 0x18b413481eb034e 0x2bbc06880e30192 0x84c10e8a4d001a 0xa444381c70146) (w 0x12d449140a39aba 0x22642d58ce7114e 0x3fc18a85a7106e 0x1c011801b01da)))) (q (q (q (w 0x146ae82f30146 0x248a051c029038e 0x8c436b40a9800a 0x1b9c6f48623064e) (w 0x1a942a185a50f9e 0x2a418086311146 0x9b42d381f90b56 0x3c67d802312d2)) (q (w 0x1415b800d0572 0x28c1488887038e 0x33c05142318052 0xb54530823085ab) (w 0xbaa118c10902b6 0x1f7457442d58f86 0x71c118885f01f2 0x97c31342318146))) (q (q (w 0x1a942b587cf0ede 0x97e40f826d083a 0x33fc180c27b1146 0x69c109831504ca) (w 0x2c1508d21061a 0x28c44381c7000a 0x84e11888a70052 0x188c193869f0c7d)) (q (w 0x1f3c37387df0cd2 0x1a942a185671802 0x7e42d585770b4a 0x25a442f85a70b52) (w 0x346ac800f0046 0x3834451898b04da 0x69415c83090d92 0x229c10982b70346))))))) (q (q (q (q (q (q (w 0x71c2c480050462 0x28c14888870ba6 0x226457a8029114a 0x272413d825e8427) (w 0x33fc73b81a71146 0x28c44380050542 0x8c6439802914aa 0x53c497816f13d5)) (q (w 0x25e431f88490fca 0x229c45485770cae 0x27a40338045103e 0x272414186c90d8a) (w 0x3a410e898b10be 0x340d282cb059a 0x1452a8231056e 0x28c1488887038e))) (q (q (w 0x84c41b80ed114a 0x353a118c8730052 0x383413282c90616 0x71c10988370462) (w 0x29aa109c8730146 0x383413289a303e6 0x9044d74231838e 0x8c40f78e77034e)) (q (w 0x71c65c85810546 0x18ac2f442318146 0xa84006898b009a 0x25744018cd1034e) (w 0x8c452a80a3038e 0x35fa120c9c90052 0x229c45481670cae 0x1b24362881f02ee)))) (q (q (q (w 0x3c44c58081106e 0x329c00d885f15d2 0x71c00281a70542 0x8c445280a30522) (w 0x9f4180425f80ce 0x2724120857704be 0x8c452a8887000a 0xa8452542418052)) (q (w 0x2954120821d1cee 0x90611880a30052 0x84c12087d71c19 0x21cc01480a30462) (w 0x71c07b89e88053 0x12c6328ae88147 0x226a109c0290b0e 0x2be427f84190a9a))) (q (q (w 0x217c36588a9113a 0x3f407884a30d86 0x257c03481c713d2 0x161c2c482dd0d02) (w 0x8c600388730052 0x20dc120c17713d5 0x3f4078892f10be 0xa0c40f89e90a86)) (q (w 0x1c02782310cde 0x302c10982691836 0x161c0e38005110e 0x33ea109c8730052) (w 0xcbc3e08d2d1d4a 0xa42c38213041e 0xb44696421390e6 0x38c39c4231992a))))) (q (q (q (q (w 0x217a112c225001a 0x150c07e892f0482 0xc1c40f883713d2 0x89468f8e770506) (w 0x2ae4118800518b6 0x1a41098d5d0046 0x21cc0e380290b0e 0x347c52689e88463)) (q (w 0x8c0e383091cee 0x84c6ae8ab900d2 0x8c443980290b0e 0x3c43668d868427) (w 0x2244f4885f109e 0x207c4c389c9000a 0x161c5b1866f0506 0x71c10982650052))) (q (q (w 0x12d42ab423190e6 0x3cc44c883710be 0x8c400680f701c6 0x229c3378283103e) (w 0x9940348373000a 0x161c4c38b63038e 0x84c4e480670052 0x12fc175423190e6)) (q (w 0x28c0068081103e 0xb74118868112be 0xdcc4ae85ab0b12 0xa42c3898700d2) (w 0x99413689c900ce 0x1a643981c70426 0x2122051c9c30935 0x22a444d81570a32)))) (q (q (q (w 0x5dc36288b517d6 0xb4c183883714c2 0x13413e81a705a2 0x1442f808d1a3e) (w 0x22840f9801b103e 0x71c0348d470052 0x1b34157421390e6 0x5dc5f58a1b02ae)) (q (w 0xb4c183883714c2 0x13413e81a705a2 0x7c04686f31a3e 0x217c0148213138e) (w 0x21cc0e380691a8e 0xa8c67f4157903e 0x55c109cd5d1c1a 0x320abc06910e6))) (q (q (w 0x21cc0e38d1f19f6 0x16ac2848c7e8463 0x90640f88a3000a 0x9044e3837305a9) (w 0x228c439800504da 0x2dc4118881f02ae 0xb520abc8731a8e 0x7bc4e38373000a)) (q (w 0x8d440f88a3051e 0x71c0ab82691392 0x59c42f423190e6 0x1e8444c892f01fa) (w 0x13040c182e91826 0x207c64b80050836 0xc1c41b86c9114e 0x8c414081a70426)))))) (q (q (q (q (q (w 0x55c13489c9046a 0x55e4398069038e 0x2bbc0c1c06d10bd 0x8c60f5868e8427) (w 0x9060ab8183103d 0x1e0437084010935 0x12d44f485690aee 0x1412080e9106e)) (q (w 0x84c00381f91142 0x19c4e481c7103e 0x2264014887302ae 0x192451e8b0e8483) (w 0x7ac34a8d5d0c8a 0x229c6678ea503de 0x84c00382190482 0x272411a881f00d2))) (q (q (w 0x71c0ab806704d2 0x3f40c1421390e6 0x55e40f81570426 0x226c5a88b9915ed) (w 0x7e40278d7b17d6 0x217c04088871392 0x228407e8a4d1742 0xb4c11882d10052)) (q (w 0xc240e38c5b0aee 0x69c03482a31aba 0x21cc141827b04fe 0x1e04051418382ae) (w 0x226425a85691246 0xc2441b88a70306 0xa8c6ae82f30462 0x1413d827f034e)))) (q (q (q (w 0x28e0ab806910e6 0x5c20c1c90f0449 0x24bc0b3816f029e 0x22a42f885db0f8e) (w 0x8e436486c31146 0x140c18ce7046e 0x19c0fc8e0d1142 0x38c0148d4710be)) (q (w 0x29344f485770192 0x9a41328d1f001a 0x55c0518819038e 0x12d4556418390e6) (w 0xc340f288a71b56 0x38c44c88370306 0xbcc0068a4d01a2 0x28c7068d1f1032))) (q (q (w 0x71c014806902ae 0x5a2051c00510e6 0x600081578266 0x60e56f813f0f59) (w 0x21220f2c4b51231 0xecc53142138252 0x50409f8bb2844b 0x8d600287288463)) (q (w 0x1d4a11bca3b1149 0x195c37642398682 0x97e3e18c5c8483 0x99601a852318a9) (w 0x3552150c46b0fb1 0x2d3c61442b78af2 0x139c2ce42b98b02 0x195c14c875310aa))))) (q (q (q (q (w 0xb3665988a48593 0x12b42b18ae10805 0x1dc41bd8967093a 0x1cd2168c5690f02) (w 0x1282169c5030a0a 0x201a16ac505081a 0xa5c2f343018406 0x265450182990526)) (q (w 0xa4e2a1856b0602 0x1672183cc451149 0x24218ac299160e 0x2d62048c8cb126e) (w 0x13e225fc727130a 0x172c31945058a4e 0x15dc31d8c268a13 0xe8c5144519887e))) (q (q (w 0x1f40ab43a3806a 0x155e0368cd882af 0x81e10383bf0bbd 0x1c021dfc41d178d) (w 0x280c2ec87f90d3a 0x16961dd80050ad6 0x302456d8a05034d 0x2f1445245cb8436)) (q (w 0x24f43588a0c8bbf 0x179e158864d0906 0x22a445082411145 0x19c3b082648483) (w 0x2ad40b484f9113e 0x117c2bb8d9906e6 0x7e444d8c4511d6 0x153c3d786e50522)))) (q (q (q (w 0x15942b4874b0ffe 0x1b2c36688a71146 0x217c0908005099e 0x5c436388a90682) (w 0x193a132c8491db2 0x195445085eb09e6 0x2fdc3548a0f0bde 0x33a22f4c3410a02)) (q (w 0x2282315ccf9085e 0x193c56486550dda 0x226425384d71c52 0x142b2898504ca) (w 0x217c090874b0522 0x5c436388a90682 0x99676c88a31092 0x99431585e90ae9))) (q (q (w 0x1470f87fb02de 0x1ffc0fc874b0522 0x5cc36388a90682 0x228c424885f0242) (w 0x153c44d42659db2 0x3b6436388a904ca 0x99676c86cd1092 0x2cc22a7c6cd1db1)) (q (w 0x35cc2f4c5750816 0x1a9c280851d09ae 0x90432b8bb30a4a 0x226c44c86cb114e) (w 0xa5443c86071862 0x1f3c3fd8977136e 0x159c3a5885511f6 0x153c45185651c3e)))))))) (q (q (q (q (q (q (w 0x4840b78005114a 0x1b1c454834110be 0x9944248ed902e2 0x14763658ed884cb) (w 0x7d42e881f3023d 0x4c01f8a5083e7 0x21e43ca84c9093e 0x10fc32a869f1b56)) (q (w 0x1d242dc868a83eb 0x159447d844103ea 0x26dc1f98e1f0f9e 0x374434541f58ace) (w 0x1b44223875f0b6e 0xbec008824d1302 0xa4417182e71b92 0x3664264803b066a))) (q (q (w 0x7d444c8c3110f2 0x23ec132888702e2 0x387c3e7856512da 0xd1409f83430676) (w 0x142b389b7164e 0x3b6436388a91092 0x272c5e5889e83eb 0x1d2431088a10caa)) (q (w 0x7d41eb85fd0772 0x22a459383f3087e 0x387c3e78ed90d8e 0x4fc0028567136e) (w 0x1a1475841f59092 0x21e41488b7f0773 0x195421f8dab0c9e 0x315422f8a24888f)))) (q (q (q (w 0x153c69b88988a9f 0x111c5bf89cb113e 0xf542fe84d70e92 0x1f3c2b2898512da) (w 0xff40b444479c3e 0x22841dc86c114ce 0x2f2c43c85770522 0x19546d5864b0c9e)) (q (w 0x2cfa1dcc43f027e 0x1a2c45085b908da 0x10fc1dc88970e92 0x25b447d88a70932) (w 0x15ac5018565130a 0x22a41a185690dca 0x1e5424f875a8773 0x34140ee8303033e))) (q (q (w 0x1ca444586610d3e 0x153c1dc889e8a9f 0x387c3e788a70212 0xd1645483450686) (w 0xee66cc8d7b066d 0x226c22383451132 0x229c0b8800503ea 0x3b6436388a90a3a)) (q (w 0x21244518265110e 0x3ac443c41f58676 0x15dc3268a7f0522 0x225c2ed86550d0e) (w 0x280c2b2896d0be2 0x323c0b443458ad6 0xd14450821b10e6 0x142b486e503f2))))) (q (q (q (q (w 0x201417d8b1e888f 0x21e475886890d0e 0x153e19989350522 0x226425984ab088e) (w 0x1b1c45481710772 0x25b413288871db2 0x387c3fd87cf0aca 0x12cc2a743b9800a)) (q (w 0x86c6478872888f 0x111c0fc83451142 0x1f3c2b2896d02d2 0x15a43728e1f0ff6) (w 0x189a1a2c46f000a 0xbec1268b1f072e 0xb9c3448687100a 0x5a419a829105c6))) (q (q (w 0xd1444c8c3110f2 0xee444d8b2708de 0xcec1a1813f03ea 0x1b1c454851d114e) (w 0x25b413288871db2 0x387c3fd87cf0aca 0x15a43728567136e 0x4fe00288491146)) (q (w 0x7d622f893f1b31 0xecc5538a910bd5 0x2c9c1f987c9087e 0x133c0fa889b0246) (w 0x26dc132888702e2 0x17bc50788a10ace 0x387c3fd813f0d56 0x22a400288491146)))) (q (q (q (w 0x21ca0faced90d8e 0x17ac4d681f90ffa 0x10fc1d982ad1796 0x48c59383f30f92) (w 0x32d45664343936e 0xd165e5864b113e 0xee644c8cb50939 0x2d0457183c51361)) (q (w 0x116467c83b90b02 0xd0c44d8345087e 0x22842f785b903ea 0x1aac32a86610cc6) (w 0x5bc09f86a9141e 0x1474453817102e6 0x221c76c86c71152 0x1ebc4c2856704ca))) (q (q (w 0x228c70f87fb0aca 0x126209fc0051092 0x33e444c8575094e 0x5bc21f845908be) (w 0x1404288889b09f2 0x142b28985027e 0x3b6436388a902e6 0x3b64366885f1092)) (q (w 0x7d61328886827f 0x1012132cae7110d 0x8f40aa434398f6 0x195c380423f847e) (w 0x17f43a443458892 0xef426d43b98a1e 0x4b428544478262 0x147644788a28a17)))))) (q (q (q (q (q (w 0x285c2a7cb1b0809 0x19d45e545b980fa 0x2045434607967e 0xa6412789ce8c57) (w 0x184a127c35f13c2 0x26bc452406f80de 0x117e22f88a486bf 0x2292151c2a31149)) (q (w 0xaa445242a7854e 0x184e33a88a48553 0x2292316c6731149 0x192c452463b8c9a) (w 0x16062c088a48c97 0x2292326c6350cf5 0x18d42c3464f929e 0x191632288a48b0f))) (q (q (w 0xad2324c6491149 0x18d423542b58c6a 0x115e22b88a488d7 0x229222cc4591149) (w 0x18d4234445d88ba 0x119623288a488d3 0x2292231c4631149 0x18d433c42ad855a)) (q (w 0x19a633688a48cc7 0x2292158c2b11149 0x286c452466d927a 0x161631a85848ce7) (w 0x229233aca4f1149 0x2b644524679948a 0x1a1654488a48cf7 0x2ce2343cb3f1149)))) (q (q (q (w 0x2cec45246898c6a 0x1a7648088a48d1f 0x229234fcb2f1149 0x120c45246f39486) (w 0x1ca65e088a48907 0x2e02399cb411149 0x23ac45247398c6a 0x1d865e188a48e93)) (q (w 0x22923c2c9271149 0x312445247a1979a 0x1f9662388a48faf 0x2292402cc791149) (w 0x30ac4524831962e 0x239e31a8c4a911f 0x2292475ccb11149 0x21ec45249019582))) (q (q (w 0x243e51188a490f7 0x2292491ca7f1149 0x2e144524927926a 0x18de31b88a4926b) (w 0x229249bcb471149 0x35ec452493d9882 0x257656288a4929f 0x229245ac8b51149)) (q (w 0x2dd445243ad875a 0x25a66c888a492bf 0x22924bccdb71149 0x2af445249439286) (w 0x261e70988a49303 0x22924d4cdef1149 0x2fd445247c98f92 0x114622888a4935b))))) (q (q (q (q (w 0x35c24d7cbcb1149 0x2acc45249b18c6a 0x17562ea88a4937b 0x22924e1cd4b1149) (w 0x18d460547098e12 0xd601a88a4938f 0x229240ec81d1149 0x32ac45249c99de2)) (q (w 0x286e5d088a4941f 0x2292243c4871149 0x21044524a2398aa 0x289651688a49083) (w 0x2292514c6351611 0x26ec4524a2d9b26 0x28ce65c88a49377 0x22924e6c6351399))) (q (q (w 0x18d433e429f853e 0x123631a848c8cfb 0x2f3a51dc63516dd 0x2efc4524a438c6a) (w 0x292e31a8c6a948b 0x2292527cb5f1149 0x18d45f24a5597d6 0x29a65b588a494c7)) (q (w 0x2292535cbe11149 0x32f44524a7f9876 0xe861d088a4950f 0x2292030c0611149) (w 0x2c3c4524a8998e6 0x1bc637888a49523 0xb3a559cbed1149 0x18d43c542cf8c6a)))) (q (q (q (w 0x14d629a88a48f17 0x229255ccc2f1149 0x18d40f846af8d5e 0x1a631a806883e3) (w 0xa8255ece051149 0xae445242a18c6a 0xe8e1d188a48573 0x22922f3c5e71149)) (q (w 0x181c452413f827e 0xb1e47682c68c0f 0x217c443832d1141 0x1b14468432d9136) (w 0x10f621e88ce8c6b 0x229644f8b531135 0x2b0600285111d35 0x1a62562c45f1931))) (q (q (w 0x3f443c4ac9894e 0x200407d8c06959b 0x387c3cb84ee95b3 0xa3c6428ae695c7) (w 0x68c0038ad9110e 0x1e7c1954b09834a 0xcae09485110682 0x1de40c6829b1619)) (q (w 0x1e344bb832b1092 0x15a42b387970ff6 0x2b644438cd31c3e 0x2c24141881f0acf) (w 0x1e7e45088a91136 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915281890429065996001294),(2,63),(10,515043509127709532471063355532),(11,126455515504777),(12,62871485144761566481203340),(18,8560329705972183711912),(19,4243165518152533000218),(20,129208119910446),(26,121510666362994),(27,136901748514995),(35,53199119357152700186869899),(42,1062978719843836079),(48,129207314276466),(49,111611974221965),(50,1080943082385825830),(52,127005874872366),(55,8486322008206566809615),(58,463903200903553035),(71,648596970684858415),(72,4868332967906213823234318222942240),(73,851248505401106459),(79,76166496081818039397875760),(80,1974392),(81,15503646766),(84,66527433523256),(85,103371422700298190545748056),(86,66498631664601462463430801),(88,1504242962169978911),(91,72543814282076662012780625),(96,74962071605560355104497695),(97,34456525938062699905761286),(111,121508719665298),(129,3357586677029776121870),(134,720663361822531718),(135,235850210787342),(138,842272098110136459),(139,8486497689285307326664),(147,183632469254214),(156,126458670014677),(157,282277532887434866873424109578),(159,86871888511009),(163,4612167956919937654801),(165,414381199000584218),(171,10551947471816774508575),(172,623994324093756131316914692244),(175,9298217483319410811053),(176,1288047087694594062),(177,126458199097358),(178,10551816850933027127310),(179,1288063580436160526),(180,1288063580369010702),(181,1504246260973166609),(184,86871888822305),(185,86871888756769),(186,9150666050926625734753),(191,1558374128561045530),(192,123155772473377),(193,3947868971642803986461),(204,1013422626637512849),(206,2482238),(207,222104838832168),(219,108203325485551235583762519),(223,1121499123834757255),(231,37783396492986988307603485),(233,1117019163707097185),(234,9150638968851158327395),(242,66526292525081),(248,8523409193480435769459),(249,614090803631881119930512515220),(250,102265185861665),(256,1630361895557537869),(259,1630361895557357579),(261,32038452888361113923944458),(264,1085463729074856075),(265,85768014356507),(274,7505387883296789250697935456788507),(278,70729023460508926341406892),(280,114852565094406978030247963),(281,128452353101016640017219596),(282,544999334170386520),(283,120960977657970),(284,37783396492987538264776733),(285,1058470170803470504),(287,990889236411711645),(288,76171182126785859567468604),(289,76170444040882567685316756),(291,544759209186050283942687482001),(294,3288653839),(295,4243016879570935824399),(296,76169300311222052193534094),(303,481935193276989502),(306,9298240005717674639516),(324,131953543487662),(325,67706339863979995392180257),(326,1540340479873966162),(329,309519165923631669388991914015),(333,725166959570427995),(334,3800281511003024523295),(335,9187518983037898793074),(336,4422100148680620480214831994126451),(337,100617462112370),(339,102816485367922),(340,99517816004722),(342,102816619585650),(343,70730425570671311420907534),(344,102816350888050),(346,819754100241612915),(347,109412398879118454434881627),(348,72846451641947976275509362),(349,8265132240304597991457),(350,9150593984536695742522),(353,1035928528602734689),(354,7707625170669437038695704552898632),(355,91280319496422626523660302),(356,309521584070549409865490980919),(358,1058472919313989746),(359,1103484175300837491),(360,31133418933302399909240838),(361,1747449987975569480),(362,1585320401255989325),(365,75264635128894884081246356),(372,1585320401054597152),(373,1504264402646474766),(374,136901614207129),(383,4464512927989814886425),(384,37782879731931553494065183),(385,2103172047373022330904),(387,1017933926738837618),(394,66499000275189672247255095),(395,136351858475160),(396,14698496083),(397,11677204511),(401,4612194984015327617083),(403,1414163272303001642),(404,1414163272303001626),(405,940939013525403961419945697309),(406,94909310897861870236352559),(417,12323136689149311533103),(418,37783396492990838746046526),(420,157785824878674),(428,1974396),(429,1414190210337841178),(430,819734300642762767),(431,1062978720179241074),(432,1288059732145463310),(433,1734183115005916078094),(436,220457719136328),(444,1135036313881665675),(449,100957333674372041076719688),(460,1053968771273375758),(462,119860459298963),(464,1058472920589369458),(465,1049462423068270706),(469,435805674616520401644369838214),(470,986406529921523826),(471,9298240006267967348906),(476,4612208498112677388350),(479,4169428079252425007121),(480,37783175096029308653125663),(481,47834259308606),(486,128657491894475),(493,747786514375157185341655736334),(497,18136064199188913963900942),(499,1585320401323098144),(500,129207784546474),(501,1540350933690376280),(504,1135030266030686301),(505,1558296054712582170),(506,968361339180032089),(507,131951059410991),(513,183623811153990),(514,183623811153934),(515,183623811121166),(516,183623408467982),(520,12359863518272464486432),(522,224307956056145),(523,74962256289213461229142048),(533,1540294301392265303),(534,123709622509772),(539,1558296054712647754),(541,131956429430928),(542,9150593986731289845789),(547,1558295504352436235),(552,55314960695216860261900319),(555,118211795902578),(556,120410819158130),(558,117112149532786),(559,120410953375858),(561,118211661160562),(562,120410684416114),(564,963886882650996851),(565,981901281160478835),(573,265729972281516046),(574,1062978719844090065),(575,2990435),(577,124259109585010),(579,846779546028277874),(580,1135043461982658740),(582,1053968764427460658),(583,13356357008817132494946),(587,1585320401323032608),(588,188022394642514),(589,188022394642502),(590,188022327492678),(591,1657386792527667271),(592,1585320401323098192),(604,1837521980254421017),(605,584378731273543600310540959904),(607,750222797004499309306321125382),(609,1117019166458962054),(610,36271058496239748084465688),(612,30238650351630),(616,1540284404713701401),(619,123709622419609),(620,2809918),(621,1558295504352788506),(623,1135028616763613340),(624,34087008198670),(629,436899747295903776),(630,12765561280206010277919),(631,12987588814957059964960),(632,4612231017210124419128),(638,120410617757789),(642,139103322202322),(644,8892393607402762928297),(645,856757880895007686585502392339),(646,1540297598853333017),(650,1837521980522823709),(652,97863179329587),(654,13208949747138566045766),(656,37480131907821365445066780),(658,129207717552333),(666,8154172528493234233375),(667,1288061931168718877),(668,74962256289213459215089696),(669,34088619008050),(670,544969643463688217),(671,100954161428872561898864654),(672,544999332492329016),(673,3539006),(675,4612208489316584243260),(676,871585959133831136440144814112),(677,8276050094276458852959615952977930),(678,37782510941179011878092831),(679,826971452515142071625730637838),(680,104576326562183575138156550),(681,463901001343385614),(682,188023401283671),(683,12322934004626560901137),(684,3154378783),(690,3440702),(691,35726694218594552368277612143812280337),(692,3506238),(693,3473470),(694,100957481266341228285886534),(704,129208120270962),(706,15436898419),(707,15705333875),(709,138548934877277),(718,522480784197009458),(720,1080990919330308294),(722,4612203991214985011282),(729,36573880323514957748928556),(730,13208413748962376736809),(732,826971452515142071624120131602),(734,36271648864101102147436584),(735,4612194984015327379516),(740,34760565381073707878301710),(741,129205167054990),(743,132506587684998),(746,76171477238698530349047922),(751,102815746908274),(755,1117016964952383602),(756,62481180285764706409408955042008801321),(765,62870636662092568835793031),(768,14020088496555383291949),(770,34087008198682),(771,76171477279255118063509618),(772,9335137998015013806255),(773,8892398125847945208020),(774,486447589735514154),(777,134704470073458),(779,1135037413930401981),(789,7453272829182474330251),(790,139104664068210),(794,132506184548448),(795,623996741834566266351730892914),(797,134155586650226),(800,4280162587442114347058),(802,134705409581170),(803,76473708738656327737770163),(804,124808731189362),(805,134155586912370),(806,1117027411990839411),(807,842271545871089778),(808,34155733486842573278617614),(809,2454453844411180794460149293350950),(817,1135043461982355571),(820,136905641074802),(821,343),(822,103366643572850),(823,9150666051479267508390),(824,183624683593798),(825,120410953302130),(826,1017928977057505394),(828,124259512524914),(829,9298276030116244635762),(830,111834272426527470155358258),(834,1058448729051324530),(835,76171477279255118197964914),(836,8043753311868605218931),(839,8892389116448459006066),(841,826975986097646090927729082438),(842,1121523314097250473),(843,37783396411922196894187582),(846,1058473471284658290),(847,9335020892325443477618),(850,3383355),(854,9150688574425945243852),(855,1117016967099867250),(857,436897547735777312),(859,594277717488521021629024829580),(860,12987070831177367224352),(863,1013431426757615773),(864,4612194984016132833342),(872,213856219643910),(873,4243233078742872473638),(874,216055242899462),(875,213308745809960),(876,34456525915544702910005266),(877,222652312666118),(878,224851335921670),(879,224853617901608),(880,481939041164967978),(881,1400676665629884454),(882,3514655),(883,3547451),(884,1085463728873414795),(885,1139513522210095274),(886,4612208498113751007292),(887,4612194984015662923824),(888,8670811983990337093746),(889,124259646742642),(890,96768164479022),(891,3383583),(892,1044962121572802695),(895,4427475311459307946008),(896,522480785270915134),(899,3318049),(900,8080642274973436698738),(901,218256548134952),(902,220455571390504),(903,216059672625224),(904,3187043),(905,13577884581334025592879),(907,3350823),(908,3186987),(910,17531121683048928624328710),(911,3350827),(912,3187015),(913,3023151),(916,1121520566459342962),(917,24181246789665060838260750),(918,279805883901564223847603159054),(919,1918682085339255078928),(921,1062978720179503218),(922,213310893555784),(923,9298276025712023183453),(924,8523377665534265466995),(926,3023159),(927,129207784038539),(929,3547447),(930,9298276032309361516649),(932,986407080079966322),(933,32989308665882),(934,4612122900030191558685),(935,13872496542762679066649),(936,10551929453568162258970),(937,4612231017210392854588),(938,195168951697480),(939,4766925866810822756533348409401358),(940,3285347),(941,222656742391880),(942,8855491084563197567006),(943,224306009833544),(944,120410080436338),(945,4612194984013313998865),(946,413),(948,9298240006267967332527),(951,3481935),(952,3514703),(954,508960090381549630),(955,123323051687098434535866386),(956,96218006151307),(957,8486322025807343861928),(958,113643491678320666228826199),(960,3514711),(962,74962256311735308865028210),(963,8670992152169519997106),(964,12765583798204147130397),(965,950359589014364275),(966,3514715),(967,931005871798913197877985361976),(968,222108463186019),(970,396364600662482975),(972,3473467),(973,4612194984015730008106),(974,96768767614991),(975,343043510197280342786124217640105251266592),(976,120960977100914),(977,1824024375511933004),(978,391858252256100383),(979,3948067152569081397310),(982,481918149437308975),(983,3449191),(984,13355929156955450859567),(985,4612194984014522073136),(988,36271648796553706417479720),(990,1040455772226838663),(991,32644945142686766466457614),(992,842273747646120104),(993,2744382),(994,2974049),(996,1032495794575179479632694444058),(997,7707625169460437423097580949741640),(998,11585118278274758623261),(1000,13651153631026661179442),(1001,9150548930945954291766),(1002,3481969),(1003,68312389450507019835555954),(1004,65289927304997658451706002),(1005,1053962721878499375),(1006,1058442130840871051),(1007,3416435),(1008,3449203),(1009,121510666264719),(1010,1017933926738862194),(1013,109411956121223638827786285),(1014,118209782038662),(1016,118208171425926),(1017,1013431426891849943),(1018,353),(1019,123155504037921),(1020,481935743771099198),(1022,1035927980456927274),(1023,32989308600346),(1024,14429708426),(1025,1040455773166362759),(1026,9335174021861613166706),(1027,37781108826483329887191071),(1028,4612122917624927993888),(1029,3579078221850168524829),(1030,4243233078743140909098),(1031,73752592536779443454320793),(1032,4243215057748501389374),(1033,963870386017157263),(1034,5608458770086332391440),(1035,65892213201719965962977312),(1036,1040428282691068039),(1037,12987052816778924843040),(1038,846779546027999346),(1042,279249568330498086),(1044,9298240005718076661856),(1045,1116971880478400527),(1046,9298140877039728304144),(1047,463901001410535438),(1048,76171182131349938308202610),(1049,13872496542763753201720),(1050,72844680538322124993282214),(1052,1117015867252736089),(1056,8633918495293162176626),(1057,31133049948863736691679246),(1058,1117015863091470423),(1061,623986463087249792682428973088),(1062,1135018167241547869),(1063,34087008198673),(1064,106394622792095407274688544),(1065,1585399016740061272),(1066,517946946456313882),(1068,2515318406800869481697668424515616),(1069,819741997224288271),(1070,2454453841690544221455374980022290),(1077,8080110801832989147168),(1080,500184299868538469886584078382),(1082,8633859946850014077069),(1083,183632065593358),(1085,1099002568590942322),(1089,13208337187767973240879),(1092,1080917243057602622),(1093,4464621029226359275576),(1095,1121520564580032626),(1097,931005871798895159290219675704),(1099,4612208498113751253054),(1106,13356478657134496407594),(1113,8855401009271242760281),(1114,128107803238514),(1115,1121499123901980838),(1120,129206643695786),(1126,9335061428024181506081),(1131,428),(1139,842273197621600371),(1141,9298276030114096889970),(1142,95667176218673),(1143,1504264404458881094),(1144,14832836817),(1145,11142342353119804121105),(1146,1837521980254511180),(1147,9150621011629736509529),(1148,9150666047626010296409),(1149,3449209),(1150,37783101309056312685330464),(1151,8264979067335235330075),(1152,8671014676764995158130),(1153,119311441690777),(1154,1657386792527921249),(1155,4612122911575868964893),(1156,508963936658645009),(1157,1053953923772194957),(1158,2892063),(1159,842274297670066290),(1160,129207784661197),(1161,3088695),(1162,1053945129088696458),(1163,12618608894186114187351),(1164,5906292806),(1165,436899746759032864),(1166,106390084357094681826557981),(1167,3481959),(1168,871585959134110364018242494496),(1169,1099002566443196530),(1170,129755929460842),(1171,846779546565165170),(1172,4612122915973915475997),(1173,309521584070576447957808676896),(1174,71334740879533037279838348),(1175,3547423),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,842274297670320242),(1179,1139534962686836850),(1180,8486322025257252274310),(1181,508960090112901152),(1182,8338874179505261527154),(1183,129207314825355),(1184,842273747042107549),(1185,16375767154),(1186,48384350666814),(1187,12618090910408166268998),(1188,1040440377856114857),(1189,11142315338119512449038),(1190,1044962120431952007),(1191,986406527370879090),(1192,14020088512500382261301),(1193,4237642543515028428393852329292736487647207468),(1194,10551974489564368805902),(1195,53332220182560),(1196,88521223381088),(1197,121504357154906),(1198,1017916332405334130),(1199,1139534963089514610),(1200,103914385932346),(1201,157233317150751),(1202,139100771729565),(1203,56630755123262),(1204,9298176929482153582706),(1205,3514721),(1206,3449143),(1207,8486515705333084250312),(1208,436897547735752736),(1209,1085496717980688557),(1210,4612167953619255377949),(1211,3416379),(1212,1017933924859535474),(1213,4612231017211466842174),(1214,3099395317540793450536),(1215,3481903),(1216,1121520564311597170),(1217,87421443260554),(1218,3449175),(1219,1139534962821079154),(1220,3247018815225808371782),(1221,72544219934816898037104779),(1222,138546586230899),(1223,544988887064903712),(1224,8670811988390866665606),(1225,94909975052706117683920943),(1226,3547439),(1227,56831271429371022594851252093598662687),(1228,96218878451851),(1229,9150593984536427307062),(1230,3579064714900986708000),(1231,3416445),(1232,87971601670190),(1233,1040455770549117063),(1234,87421443195014),(1235,842269349062525062),(1236,8338910223695174844530),(1237,416),(1238,1058472919582457970),(1239,1099007517198532722),(1240,986405975736017011),(1241,8892371075658583056529),(1242,986405429805555859),(1243,3416411),(1244,2072696),(1245,1058472920119394418),(1246,1017933924591100018),(1247,1085494517078286505),(1248,2941271),(1249,842273747377414258),(1250,31133049957870934872547345),(1251,8523413677836462268531),(1252,1017928976990388338),(1253,15100354663),(1254,1058448728984215667),(1255,34088551858214),(1256,13208413754460270542886),(1257,8634112177563386011744),(1258,8080597230179862085772),(1259,842269899086766219),(1260,188023401275474),(1261,13651153631026661310514),(1262,792729753027223687),(1263,129206173802669),(1264,517946396431958042),(1265,32342123342433154566053902),(1266,6494024117452704669832),(1267,10603585568),(1268,1040455773099180166),(1269,1288063580436160529),(1270,563003285842821152),(1271,12550873269),(1272,17833685210871661313736710),(1273,1918659564040838266886),(1274,13208332681419566800943),(1275,91277847263391892178780174),(1276,1612380482732572742),(1277,571996609764109550678333390903),(1278,8670811983992216232071),(1279,1396207697866981431),(1280,7969930299079226622057),(1281,3481963),(1282,102816082665614),(1283,1085494515534741673),(1284,3416427),(1285,8117288054694178070667),(1286,1135043461982617789),(1287,120960977641586),(1288,14765744275),(1289,1360173952038944806),(1290,136355885326525),(1291,1504246260704862239),(1292,1585320401255899168),(1293,103366643867762),(1294,13577366650333239574576),(1295,85770296074299),(1296,121510599155912),(1297,69823546729544850863652978),(1298,102816619511922),(1299,87971601719435),(1300,8634062632472007491699),(1301,14698561741),(1302,1121511768352768114),(1303,1843320),(1304,103915929870504),(1305,1058473471284396146),(1306,123705729622155),(1307,128658296430691),(1308,123709890486414),(1309,842273197286113395),(1310,119311374540934),(1311,86871888371745),(1312,129207382008013),(1313,981904029939548275),(1314,1121520566325100658),(1315,123709756686493),(1316,1080992018707652811),(1317,986405979695497331),(1318,14429905034),(1319,9334894770645156020338),(1320,27506272503542194532073478),(1321,72845861093901949281116299),(1322,121510464929906),(1323,136351656902706),(1324,109412398870107955571154991),(1325,4612122917624525439038),(1326,3357685765020355543046),(1327,127007620407462),(1328,117658348617867),(1329,69823768099480934096117875),(1330,12282175626),(1331,13356005721448725102666),(1332,1017931725836279922),(1333,74962256311725963015503943),(1334,1585329197751664672),(1335,1292586425275514912),(1336,28110587807869520008265734),(1337,1008889886998716448),(1338,119860794843279),(1339,12765709902292852490266),(1340,1013413832088191132),(1341,8117382631936224305292),(1342,1139539913509396685),(1343,9335110974215608942706),(1344,13577312604388663763017),(1345,1585329197751697440),(1346,9298167939323516395550),(1347,68312352552513623454531698),(1348,4685796232327918672648607036915826),(1349,1585333595798052896),(1350,238047421792287),(1351,1035925232752582790),(1352,75264635327072511286788210),(1353,8080619713538214330382),(1354,4464548965584940433470),(1355,1288063581442793498),(1356,468430992672538662),(1357,129204025581643),(1358,517514552912656480700996878472),(1359,1035946675981140168),(1360,1504323236518297614),(1361,990912325283471499),(1362,14020088509751536082989),(1363,118761685926023),(1364,10604372000),(1365,12618617908535617060951),(1366,1103448435065339960),(1367,131956428898385),(1368,11142914371302220750890),(1369,1017930623036211314),(1370,13208413754460270772294),(1371,129207784259659),(1372,8338910223695779127410),(1373,1121523315976364201),(1374,8671010163816297185394),(1375,1040424433863508106),(1376,563008783400542234),(1377,1044962122311344342),(1378,1053962723757473906),(1379,7674566194725924208775),(1380,1121530463204606041),(1381,1053967122072944819),(1382,14429708342),(1383,547232368480420023590592848008),(1384,4169428079252894523406),(1385,614085967264501865862003212471),(1386,235850613473294),(1387,544757696257672148603311890571),(1388,118210050777247),(1389,1058448728514699406),(1390,8670987648018593210506),(1391,481917599077490714),(1392,3357699280217485934598),(1393,8855446040867859054624),(1394,1062978719844090060),(1395,9298240005717674393659),(1396,12013617286),(1397,3210111812980367835146),(1398,100615985381510),(1399,12282224778),(1400,9298280538664613544106),(1401,837756396002205711),(1402,5973401625),(1403,1630361895557619754),(1404,123155906756641),(1405,8117522243524672815244),(1406,8265132223811252477985),(1407,186368428949510),(1408,1585320401322639377),(1409,127558852591655),(1410,127000640020519),(1411,14765744211),(1416,871585958027008451779867836448),(1417,12322934004627232448526),(1418,9298240006267967611082),(1420,27506272508045244336586758),(1422,93469629595694),(1424,120960977658003),(1425,13577366650333239771233),(1426,14765744203),(1428,931039717331005828323848421448),(1429,139103053611165),(1430,1080983763846643793),(1433,14020088509751939129436),(1434,911200040096166688525550100510),(1435,11678236704),(1438,1121523315976626377),(1441,931043344219167655751412547668),(1442,1044962121573015718),(1444,76171182131347190468673708),(1445,15906463915),(1446,129207382007947),(1447,1085496717980950733),(1449,13355960682153648021546),(1450,61147003124512628533347499552801423432),(1451,1630361895557636173),(1453,856730678146176985348222976092),(1454,4464634531777159290905),(1456,114852565094406983399596124),(1457,1040455770481967273),(1458,436897546527514641),(1459,127008761258150),(1460,12765628834200420835359),(1462,39216931939441972540383522010923368584),(1464,86871284777103),(1465,623994323983093688965452513322),(1467,129205234262155),(1468,436899745550827537),(1469,8597196169225585631392),(1470,13577366650333038387277),(1471,1657393389933232205),(1473,7707895048851962056212470370631696),(1475,139100906021032),(1476,121510733349021),(1477,1540284404713799705),(1478,136903762043084),(1479,1121523315976511686),(1480,12987070831177098764368),(1481,136903761952921),(1482,74962256262134682551304224),(1483,111229698818183583327068231),(1485,1540287703315832914),(1486,130306826453197),(1487,72846340961464289745772680),(1489,826975986208353579167042306118),(1490,53199119357155448965939336),(1491,87421711753358),(1492,15054128499941815549984),(1493,8670987639222433071242),(1494,6936754982421794029713),(1495,10551929453568162258958),(1496,120410080870557),(1497,14020088512500852293692),(1498,1040427732599685255),(1499,111230030490288337657135151),(1500,36272091640008665385730100),(1501,127006881923177),(1502,6936696433977102327948),(1508,7626493056676983223126425174900808),(1512,9150666051479267909830),(1513,13577920662914648899632),(1514,100067437764751),(1515,1540294300586934359),(1516,1504264404458881038),(1517,1504261105521393678),(1518,1932078327082991630),(1519,481918149437284378),(1521,7261716727097430492021553269448794),(1523,14161338506),(1524,68613440138143526198296711),(1527,129205167079563),(1528,9150404803109803728950),(1529,129205167079599),(1531,14020088505352482938909),(1532,1558304301117038618),(1533,11437499272096421175334),(1534,851283145454321821),(1535,103916399558813),(1536,1842004685268148230),(1537,14020088496554242416693),(1538,123709890822301),(1539,842269348257161350),(1540,12550840490),(1542,856727051368718126064448798779),(1543,508963937866727472),(1544,139100771664029),(1545,4464548962835691454496),(1546,1085463728873414798),(1547,129205234262191),(1548,91277847448039477437923375),(1550,1085463728604979342),(1551,9298194903193631940710),(1552,123705729720462),(1553,235851150450770),(1554,8670987648019666911370),(1555,124258908258418),(1558,1040428282691272873),(1560,968374535803076641),(1561,972895730300936330),(1562,103366643679391),(1563,9298217461878128738460),(1564,15975159617400802197518),(1566,1135011021960126620),(1567,68614325631402508985647250),(1569,1085494518957334663),(1574,8523413684433464967302),(1575,9298226489421435928732),(1576,1135039063399309484),(1577,15503999111),(1579,111829918476942290041921591),(1580,9150666051479267565703),(1583,66800604784014498437644427),(1584,9298240006267967594698),(1585,9298240006267967332522),(1587,139102919409821),(1588,127008760971399),(1590,117659959230603),(1591,129205167079470),(1592,8486511180284925698087),(1594,11585118260682304167978),(1595,30829600828698431366184966),(1597,86871082655759),(1598,1035946675981140177),(1599,1657386792259026961),(1600,409868252719071246),(1601,9298140851200600817696),(1603,123155906691105),(1604,20771520163811004558438385790922932230),(1605,1085496717980573866),(1606,12322888965331752443921),(1607,10603585551),(1608,213862662881379),(1609,8486511163792654278743),(1611,1974368),(1612,128657559011466),(1613,139100771688618),(1614,1139539913509134509),(1615,8670811988390866895007),(1616,96768433111086),(1617,1139539913509036205),(1618,8892118868581690892434),(1619,96217938935951),(1620,100616522227758),(1622,1040455773099319471),(1623,127008760971335),(1626,15436791879),(1627,1134992874514653275),(1629,123706803478673),(1631,101716571013289),(1633,409861653098913811),(1634,995415378779332754),(1635,1540297599927197783),(1636,11437526295343385591833),(1637,1058470171944280203),(1638,2039932),(1639,1121493625538412688),(1641,12483739711),(1642,4612194978515755728925),(1643,224308023312483),(1645,1540297598853234713),(1646,1139513520800653469),(1647,824254950284402785),(1648,1053962723757547658),(1649,15705268371),(1650,127006882013353),(1655,96217066512527),(1656,2072672),(1658,788223404620783751),(1659,134154512908402),(1660,123709286916241),(1661,11812593799),(1663,132503232192687),(1664,1085496717980590253),(1665,129758144512139),(1666,13577348635934797389872),(1668,132505379938449),(1670,13355929156955920621615),(1672,1121523315976298665),(1674,8043744303020015943879),(1675,1058466322579603590),(1677,85768416796697),(1682,7895918098815776399390),(1684,128104850071694),(1685,842269899086880907),(1687,1135030265493815389),(1688,8117490741968861659293),(1689,65288783476248604570755208),(1691,1540279456911474719),(1693,127558852329607),(1694,14698561629),(1695,108203104088588605979025455),(1697,1135033558256771143),(1698,14698561611),(1700,2039904),(1702,13356577678601401155626),(1705,1058472370967634059),(1706,13356005721448725102683),(1707,8707921672960638042284),(1710,1040432681274720431),(1712,1053967119656853683),(1714,9298240006267967209642),(1715,14697603155),(1716,129753781329995),(1719,13208413754460270772262),(1722,1396179110363332663),(1723,139100771754162),(1724,1396146674501730335),(1726,828762948898177171),(1728,8486484121854260568154),(1729,1008926170479853643),(1730,954879131560116373),(1733,8486322015903215378464),(1735,12322888959833321889823),(1738,10738720903),(1739,11437260581316103290899),(1740,14429659274),(1741,1121498024188821643),(1744,102816485187731),(1747,109412398870107956040917039),(1751,8744693534779314937998),(1752,792729753027199111),(1753,1824026575072108616),(1754,1139539910891790493),(1756,98967926202513),(1757,1837537373954220104),(1758,6936682920978861400204),(1759,6863017558368784269427),(1761,1085494518957334697),(1762,87421711687819),(1763,74962256293718159898493070),(1764,1842038771873669164),(1765,102816284008587),(1766,9150666051479267631279),(1769,1666447868389384290),(1770,96218006151313),(1771,1058442681200525451),(1772,1058470169058599051),(1773,1040455773099180175),(1774,11437526291494759424041),(1775,1914089222441812010),(1780,1751932692720738310),(1786,792729753094307879),(1787,13577366650333239771184),(1789,117581244339748101895807014),(1790,1585333595798208585),(1791,3911169165217732329512),(1792,1823983689688825871),(1796,11585037196439035723823),(1797,11142315338119512449041),(1798,1040432681274704047),(1799,1058470167984726155),(1800,100615582728326),(1806,65288746582760457151651976),(1807,3383358),(1809,1135009922515615900),(1810,106394622792077815088644128),(1811,27202970889757340920266758),(1812,1540347076943732767),(1813,14020088509750865256508),(1817,9150233632238566301712),(1821,842269349196734606),(1822,136351656902713),(1823,1040455772226789511),(1824,132503232192657),(1826,16106922065),(1827,9664061455),(1832,1053921483749416976),(1835,103366643785867),(1836,1139544860908814445),(1837,134702188298408),(1839,8080633258976881090700),(1842,62870046285209169762017416),(1844,111829881506892948957519927),(1845,9298212975316300472413),(1846,1824007880823758854),(1849,297137952068374072137322389544),(1851,98967926169768),(1857,1139514621117661341),(1858,1080990361923018823),(1860,9298140900131283918875),(1861,2842686),(1864,1058470170803527819),(1866,1080950778497736734),(1871,111225787635561995961163824),(1875,716158662213771398),(1878,12617998483),(1879,1288077325338148895),(1880,1396146674501828639),(1883,842273747645841542),(1884,74962256293718160435437736),(1885,13355929156954108542991),(1886,9298212923639857995875),(1888,11585118260681968443421),(1889,15975362285431414972430),(1890,86871619936289),(1891,119857237205085),(1894,1135030266232520905),(1895,139102919475357),(1897,14429708312),(1898,114852565058373787260248124),(1900,123155906789409),(1901,87971601727626),(1910,86867525984283),(1911,1117010917302984761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c2614c86c914ad 0x1b241358e3d13fd 0x2244438b09129e 0x334c2b2896d01d6) (w 0x32ec44e494f95b2 0x253c451828f0dde 0x334c0d181a50f3e 0x9b44508ad91152)) (q (w 0x1d8c4a788a28f3f 0x9b44508ad919a6 0x253c2b3889a929f 0x22a43cf8db9103e) (w 0x17c430645679142 0x19cc364889b1146 0xb9c17282991c7a 0x13c0d4856512da))) (q (q (w 0x159c133826903f2 0x221c4548cd301d6 0x200404488a115b2 0x12042b88c4e8acf) (w 0xf2c27d84ff0bd6 0x22a442487cd1136 0x120610e8ad9110e 0x15c61e58c5f09f5)) (q (w 0x15c444d829b1601 0x37140c6881f113a 0x87404488a90902 0x1cec4b589770ef2) (w 0x221c14c82e70e82 0x20043ee81a915b2 0xa6c2c083788537 0x2b6466985671002)))) (q (q (q (w 0x22410e89388537 0xa6429d4481800e 0x15ac2bc8dde8acf 0x18346c085da8ae3) (w 0x230a39dc56b1406 0x21223a0c8b9095e 0x22023cfc8a112ea 0xa6424647cd8c1a)) (q (w 0x3ec753488190f2 0x228469f88789273 0xa6456f494f913e 0x27fe5568cf692eb) (w 0x1542556c07902d1 0x15a43c6896b1bfa 0x4a609480268aa3 0x32580c51b0471))) (q (q (w 0x39c0864b09944e 0x2c2e0668468821b 0x18ca26cc4d917ad 0x21c1344b0d8b56) (w 0x29ba587c1bd04fe 0x15d2537ceaf0962 0x8f41aa4b1799f2 0x2c7e1488cf69637)) (q (w 0xd2593c6f713d5 0x1da40124b2f8a52 0x2ce62c087689663 0x215a035c06b105d) (w 0x10f648d8c13087a 0x215e0d0820f0ef5 0x1282109c2131135 0x2d9c4334b3b883e))))) (q (q (q (q (w 0x132259fc1a90362 0x26c4a5424f849e 0x24e607a89389683 0x2d1e41b8d1b1139) (w 0x68c0e68ca71bad 0x169c44f4b51801a 0x16ac16382eb0b1e 0x15a460789950ee2)) (q (w 0x186c1fb80050a86 0x19c40f841d10e6 0x20c653801d003e 0x17bc2eb89248107) (w 0x1dc412a8625080a 0x387c2b489950f9e 0x186c1fb80050a86 0x1fc40f841d10e6))) (q (q (w 0x20c006804d0096 0x2332041c067194e 0xd240b342c78a0a 0x1f5c06783068693) (w 0x175e32a8b1e8b1f 0x140c0891b16e5 0x2423ebc3f1155e 0x145b940919166)) (q (w 0x246c05b84ea9167 0x230c17e84f0919b 0x20ea492c4d9118a 0x15dc5b34b1f89b2) (w 0x69c0e48ca496b3 0x24c42c34b5f8012 0x2dbe0458bb496d7 0x2dca40ac8151045)))) (q (q (q (w 0x2e2a466c3f1119a 0x1cdc4674b738892 0x373464f85868e6f 0x2dd636281c70d86) (w 0x86c5c0cb6f0019 0x161c62c800c970b 0x2ba45f94b85970a 0x245ccc9e90b0e)) (q (w 0x1b145ba88e7170a 0x3ab25c2c8730d86 0x6f40e4800d170e 0x21cc5ba88e7170a) (w 0x2240458b9896eb 0x2e1e60481a6970b 0x2e165c281bd04c2 0x2fcc5ccc0d11451))) (q (q (w 0x144444d8dcb09f2 0x229c42487530a02 0xcec1a382cb1152 0x370c57142cb800a) (w 0x69c41c8adb0b0e 0xd5c610818b0312 0x140b6816f0596 0x2b8e12088a68597)) (q (w 0x11fe2bd847f0c05 0x86c5bb8ead1701 0x2e06756800c8c07 0x152443f4ba18392) (w 0x387c4b6879705ce 0x6440c782910aca 0x31b4198816f0312 0x6a45d082190ef2)))))) (q (q (q (q (q (w 0x260a198c0051132 0x32bc4a2454981c2 0x22642a488391743 0x8643018587000a) (w 0xa4419a4bb584d6 0x38f45d087d30a76 0x6440b647d39132 0x161c0028bb50fa6)) (q (w 0x2e1416583310c06 0x31a44f442cb96ea 0x63c66743318b0e 0x180e695877918da) (w 0xd1c3eb818f1199 0x30245c081f90d96 0x3264364816f000a 0x7243018be702da))) (q (q (w 0x161c68881a70662 0x86c56d8b868663 0x2e145ba82cb0662 0x71c5b58cac8663) (w 0xcc64398b850662 0x1672301ca1f1151 0x112442a80270d42 0x17c42b846a18532)) (q (w 0x1f5e07c800c8fa7 0x1aa466c0ff02e9 0x1240a8406b84e6 0x2dae17789a8943f) (w 0x229a505c1951415 0x221a5bac89d1826 0x287c76c46038c06 0x7944534a1f82de)))) (q (q (q (w 0x13cc66241e5906e 0x2e160c487789703 0x30e2235c46b0069 0x1be412854300de) (w 0x1458f892510f1 0x2c7e2328c98924b 0x2e1e2ed85770c75 0x11bc0628aff08a5)) (q (w 0x1e41bd89670786 0x114e2708605007a 0x126a57fc45f1131 0x1e042b083f307f6) (w 0x101a2b0c5690f1a 0x8445b454f8a9e 0x285467b4ba18612 0x2ed65c48152942b))) (q (q (w 0x21ec1b8848b046d 0x1a3e2c0868f169e 0x257c64e8b63034d 0x2ce62c08b390436) (w 0x9a25dfc5810b1e 0x62c6ea4bc18502 0x71466589909787 0x2e840df81a6838b)) (q (w 0xdb42338686837f 0x16843c28c331323 0xb342c086cd0d96 0x16863638009000e) (w 0x17441b583cf1061 0x1b3436586c706f2 0x3134166869d03d2 0x1a1a2d0c5a10b02))))) (q (q (q (q (w 0x1844365878506da 0x192c6138e5b1916 0xb3434e81e90b02 0x322c3c2461186be) (w 0x115c54381a70d96 0x1a740f4858106da 0x18462d08611059a 0x171417786ad0c75)) (q (w 0xfa430883710c16 0x1a74166858106be 0x20c2308c00b0b42 0x120c30585d106d6) (w 0x8ec1518981130e 0x1604308804f0e66 0x1684166869d03d2 0x2ae41e78baa8547))) (q (q (w 0x2f442e88c3306d6 0x71c34e81e90b02 0x1b3415182cd0b42 0x30944d641e98d96) (w 0x1b1c36586868547 0xe141e7800b08ce 0x16041f489ad06e2 0x174448045a183d2)) (q (w 0xe2a308c6190342 0x26b422b83cf000e 0x16841b681e907d2 0x2cc449e464b8b02) (w 0x68433785d105de 0xfa41af86cd0c32 0x16042d0848306da 0x26b41ce864b0d96)))) (q (q (q (w 0xe76363858107d2 0x34541c484630019 0x2b941b586cb0d0e 0x13c36381e90b02) (w 0x2b921f4c39d0e66 0xfa62c083e906de 0xdbc241c6cd1061 0xe741f485e10d8e)) (q (w 0x1a1c2518d148b43 0x168436381e90d96 0x1b1c1b5848283d3 0x7a41ce83e90bc2) (w 0xe762a284f883d3 0x5921f4c6dd0eed 0x2f020b2c0730262 0x2ff42434483837a))) (q (q (w 0x11462288c268a8b 0x174c0028a370dc1 0x5fc21f84508b43 0x217c3fe81331d16) (w 0x174c2c184e3000a 0x11461dd82030b42 0x22740e9c0f903a5 0x17c445486c70d86)) (q (w 0x80c00288a30c1a 0x3e475345d188a2 0x10242c889f68c97 0x1b142e845919c8e) (w 0x192e079864a8ba3 0x1b843b889950b22 0x22a43cf88d70a86 0x227c2e980050ba2))))))) (q (q (q (q (q (q (w 0x164622883bb0406 0x365c2e8c1df13e5 0x31d449c88991106 0x1d422885d30f3e) (w 0x1d0c2a9807b1c8e 0x15943d785430dce 0x6c4412860d045e 0x227c2c888790406)) (q (w 0x102c58646ad800a 0x24e444c87a71106 0x24e444c4777800a 0x1ddc451861f0f4e) (w 0x1ebc2a98e4708a2 0x9b430685ef0aca 0x164443c81b1104a 0x11461018005113e))) (q (q (w 0x2b7c451827113e1 0x22a422882130d8a 0x209403d822f0d5a 0x6c42a980750c1a) (w 0x1444f859110f2 0x15d2228c20309c6 0x8400645918a52 0x2b6c0e8461f843e)) (q (w 0xf406141d19262 0x1d445d782e71af2 0x217a061c92f0e86 0x5de41b881f02ee) (w 0x1a1a356c58111d5 0x160400584631566 0x181c31689ae8eef 0x18b600287c28c0f)))) (q (q (q (w 0x1e7e14886550c75 0x2a623e1cc93115d 0x142a147fd800a 0x22be25882e88a87) (w 0xe4c12f49318836 0x1576002855d05a6 0x172a4c3cd7d1b7d 0x1baa4d7cbaf00ce)) (q (w 0xb32375c1a70f82 0x296a543c0210712 0x18b450b4a5b800a 0x87c2c08c628c5b) (w 0x2a6610f8c62942f 0x144a283ff0d65 0x23740ce894a8d67 0x2f20cec00510e6))) (q (q (w 0xdc24a2c40b04da 0x2e2427c8a4108b6 0x2b7e2728b9a9567 0x142b487710a9d) (w 0x9e00280268ad3 0x2c3600281b11991 0x2b3a2a0c0050a81 0x1412b4acf8ade)) (q (w 0x956002825484af 0x962129c00504a5 0x140b34259800a 0x5a6002816882cf) (w 0xb82172c00505c9 0x1417342e1800a 0x138600284e085cf 0x13c2275c00509d5))))) (q (q (q (q (w 0x1440444f1800a 0x14ee002853a9013 0x1e9229ec0050a79 0x143ba47a5800a) (w 0x159600285648eeb 0x1fe22b5c0050ad5 0x1430247f9800a 0x204600288108c0b)) (q (w 0x1b024fdc00513f5 0x1436946c1800a 0x1c0600287008da7 0x1caa48dc0051235) (w 0x143a9472b800a 0x1d8e00287628ea7 0x1eca598c0051901 0x1440647b3800a))) (q (q (w 0x20960028824901b 0x213a2a3c0050a8d 0x1442c484f800a 0x222e002888a90b3) (w 0x242244bc005112d 0x144944909800a 0x24ee002893a9253 0x22225d0c0051905)) (q (w 0x140a54889800a 0x1cb6002872c8297 0x2a524f5c00513d5 0x144bd4a95800a) (w 0x259e002896692f7 0x1bb21e0c0050781 0x1437046ed800a 0x1836002860c8dc3)))) (q (q (q (w 0x1e9a483c005120d 0x1443547a7800a 0x212e002884a90d7 0x2b422cec0050b39) (w 0x1440b4ad1800a 0x2e560028b94902f 0x365a5aec00516b9 0x140814bc1800a)) (q (w 0x2f160028bdc8207 0x1a5a2e4c0050b91 0x146074697800a 0x1d5e0028756978f) (w 0x2d925e5c0051911 0x146614b65800a 0x194e0028652979b 0x55a5e7c00519a9))) (q (q (w 0x141684157800a 0x6002800085a3 0x1bba149c0050525 0x1416446ef800a) (w 0xee600283b88593 0x97a18ac0050629 0x141a2425f800a 0x142e002850a868b)) (q (w 0x10f2120c0050481 0x145ba443d800a 0x1be002806e96eb 0x2de2580c0051601) (w 0x145934b79800a 0x1f4e00287d2964f 0xf0a11cc0050471 0x142b343c3800a)))))) (q (q (q (q (q (w 0x2a5e0028a968acf 0x1542556c0051559 0x140944551800a 0x16fe00285be8253) (w 0x1cea2b8c0050ae1 0x144ff473b800a 0x27de00289f693ff 0x1f324e7c005139d)) (q (w 0x1457147cd800a 0xb8e00282e295c7 0xd22350c0050d41 0x146644349800a) (w 0x114e002845297bb 0x5922b0c0050ac1 0x140614165800a 0x1600284d88187))) (q (q (w 0x14ea26cc9b71355 0x30c22ebc5410bae 0x11ac6624be182b6 0x29fe10f8a7e88d7) (w 0x57a0bcc17914dd 0x1c603415f9946 0x14d60ad853494df 0xb2a14dc2dd0535)) (q (w 0x10fc1e142cb95b2 0x2fae3668c8697cb 0x11ee443847b1091 0x2fb6443885510f1) (w 0x1c725faca690b1d 0xeec57b85d90456 0x235c31c8c2295ef 0x18e617e8b5d0a76)))) (q (q (q (w 0x20943e7858d0c45 0xeec370458d8eca 0x217c2ab881e96bb 0x30722abc89f1146) (w 0x2bd44b34bfd810a 0x2264051889f106e 0x2bd607f80ed0492 0x129c603c66b0931)) (q (w 0x15dc4fc826a9817 0xca24fcc21d06f2 0x36f2020c3270082 0x1a5a194cdb901b2) (w 0x160449e4c0f8ac2 0x36e41a880ac927b 0x2e4c08f40ad947e 0x299443c43138626))) (q (q (w 0xa443e4435190aa 0x3b141a8874b1356 0x221c00588a90a0e 0xaa45d681a686a3) (w 0x1f263348cf68553 0x39444c4bad88ba 0x306e45386971827 0x321c0b782a9175a)) (q (w 0x28fc76280db0ab6 0x9c6094bad8832 0x3b141a8833b175a 0x306a1a8c8a90a0e) (w 0x122c0d382a505b6 0x321c0a7815300b6 0x5bc5da889b0ab6 0x28fc76280db06da))))) (q (q (q (q (w 0x221c776835085b7 0x2ed444d88a905b6 0x36c1b6816f0676 0xb6e20c8a3f1d8a) (w 0x229c34b84af0ac1 0xaa43e4885f0266 0x321c44c802708ba 0x1b1445485070ab6)) (q (w 0x2ed444d885f0266 0x3b1406d836d02de 0x9e76280e5147e 0x17ec154c0530019) (w 0x28fc762816f0172 0x34242ad8c8719de 0x18321a8c55b190e 0x43c46b445d8be2))) (q (q (w 0x2e7c439410f86f6 0x158609686dc8917 0x17ee03c837f0811 0x14fe29f8b2d080d) (w 0x1f2644d8133110d 0x4c1c986d105a5 0x4b42748403080a 0x141c4bd440582ca)) (q (w 0x9ee13d8c86947f 0x221c16d80271145 0xb6e06d8370804f 0x1d4a1a8c28306a1) (w 0x6c41724b9f8a0e 0x2ed632a8546975b 0x2bee26386bf15f5 0x14463a985111091)))) (q (q (q (w 0xb920e7c1cf1091 0x31c44e74c1398e2 0x30762c080249837 0x93e1278af30991) (w 0x1242579c1a905cd 0x308e28083f108aa 0x30966ee8dff0c7d 0x23244468ec30a85)) (q (w 0x228420e89e2911b 0x221c40f88a31136 0x2122614c3f700ce 0x2be2615c81f02fa) (w 0x30c607d8c2f81de 0x14a4619c0ef02e1 0x2752618c0fb1862 0x2f4042828901ba))) (q (q (w 0x131c3668009016a 0x5c40bb842d00ba 0x5bc6188575099e 0x29ec0cc49d581f6) (w 0x8fc0d38a7b80ba 0x275400ac02d002a 0x10b40b8817700ba 0x5bc2ba84cf099a)) (q (w 0x3ec6178c3101f6 0x8fe0b78ac6805b 0xbc1d882a10745 0x14c460280ff070e) (w 0x5bc57c81770aea 0x3bc01680fb0012 0x8fa016c0fb1866 0x321c76c890300ba)))))))) (q (q (q (q (q (q (q (w 0xbe07d802d099e 0x21414480dd0331 0x131c00480b5017a 0x10b4366817700ba) (w 0x5c40b78af9005a 0x17400a80fb005e 0x5dc266842d0d7e 0xb40178af902e2)) (q (w 0x169200ac0fb02de 0x314c44d88a1146e 0x195c453402d8b0e 0xb423e85770e02) (w 0x115422b848502b2 0x1b1c4548aa7087e 0x10a42198c05098e 0x5dc365842f19f2))) (q (q (w 0x5407d816f02e2 0x9ac0f58e76802b 0x3bc00a402d84d2 0x226a00ac0fb185e) (w 0xbe46b877117b6 0x20bc44f85c11689 0x21cc033826d17aa 0x34241a880b5017a)) (q (w 0x54006805302de 0x321c57c80331db2 0xdcc50040dd85ba 0x19c13684070c4e) (w 0x227a077c0b5017a 0x265441782571606 0x92c17341598a86 0x56211fc85f100e)))) (q (q (q (w 0x150c3a1823f191e 0xc9c19d832882b3 0x21cc31581f913ca 0x3bc1d4839f02b2) (w 0x1b9c06e88a30832 0x235c2a187cf0ee2 0x5bc14c889d0d4a 0x540068053110e)) (q (w 0x321c57c80331db2 0x3be078887881bb 0x14b4481852b01ba 0x13ec52a8af91712) (w 0x37657c80e51db2 0x11840acc2c71151 0x92e63388a8847f 0x273a06eced901ba))) (q (q (w 0x21e403e8299167e 0x21cc10180f10e56 0x2cc205826d1b72 0x161c1b88033016a) (w 0x8dc06c80db1142 0x287c1e5804d078e 0x22a4006852f00a6 0x2be400a816f047e)) (q (w 0xecc4438c871db2 0x36458d423f81ba 0x9a60298a0b02aa 0xe7c13484f30949) (w 0xdc401980b50166 0x1341e38e5f1206 0x3b6457c816f00a6 0x32135c69b190e))))) (q (q (q (q (w 0x54135828981ca 0x37606e823f15f2 0x2b8a11fc0150019 0x13ec02481550676) (w 0x1b3411b86cb0d8e 0x8fc2948b4d02de 0x5c2024c1f501ba 0x1242308a4701ca)) (q (w 0x289c40f404981ba 0x34075883702fa 0x5bc07a80151092 0x342948aa281bb) (w 0x5bc07a801501ba 0x5f607a823e81bb 0x289c3fb423f8092 0x37411f80eb02de))) (q (q (w 0x3ac5a340498092 0x101c4a2825681bb 0x235c2a18771132a 0x37649c80dc847f) (w 0x2d405c81ed0071 0x37407587f68073 0x37661588368173 0x10743ab41ed81d6)) (q (w 0x1346148a630b0a 0x21cc47680351c8e 0x228c006877902da 0x5bc07a8015103e) (w 0x1b342ba81ed180a 0x2bea135c16f085a 0x15d400684cf00b2 0x540b7853301ea)))) (q (q (q (w 0x1ada02cc1ed04d6 0x1142b780eb0d9a 0x1640b7817d02da 0x16605c804903da) (w 0x226c45385111151 0x229c11c88a883db 0x2a7a11cc8871092 0x84c5f6845703d2)) (q (w 0x10cc0248265110e 0x37143018cf9085e 0x10a421686c701fa 0x99605c805902fa) (w 0x9ae03f8a390ae9 0x133421680570071 0x1fc00a80eb04d6 0x1640be826502de))) (q (q (w 0x12140a840578172 0x5c4005816f0fb2 0x2c6c023405980ae 0x5540a882d706aa) (w 0x15c0b8805302de 0x2b8c00088a0808f 0x162442f88871136 0x12141aa8a9f13be)) (q (w 0x544439833b05ae 0x19c53a808102aa 0x14c02c82dd008e 0x5c436385310d96) (w 0x10cc02b804902de 0x10a42168cf9085e 0x14c406d8a0a8003 0x15c0fa800119f2)))))) (q (q (q (q (q (w 0x11e02b81f48003 0x90a02cc0150fd9 0x3467b80d70c26 0x33e4363845715d2) (w 0x12400a816f006a 0x54a0bec001008e 0x301442a80d70676 0x221c3e4800d19f2)) (q (w 0x10bc024816f10be 0x5402b805910f2 0x6000804702fa 0x1f2440f806d0991) (w 0x15c000804910be 0x15c000817701de 0x11e1a98e828003 0x129202cc25f1141))) (q (q (w 0x98c43940d788ae 0x2bc6cd8d3282fb 0x4440a840af9b72 0x5bc04080af0166) (w 0x321c76c805315f2 0x2ce31680a2815f 0x15c00080e515f1 0x1af406c864c84c7)) (q (w 0x2fb4454833b02a6 0x290c3ba8ad30a0e 0x227444d8ed902de 0x129c42f80490f92) (w 0x15c57c84d509a6 0x3b6402982ba84cb 0x13640bf426b990e 0x2ab44f842a18f0a)))) (q (q (q (w 0x2f1c0ee86e5044e 0x21e446b874b0ffe 0x227c0ba85ad1116 0x2b414542c7914e) (w 0x141c43980671152 0x44c3ba8bdf0992 0x10fc56988790236 0xb1c3c282a11142)) (q (w 0x102c132826b0676 0x1f2444e889b110e 0x3424451885f0092 0x98c00680530076) (w 0x129c6438ed9002a 0xfbc26a88f109a6 0x15c0008af91206 0x1663998058815b))) (q (q (w 0x2284439821d1181 0x2b41b9825f0c5a 0x226c57c840b1206 0x98c006885f0092) (w 0x2b600a80570002 0x1d0c10581d905cd 0x8a42a1825f0582 0xa6412789e10ace)) (q (w 0x1f24078887917da 0x16402b885f0092 0xe341b883e507de 0x2be42058373073e) (w 0xec024889b110e 0x15c0008263001a 0x87455b403b802a 0x5fc26d88730b02))))) (q (q (q (q (w 0x235c264878d191e 0x217c02487c91136 0x21e400a8263001a 0x15c0008af901e2) (w 0xec05684a5087e 0x229c2bb851c80b3 0xecc20080af0bda 0x5fc26d8873043a)) (q (w 0x13243c687af191e 0x10fc02c88d70aca 0x1f2444d8035094a 0x321c684885f0092) (w 0x21e400a8263001a 0x2be4056803b01e2 0xec34480570002 0x297201dc049015a))) (q (q (w 0x229c22784bd155a 0x1b2427683f30942 0x25ac372889b0a02 0x14c0b7815080b3) (w 0x3b6400a80ad801a 0x235a057c057190e 0x227444380af00b2 0x15c42f80490f92)) (q (w 0x36c23680e509b2 0x16602b8ed915f2 0x22a4407833b1769 0xd434f845702a6) (w 0x132c06d843500b2 0x227401d836d06de 0x457c8ed91136 0x102c02b804902de)))) (q (q (q (w 0x1a2c4e5889e8003 0xc8c606403b8cae 0x224c3c785011136 0xec253810b0aea) (w 0x235c3b2878d0fde 0x166366816f0cae 0x1740a88a7b1b09 0x15d4263842d0cf6)) (q (w 0x1242c18059006a 0x436388371152 0x2be40bb817102de 0x54202cc057114e) (w 0x42e00680af95ae 0x42c0aa8a0d1285 0x15d4263842d00ba 0x1b1c0248015006a))) (q (q (w 0x5dc0b8816f0002 0x25ea085c05715f2 0x15d425d85010bde 0x1d943f7803b094e) (w 0x229c02c810b0b0a 0x5bc57c86c71152 0xee00080570092 0x2c545a487e31b5d)) (q (w 0x2d202cc5750976 0x33bc439410b8552 0xaa405e826d07b6 0x265402c810b00ce) (w 0x394420440598a86 0x1b45c1410b85d6 0x42e5ad810b1056 0xde41d980b110e5))))))) (q (q (q (q (q (q (w 0x217c006810b162a 0x3c402c889b1146 0x1dc43c6899f01ca 0x235c4d58373074a) (w 0x4e41b584df0d12 0x1b34363850112de 0x540b784cf0aea 0xec00080570092)) (q (w 0x28fc44e40598b0a 0xdbc1c686888217 0x161400a8ae506d6 0x229c454810b0bde) (w 0x46e02c80491136 0x18fc18f85471139 0x2824450857916a6 0x229c32b89ab0fbe))) (q (q (w 0xa0c1428d568273 0x1a2c2d586cf0c66 0x1614000811b094e 0x4e42f78657190e) (w 0x1fbc45488a70216 0x12444d889f0eca 0x46e02b8059110e 0x18fc32d865912f9)) (q (w 0x3c443c82990b6a 0x17cc2fa8ab506ee 0x4e62b287af0af2 0x179457283c90511) (w 0x4e42ec417f802a 0x227209cc5790776 0x22840bf85ef120a 0x226c2c285ad0272)))) (q (q (q (w 0x28243b287cf114e 0x221c44f89ab0fbe 0x228c024803b00b2 0x21ca02cc11b0d8a) (w 0x9b46dc8067105e 0x36408880bd016a 0x21e40a8811b80a6 0x227c006805301e2)) (q (w 0x400a816f190e 0x12401a8057027e 0x4e601d805901ca 0xd409c84cf0ae9) (w 0x1240b7803b00b2 0x46c43c403b8002 0x2f202cc16f01e2 0x54208dc05304d2))) (q (q (w 0x34029889f00b2 0x321c57c8ed9002a 0x5bc000803b0d96 0x3b3408b405980ae) (w 0x2be426a804900b2 0xec36180570d96 0xec3658af901ca 0x1d943f7403b80ae)) (q (w 0x129c31985ab0d16 0x22a432b86cf0506 0x195c3454059914e 0xd40f881f4822f) (w 0x15c024816f0aea 0x21ca09cc03b0002 0xe6c310417f8dd2 0xed46b484c50bde))))) (q (q (q (q (w 0x1e343e7844507e6 0x1d940a5877503f2 0x3c443c89e111ae 0x1b3c4518e450d02) (w 0x140444d88870212 0x124c01a87391656 0x217c02487c91db2 0xec09c889d00ae)) (q (w 0x235c03c8bc483e3 0x227442f88a70aa2 0x82c36481f08417 0x140401a885f0f92) (w 0x15c09c80491136 0xfe435a815483e3 0x44405a811b009a 0x40b780db06e2))) (q (q (w 0x54072800d00a6 0x15c09c8c871db2 0xec024873903e2 0x34029816f02a2) (w 0x321c76c801501ca 0x82e0f880570272 0x2b210ec28310e5 0x321c76c801501ca)) (q (w 0x2b60f880570272 0x674446841913c5 0x21cc4d682871142 0x19c026804b008e) (w 0x2d408d826d1b72 0x40b78111017a 0xec024889b110e 0x54072800d00a6)))) (q (q (q (w 0x36410581f1190e 0x15c09c8ed9015a 0x3402981f10576 0x5409c8ed9190e) (w 0x53a056c0e500ae 0x34029816f0226 0x321c76c801501ca 0x44602b80ad099e)) (q (w 0x14045958bb31151 0x1ec4450411b9db2 0x91c13485ef0c1e 0x28244cf811b07f2) (w 0x14c443816f1356 0x1efa08dcc871db2 0x91c45085ef04da 0x46c01a89ad07f2))) (q (q (w 0x134025808110e6 0x221c01d800100ce 0x134c1b880491136 0x14c26a88a70996) (w 0x3b6400a80e5001a 0x15c05684cf190e 0x282a0cec1110676 0x7c66438ed9006a)) (q (w 0xfe2105c5ef0215 0x321c76c8053143e 0x16408d88728453 0x7c410582291442) (w 0xc408e80471152 0x44419d819d016a 0x341b888a700a6 0x135476c8c871136)))))) (q (q (q (q (q (w 0x2b426784cb09a6 0x12400a816f01ca 0x38f2023c00100ae 0x91430a40598146) (w 0x13c40f483d307f2 0x55404a824900b2 0x1743668039015e 0x129c26384cd0d7e)) (q (w 0x4e421688a9114e 0x5c40bb86cb0d8e 0x401d804715f2 0x540b7804900ae) (w 0xeb40268e648003 0x3945c4800d0066 0x540b782370ce6 0xee6438ed915f2))) (q (q (w 0x14c023c03502a9 0x54144404982de 0x2fbc02ccaf900af 0x6c44e740ad8002) (w 0x26b44398111913e 0x46e6438ed90c56 0x129460d843f14b5 0x21cc684839f142e)) (q (w 0x240c1b88adb016a 0x46c1d983c9009a 0x69c01880ad0522 0xd3c1a583471152) (w 0x226c57c816f0092 0x87c64380530076 0x3b6402c868510f2 0xd457e40498002)))) (q (q (q (w 0xec57c804901b6 0x227a024ced900b2 0xdc44178b6d070a 0xfe413681ef1206) (w 0x289443c816f017a 0x36c033862b10e6 0xd1c0d3803115fa 0x14401a82bb0696)) (q (w 0x3b6402c80530076 0x2b66438af90002 0x1dac4cf8ed51139 0x1854056840b17b6) (w 0x124450889b1146 0x22a41a5833b00ce 0x14401a82bb069e 0x321c02c80530076))) (q (q (w 0x2f2028ced90002 0xc40288d09050e 0xd2c1a380db034e 0x5bc01a82bb15fa) (w 0x14c000803b15f2 0x1466438ed900b2 0x2b606c8347029d 0xcec1a78a85013d)) (q (w 0xeec39582bb00fa 0xa1c20588a3006a 0xc44f280b504da 0x8640258873034e) (w 0xec44d81f9042a 0x14c05680491142 0x2be476c8059190e 0x2d204fc16f0002))))) (q (q (q (q (w 0x11a08dc031079a 0x13408d81a70696 0x124056809f00a2 0x5bc01d805900a6) (w 0x321c76c8af90002 0x2ef472b800c8077 0x540b7805b0696 0x321c76c8af90002)) (q (w 0x2c51d803a808f 0x12657c80f10002 0x22a444f8c670e71 0x21e441287b30362) (w 0x3b6457c83a701e2 0x22a201dc40b0076 0xfb415d834f0f66 0x228c06d803b06e2))) (q (q (w 0xa1c0f5840b153a 0x21cc45080b504da 0x87c027804b13ca 0xc402481f90432) (w 0x40b780ad034e 0x11c6438ed915f2 0xee57c80150512 0x321c01d80530511)) (q (w 0xee00a8af91db2 0x64567825d0129 0x15d4602814d074a 0x3442528339002a) (w 0x5bc00080cf066a 0x15c0b881770076 0x1bb44dd88a0808f 0x33e424886550cc6)))) (q (q (q (w 0x344023856f18fa 0x33c19a833b0192 0x1b340008da11146 0x5dc36388a90d96) (w 0x11e01d805702e2 0x33dc1208bf30129 0x55406680cb0676 0x122402e81990072)) (q (w 0x133435f842d0ae6 0x229c0068da1008e 0x5dc36586cd0d8e 0x540b7805702e2) (w 0x2ba00ac03b0002 0xe602984c70d7e 0x15d40a8848519f1 0x14a4298846a808f))) (q (q (w 0x17244504047808e 0xd42c2889f0bda 0xe1403387e30096 0x14042b78c050032) (w 0x11c523889b094a 0x5bc00580530072 0x4240b8801502ee 0x2cc63e40198076)) (q (w 0xdcc00c85750816 0xe402387d9094a 0x4240b8817700a6 0x54005803b02de) (w 0x36c67c401990be 0x28ea01cca0b0aea 0xcc05a80350096 0x3c401c856f180a))))))))) (q (q (q (q (q (q (q (q (w 0x5bc0298047148e 0x133c00a800b0002 0x2c51d40398076 0x2b8c0a28896808f) (w 0x195c023821f1142 0x1b3436588a3114e 0xe409f8be11092 0x5400086c71152)) (q (w 0xec00c883710be 0x2ac439187128073 0x86410f88731142 0x8dc017404783f2) (w 0x1b44508241165e 0x229c451881f083a 0x11c19b833b0d96 0x217c36686c71152))) (q (q (w 0x401c81730076 0x30fc252402f802a 0x285a024c33901e2 0x1f7c3d7851d13b6) (w 0xdcc203876b0eda 0xbc54c85770092 0x1b2c45383390522 0x107403684cf0016)) (q (w 0x22a402388a3103e 0x1b3400c88370d8e 0x5401c803b10be 0x20c45140018002) (w 0x3d400cc16d002b 0x1b34000816f005f 0x1672000c0010172 0x18041b44039887e)))) (q (q (q (w 0xc1437f8747067e 0xec1608c028077 0x197425486408077 0xa4417340478886) (w 0x14603c8c008093 0x1fa433382bf0a75 0xa6417340578eb6 0x7740ec825280b3)) (q (w 0x25613e887280b7 0x1f0a04fc20f10e5 0x281443940ad86f6 0x2ce34a8872815f) (w 0x27d417382910a31 0x1acc27040b58362 0x2274060885e8173 0x32e62c88728183))) (q (q (w 0x21ca066c9af10e5 0xd2c24340f18b96 0x259c44f411b8a8a 0x4e648683e6823b) (w 0x29120a7cb3910e5 0x2e4463417188b2 0x2044431417392ce 0x1dd20ccc86110ce)) (q (w 0x67645188a90a0e 0x7ae2b28985122d 0x13220f8c8ff1171 0x1c5436a8073025e) (w 0x35d417382fb036a 0x82e2a187430532 0x3ae2107c98507d5 0x19c44cb4229938e))))) (q (q (q (q (w 0x906541841906f6 0x2352123c27d10ad 0x108c4ab424f9276 0x226c1e088a084bb) (w 0x98e257885884bf 0x1e9a132c36b0715 0xc3c70642698832 0x9f622988d884d7)) (q (w 0x2942133c26710e5 0xff41f942838262 0x1f2430242859236 0xd141ad847e8513) (w 0xed436288a90216 0x11240998b6909b6 0x226444d8887114e 0x186c2c482890002))) (q (q (w 0x42e4d589b712ee 0x310c15e87770019 0x4cc74486b906f2 0x160446b896b03e2) (w 0xa86302810b0d8a 0x206c6fe885d0ff1 0x141c35c88951122 0x4cc0968e891432)) (q (w 0x42c150860503e2 0xc6c36288d712d6 0x29dc1fe86968217 0x4cc43c84c9113a) (w 0x226445389ab136e 0x4ce12480a30002 0x22a4099815710e5 0x221c46b86e50d8a)))) (q (q (q (w 0x42e366889b0216 0x4ce2a1892f02ad 0x1a443c8aad0415 0x1e043c6850b0266) (w 0x16242a188d7125e 0x444c88870f92 0x4ce45382891136 0x23d20f8c5811b99)) (q (w 0xb6c0f942a18dbe 0xe842c08a3316ce 0x1cc575849a8553 0xb5425085030ad2) (w 0x1d943cb8419095e 0x235c3c0878d0a16 0x444c8543125e 0xafe2be8d54857b))) (q (q (w 0x1b7436387ab1152 0x22845e2807900e6 0x142c15e889d03d2 0x24bc3c0878d1412) (w 0x16242a188d71356 0x228c3e4889b0266 0x444c88a70216 0x145c24b410b8512)) (q (w 0x12e45d44133881a 0x300409988f4857b 0x1d9430280790f2e 0x28ca160c4e10172) (w 0x160418382ef116a 0x12dc32b87ca858f 0x14bc275891b1152 0x1fec27d8a8b0a02)))))) (q (q (q (q (q (w 0x323c23d86a50f2e 0x229c44385d302b6 0xe1401c84a485ab 0x1d344248b8909a6) (w 0xa6436288a90cae 0x42c27d888710f2 0x12bc05c4039914e 0x30401c80b99132)) (q (w 0x42c0ad82d500d2 0xe630d889d114e 0x1a40608d990171 0x56c01c83cb0ab2) (w 0xe644e88a70216 0x42c01c868f0171 0x366201cc89d114e 0x140444c8837169a))) (q (q (w 0x24ec48d8b750982 0x227472288a70216 0x1b3401cc0391146 0x2c545c086868183) (w 0x355a16ac5810a46 0x2d9c33786110342 0x2eac00683c50396 0x7c42c089bd058e)) (q (w 0x1b1c16a8b4d03e3 0xe416389bd0182 0x19e2060c5810216 0x180c5d942c78b02) (w 0x1404294852712b6 0x1f4216bc55b09c6 0x1b1c45482db960e 0x15943fd87e105ae)))) (q (q (q (w 0x229c08580390d4a 0x1a444388790532 0x30606082ef8ab2 0x29ac66587bd0019) (w 0x10fc23283c3166e 0x1b3444c86c70d0e 0x1604060858f058e 0x56c085803905de)) (q (w 0x12642558aea8073 0x4ac27c843f0786 0x1e043728a97025e 0x103c55040c191ae) (w 0xbbe46b87710182 0x7c40e58a7d0551 0x8469d42a98b02 0x36c4da81f3001a))) (q (q (w 0x135c2ba842f19f2 0x7c206dc529169a 0x110c24c41f18d8e 0x2a543fd87810f96) (w 0x12bc3ba86a511ae 0x1fec3e541f38cae 0xc1632b86a5152a 0x14bc1c781f31151)) (q (w 0x226444e85011712 0x145c18241f38002 0x304182c36506ce 0x227403486c51152) (w 0x56c0fa81f31132 0x42c2e98887114e 0xc6e30d80390002 0xdf422680c10415))))) (q (q (q (q (w 0x12bc3ca859d060a 0x1b1445486570532 0x162430d831b10f2 0x7cc44e80011132) (w 0x221c453815b03ea 0x30608585d30072 0x1dc40ad8c8f1541 0x1134105430591ae)) (q (w 0x21e43ca8d3706fa 0x235c3c0830500d2 0x16240f980c11c8a 0x7d4443810b0ba6) (w 0x444c889d095e 0x30601c815b114e 0x182c3c0828d0d39 0x13cc399883111ae))) (q (q (w 0x14bc2968687087e 0x444c84af0a56 0x2e940d341f3914e 0xa364d98e1d1c82) (w 0x1e041468e291279 0x12bc0b782b911ae 0x18445380011132 0x1e845a6800d0056)) (q (w 0x3040fa889d03e6 0xe457c8c870216 0x19ac69b428d82b6 0xa34154893d087e) (w 0x7cc5a687a1001a 0x2be40fa816f0216 0x226444e84af02b6 0x30445380390002)))) (q (q (q (w 0x7ce64782ee8183 0x1b34451888700d2 0x42c06081f50a52 0x444c88a702b6) (w 0x2d6421c428d8072 0x135c32b85750c7e 0x295c0d488a901b6 0x21e414c80590d8e)) (q (w 0x15944b687e1051a 0x1b34453888702de 0x14940ad81f50a52 0x36e060810b0072) (w 0x29ac34e8bd116f5 0x24f421f83c306e6 0x444c816f03e2 0x1e842c086cd169a))) (q (q (w 0x7d4060852901b6 0xe6085815b0072 0x19c2060c81b1c49 0x1a206dc3e1172e) (w 0x12dc5d441f18ab2 0xa360998a8b0ebe 0x2a941468dc905c5 0xd64154c2990cae)) (q (w 0x15944b681f110f2 0x22843b287970ff6 0xae601c8887114e 0x36c171c5370a41) (w 0x228c49d8a83096e 0x7c443c82a90572 0x161c08584e31516 0x227445088a7110e))))))) (q (q (q (q (q (q (w 0x1d943fd87cf0f2e 0x25b446b87710dca 0x27a206dc0390aca 0x323c4fb81a901da) (w 0x2284443858700d2 0x562034c543132a 0x11341be820b0602 0xa6469b8795087e)) (q (w 0x226446b878102b6 0x1a443c41598002 0x226457c84af02b2 0x228444e80db0002) (w 0x16240ad8887114e 0x258a034c0390216 0x14b451184a70272 0x117c27c85010a56))) (q (q (w 0x17e432a8b8681b7 0x212209cc1ff154a 0x1b1406d860307c6 0x80c44e810b00d2) (w 0x323c01c88a1110e 0x229c05c80a302b6 0x2bfc54940db913a 0x1a406d8e4516ea)) (q (w 0x56c647889d0216 0xdf463b40db8146 0x2a5c24d812f0256 0x265412a825903ae) (w 0x235c2a186e50f02 0x36c0008899095e 0x229c2c4815b191e 0x28c10182dd113a)))) (q (q (q (w 0x36e01c88a1110e 0x14627080510c09 0x2a0c25b8b5705c5 0x22a436288a31276) (w 0x163c2bb8051051a 0x1b94450888709c6 0x2a2c4d58a0911ae 0x2e605c87650f2e)) (q (w 0x1b840d4832505cd 0xffc2d38577178a 0x12842e0867b07f6 0x1e5c2808b890a56) (w 0x10fc2b2896d0eca 0xdcc46b87811a6e 0x221c36284f90f2a 0x34dc21f8ed91142))) (q (q (w 0x12bc46b878110f2 0x36c05c80011132 0x42c01c806902b6 0x1dd2095c8a7113a) (w 0x10fc09588a31a7a 0x444c84af1a6e 0x1a446b87810172 0x227401c88a70216)) (q (w 0x2e6366806981b6 0x19ba06dc5590145 0x22844fb81a9138e 0x21cc4ca8c8f110e) (w 0x161c36682290a86 0x4ae034803902b6 0x229c05181f31145 0x4fc29486cd110e))))) (q (q (q (q (w 0x36c00088990256 0x36e034810b02b6 0x18941ec816b04f1 0x1e4c20a87310a3e) (w 0x35d417d8dc90e16 0x1f4419e833f08e2 0xa4c2f88b611d82 0xa6436388a915c6)) (q (w 0x1a42ad810b09c6 0x21e445088a7110e 0x1dc43b287fb0f9e 0x15943f0896d11ae) (w 0x36c01c85430dce 0x2262095c0b91146 0x2fdc3a88501046e 0x17c444388490242))) (q (q (w 0x15f4247412f9152 0x14a402887ab09f6 0x4ac36388a9025e 0x1b9450480b91146) (w 0x1d9446b89ab0ff6 0x162444388a110f2 0x36c03480390216 0x13241be8de88173)) (q (w 0x9d403682eb0dae 0x1b0450e881f03be 0x1dbc3ea840b19f2 0x15dc247406d8f32) (w 0xdcc21f8bd109ea 0x4be25387951a6e 0x15d44508a0f00d9 0x1e043fd8951025e)))) (q (q (q (w 0x1e6446b87651406 0x228445488a30be2 0x1b343638887114e 0x21e4095813f0a52) (w 0x2e40b780011132 0x42c01c806901b6 0x10fc112406982b6 0x2e66fa887280db)) (q (w 0x1f3c25b84bd16a9 0x2a2c25b8b5481b7 0x42e20c893b1506 0x202425b84bd0f95) (w 0x1d943fd850713da 0x7fc2fc85da8257 0x5665408dba825f 0x1f220b5cb79103d))) (q (q (w 0x42c44e41d789f6 0x1e5c44f88a71146 0x1a41ac87650f9e 0x7c645486c70ba6) (w 0x14bc767806d03ad 0x221c3e481211092 0x26ac50485650fc2 0x22a451b88a10c0a)) (q (w 0xb6a036c06903e2 0x25ec35385010642 0x14414641d78cae 0x1b4453888703e3) (w 0x3ba0f9c7650f2e 0x22646dd88371b92 0x1a2c25784bd0982 0x144c19f85b30d1a)))))) (q (q (q (q (q (w 0x25ec35389510a2e 0x1fec3f78657110e 0x7cc64b40ef8eca 0x3724466887883e7) (w 0x12f444c85ff0ebe 0x1df40778b7d096e 0x1fbc41985ad0f9e 0x227c45182350eca)) (q (w 0x229c036865700d2 0x25642f4830281df 0x1f4441b8299052a 0x17f42ff843f05fe) (w 0xb5c42481d709f2 0x195c44387c90242 0x1d943fd87ef0f9e 0x227425385650fc2))) (q (q (w 0x8d441980ef0c0a 0x195c44f81f31146 0x1d943f788a700da 0x1014541406d80d2) (w 0x22620ebc41901df 0x3fc16141f388a6 0x82e280823683ff 0x21443942259506)) (q (w 0x235c3c68284810b 0x22a2081c5070206 0x1e5c44386c503e2 0x7c644e88a70eca) (w 0x246a114c7f50449 0x36e3b2893b01b6 0x226211ac4af12e1 0x228c72282350452)))) (q (q (q (w 0x229c443806d03e2 0x7ca0f8c89d0512 0x4844248529046e 0x1b430284e3110e) (w 0x7c41448069113e 0x235c3c0842a80db 0x259c2598a508243 0x136c087807900e6)) (q (w 0xf0a0f8c0011132 0x1e3428781f109ca 0x444c837b11ae 0xed43d18b4283e7) (w 0x1fbc0a583f30882 0x1ea446b878d0eca 0x2b7a114c7590fce 0x8a433881f10f46))) (q (q (w 0x1e343c087710f52 0x444c837b11ae 0xeec33881f08453 0x444c837b17f2) (w 0xd941ee8b5483e3 0x294400889d0846b 0x46259849502d2 0x9d600089671131)) (q (w 0x1dc40f882290afd 0x9d2114c8d70f1a 0x22645bf83bd0022 0x1b943b287cf0002) (w 0x52c2b287af0b5a 0x4646b878d07e6 0x127403980c707d1 0x1e043728169155a))))) (q (q (q (q (w 0x164409384f4818f 0x126c24e84a7087e 0x22640b7837b0a52 0x235c3c087710002) (w 0x2274257811c824f 0x52e0008899114e 0x4213cc06d00d2 0x14742d6822903e6)) (q (w 0x159436687af1146 0x226444d87c90242 0x32d413c889f114e 0x46034806d0002) (w 0x227a0f9ca370a39 0x7d40348011024e 0x4613c815b00da 0x1e40b3406d8d86))) (q (q (w 0x36e44cc822c824f 0x72c01182cc83eb 0x260411d83cb001a 0x72e2c08abb137a) (w 0x8a617486b91659 0x2a2116c4af10d5 0x15ea11dc1a91776 0x252c45042798eaa)) (q (w 0x7bc52480ba850b 0x168c3378bb10056 0xae5b389e91bb6 0xdf469b83d914e1) (w 0x1e043ca877506ea 0xbaa05dc04311ae 0x7be12b8c7f160a 0xb9c1488be7184d)))) (q (q (q (w 0xf141b88b670352 0xdc2154c5810796 0xae62c082c7169e 0x2f642dc84a90175) (w 0x235c2648771025a 0xb6e21f84fc8177 0x6cc270801313a1 0x246a171c5650f5e)) (q (w 0x97211ac41f046a 0xcf43d6425d897a 0x1e741734295852a 0xba62b2896d09c2) (w 0x8d2175c57d025d 0x2f6211ac7650f9e 0x1ce03981610086 0x16742ee86551cb1))) (q (q (w 0x282428084e709d2 0x195c09541619356 0x39a473687908257 0x26411942ef8d42) (w 0x2664a9894b067e 0x1064541837b1745 0x24ea119c4ad0952 0xf2c52542ff895e)) (q (w 0x2a1448d43018016 0x24ec47243039d2a 0x30439b84af0452 0x1eac6e48d748183) (w 0xb2431f833f0af6 0x1d0c14c85890cae 0x8a62b287e10a86 0xb262ae87210705)))))))) (q (q (q (q (q (q (w 0x2262182c6df0519 0x1cd218dc2250466 0x97442c84b7046a 0x1e0c3a18b0c846b) (w 0xdec05a83c2863f 0x15943d785430e86 0x13e428088508643 0x2fda191c45f01d6)) (q (w 0xca62f883258a36 0xd46457858f1131 0xd4e4238b731189 0x190c21f8d450dc1) (w 0x18e21aac5650fc2 0x1de44c14359896a 0x21ca1adc0e110e6 0x9240e641b98372))) (q (q (w 0x86e10d8872839b 0x21ca0e4c1c910e5 0x253443941bb8376 0x22e045887286cb) (w 0x882140c28110e5 0x92411142218492 0x86610c88728447 0x21ca0e3c1c710e5)) (q (w 0x21c43940898112 0x9861308872810f 0x21ca040c08110e5 0x9fc43941bd837a) (w 0x96e12d887284ff 0x921b3c7dd10e5 0x26fc43940258492 0xdde5f4887286d3)))) (q (q (q (w 0x21ca1c1c2491755 0x924626438791ce 0xe8e6168872871b 0x21ca1d3ccf510e5) (w 0x329c43943ad997e 0xed656e88728763 0x21ca1decd0110e5 0x33ec43943c7982a)) (q (w 0xf3669488728793 0x21ca1eccdb110e5 0x370c43943db9b6a 0xf8e6ec887287c3) (w 0x21ca1f3c2491aad 0x27f443943e993ae 0xfbe71d887287db 0x21ca1f9c70910e5))) (q (q (w 0xde443943fb9996 0xff6529887286f3 0x5a202c249151d 0x207443940178492) (w 0x10262438872880f 0x2452214cd1110e5 0x924420442d8492 0x10ce4018872885f)) (q (w 0x21d221ac81910e5 0x1be443944398492 0x113e6ea88728883 0x21ca22acc1710e5) (w 0x57c439425184a2 0x45608a887282bf 0x21ca108c21110e5 0x328c439405580aa))))) (q (q (q (q (w 0x11b6304887288d7 0x21ca238c77b10e5 0x372c439447b940e 0x11fe6ae887288fb) (w 0x21ca243c83510e5 0x33fc43944899316 0x12464ee8872891f 0x2a2224bcb6310e5)) (q (w 0x268c43944b38492 0x12e63788872896f 0x21ca25dca6f10e5 0x30dc43944bd8ed2) (w 0x131e6218872898b 0x21ca265ccbb10e5 0x293c43944cd9386 0x135666f887289a7))) (q (q (w 0x21ca26cc9a710e5 0x371c43944db970a 0x1396587887289bf 0x21ca123c24710e5) (w 0x1204439429b8536 0x139e5af88728903 0x21ca279cb6f10e5 0xb2c43944fd95b2)) (q (w 0x140e5df88728597 0x21ca0e2c1c510e5 0x46c43944838906 0x7460e888728237) (w 0x21ca287cbc310e5 0x9ec439402d805a 0x14464fc887284f7 0x307228ccbfd10e5)))) (q (q (q (w 0x2bd443942498492 0x9ae13588728a3f 0x21ca174c2e910e5 0x444c41f583ea) (w 0x1c0c64887fc8a63 0x27404d82568a67 0x14de033816c8137 0x5060a281410e95)) (q (w 0x30940fd833f064d 0x1d0c37387e105ee 0xa642a1856509e2 0x4e414887ac828b) (w 0x2745a04139867e 0x151e09c89528a8b 0x40b7881302d9 0x3654508800c8aa3))) (q (q (w 0xf3a2aec501169a 0x9961c1838d04ca 0x217a11dc3730475 0x331c29843cf8022) (w 0x391446b80db0f02 0x174c44f889d1146 0x36e36288a70d36 0x159411a87af1bf5)) (q (w 0x9bc12942358b5a 0x150c329899503f6 0x38f2129c1b10b5a 0x1204400456f8a92) (w 0x32d425789188ae7 0xb742b985a59132 0xb922b9c89d079e 0x169e0d885430e86)))))) (q (q (q (q (q (w 0xc9c03d82970db9 0x37240fd833f0aa6 0xa342b980750b4e 0x1d942a187970dce) (w 0x221c44f889d1152 0x9d444f40db81b6 0x227406d8531095e 0x6a458e40db914e)) (q (w 0x9d63cf82e083f7 0x1d943f7883317f6 0x16542bb85430e86 0x15943d785ad0362) (w 0xb864008898852f 0x15242b9c837096a 0x16ce0c8835a8b4f 0x227c2b7888b0ae6))) (q (q (w 0xb741e7848101b6 0x15be06d86cd1146 0x15ce2a1874300b1 0x94a2dac0eb1131) (w 0x221c44f81b10ae6 0x36a129c56f0ba6 0x229c12988a30d9a 0x227a129c6c301b7)) (q (w 0x1442a543218642 0x2a0c03989ed0a26 0x22a442f8e450266 0x174c44f889d1146) (w 0x24bc3b2879704a6 0x221c46b87710a86 0x27b411982e08a97 0x228c4548e451276)))) (q (q (q (w 0x1d943cb889f113a 0x94c2e988d70ee2 0xb8616e854b0902 0xb8444382990221) (w 0x226c77686a08a97 0x13d22b7c8a90a62 0xecc1e18b15087e 0x1dc444e88a311de)) (q (w 0x15bc1bd84f591ae 0x94c44f88870a62 0x2c4a2b9c54b0b0a 0x228c46b87710a6e) (w 0x15cc29bc89f113a 0x1b2c2a5853102de 0x16bc4be454b81b6 0xc8411288988ae7))) (q (q (w 0x1e5c44e854b1146 0x226a170c2e10eca 0xc864548e4513da 0x1b2c129889d05c2) (w 0xec29d42e181b6 0x12b42cc80c7035a 0x15542bb815d0abe 0x217c27a8b131722)) (q (w 0x1e5c44e88a31c8a 0x1e043b887650ff6 0x22a42b287af11ae 0x14c41bd8af90212) (w 0x31e44f868109c6 0x217c589807905a1 0x1dc4298889d1146 0x31c0d6c89b11ae))))) (q (q (q (w 0x152c129889f110e 0x1fda063c0db05c2 0x5bc129c35b089e 0x5bc29b80c685a3) (w 0x36c36582e10a62 0x217c16088a8818f 0x76401d42e1913a 0x3ac4023855f095a)) (q (w 0x227442f879500b2 0x1fec57c81090a62 0xa642a187430eca 0x1f2408188a8808f) (w 0x162c0b541039136 0xd6e0c7844e82d7 0x31e06d86c9018d 0x36e437845311b5))) (q (q (w 0x13d6063803910bd 0x20dc29bc4db0a91 0x13042a5c8490a93 0x391444d893b1016) (w 0x1556453889d1146 0x229c44e82ff1145 0x26922ccc89905ff 0x39c17381a906ce)) (w 0x150c29e8743106e 0x13d444388a70532 0x6041ad8b4689eb 0x6b7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761313),(2,63228026224727),(8,16644522015),(10,131952066838671),(11,126455045496879),(12,131952134054034),(18,8560329705972183662639),(19,41875002485992103823002945110197903393),(20,129208119910446),(21,2765619114076084127998559197473185428032135313),(22,833264898251276334),(23,131955825049759),(26,121510666362994),(27,136901748514995),(28,1117021915707818015),(29,63140865398117378243453527212329074712),(32,1414163272303001611),(35,4543650978053747954618348427730977),(36,170436315242534),(40,224854087565343),(42,1062978719843835950),(43,307044495029234029039094005815),(44,1396179110363324454),(45,1360118426701742121),(48,129207314276466),(49,111611974221965),(50,1080943082385825830),(52,136354945515551),(53,4169428061659701960721),(54,16980066335),(55,8486322008206633984042),(57,100955857984391784306040843),(58,463903200903553035),(64,79724190720046),(65,87420973473905),(66,79724190687278),(67,87420906364974),(68,87420772114478),(69,87420772081710),(71,648596970684858415),(72,326708295050078081655874518054824764432416),(73,851248505401106459),(74,132503030833198),(76,1432403508107330042181900375915180327583513747116402656373032150712337),(77,11142198237931459846161),(79,102815948431406),(80,1974392),(81,15503646766),(84,66527433523256),(85,103371422700298190545748056),(86,69521499733040088539127879),(87,102815948193838),(88,1504242962169978911),(89,1121523314097201198),(90,108210298300753607003660335),(91,72543814282076662012780625),(92,792727002435403815),(93,2292152473086532611699218925740046),(96,7140032177227444083076540836536352),(97,8782565635006407006921444039057414),(99,129208052826167),(101,9150666051479267237934),(102,708172733762614003680923615263),(107,972895731307823218),(109,623991298864189136050919759904),(110,85772108693537),(111,121508719665298),(119,479173073694554327207190252340259489832987),(120,129205166784558),(129,76170370253860636335538207),(133,7464798281412636652810498506235936),(134,87971601784977),(135,56630687907854),(136,126447528591407),(138,842272097036230702),(139,13872514559911175979096),(141,842265499832041518),(142,15435759703),(144,63228831555671),(147,157232310509575),(148,4243165518152532975645),(149,309521584070644009649404862496),(151,13356005718149585920045),(153,1585335794821341216),(156,940943842255763620476385353773),(157,282277532887434866873424109578),(159,86871888511009),(160,418867204294189085),(162,20771641892938202008934586470543843375),(163,4612167956919937654801),(165,136354878717985),(167,8855495628299160141870),(171,1288079525166833695),(172,1010270297844469834767580012637),(175,1058470169796780078),(176,5131915129939209256279175743225883),(177,126458199097358),(178,1288079523354763275),(179,157232310509582),(180,157232243359758),(181,1134992877668802592),(184,1121520566727778418),(185,8486511128607275089951),(186,9150666050926625734753),(187,86871620321313),(188,3579060207450853728281),(190,792727004046802990),(191,1085460978416574510),(192,123155772473377),(193,3947868971642803986461),(204,69521278372114504304230430),(206,1135039054003003480),(207,222104838832168),(214,8855446081554487238689),(219,108203325485551235583762519),(220,100616656707630),(221,92919940833326),(222,127004935774254),(223,1121499123834781831),(226,71032730817071915744944174),(227,127005875298350),(228,127004801294382),(229,9187537021628080119922),(230,819747502366441519),(231,47152719195987748139262007),(232,71032878246906565814698030),(233,1117019163707301985),(234,9150638968851158327395),(235,58492806847479776270408966346908098587),(242,136349643104326),(244,1058472921126355058),(245,1035947768780882007),(246,9298276025714439249980),(247,7464753769372479635635926917586958),(248,7018540703383674711204479551922202),(249,108207716346633456483983430),(250,70729023460508924260737070),(253,93468018196519),(255,1035946124077113441),(256,1630361895557537869),(259,1630361895557357579),(261,120410952581213),(263,1896135304252645464),(264,1085462628623540270),(265,119857236893723),(268,102815813951534),(269,129205167022126),(270,132503030603822),(272,837764100167647279),(273,1053936882281431087),(274,106393552768328251789287456),(276,571966081546338682240187719735),(278,986354845357891616),(280,114852565094406978030247963),(281,58492806419150407278871016666615701536),(282,2515318406800869495211766445293600),(283,120960977657970),(284,9298276008122253205596),(285,8522940745992001486887),(287,396184641297983586949361090574),(288,3925396716716939097659451161463684616784445471),(289,76170444040882567685316756),(291,8892366574258851520558),(292,71032952232041246001872943),(293,120410080518268),(294,3288653839),(295,8855473039376483287072),(296,76169300311219302474825774),(297,1008894288131899425),(298,1360113478899417102),(299,1360113478899384334),(300,1360112928808026126),(301,97318256042030),(302,544997683828957216),(303,8634058079942031892511),(304,94019452526638),(305,307045703955184262902547406880),(306,39050758172415139412622378898407079983),(307,96768432914478),(308,4169446102449846444119),(309,9187518980838405644334),(314,93700089475438910080737318),(316,3911169165219880075336),(317,8264938577274283081761),(318,614087777147908495059185827871),(319,97318121644078),(320,132503030800430),(321,225331384349017657608155389958),(322,11142887295272188502030),(324,119859249938463),(325,67706339863979995392180257),(326,15054128499943426236448),(329,37783101309035419481268255),(330,4612203991212367454255),(331,36574175471406391864254511),(333,76170849999845026569764896),(334,3800281511003024523295),(335,9187518983037898793074),(336,29319735037954830299922472),(337,71032915316054891789631602),(339,102816485367922),(340,767593857272220296835534569527),(342,102816619585650),(343,70730425570671311420907534),(344,102816350888050),(346,819754100241612915),(347,109412398879118454434881627),(348,8892389116448727433330),(349,8265132240304597991457),(350,123323420671523352180162585),(351,896375582989850704623424028763),(352,4612122915423958335519),(353,1035928528602734689),(354,7707625170669437038695704552898632),(355,1058472920723660914),(356,454635022699863378487843325293418296983624),(357,614088081851533394453029871662),(358,1058472919313989746),(359,1103484175300837491),(360,123155972997153),(361,1747449987975569480),(362,343045836792535510081774765780566616981618),(363,114856254893638867550675059),(365,120410079993939),(368,9298167906333402554400),(369,36574175471404191230189575),(370,170428060852262),(371,170427993702438),(372,6493501639416145510431),(373,896375582989850701324553248813),(374,136901614207129),(375,61479330391011064914006987279859900422),(383,1117024664016314400),(384,1058466323317743731),(385,623994323614131752908215287838),(386,871547571053319614282514890784),(387,1017933926738837618),(393,75263159303789047847223432),(394,8117553744529989263415),(395,136351858475160),(396,14698496083),(397,479173072335635364478863648536815962103840),(399,12655011426748204441625),(400,1135039062123225120),(401,7140022271288503356989156394541088),(402,14020088505352818483229),(403,1414163272303001642),(404,114852565058373787259985949),(405,940939013525403961419945697309),(406,94909310897861870236352559),(408,69823362131476081516896302),(417,12323136689149311533103),(418,4612231017210795745367),(420,3247018815222586793998),(424,58490616181380682658020269913045991449),(425,846827157241300861127171514455),(426,8080191877072380379178),(428,544998782669348889),(429,1008893738174758945),(430,819734300642762767),(431,1062978720179241074),(432,1288059732145463310),(433,1734183115005916078094),(434,1044962120431624238),(435,1058437182568620078),(436,1085494517078237230),(443,68613440138141325228826670),(444,1135036313881370670),(449,8670987639222432776239),(451,842273195205484590),(454,8523413684433464639535),(460,1053968771273375758),(462,76170591763471540606828700),(464,1058472920589369458),(465,1040428282355720238),(467,765704855117422638),(469,435805674616520401644369838214),(470,101716235460654),(471,9298240006267967348906),(472,87420973473838),(474,8670987648018592907310),(476,563013732679770189),(478,1085496717980573742),(479,4169428079252425007121),(480,4612203991214515216415),(481,5839142982),(483,1085460978416599086),(484,11812266030),(486,128104447197230),(487,16644522142),(492,792726452680319022),(493,1139539910891642926),(496,1085494518957285422),(497,1058470169058304046),(499,8707921672960638025775),(500,842269897073451054),(501,1540350933690376280),(502,8670811979043004538926),(503,842268247806033966),(504,1135030266030686301),(505,8080642274971020574766),(506,968361339180032089),(507,131951059410991),(509,1058470171943985198),(510,72845861012834956428271662),(513,183623811153990),(514,1035925232282550319),(515,846779543276372014),(516,846779545558073390),(520,12359863518272464486432),(522,224307956056145),(523,74962256289213461229142048),(532,1121523315976249390),(533,1540294301392265303),(534,1053945129088401455),(535,8633918475501684277295),(537,1040455773166034990),(538,1040428280677720110),(539,1558296054712647754),(540,8633846428353745231919),(541,131956429430928),(542,614085967374930066595136536608),(544,1044962121572474926),(547,1558295504352436235),(551,87971601719342),(552,1035886744274690095),(553,4206321569051258912799),(554,129205234262062),(555,118211795902578),(556,120410819158130),(558,563012083009675306),(559,120410953375858),(561,118211661160562),(562,120410684416114),(564,963886882650996851),(565,1139539913509019694),(566,9335137998015013806126),(568,8486322025807008301102),(573,1085494515199189038),(574,102816283713582),(575,1040432681274720302),(576,8671005642624014049326),(577,1085494515131858990),(579,72844680538322124657705006),(580,72544219921303899997298734),(581,72846340961464289342849070),(582,1053968764427460658),(583,132503232192558),(584,792726452881645614),(587,1040455770146414638),(588,188022394642514),(589,188022394642502),(590,188022327492678),(591,1657386792527667271),(592,1585320401323098192),(601,4685796232327918672633213068656687),(603,1040455770548789294),(604,8670811963649103380526),(605,102815008645166),(606,9298240006267967332398),(607,750222797004499309306321125382),(609,1117019166458962054),(610,9298217461877927280686),(611,1085494518957006894),(612,30238650351630),(613,123705729622062),(614,842273744961290286),(616,1540284404713701401),(617,9334894760748007702574),(618,824250549150687278),(619,123709622419609),(620,842267148361449518),(621,716158662683484206),(623,74962256293718159294316590),(624,2147737614),(626,1040424433326628910),(627,72846303838283764163731502),(629,53332488683552),(630,12765561280206010277919),(631,12987588814957059964960),(632,563016481593032760),(633,1040424983082360878),(634,9150643508734669021230),(638,118210050646062),(641,594282251772267059997515333678),(642,139103322202322),(644,8892393607402762928297),(645,104584702257691367991140371),(646,1540297598853333017),(647,87421711687726),(648,886441239125577300679326220334),(650,1837521980522823709),(652,1085458779393286190),(654,13208949747138566045766),(655,12282028078),(656,37480131907821365445066780),(658,129207717552333),(664,704545),(665,10662731543242737508390),(666,995374690136760351),(667,87421711753262),(668,74962256289213459215089696),(669,3758546994),(670,66524144877593),(671,100954161428939082754998286),(672,66528238829624),(673,432),(674,91277847348960285098778641),(675,517290349550174368700421426915617247027247),(676,87421710876696),(677,87414261645336),(678,37782510941179011878092831),(679,100948663637102303664816142),(680,819742553557581857),(681,463901001343385614),(682,614090803299848711256228085792),(683,12323506031602990973015),(684,3154378783),(686,1058466319694028893),(688,15089846496904746188806),(690,420),(691,63225878478903),(692,3357699280767576850446),(693,424),(694,100957481266341228285886534),(695,76170370127769742374002721),(696,517973337956999210),(697,279806186981668449480836743208),(704,129208120270962),(706,15436898419),(707,15705333875),(709,138548934877277),(710,34156139364758386114945066),(711,8338914727845095194738),(712,8302021240248908120221),(716,1117024664017354784),(718,63779392602162),(720,1035891143395065898),(722,126458199482465),(723,87420436422745),(729,123705729687598),(730,10671562838),(734,36271648864101102147436584),(735,563012083009683516),(743,132506587684998),(744,31736221446968253834412038),(746,76171477238698530349047922),(747,7748177509190992330807),(751,102815746908274),(755,1117016964952383602),(765,1504258905356886023),(769,138550948626493),(770,2147737626),(771,9150643533480057020530),(774,59380809293866),(779,1135037413930401981),(783,1058448728246247570),(790,43985163116575),(794,132506184548448),(795,623996741834566266351730892914),(796,4464630028179209642009),(797,134155586650226),(802,134705409581170),(803,76473708738656327737770163),(804,124808731189362),(805,100615985537169),(807,842271545871089778),(808,34155733486842573278617614),(820,136905641074802),(821,343),(822,103366643572850),(826,1017928977057505394),(828,124259512524914),(829,9298276030116244635762),(830,111834272426527470155358258),(835,76171477279255118197964914),(841,826975986097646090927729082438),(843,4612231007314721300560),(846,1058473471284658290),(848,37783175023969513712836634),(850,3383355),(854,76171477279255116050219122),(855,1117016967099867250),(864,563012083009781840),(872,213856219643910),(873,517972787932479526),(876,34456525915544702910005266),(877,222652312666118),(878,224851335921670),(879,224853617901608),(880,58830449360938),(881,1400676665629884454),(882,3514655),(883,3547451),(885,9334894775044209459368),(887,563012083009724464),(889,124259646742642),(890,96768164479022),(891,3383583),(895,4427475311459307946008),(896,63779392733266),(899,3318049),(901,218256548134952),(902,220455571390504),(903,216059672625224),(904,3187043),(905,13577884581334025592879),(907,3350823),(908,3186987),(910,17531121683048928624328710),(911,3350827),(916,1121520566459342962),(918,34155991687194967395319822),(919,1918682085339255078928),(922,213310893555784),(925,8486484121854327742506),(926,3023159),(927,129207784038539),(928,9150593986729276547159),(929,3547447),(930,9298276032309361516649),(932,986407080079966322),(935,13872496542762679066649),(936,10551929453568162258970),(937,563016481593065532),(940,3285347),(941,222656742391880),(942,8855491084563197567006),(943,224306009833544),(944,120410080436338),(945,563012083009323025),(946,413),(951,3481935),(952,3514703),(954,62128917282904),(958,113643491678320666228826199),(960,3514711),(963,8670992152169519997106),(964,12765583798204147130397),(965,950359589014364275),(966,3514715),(970,396364600662482975),(972,3473467),(973,4612194984015730008106),(976,120960977100914),(977,1824024375511933004),(978,47834259308575),(979,481941791085092944),(982,481918149437308975),(983,3449191),(984,13355929156955450859567),(985,563012083009585200),(988,36271648796553706417479720),(992,842273747646120104),(994,2974049),(996,119859249930267),(998,8633895941007986835498),(1000,13651153631026661179442),(1001,4612203994514123972650),(1002,3481969),(1003,100615985447050),(1005,1053962721878499375),(1008,3449203),(1010,1017933926738862194),(1013,109411956121223638827786285),(1016,118208171425926),(1017,1013431426891849943),(1019,123155504037921),(1020,58830046847058),(1024,14429708426),(1026,9335174021861613166706),(1029,3579078221850168524829),(1030,517972787932512298),(1032,517970588104065111),(1034,8264825971336050040848),(1035,8043483056850581782560),(1037,12987052816778924843040),(1042,26391433527334),(1044,9298240005718076661856),(1046,9298140877039728304144),(1052,1117015867252736089),(1057,31133049948863736691679246),(1058,1117015863091470423),(1061,76170222544830296958304288),(1062,1135018167241547869),(1063,2147737617),(1065,1585399016740061272),(1068,307045703955184262902547415072),(1069,819741997224288271),(1077,986341650614378528),(1080,500184299868538469886584078382),(1083,183632065593358),(1085,1099002568590942322),(1088,8634112154473709068347),(1089,13208337187767973240879),(1092,131947905646680),(1093,544997684231733304),(1095,1121520564580032626),(1099,563013732679901276),(1106,13356478657134496407594),(1111,12986944724889504055321),(1113,76171182126842491328790570),(1115,1121499123901980838),(1131,428),(1141,9298276030114096889970),(1143,1504264404458881094),(1145,11142342353119804121105),(1146,1837521980254511180),(1147,9150621011629736509529),(1148,9150666047626010296409),(1149,3449209),(1150,37783101309056312685330464),(1152,8671014676764995158130),(1154,1657386792527921249),(1155,563003285104230429),(1156,62129386676241),(1157,1053953923772194957),(1159,842274297670066290),(1160,129207784661197),(1161,3088695),(1165,53332488618016),(1166,106390084357094681826557981),(1167,3481959),(1168,871585959134110364018242494496),(1169,1099002566443196530),(1170,623996741244247920398138277975),(1171,846779546565165170),(1172,563003285641101341),(1173,309521584070576447957808676896),(1174,71334740879533037279838348),(1175,3547423),(1176,12986944724886282772497),(1177,11142297321521979711530),(1178,842274297670320242),(1179,1139534962686836850),(1180,118208171581585),(1181,62128917250080),(1182,71032915243979706371031154),(1183,129207314825355),(1184,842273747042107549),(1187,12618090910408166268998),(1188,1040440377856114857),(1191,108207494967663784778072111),(1194,10551974489564368805902),(1195,53332220182560),(1198,1017916332405334130),(1199,1139534963089514610),(1200,103914385932346),(1201,157233317150751),(1202,139100771729565),(1203,6912933975),(1204,9298176929482153582706),(1205,3514721),(1206,3449143),(1209,1085496717980688557),(1210,4243233054552609906714),(1212,1017933924859535474),(1215,3481903),(1216,1121520564311597170),(1218,3449175),(1219,6863017558367844589683),(1220,3247018815225808371782),(1222,138546586230899),(1223,544988887064903712),(1224,5111781309412621775474955117543538),(1225,94909975052706117683920943),(1226,3547439),(1229,9150593984536427307062),(1230,3579064714900986708000),(1231,3416445),(1232,87971601670190),(1234,87421443195014),(1236,8338910223695174844530),(1237,416),(1240,986405975736017011),(1241,8892371075658583056529),(1242,986405429805555859),(1244,2072696),(1245,1058472920119394418),(1246,1017933924591100018),(1248,2941271),(1250,31133049957870934872547345),(1252,1017928976990388338),(1254,1058448728984215667),(1255,3691397158),(1257,8634112177563386011744),(1260,188023401275474),(1261,13651153631026661310514),(1263,129206173802669),(1266,6494024117452704669832),(1267,10603585568),(1268,1040455773099180166),(1269,157232310509585),(1270,563003285842821152),(1271,12550873269),(1273,1918659564040838266886),(1274,13208332681419566800943),(1277,69823804902845404135489591),(1279,7748434218219788238904),(1281,3481963),(1284,3416427),(1286,1135043461982617789),(1287,120960977641586),(1289,1360173952038944806),(1290,9150580471538992431218),(1291,76171182131349937166835826),(1292,1585320401255899168),(1293,103366643867762),(1298,102816619511922),(1299,87971601719435),(1300,8634062632472007491699),(1301,14698561741),(1302,1121511768352768114),(1303,1843320),(1304,103915929870504),(1305,1058473471284396146),(1306,123705729622155),(1307,128658296430691),(1308,123709890486414),(1309,842273197286113395),(1310,119311374540934),(1312,129207382008013),(1315,123709756686493),(1317,986405979695497331),(1318,14429905034),(1320,27506272503542194532073478),(1322,121510464929906),(1324,109412398870107955571154991),(1325,563003285842837578),(1327,127007620407462),(1328,117658348617867),(1330,12282175626),(1331,13356005721448725102666),(1332,1017931725836279922),(1334,1585329197751664672),(1337,1008889886998716448),(1339,12765709902292852490266),(1340,1013413832088191132),(1343,9335110974215608688754),(1344,13577312604388663763017),(1345,1585329197751697440),(1347,1058472920454586482),(1349,1585333595798052896),(1350,238047421792287),(1352,75264635327072511286788210),(1354,544988887400505424),(1355,157233317142554),(1356,9298240006267967332491),(1357,129204025581643),(1362,14020088509751536082989),(1363,118761685926023),(1364,10604372000),(1365,12618617908535617060951),(1366,157232243359751),(1367,131956428898385),(1369,1058466322378367123),(1372,8338910223695779127410),(1374,8671010163816297185394),(1375,1040424433863508106),(1376,563008783400542234),(1377,1044962122311344342),(1378,1053962723757473906),(1380,1121530463204606041),(1381,1053967122072944819),(1382,14429708342),(1384,508963388580306958),(1386,235850613473294),(1392,3357699280217485934598),(1393,9298276037814301646908),(1395,9298240005717674393659),(1396,12013617286),(1397,3210111812980367835146),(1398,100615985381510),(1399,12282224778),(1400,9298280538664613544106),(1401,170435509936178),(1403,7342497225312351914061631659786246),(1404,123155906756641),(1408,4612231017210728374301),(1411,14765744211),(1412,720663361352769670),(1413,963886882651021427),(1416,871585958027008451779867836448),(1417,12322934004627232448526),(1419,8302025743848803926161),(1420,27506272508045244336586758),(1422,93469629595694),(1423,1053962719194071154),(1424,120960977658003),(1425,13577366650333239771233),(1426,14765744203),(1427,227051298873361),(1428,931039717331005828323848421448),(1430,1080983763846643793),(1432,50032745693198),(1433,14020088509751939129436),(1434,911200040096166688525550100510),(1437,12987016787981905887309),(1438,1121523315976626377),(1443,123155772538913),(1444,76171182131347190468673708),(1445,15906463915),(1446,129207382007947),(1447,1085496717980950733),(1448,581886831267435274867204833414),(1449,13355960682153648021546),(1454,58830449500202),(1456,114852565094406983399596124),(1458,53332219731985),(1459,127008761258150),(1461,68312352552513622515007602),(1464,86871284777103),(1466,1117015858729320480),(1467,129205234262155),(1476,121510733349021),(1477,1540284404713799705),(1478,136903762043084),(1479,1121523315976511686),(1480,12987070831177098764368),(1481,136903761952921),(1482,9150666047623862616096),(1484,8634062632476369567859),(1485,1540287703315832914),(1486,130306826453197),(1487,4612231017210728636476),(1488,1135026959375073312),(1491,87421711753358),(1494,1396172513092231215),(1495,10551929453568162258958),(1496,120410080870557),(1499,111230030490288337657135151),(1500,36272091640008665385730100),(1504,1396148323769171987),(1507,62129386946608),(1508,7626493056676983223126425174900808),(1509,2535585957496460517387498265133062),(1510,50029926801427),(1511,563012082338103325),(1513,13577920662914648899632),(1515,1540294300586934359),(1516,1504264404458881038),(1518,1396182408629633049),(1521,7261716727097430492021553269448794),(1522,14160683078),(1523,14161338506),(1525,132501755527201),(1526,837769593967050778),(1527,129205167079563),(1528,9150404803109803728950),(1530,8338914727844826472562),(1535,103916399558813),(1539,5906292818),(1540,12550840490),(1541,14563336274),(1543,309521583406466637507410010138),(1544,139100771664029),(1545,767592345856524664549379858479),(1548,91277847448039477437923375),(1551,9298194903193631940710),(1552,123705729720462),(1553,5111771402567208072658962749751389),(1555,124258908258418),(1562,103366643679391),(1566,1135011021960126620),(1576,1135039063399309484),(1577,15503999111),(1579,111829918476942290041921591),(1584,9298240006267967594698),(1585,9298240006267967332522),(1587,139102919409821),(1590,117659959230603),(1591,129205167079470),(1594,11585118260682304167978),(1597,86871082655759),(1598,1035946675981140177),(1603,123155906691105),(1605,1085496717980573866),(1606,12322888965331752443921),(1607,10603585551),(1609,8486511163792654278743),(1611,1974368),(1612,128657559011466),(1613,139100771688618),(1614,1139539913509134509),(1616,96768433111086),(1620,100616522227758),(1623,127008760971335),(1626,15436791879),(1627,1134992874514653275),(1635,1540297599927197783),(1638,2039932),(1643,224308023312483),(1645,1540297598853234713),(1646,1139513520800653469),(1648,1053962723757547658),(1649,15705268371),(1650,127006882013353),(1656,2072672),(1659,134154512908402),(1660,123709286916241),(1665,129758144512139),(1666,13577348635934797389872),(1668,132505379938449),(1670,13355929156955920621615),(1675,1058466322579603590),(1682,7895918098815776399390),(1687,1135030265493815389),(1688,8117490741968861659293),(1691,1540279456911474719),(1697,1135033558256771143),(1700,2039904),(1702,13356577678601401155626),(1705,1058472370967634059),(1706,13356005721448725102683),(1712,1053967119656853683),(1714,9298240006267967209642),(1715,14697603155),(1719,13208413754460270772262),(1722,1396179110363332663),(1723,139100771754162),(1726,828762948898177171),(1729,1008926170479853643),(1733,8486322015903215378464),(1735,12322888959833321889823),(1738,10738720903),(1744,102816485187731),(1747,109412398870107956040917039),(1753,1824026575072108616),(1757,1837537373954220104),(1758,6936682920978861400204),(1762,87421711687819),(1764,1842038771873669164),(1769,1666447868389384290),(1774,11437526291494759424041),(1787,13577366650333239771184),(1792,1823983689688825871),(1796,11585037196439035723823),(1797,11142315338119512449041),(1799,1058470167984726155),(1800,100615582728326),(1809,1135009922515615900),(1811,27202970889757340920266758),(1813,14020088509750865256508),(1817,9150233632238566301712),(1822,136351656902713),(1823,1040455772226789511),(1826,16106922065),(1827,9664061455),(1845,9298212975316300472413),(1849,297137952068374072137322389544),(1851,98967926169768),(1858,1080990361923018823),(1864,1058470170803527819),(1871,111225787635561995961163824),(1875,716158662213771398),(1878,12617998483),(1880,1396146674501828639),(1883,842273747645841542),(1885,13355929156954108542991),(1886,9298212923639857995875),(1891,119857237205085),(1895,139102919475357),(1897,14429708312),(1900,123155906789409),(1901,87971601727626),(1911,1117010917302984761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227449c83f509dd 0x226c722880a89df 0x3bbc2b345b99092 0x217c16e82ff1132) (w 0x159e44380c70072 0x1f4444d843f148d 0x174c36388a90452 0x1f8445385670532)) (q (w 0x172606388870aca 0x1f442808b071135 0x1b1c4548239039e 0x1f8445385670532) (w 0x73e2e488870aca 0x13e411cc43f0931 0x41f545678a5e 0x21240a088888b93))) (q (q (w 0x172e298889d095e 0x51645486570289 0x12bc2e485cb0ace 0xa6429885d3113a) (w 0xc522b3c8d70f02 0x195c114889b05ae 0x1fec2b386c71152 0x174c44388a70d4a)) (q (w 0x73c06384f50b12 0x195c3a78ed2839f 0x1a943f786c51152 0x1b140a24229910e) (w 0x174c1148899095e 0x221c0e784f50b12 0x31c01c885f114e 0x1b340e74145913a)))) (q (q (q (w 0x6bc1734145828a 0xb9439e8622839f 0x9b42f785ab11f2 0x340c34e89fb0352) (w 0x38f4251836707c6 0x3d4075893d001a 0x217c2c080cb05ba 0x8a60638039028a)) (q (w 0xa3c16bc18f18d9 0x34c0068b511c1e 0x6f40d38607126e 0x1b14065846b13d2) (w 0x8a445343158b02 0x217c36386c5062a 0x51416e80c70072 0x2a1c07a84b28453))) (q (q (w 0x1b1417f43158b02 0xc541f1c89906cf 0x51401c885f0452 0xe32235c2dd018e) (w 0x12ce073849b06e6 0x27a2235c6c708d5 0x3d40d3860717ce 0xef426383e1001a)) (q (w 0x1abc0f443bd8b02 0xef406586cf001a 0x2e821dec58106f2 0x226444e84af10d6) (w 0xacc35644f5862a 0x170423280250346 0x160416382b90d0e 0x9601c885f077a))))) (q (q (q (q (w 0xe442f84f50779 0x11ac16e80c7028a 0x2f9c5b342b9914e 0x2d341c183c506e2) (w 0x94343846505aa 0xc5415c81e9058e 0xe442f846b077a 0x51416e80c70b02)) (q (w 0x15043a182748573 0x16ac51942758a86 0x160413a80a90352 0x1e042598e3c84eb) (w 0x227425788d704ea 0xe442f8275914e 0xae411485810a62 0x1b1c0a282dd018e))) (q (q (w 0x14c42c082748453 0xe442f8229077a 0x51416e80c70572 0xb545a68eda84eb) (w 0xb1c012868708ca 0x4114827503d2 0x51442f82b902de 0x9606382dd0072)) (q (w 0x9201cce45115d 0x2a0c44e41458d86 0x26d461187650f2e 0x3433b80c91146) (w 0x2cf45c6843306e2 0xb8444342298002 0x2e3c5594275828a 0x12dc201800d06e6)))) (q (q (q (w 0x180c287828f155e 0x9d44438299064e 0x1b246b2842903f2 0x1b9c44c8145018e) (w 0x9446b87710a86 0xcec013837084eb 0x314c019889d001a 0x3645c9811f064e)) (q (w 0x2be476c82990622 0x5bc1688887190e 0x7e42a186e704ea 0x69c11485e50766) (w 0x18641f38d030852 0x940a286c91aca 0x190a013c911018e 0x15943f082990632))) (q (q (w 0x15dc2f188870067 0x1a642cd84a481b3 0x190c1798655087e 0x15dc14c8d750c7e) (w 0x15943f085430e86 0x945c68027110e 0x178c019411f818e 0x7ec17340338aee)) (q (w 0x22744518bd900ce 0xa6401985eb0766 0x1dc42a18743110e 0x323c5ec41fb91ae) (w 0x17ac1d9889d1146 0x235c3b888870066 0x23bc24a8a6c8067 0x1d943cb889d1146)))))) (q (q (q (q (q (w 0xa6432188d70ee2 0x1dd2114c5650fc2 0x228c2ae88ef092a 0x190c114816f113a) (w 0x17ac1d988870532 0x7ec01983010442 0x235c2b287710fc2 0x47c44c80270aee)) (q (w 0x9436481450c32 0x9c06c85ea8067 0x221a06cc033078a 0x15943f086430532) (w 0x15dc06c8b9d087e 0x2272013c033004e 0x3660a280338642 0x152208fc1450add))) (q (q (w 0x1a8422482131716 0x1e0444e88a91136 0x47c29881fb91ae 0x9c0a280d9110e) (w 0x22a4177889a8427 0x15943a187e1039e 0x221c14c85310a86 0x174c10980d90443)) (q (w 0x9c0a280c70b12 0x15b2013c0250d92 0x84e3b3875f0726 0x226432184ad04f1) (w 0x217c27c8801087e 0x145c5a6821300a2 0x11d43b887e10a02 0x24ec46b85651236)))) (q (q (q (w 0x227445488a31c8a 0xa6427185890ba6 0x3640a280c7110e 0x36ea06cc0250d92) (w 0x7640da803b0e2e 0x164758837d06ea 0x2be442f80470212 0x22a444e853105a2)) (q (w 0x1d0c3b287fb0532 0x7845e341b58a86 0x12c429d803b03ba 0x2e443fd8775095a) (w 0x2c2a01dc7650f2e 0x140427c8243090a 0x9c0d286810076 0xa6444e800102de))) (q (q (w 0x14c444381451152 0x23d2013c02501b2 0x222409286dd0bfa 0x21245f680410d56) (w 0x73c01386030b16 0x1d0c3738b91036a 0x1d942a187970ff6 0x22a44518e450532)) (q (w 0x162416e8887113a 0x14c40a280250d02 0x9436480c701b2 0x221c0fd811e804f) (w 0x9c06c8531028a 0x31c2c485d30442 0x1b2c01380d9028a 0xb0444c4027804a))))) (q (q (q (q (w 0x39142a6889b0a06 0x217c443889d1152 0x31c01380250d86 0x20da01dc9e705ba) (w 0x226442484b1174e 0xa6c5e7893b00c2 0x227445488a30066 0x3662328c268083)) (q (w 0x31c01286c30081 0xb32020c03b004e 0xdcc27c8b4d17ce 0x2e4425686930a02) (w 0x24ec0998a8313da 0x22a44518e450066 0x1dc43b287970ba6 0xc5444c889d11ae))) (q (q (w 0x9c361803b0082 0x1b2c16e80c7004a 0x18641f3403b804a 0xb1c1548c608083) (w 0x150c3a185810d86 0x47e01280c7004e 0x29dc3ba84ad15c1 0x1f2428384ed155a)) (q (w 0x24bc3c6811f1136 0x2274451854311ae 0x1b0c45488870a62 0x47e42f80250076) (w 0x3422780e10fed 0x1b0c08f837918a6 0x9c06380250b02 0x94365803b02de)))) (q (q (q (w 0x4961e58c60823f 0x171412481a10081 0x4941c183c506e2 0x1062c086c3058e) (w 0xacc1b781a51691 0x160449e89a908ce 0x240058264824b 0x47c0208581024a)) (q (w 0x94361803b0002 0x1b2401382dd018e 0x1b0c1e74025804a 0x1440ac8a82804f) (w 0x228c42f88a10be2 0x1e5c44f889d1152 0x9c01dc7650f9e 0x1bfa020c025110e))) (q (q (w 0x1d0c02c8eb103b2 0x197c42f82990a86 0x26ac5048657025e 0x15943f085790c7e) (w 0x9c45440c78532 0x221c57c8109018e 0x9402088a1113e 0x246c6b386428083)) (q (w 0x1f8444e8e45146e 0x42c46940c78aca 0x1e5c46488dd11be 0x31a085c7650f9e) (w 0x31e01288870532 0x10406386c30aa9 0xecc16d40c7910e 0x28dc5338a830c86))))))) (q (q (q (q (q (q (w 0x227445488a31142 0x15943f087650f2e 0x9408fc9ab1412 0xcc06388870532) (w 0xec40b640c7818e 0x19f2092c16f19c6 0xa6400085650fc2 0x1040638887024a)) (q (w 0x31e3638041804a 0x1d7c20a85af0d81 0x299c32e83b700a2 0x217c4508a371102) (w 0xb7444f88a91146 0x221c01289ab1412 0x9dc2b94145818e 0x10743b183b70d82))) (q (q (w 0x4bc533865f0cba 0x228451b8881103e 0x282444f88a91146 0x51402084cb1356) (w 0x221c01280c705ba 0x226c15b88a08083 0x51644f88a91146 0x11340ed81b313e5)) (q (w 0x190c32f86d30b26 0x220465a812f040e 0x227c45488a1146e 0x26ac50487af05ba) (w 0x221c2b287e10532 0x1040008531018e 0x18746864041804a 0x228451b894f1832)))) (q (q (q (w 0x221c16e889f1146 0x15943d78543132a 0x10401289ab1412 0x29b41fa88988083) (w 0x1e5c451889d05fe 0x217c063c8a70eca 0x1b0c02080690d8e 0x4a4092889a825f)) (q (w 0x20dc29b88490282 0x1a4453885f0a7a 0x14c44438299004a 0x4a6020812f0d86) (w 0x2a0c028839b1b75 0x1e5c44e890514da 0x1b2c45187650f9e 0x228442f85f10022))) (q (q (w 0x221c09488a91146 0x22bc41b4141804a 0xca44248e450a6e 0xa6c450889d1132) (w 0x4a402088a91146 0x943b287fb0f2e 0x180a0acc8870282 0x229c571853d0a92)) (q (w 0x6ce3658129004a 0x56444382990282 0x6a465780468283 0x217c00880590d02) (w 0x942a187430b0e 0x221c09480411152 0x1a442f40478282 0x10602386cb0082))))) (q (q (q (q (w 0xb4444382990365 0x42020c1410082 0x228442f8293199a 0x9402088871146) (w 0x207c2138bb6808f 0x9c415040599146 0x2264377813314da 0x1e5c44e80591272)) (q (w 0x264c02387650f9e 0xcfc14a85430dce 0x4bc45482990f5a 0x9444388a11146) (w 0x13dc44d40698082 0x1f4428084e9087e 0x28bc094c3b316c2 0x25d42f885dd00d2))) (q (q (w 0x228c45088a90406 0x15943f087650ff6 0x9402089ab1412 0x1a609788870532) (w 0x54c24280d508d1 0x1cd206ac52f1d9e 0x2cec36886590722 0x4d462b8947152a)) (q (w 0x35444d813702c2 0x1e5c257853d106e 0x1f8446b87810eca 0x26e467882990aca) (w 0x60c0e7833b1092 0xa6410189750f5a 0x1d0c44388a31142 0x5bc01280410a86)))) (q (q (q (w 0x4be03485310002 0x61209ac4490ff1 0x67c09bc4d10e0e 0xedc5c881df0f72) (w 0x14c472289050dde 0x16404b88a30be2 0x1e043b287cf0f2e 0x229c6a4815b11ae)) (q (w 0x17c419f85dd0252 0x25d43d68183052a 0x11c45482990406 0x1fec44388a31142) (w 0x28242b287e10eca 0x1a401280411356 0x11dc3324041825e 0x2122023c89709d6))) (q (q (w 0x226c21f85370f12 0x13042c789c9106e 0x229c13188591132 0x217c34d889f113a) (w 0x160c020888705ba 0x9400888d70f1a 0x16d471e40699146 0x2274453829704c6)) (q (w 0x10434d82dd113e 0x44034885f110e 0x16e2034c14b1146 0x221c02084ef0646) (w 0x227446b896b079e 0x217a094c599114e 0x5060b7812f84a6 0x1faa0a9c0110252)))))) (q (q (q (q (q (w 0x1c14388870b0afa 0x9cc70541598e06 0x17741db852082c3 0x15a0d9c2030f62) (w 0x16dc23c81b30be6 0x26ac50480a90a82 0xbdc0ac818480af 0x58402b805b05fa)) (q (w 0x150c4ca813d0eea 0x228410189ab1412 0x2274257869b0b12 0x187434540578a62) (w 0x15dc32a88251a1a 0x27fc6138cf705be 0x26ac50487650fde 0x60c11c82910406))) (q (q (w 0x227425780571092 0x228446b87810a62 0x444438153114e 0x94094804100d2) (w 0x1b3c02bc6c31146 0x1a62c7828880b7 0x15c443815b0075 0x39141a8403b804a)) (q (w 0x217c29b88370066 0x1fec19488490076 0xb742c187650f2e 0x228445188870082) (w 0x227402b88a9004a 0x144c1cd875e8077 0x2a0c591813300a2 0x228445188871276)))) (q (q (q (w 0x1f3c3cb889d1152 0x4a601280570eca 0xa6c41b80391131 0x2124094885f0a6e) (w 0x1d943cb87fb0652 0x9445088a3110e 0xec44e80571152 0xcf419f872e8073)) (q (w 0x1b043d985bf0b62 0x1e5201dc5630abe 0x221c0bd803b196a 0x227445488a11146) (w 0x15c01c80010a62 0x47201dc89f004a 0x217c29b88370962 0xca442485310076))) (q (q (w 0x221c01c87650ff6 0x22a444e80251142 0x16f201dc8a300ae 0x12b42df833d067e) (w 0x1ee208ec5310abe 0x4743ca84a10a2e 0x1bbc5918b9103be 0x16c34088871c8a)) (q (w 0x227445488a11146 0x1d943e787970a62 0x162401280570072 0xe40b7812f0076) (w 0x36cc3f380468073 0x9c4137819f0e1a 0x1b9c2c68a8118ea 0x1d942a1879b0f9e))))) (q (q (q (q (w 0x16c3408041113e 0x15c45485f1113a 0x221c01c82031146 0x2ec201dc0251142) (w 0x141c6d9889b071e 0x21241d987e7008e 0x31d42ee87a90eb2 0x1b9c504857d0652)) (q (w 0x150c4d5879b0ff6 0x162410185f10eca 0x1a0444380410076 0x9445088a300b6) (w 0xe444e80571152 0x67c1c081368077 0xfc138826f13e6 0x6c42a9858d1782))) (q (q (w 0x1e042a187430a62 0x11cc5dc403f91ae 0x127c6d988971676 0x6142588b8b09a2) (w 0xfc2be87a90e0e 0xca463a85dd012e 0x1b9c3c08a0900b2 0x1e6c3cb87cf0ff6)) (q (w 0x150c46b89ab0526 0x80c01d85310eca 0x22a444e85f10072 0x221c02088a31142) (w 0x16c340802500ae 0x3201dc6c70073 0x2b9c01fc9a119c6 0x940c8853701ce)))) (q (q (q (w 0x169a023c039110e 0xcac424818d1342 0x12d444c858f1136 0x11c41b8e3d1116) (w 0x221c0208583113e 0x22a445088a30072 0x1fec008885f114e 0x1e342a186e70eca)) (q (w 0x11e01282dd11ae 0x2124195803f1135 0x22840c8853701ce 0x8ec66d403f90be) (w 0x38f45ee84b500af 0x226401fc03f106e 0x1e043c680470536 0x235c3fd87430dce))) (q (q (w 0x229c42f87650a86 0xe444382dd0022 0x1b2c01d88a9004a 0x1b2c01c405b8072) (w 0x22a2094c3cf023b 0x228c450885f0526 0x2edc6828098825f 0x17c410183f7103e)) (q (w 0x1abc0738b088133 0xa5c2a341378322 0x296444d81371c7a 0x369c2bb80998132) (w 0xe402088a71152 0x1fec3e7856b0252 0x26ac5048543132a 0xec3b288a11146)))))))) (q (q (q (q (q (q (q (w 0x16c44382dd004a 0x1b2c1e7405b823a 0x1d0c373803e823b 0x150c3c0878d0ff6) (w 0x11c45388d70eca 0xe444382dd1152 0x9401d805b0a62 0xe4365812902b6)) (q (w 0xb7404c88a6808f 0x1d943fd87cf0ad6 0x369c2bb8543132a 0x1b2c4d58a091146) (w 0x228401d88a9025e 0x11c01c88870082 0xee3628039804a 0x106453898d0919))) (q (q (w 0x9401d88870532 0xe2023c0390d92 0xb8444c405b8d92 0x160c16e885f00d2) (w 0x221c012803b008e 0x152a034c0390d9a 0x2e8444d84c10656 0x163c2d240999152)) (q (w 0x11c2c182dd0132 0x150c37387650ff6 0x1a444388d70f1a 0x28401d80251142) (w 0xe43668039113a 0x220c03d85d080d3 0x4e444c8bc100ea 0x1fec2c182dd0b1e)))) (q (q (q (w 0x15943d787430eca 0x265460c89ab1412 0x150c3738c750362 0x228410185531152) (w 0x9401d889f110e 0x226a023c04700d2 0x221c450804708a2 0x16c0a5802500d2)) (q (w 0x207a023c0390d9a 0x206c2c5841b0a1e 0x1d943cb889d16ea 0xa6c44c803f114e) (w 0x221c454885f114e 0x1d0c3fd8011008e 0x1e343c085430dce 0x9401d876511ae))) (q (q (w 0x2a94182405b85ba 0x1e5c14c86571bba 0x31d43a187650ff6 0x221c2a186e70406) (w 0xb92034c03b1152 0x4e436f8dc90356 0x26ac50487430ff6 0x150c373820318ea)) (q (w 0x1a43b28797051a 0x325c01d88a9110e 0x9401c88a1114e 0x440a0405b80b6) (w 0x221c45488a7007e 0x1fec008804705ba 0x150c37387430eca 0xec46b878d0f02))))) (q (q (q (q (w 0xfe02d8531004a 0x614351809d1529 0xf438385dd050a 0x2a944f9819f0086) (w 0x3143d68ddd039e 0x195c3e88b010c72 0x1fec00889750532 0x1f843a189950eca)) (q (w 0x31d44d58a090aca 0x1b9c01f88a10406 0x22a444380250a86 0x229c44e84af0076) (w 0x2092034c05b0a62 0xbec0d580a903be 0x1c44175870a80eb 0x126a03dc7030e0a))) (q (q (w 0x19840cf875b0722 0x2a5435485f90bee 0x1fec1a0851b064a 0x31d446b87810eca) (w 0x12bc03a85430dce 0x15c5ee40998406 0x1e042a1874305fa 0x335c370405791ae)) (q (w 0x13ec09c83b30dbe 0x1a5c54a889b0a02 0x26402b81850a8a 0x12bc034807500f6) (w 0x1fec0238589113a 0x26ac50489950eca 0x229c008805b0a62 0xfc450820318ea)))) (q (q (q (w 0x221c01285430dce 0xe4366803b1152 0x221a008c0390d92 0x5d2012c89d0206) (w 0xfaa01cc89d01f2 0x4443c403b8962 0x9045268898807f 0x138c3cb87710f02)) (q (w 0x941fd86a511ae 0x217c44e8585113e 0x174c44380291146 0xc6a012c03f004e) (w 0x1d9449d876f0f2e 0x221c27185d30f32 0xa444f889d1146 0x22741908025007e))) (q (q (w 0x36ea012c9e7004e 0x22a42f88a8100a2 0x1a943e7891b00da 0x228445180a3113e) (w 0x22744f3885f1c8a 0x960128887007e 0x92013c0111599 0x20da014c03f01fa)) (q (w 0xfc49d84b101d2 0x228c0148899004a 0x2dac55e4025913a 0x165a014c5810396) (w 0x1f3c48f8627049a 0x15ac2d6841d15a2 0x229c40f8cb50d4a 0x11e44c8887113e)))))) (q (q (q (q (q (w 0x132c01f83cf01fa 0x226a028c3cf004a 0x235c3c0889f0856 0x1b2c02888a280b7) (w 0x4740124051804a 0x3cc51387d680d3 0x242440f406d8326 0x227c45385ad00da)) (q (w 0x1a402880251146 0x14601286cb007e 0x7ba034c03f0146 0xfdc03ac81f1c8e) (w 0xf3c01f802500da 0x1f5446b877100a2 0x228c034856b12fe 0xf3a012c0250d96))) (q (q (w 0xe600888790072 0xe2028c0e90fed 0x4443c83cf00da 0xe400080468073) (w 0x3cc7534039804a 0x1a60748b46808f 0xf3c023c0f9008e 0x1b4008802510f2)) (q (w 0x1ee0088879079e 0x1f544bf876f00e9 0xe405183f70ad6 0x228c03d801110f2) (w 0x1d604085108073 0x1b0c298889f06f6 0x3b42b5891f1c22 0x2be400888790072)))) (q (q (q (w 0x2b244b3407b804a 0xbc44c385ab059e 0x1b4c2bc81a90b26 0x2be4187807b1142) (w 0x227c2b5891f06f6 0x9443c80390a62 0x1d4006407b8022 0x2be407686c301c6)) (q (w 0x344c081f480eb 0x1d42c18af901da 0x14c41bd856b123e 0x940088879113e) (w 0x21e457c807b01c6 0x1d601c8011004a 0x1ee00b84050515 0x5c03d8067047d))) (q (q (w 0x227c1bd816f0352 0x391431640178a62 0xdec03a885f113a 0x1b2c0128531113e) (w 0x1b2c64340758072 0x358203dc0250072 0x38c00681a70912 0x3b44f4827b04fe)) (q (w 0x40e3826b08fe 0x2be4187807b00ea 0xe4008802510f2 0x226c1d98a4a8133) (w 0x2274647815717b2 0x1dbc443800110be 0x228c2b588d70dca 0x2be407180250132))))) (q (q (q (q (w 0x276008802510f2 0x27400080e30051 0x1ec03a8af901da 0xe4008802510f2) (w 0x2e242e28a908053 0x36f415d832d0226 0x1f1c3738e090676 0x15dc32486451a1a)) (q (w 0x221c4508af91db2 0x3402989e90522 0xc3c00082f101c6 0x22842f880ed0132) (w 0x27436188a90052 0x1ec45180751db2 0xe4008887915f2 0x19545994053804a))) (q (q (w 0x171426e85010d32 0x226c1d98bb109f6 0x28244cf8a590bba 0x14c0d48a130e4a) (w 0xa445082030be2 0x22a404c830f110e 0x228c03a8ed90d86 0x4443c8af900f6)) (q (w 0xe436580250072 0x21e402380508053 0xe401486cb0022 0x135428c4025804a) (w 0xe636280248053 0xb0a023c6cd0049 0x4cc15e40298052 0x9436483ce80a7)))) (q (q (q (w 0x20e4435889c80eb 0x106c4c7407b9132 0x27646f88270133 0x21e4325804700a1) (w 0x207a023c0750022 0x14644e88371262 0x28641d842b107d 0x2a627f80d11495)) (q (w 0x1d943cb864b00a1 0xfc07480fd1132 0x9c03a403f80ea 0x227448e88a8804f) (w 0x3164248051914e 0x1d943cb80271132 0x227a013c03f0072 0x20e44354039998e))) (q (q (w 0x943668026807f 0x1d40348047004f 0x1b34008802710f2 0x4601286c9004a) (w 0x1aec5904025863a 0x43c44c800d066e 0xfec02a81d100ce 0x86c2c285ed0766)) (q (w 0x2451d40278022 0x161410d84bd004e 0x227a013c89f0022 0x3b6458e81a9046a) (w 0x228c453889d00c2 0x86c2e9869b1822 0x35bc44f40478022 0x229c0308b1d0352))))))) (q (q (q (q (q (q (w 0x11c25e85771146 0x9c10d856b123e 0x2c9c3e740278022 0x321c40f826d0c4e) (w 0x13541f68ca11c8a 0x227444f85ad02ea 0x9c451885f114e 0x12f2013c0110436)) (q (w 0x4401385850d86 0x4403080f0804f 0x10041b04027804e 0x217c51b85a10a3a) (w 0x150c49788a710f2 0x42c023c56b123e 0x2d2c32340698d36 0x319c4b2852f1d9e))) (q (q (w 0x1a203ac011069e 0x3b62034c1f9004e 0x822034c06900ea 0x188428a822f0e3e) (w 0x9742d68a8317a6 0x3914023884900e6 0x228c42f889d113e 0x1d943e78797114e)) (q (w 0x15ac3b78543125e 0x3b6408580251db2 0x1a6c0348c11008f 0x23a2034c011004e) (w 0x1d647188d90fa6 0x40e46388290ae1 0x1b82034c0690d9d 0x2a0c2bc8501164a)))) (q (q (q (w 0x44e3b2879711b6 0xce41c3878b1931 0x236a08ec0111812 0x40c46441298af2) (w 0x4be15280108207 0x4209bc2a70021 0x85c0084139868e 0x54e10f80108283)) (q (w 0x420abc21b0021 0xccc00841598c9e 0x58619b801082b7 0x420bdc3350021) (w 0xce40084183869e 0x636012820c830b 0x420d5c0250411 0x27c00841b3855a))) (q (q (w 0x6d610c8010813f 0x420e3c2b10021 0xcbc00841cb8556 0x74610a8010839f) (w 0x420ecc34d0021 0x944b041db8696 0x78633a801083bb 0x420f7c7870021)) (q (w 0x177c00841f586ee 0x80e402801083f7 0x42103cc630021 0xe1c0084209911e) (w 0x84e012871c841b 0x4210acc350021 0x2bc0084217876a 0x8664f78010815f))))) (q (q (q (q (w 0x4210dc7c10021 0x248c008421f90e2 0x8a649380108443 0x42117c9350021) (w 0x354c00842358c6e 0x8ee1ed80108473 0x4211fcd770021 0x257c008424192ba)) (q (w 0x9364b480108487 0x42129cda10021 0xfa4008426392f2 0x9ae0128e2684cb) (w 0x4209dc0250275 0x2ffc008427187de 0x9d62ea801084e7 0x4213bc4070021))) (q (q (w 0x102400842799436 0xa16711801084f7 0x42144c42d0021 0x3a44008428b885e) (w 0xa4e5128010851f 0x4214ac4550021 0x31bc008429797de 0x57e0af80108533)) (q (w 0x4208ac1150021 0x154008429b9282 0xa86236801080ab 0x42152c7db0021) (w 0x2ddc00842a7939a 0xaae23e80108553 0x42156c9650021 0xa7c00842b1993a)))) (q (q (q (w 0xace45b8010853f 0x4201bc0370021 0x3ab400842b7890e 0xaf651d80108573) (w 0x42160c0250db1 0x326c00842c792e6 0xb565348010859f 0x4216dca7f0021)) (q (w 0x12ec00842dd8972 0xb8625e801085bf 0x42175c4c50021 0x179c00842ef9572) (w 0xbf6604801085e3 0x42182c4cd0021 0x134c008430f99ba 0xc5648780108623))) (q (q (w 0x4218cc4d90021 0x13f40084247848e 0xb2e16580108637 0x4218ec3310021) (w 0x714008414f829e 0xc8e75b8010838b 0x420dfc1bf0021 0x187c008411b8236)) (q (w 0x3c60788010864b 0x42061c0250185 0x1bac00840cd819a 0xca650b8010864f) (w 0x2bda195ca990021 0x19b40084025804a 0xcb601388a08023 0x13ea034c6c300d1)))))) (q (q (q (q (q (w 0x2a0c1d9832f8a02 0x1e5c08985f10bba 0x228c2b58a030eca 0x9c19680690206) (w 0xecc125406983f2 0x3b6444f880d0fa6 0x7e403488a31142 0x39143124069804e)) (q (w 0x1d943e785f5044e 0x1a408e41138426 0x56406c4069804e 0x8b413e40d98632) (w 0x2264271885f113a 0x9f613f84908497 0x1a40da8ac50495 0x8cc469432d804e))) (q (q (w 0x8cc2f88eba8467 0x10fc1e18e851a86 0x138c5d781731932 0x150c49787650f2e) (w 0x217c2b58a030ede 0x22640fc889d10f2 0xcb436181b5158a 0x22720b9c069004e)) (q (w 0x228c3b28797044a 0x894361824a844b 0x19c05c422580d2 0x19fc37984f88173) (w 0x8ce3f2887b08be 0x1d240d383a50625 0x2e341b881db0292 0x1c08080df073a)))) (q (q (q (w 0x58456282371456 0x1f94119817108be 0x1a4013858317ea 0xb9a06fc22502e6) (w 0x1d0c4978baf0172 0x228437788a28173 0x5c61368c3d03ba 0x5c442f80b910f1)) (q (w 0x22640b081850522 0x114c46340b98a86 0x226427180b910ca 0x9c0b9822501be) (w 0x2f9464c40b980d2 0x52c05c40df86f6 0x17340dd81f68297 0xecc3b08bb1001a))) (q (q (w 0x17c42b58a030bba 0x228c176827f0062 0x22a409f8af9190e 0x27c0da81a70d86) (w 0xc610488a103f2 0x76c0d383a7020d 0x4fc643816103f6 0x40a582090062)) (q (w 0x9c2c180690172 0x6d407f8a288063 0x255a034c1750012 0x2e620c80ed1072) (w 0x228c0ba8069158a 0x29344564069836a 0x232446381b5036e 0x20f20a5c56b123e))))) (q (q (q (q (w 0x3b421f88ad0a1a 0x26f40f0800d158a 0x233c46b87810296 0x228c013858300d2) (w 0x255a034c1b50062 0x3b41d38839155e 0xc9a0a5c17501fe 0xcec0a58ae303b2)) (q (w 0x28dc321414b82b6 0x15943f08c99087e 0x5d4003814b0522 0x2e40ba414b913a) (w 0x3b442240b99146 0x231c00688ad1736 0x10fc46b87810172 0x26f40f082ab060e))) (q (q (w 0x160c034814b0366 0xaca034c0270062 0x205205cc30d0372 0x18c27584270756) (w 0x13fc697884b1132 0x40c0cd825b04c2 0x38c07b8d7d01a2 0x69c184823f04a6)) (q (w 0x6fc18c8323137a 0x160c0fc809f036a 0x1a405c80271146 0x52e0c280638062) (w 0x86c14882cf023d 0x52c03180270172 0x5f208fc03100d2 0x3411e8ca90036)))) (q (q (q (w 0x8a44c082ab06ae 0x47c0d98203137a 0x1a405c80630536 0x18e01880270b06) (w 0x1a676c82ad0d9d 0x229c03481b70365 0x15ac48f88a11146 0xc4031889f0a62)) (q (w 0x3b418c4027804e 0x9c05c829b01c6 0xc40318af91db2 0x12bc4ec88d8804f) (w 0xf62018c8990932 0x4e40d382810036 0x55c64c8461001a 0x18e123817b036a))) (q (q (w 0x1d4a05cc21d02d5 0xcec45388a90b16 0x1e0401886c500c6 0x227464c843f11ae) (w 0x55c0da802702f6 0x2274335803080c7 0x18c1838c27087e 0x2362031c1570b06)) (q (w 0x3af446d40e383aa 0x190c36280e30cae 0x10fc2b2859d0fc2 0x6d40ab80271932) (w 0x208a08fc0630522 0x21fc43288c7138a 0x10fc44c866b0062 0x9ec13e8c99158a))))))))) (q (q (q (q (q (q (q (q (w 0x18c0e7811f02b2 0x2272018c157036a 0x52405e40638172 0xbaa05cc357029a) (w 0x79c05c8d090a56 0x123c0d384f91942 0xaf417e8b7101a6 0x61405cc0f1052a)) (q (w 0x9c12385850542 0x8e416e40bd8062 0x123c0d38ca10376 0x91c05e8185026e) (w 0xc408e8031004e 0x47e1f98106817b 0x69c65081bb001a 0x61409b81c7091e))) (q (q (w 0x9c1238031017a 0xa6405c82dc8063 0x8ec1fe83c7010a 0x55c57c8ed9190e) (w 0x326205cc027048e 0x1f8445486571ba6 0x2f62bc85650d8a 0x321c44f83fd01bd)) (q (w 0x14c405c8af91db2 0x9a018c0270062 0x712018c0310d92 0xa6414982b70b0a) (w 0x3fc18c40b982ae 0x242e740df81ee 0x2e40da80df1452 0x274c4ed88d081bf)))) (q (q (q (w 0x61465084d50522 0x1f8436280df114e 0x37e05c86c90aca 0x1b140d9824111d5) (w 0x4e403141498d92 0x6140bd8e770d8a 0x37c04a82810436 0x18e05c85830292)) (q (w 0x321c44f83fd0179 0x229c4508af91db2 0x160c364814900c6 0x9e01880270172) (w 0x280c0fc88a51141 0x161410b80318ad6 0x11a031c027041a 0x85c03181610306))) (q (q (w 0x1614013869b041a 0x15ac5018144808f 0x161402382e100c7 0xcec0b04047804e) (w 0x2e67638a82812b 0x2f63b287970306 0x216406fc1d70c09 0x24bc44d885f113e)) (q (w 0x1dc43b287970a86 0x9c451869b11ae 0x37c4614047808e 0x11c471886d172a) (w 0x235c49787970ee2 0x11e01385430eca 0x227c44d82691145 0x9c02385311142))))) (q (q (q (q (w 0x228a023c89d02ae 0x9c0c18ed9017a 0x1b3c44e804702c2 0x7e40ab88b2808f) (w 0x23545a988be817b 0x516106821681bf 0x24bc20c80ef1275 0x1dc43b287970a86)) (q (w 0x1b0c02340ef91ae 0x5265e68024808f 0x89c39a87190355 0x17c437785131502) (w 0x4cc54180730fa6 0x24bc45f88bb117a 0x1d943e787970a86 0xca099c8d70ee2))) (q (q (w 0x3c2023c027008e 0x227a0a5c16700ce 0x11e0238027035a 0x52a0a2c5850289) (w 0x52e42f8543125e 0x5fc1e3808505b9 0x55c0a2814b190e 0x229a0a5c047004e)) (q (w 0x1b1402340398072 0x49c0b28560829b 0x229c44d828d0c0a 0x1e5c2a1892f1152) (w 0x9c0a6885f0eca 0x53602386c9113a 0x57436481f1119d 0x43c3b8878d0ac6)))) (q (q (q (w 0xdec1dd88d70f2a 0x227c44d87a710be 0x53429888791142 0x11e01380470296) (w 0x161410b873f01e1 0x11c0ab8293004e 0x230c0ff8be28297 0x536451856b123e)) (q (w 0x2d4c0398bcd0225 0x235c3b88543125e 0x3c451856b1406 0x12bc164411382ea) (w 0x93c1dd8a830832 0x1dc43cb825d0226 0x44e3b288a311ae 0x44c07180730291))) (q (q (w 0x235c3b88543125e 0x3c451856b1406 0x217c039c14d02ea 0x2a0a071c69b0216) (w 0x38c18180731cd6 0x1ce45187650f2e 0x228444f81b7114d 0x247c45180730a62)) (q (w 0x27445840738ad6 0x208404c88aa813b 0xb4c22287f88133 0x2f3436e86d10ebe) (w 0x26450c81651516 0x1e5c2a1892f013a 0x34940cc40998eca 0xa400780ff0132)))))) (q (q (q (q (q (w 0x229c0148c870586 0x52c023802700e6 0x1e41bf8b30801f 0x14c45e68165004a) (w 0x23244e98d830242 0x3c43288c71172 0x150c2b5892f1406 0x32007c0270296)) (q (w 0xbbc07f80f7060a 0x9c0a58583001e 0x1b24170400f808e 0x6fc18c40298d86) (w 0x4cc4624073813e 0x1e4077860480f3 0x9c45186c30606 0x1e600785850052))) (q (q (w 0xeec2bc85fb0049 0x3c3648078804b 0xdec22487a480f3 0x14c444f889b10be) (w 0x280c0b280248133 0x2f342b586e50ee2 0x231c45c88c911ae 0xa404c807910ca)) (q (w 0x9600780270b0a 0xa4a014c1b30531 0x160c17780f700e6 0x3c01280270052) (w 0x33c15e400f808e 0x55c013c299004b 0x11e18d83e28053 0xa41068b991931)))) (q (q (q (w 0x2382014c00f0636 0xd4a039c8df0256 0x1fe452d83f10a6e 0x226c22480730776) (w 0x226402380c10c36 0x15943b28797130a 0x22e2023c31b028a 0x11c039c8c70856)) (q (w 0xa444c8565130a 0x2262023c00f0636 0x4d203cc31b03d6 0x226403c87410abe) (w 0xc6c0a280471142 0x2614039800f0052 0xc6c44c80290aca 0x22c0784029801e))) (q (q (w 0x229a023c48105ba 0xc6c44c886b095e 0x494039c89d001e 0x1e6014800f008e) (w 0x39c41c8cb50935 0xc6c46b87811132 0x229c763881a8133 0xa444c80990622)) (q (w 0xc6c3b2879700f2 0x2e82014c89d001e 0x38418c4099895e 0x226404c88a6813b) (w 0x3c03c831b0052 0x1e641c84ea8053 0x3c16880291139 0x22c04483228053))))) (q (q (q (q (w 0x1c0204cc0f10532 0x112440885930d06 0x15ac1778579123e 0xdec45c85831192) (w 0x233c04c88ad118e 0x3c18d807303a6 0xa600782d10052 0x15427c86bb15e1)) (q (w 0xbf42c2878b02be 0x55c0238299052a 0xc6202ac00f0052 0x15408e807399c6) (w 0x62436182508133 0x338c18c8105030a 0x30613b831b02da 0x56423283190309))) (q (q (w 0x26406080891932 0x26602a800f0052 0x22641e180ad10d5 0x1c0738c99087e) (w 0x3c18d80550132 0x5140234055913a 0x26625881ea808f 0x2ba4050809d0309)) (q (w 0x26446b8781041a 0x3c18d889900aa 0x22426d82508133 0x38418c89a902b2) (w 0x34461340898636 0x1b0c0448105038e 0xc6c014809904ee 0x3c02a80470b06)))) (q (q (q (w 0x13ac2878cb6808f 0x2c4405b8aaf165a 0x1e5c07386c90d86 0x22640148765008e) (w 0x227402a800f0636 0x2bba023c00f05a2 0xdc0c24055836a 0x11c007802900aa)) (q (w 0x55c6708318801f 0x1b1c3668ae28053 0x3264069817b0676 0x3c10681570632) (w 0x29e43c58a46808f 0xbf40b0818502be 0x16140078047023a 0xd543e88128808f))) (q (q (w 0x2b8c19d817b0522 0x15943f088a100ea 0x326421f86c70d9a 0x2415e81f902ae) (w 0x11e007820d008e 0xb7202ac523141d 0x2a9c33d8583127e 0x117c11b85050fe6)) (q (w 0x291a03ac00f00aa 0x123c17582e10c92 0xb7400e8ca1047a 0xa5417e86c70472) (w 0x3c0ab80f10532 0x2260da80d8803b 0x99c58e81e3034d 0x11c204cc2fd015e))))))) (q (q (q (q (q (q (w 0x14a453c8c3d0342 0xbf404c804d09f6 0x1dbc2ab409d830a 0x1b1c04e82768143) (w 0x160c04481fb001a 0x2260078047003a 0x5ec056ca0d0c75 0x74363858300aa)) (q (w 0x36a057c047001e 0x1a0c59940b78be2 0x1d1427d8501058a 0x188c1d983d7072e) (w 0x126405b85dd0c4a 0x1e0450188a31142 0x235c2b587cf0ff6 0x1b3413684e30eca))) (q (q (w 0x2bc09b81a707b2 0x27c0fc8c99087e 0x7404480070d8e 0x3c02380751132) (w 0x11e5d78878800f 0x262003caa9000d 0x3a003c0071552 0x1f4c45e40898d8e)) (q (w 0x307a057c8bb118a 0x2bc45f40b796a6 0x1cec05b80de815f 0x280c0fc80af1142) (w 0x22436681450ad6 0x2b8a057c00f000e 0x5140448095812a 0x3c36680af000e)))) (q (q (q (w 0x2de10f87cc815f 0x30a060c137047d 0x6a437a40c3824e 0x3665d780c300ce) (w 0x36443e80b71109 0xc6416a88a31132 0x6d40ab83d303f2 0x2b60e780ac816f)) (q (w 0x235c37283c9016d 0x55c2c180890a86 0x183205bc007015e 0x21a443788630eba) (w 0x227c74f88a881b3 0x1d943e788a3114e 0x36405b826d1142 0x55c0fc80070112))) (q (q (w 0x217a05bc00f0d9a 0x614148887905d2 0x31f42ba40db816e 0x6c08084cf032e) (w 0x28437e40df806a 0x37c44c885f019a 0x30f40d3887904fe 0xb8432480db047a)) (q (w 0x1c00780f10d8e 0x5840c282fd03f6 0x84a050c0af016e 0x18346828bcd044e) (w 0x22840b282e30be2 0x1f3c44d889f1152 0x228c46b86e50eca 0x284363885f10f2))))) (q (q (q (q (w 0x1b344538007001e 0x32d428e4007801e 0x1b3436383ae8143 0x55c0078585052a) (w 0x1cfc10b401d803a 0x15ac48f80a0815f 0x2de37182e68143 0x15dc36680010141)) (q (w 0x3c45380f1015e 0x7ca00ec01d000e 0x1b3400088a7196a 0x1c007856b123e) (w 0x34c41e840a1803a 0x15d2057c1b5015a 0x2741e883e51816 0x1b1c21f80af02c2))) (q (q (w 0x1542948a4709f6 0x160c298816f001e 0x1c050801d027e 0x2be2ab8530813b) (w 0x27c18c827d034d 0x2640338398819b 0x26a409b80af019a 0x27446b877105e2)) (q (w 0x1c000800f0d9a 0x1e050801d0b06 0x19c1ae8af302f9 0x762a1874309c2) (w 0x1e00786cb000d 0x20dc4538cb519b5 0x235c3c085b3013b 0x1c007831b1132)))) (q (q (q (w 0x22a2003c00f0d96 0x228444d88491582 0xc8c2c2873e8143 0x147c07882990526) (w 0xa2057c157000e 0x36e00381b501fe 0x61414886c70081 0x106007807501b6)) (q (w 0x9d2039c0af00e5 0x22403980091452 0x1042c18007036a 0x13404c4073815e) (w 0x6140e58a4b1452 0x2bc02080730526 0x3fc0034041800e 0x1cc07b831880e7))) (q (q (w 0xc41774073800e 0x1040398583000e 0x18c1494031815e 0x2bc02080310112) (w 0x1b3400786cb000e 0x1d8c40f4007801e 0x3534450400f9152 0x1c06583188063)) (q (w 0x18e14c80418b0e 0xa426f8067055d 0xab40d381bd0b32 0x6d404f8007047e) (w 0x217c03180090b0e 0xa6419d8ae30532 0x1b1c571406382f6 0x18c039c2990676)))))) (q (q (q (q (q (w 0x22a422e889a80c7 0x18c0bd40759142 0x1a4039817a80c7 0x6c1e6406380c6) (w 0xc64034c38906ca 0x1ac467b859908c6 0x1b3c11f81a702f6 0x1ce003809f00c6)) (q (w 0x15dc2b58a030061 0xc2044c8a30196 0x22418c82f10aee 0x7e42b58a031146) (w 0x1cc00386c70532 0x7e4018407380c6 0x15dc14c856b1406 0x4fc09c82ad11d6))) (q (q (w 0x18c03988a302f6 0x55c0204063830a 0xdcc29f8cf08083 0x6f426f85a900ce) (w 0x34c0978c99034e 0x6d404f80070082 0x55c46b87710b0e 0x228c64c807480e7)) (q (w 0x7e4039804101a6 0x1060ab8063036a 0x1b1c06c884f103d 0x1b1c03a40738b32) (w 0x1a40398c871146 0x32c06686491932 0x56409b81c704f6 0x55c0da81cf0082)))) (q (q (q (w 0x106031800703f2 0x92034c1231135 0x69a012c0630082 0x217a039c2cf05fa) (w 0x9940318291003a 0x1c65081c9001a 0x1040b0823d03f6 0xabc42f401d804a)) (q (w 0x19c36383110113 0x7c006804d1596 0x2640fd83a319ca 0x740d38497029e) (w 0x1c0128063026e 0x3c45140af8082 0x9b413f80af1142 0x53c00e81a70746))) (q (q (w 0x1040128063026e 0x7c083400f800e 0x76c0d383a319ca 0x2640078001027e) (w 0x940fd813702c2 0x3e00380630082 0x212444e87971239 0x765d786f71152)) (q (w 0x22742c584af1255 0x10cc51440259152 0x161c0da80070632 0xffc1e1404182ae) (w 0x233c474890709c2 0x2124012806390da 0xf840d381390676 0x226404f81570b0e))))) (q (q (q (q (w 0x10fc02084610d9a 0x3c0038c990d8a 0x7b2012c157036a 0x5ec19d80250272) (w 0x161c36283e1034e 0x27c003800f02ae 0x22745cf889a804b 0x1a405040af9152)) (q (w 0x217a034c85f1092 0x131c18c40a184be 0x161c1f081a7025e 0x9404f8007001e) (w 0x94c0d3402582ae 0x87421a83e10632 0x943668ed9190e 0x1c0ab809f0b0e))) (q (q (w 0x9e0138025801e 0xcec0d381db03d9 0x11ec039816105fa 0x51c44e4073823a) (w 0x2284454881f1136 0x1c012807281a7 0x22a2012c00f004e 0x28543d040278142)) (q (w 0xdcc1e1407388ca 0x19c0fa863106ca 0x7636286cd003a 0x22144cd892910fd) (w 0x1b3408d8849003a 0x7644c885f0d8a 0x286241801f06d1 0x46c00e80631091)))) (q (q (q (w 0x226418c80ad0142 0x2b1458f843f08b2 0x1c36286cd1932 0x5ec0ab81b5001e) (w 0x17c496401d804a 0x14642e086290c5e 0x115c18c81c90882 0x4e416c8cf708c6)) (q (w 0x17e0da809f000e 0xc5c31980a70915 0x28341b780e50c2e 0x23418c846319ee) (w 0x120c2e182810142 0x1b1401a805f034e 0x5ec04f800f000e 0x55c0da83d3004a))) (q (q (w 0x17e30b8632806b 0x2841c5836b14be 0x6f42e1828106d2 0xd40348139034e) (w 0x1c362817b003a 0x7604f8157001e 0x73c0ac80a104f5 0x226a01ac1b5000e)) (q (w 0x23ac58f857716ba 0x22846438139019a 0xd40bd801d027e 0x1b340fc8157036a) (w 0x7600780250d8a 0x7240ac811f0111 0x76c650835f027e 0x69c2478067048a)))))))) (q (q (q (q (q (w 0x58417e81850132 0x1b3400e847b03f6 0x28c003800f004a 0x23d4414400f800e) (w 0x741ff8620803b 0x1814009803d0dba 0x1b9402383c30932 0x1d943e788d70f02)) (q (w 0x4c59a88648027 0x16ac2e2837107aa 0x1d943e7800f000e 0x4c56186988027) (w 0xa421f845b1132 0x2fc0da8c991146 0xb6410c86cb047e 0x69c18c812f02f6))) (q (q (w 0x1c00785870852 0x1812009c157013e 0x2f448d8b2d0246 0x212400983f101b2) (w 0x8fc0fc86cb04a6 0x10a40d38319025e 0x1c00781570b0e 0x37dc45f4013813e)) (q (w 0xf0c22488bd118a 0x16ac1b987650f9e 0x16a4020889904da 0x72421984b70b46) (w 0x1c00786c30012 0x3b6200ec1570b0e 0x10a40d386cb04a6 0x27c00381570b0e)))) (q (q (q (w 0x7418c8013001e 0xaf406781848027 0x83457440138026 0x38ac44e401d8532) (w 0x11bc32a813b0126 0x129c1e1802d0d32 0x1e543a88067007a 0x21e427086e50ff6)) (q (w 0xcec36588d70eca 0xa644c802590be 0x7dc37a80a502a1 0x217a016c27f00ba) (w 0xdc4064802d01a6 0xe1467b8a2d0cd2 0x1b2c3618a5508c6 0x3c2e381bd0166))) (q (q (w 0x4f4014402d800e 0xf4c016809f06ae 0x9dc0ac8357163e 0x4c0a786c30632) (w 0xdcc2e381bd036a 0x3c04f81a70166 0x940bd4029800e 0x20b2012c8990c92)) (q (w 0x235c48d86e513d6 0xb6557885f1166 0x1924012813d0509 0x9f41c4802d1932) (w 0x6f42e383730052 0x6d40d384290166 0x1b2c36181f9013e 0x1c009814f001e))))) (q (w 0x2e3452a83f8804b 0xeb43228699147a 0x185421480b30b8e 0x58436181db04e6) (w 0x20421d8045009a 0x2640c281590d96 0x29800e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(2,63228026224727),(3,1884206),(7,16644292654),(8,12617670770),(9,1080963976731189294),(10,131952066838671),(11,4665508856455966841008003641368609),(12,131952134054034),(14,1058445976983724078),(18,72542264602462532533600288),(19,9298212975319790280791),(20,616566683747138179403625676846),(21,2765619114076084127998559197473185428032135313),(23,131955825049759),(24,13356577745122257289258),(25,1135039062526869536),(27,16711606451),(28,1540367427438387287),(29,103371201321300480488038425),(31,614085967412084793758184038432),(36,170436315242534),(40,106394770402116375717085213),(41,15054128499941815091225),(42,123709756711026),(43,8522940745993075220505),(44,111230030490288337657274415),(45,126458467868759),(47,623994626214584615929455812784),(48,129207314276466),(50,1080943082385825830),(53,4169428061659701960721),(54,123707340349585),(55,8486322008206633984042),(57,9150571452794127147122),(58,1135035763588472874),(60,74961665921305920362217504),(61,9150593987287354376224),(64,79724190720046),(65,87420973473905),(66,79724190687278),(67,87420906364974),(69,87420772081710),(71,648596970684858415),(72,326708295050078081655874518054824764432416),(74,9298276037814302097523),(76,11409670190),(77,11142198237931459846161),(78,12618689965583120924759),(79,11611234350),(80,1085494515131801646),(81,15503646766),(84,120410886193267),(85,103371422700298190545748056),(87,9298167939321033547836),(88,1504242962169978911),(89,1121523314097201198),(90,108210298300753607003660335),(91,3837386691972967055398),(92,12987489698379782168608),(93,2292152473086532611699218925740046),(96,16980025458),(97,1072142516423491256261112234015),(98,106394770402116380348047392),(99,1117024664016904224),(101,9150666051479267237934),(102,810741950969946158),(106,626463856463079548295373332595),(107,972895731307823218),(110,85772108693537),(120,15771746350),(129,623994323983120713863026966570),(134,87971601784977),(135,56630687907854),(136,126447528591407),(138,98966717947950),(139,13872514559911175979096),(142,8634062614881431871534),(155,12148170866),(156,12685058205),(159,86871888511009),(160,15772000427),(167,1080993118688264238),(169,15771984011),(171,15771983918),(172,98415552807026),(176,1540266),(177,126458199097358),(179,157232310509582),(180,157232243359758),(187,86871620321313),(188,3579060207450853728281),(189,1540274),(192,123155772473377),(193,16980091037),(194,1458346),(198,1342130966025822218),(206,1135039054003003480),(207,222104838832168),(217,12282388594),(218,11476754478),(222,127004935774254),(228,127004801294382),(229,12282388627),(230,819747502366441519),(232,11611234443),(237,12684992669),(242,136349643104326),(244,1058472921126355058),(245,1035947768780882007),(246,9298276025714439249980),(247,1058470721700380850),(250,8375614537016328380462),(253,11409711218),(256,1630361895557537869),(259,1135039063265132714),(260,136904365744242),(261,120410952581213),(263,1896135304252645464),(264,1085462628623540270),(266,12617777311),(269,100617327837352),(272,134155586691186),(273,1053936882281431087),(278,986354845357891616),(279,101167352037490),(280,114852565094406978030247963),(282,76171477274725678100848754),(289,139103388999794),(292,71032952232041246001872943),(294,1135031363327942770),(297,12147990675),(298,1360113478899417102),(299,1360113478899384334),(300,1360112928808026126),(305,124259511984242),(309,3320540048901900681222),(312,95117487751214),(313,12684951709),(315,103363086532654),(316,12617965682),(317,103365368234030),(320,132503030800430),(321,225331384349017657608155389958),(322,138550546153628),(324,128654806958127),(325,1053918188100534319),(327,129207784521867),(329,12282314866),(331,15772041355),(333,100616723824797),(334,3800281511003024523295),(335,1121523313090568306),(337,71032915316054891789631602),(338,128657558495279),(339,129204831215731),(340,15772123275),(344,139103993348269),(346,819754100241612915),(348,1540243),(349,8265132240304597991457),(350,100066967830643),(351,896375582989850704623424028763),(352,4206091864026900660242),(355,132506923581613),(357,74961924031618763497300014),(358,1058472919313989746),(359,16979959978),(362,124259243548786),(363,7896026207201227055243),(365,1139539913844285554),(367,10671448110),(370,170428060852262),(371,170427993702438),(375,1017933376915955826),(376,136354609651826),(382,1482922),(383,1117024664016314400),(384,1058466323317743731),(391,139098959634589),(392,1139497026381037614),(394,101167351783538),(396,94018043166766),(397,14429708334),(398,8523359626942741372974),(399,12655011426748204441625),(400,1135039062123225120),(402,129204093247634),(404,9298240006268302483570),(405,1135039063265132683),(407,14698496093),(417,12323136689149311533103),(418,4612231017210795745367),(420,3247018815222586793998),(428,544998782669348889),(429,1008893738174758945),(433,1734183115005916078094),(435,1139547060199677984),(436,1085494517078237230),(454,8523413684433464639535),(464,1058472920589369458),(471,9298240006267967348906),(476,563013732679770189),(478,76171477279255114640408622),(479,4169428079252425007121),(480,4612203991214515216415),(481,5839142982),(504,1135030266030686301),(506,968361339180032089),(507,131951059410991),(520,12359863518272464486432),(522,224307956056145),(523,74962256289213461229142048),(532,1121523315976249390),(539,1558296054712647754),(540,8633846428353745231919),(541,131956429430928),(542,614085967374930066595136536608),(547,1558295504352436235),(556,120410819158130),(559,120410953375858),(589,188022394642502),(590,188022327492678),(607,750222797004499309306321125382),(609,1117019166458962054),(612,30238650351630),(619,123709622419609),(626,1040424433326628910),(627,72846303838283764163731502),(629,53332488683552),(632,563016481593032760),(633,1040424983082360878),(642,139103322202322),(644,8892393607402762928297),(645,104584702257691367991140371),(646,1540297598853333017),(658,129207717552333),(664,704545),(665,10662731543242737508390),(666,995374690136760351),(668,74962256289213459215089696),(669,3758546994),(673,432),(679,100948663637102303664816142),(680,819742553557581857),(681,463901001343385614),(684,3154378783),(690,420),(692,3357699280767576850446),(693,424),(704,129208120270962),(706,15436898419),(707,15705333875),(712,8302021240248908120221),(716,1117024664017354784),(747,7748177509190992330807),(771,9150643533480057020530),(790,43985163116575),(794,132506184548448),(797,134155586650226),(804,124808731189362),(805,100615985537169),(808,34155733486842573278617614),(828,124259512524914),(829,9298276030116244635762),(843,4612231007314721300560),(846,1058473471284658290),(855,1117016967099867250),(877,222652312666118),(878,224851335921670),(879,224853617901608),(880,58830449360938),(882,3514655),(887,563012083009724464),(891,3383583),(901,218256548134952),(903,216059672625224),(904,3187043),(905,13577884581334025592879),(916,1121520566459342962),(918,34155991687194967395319822),(929,3547447),(943,224306009833544),(946,413),(951,3481935),(952,3514703),(958,113643491678320666228826199),(960,3514711),(966,3514715),(970,396364600662482975),(976,120960977100914),(977,1824024375511933004),(983,3449191),(994,2974049),(1000,13651153631026661179442),(1008,3449203),(1016,118208171425926),(1019,123155504037921),(1024,14429708426),(1035,8043483056850581782560),(1052,1117015867252736089),(1057,31133049948863736691679246),(1062,1135018167241547869),(1065,1585399016740061272),(1069,819741997224288271),(1077,986341650614378528),(1083,183632065593358),(1131,428),(1145,11142342353119804121105),(1147,9150621011629736509529),(1149,3449209),(1150,37783101309056312685330464),(1152,8671014676764995158130),(1154,1657386792527921249),(1157,1053953923772194957),(1161,3088695),(1165,53332488618016),(1167,3481959),(1168,871585959134110364018242494496),(1170,623996741244247920398138277975),(1175,3547423),(1177,11142297321521979711530),(1180,118208171581585),(1181,62128917250080),(1183,129207314825355),(1188,1040440377856114857),(1194,10551974489564368805902),(1195,53332220182560),(1201,157233317150751),(1205,3514721),(1206,3449143),(1215,3481903),(1218,3449175),(1220,3247018815225808371782),(1224,5111781309412621775474955117543538),(1226,3547439),(1230,3579064714900986708000),(1232,87971601670190),(1234,87421443195014),(1236,8338910223695174844530),(1237,416),(1240,986405975736017011),(1241,8892371075658583056529),(1245,1058472920119394418),(1248,2941271),(1255,3691397158),(1263,129206173802669),(1266,6494024117452704669832),(1267,10603585568),(1268,1040455773099180166),(1274,13208332681419566800943),(1281,3481963),(1284,3416427),(1299,87971601719435),(1300,8634062632472007491699),(1304,103915929870504),(1306,123705729622155),(1308,123709890486414),(1312,129207382008013),(1315,123709756686493),(1317,986405979695497331),(1320,27506272503542194532073478),(1322,121510464929906),(1327,127007620407462),(1328,117658348617867),(1330,12282175626),(1331,13356005721448725102666),(1337,1008889886998716448),(1340,1013413832088191132),(1347,1058472920454586482),(1350,238047421792287),(1354,544988887400505424),(1355,157233317142554),(1357,129204025581643),(1365,12618617908535617060951),(1367,131956428898385),(1369,1058466322378367123),(1374,8671010163816297185394),(1375,1040424433863508106),(1386,235850613473294),(1393,9298276037814301646908),(1396,12013617286),(1397,3210111812980367835146),(1398,100615985381510),(1399,12282224778),(1404,123155906756641),(1412,720663361352769670),(1417,12322934004627232448526),(1419,8302025743848803926161),(1420,27506272508045244336586758),(1422,93469629595694),(1424,120960977658003),(1428,931039717331005828323848421448),(1438,1121523315976626377),(1443,123155772538913),(1444,76171182131347190468673708),(1446,129207382007947),(1447,1085496717980950733),(1456,114852565094406983399596124),(1458,53332219731985),(1459,127008761258150),(1476,121510733349021),(1478,136903762043084),(1480,12987070831177098764368),(1488,1135026959375073312),(1494,1396172513092231215),(1499,111230030490288337657135151),(1508,7626493056676983223126425174900808),(1509,2535585957496460517387498265133062),(1511,563012082338103325),(1513,13577920662914648899632),(1515,1540294300586934359),(1516,1504264404458881038),(1525,132501755527201),(1528,9150404803109803728950),(1539,5906292818),(1541,14563336274),(1543,309521583406466637507410010138),(1545,767592345856524664549379858479),(1552,123705729720462),(1555,124258908258418),(1566,1135011021960126620),(1576,1135039063399309484),(1577,15503999111),(1584,9298240006267967594698),(1587,139102919409821),(1597,86871082655759),(1603,123155906691105),(1605,1085496717980573866),(1606,12322888965331752443921),(1607,10603585551),(1609,8486511163792654278743),(1616,96768433111086),(1626,15436791879),(1650,127006882013353),(1660,123709286916241),(1666,13577348635934797389872),(1675,1058466322579603590),(1691,1540279456911474719),(1706,13356005721448725102683),(1733,8486322015903215378464),(1735,12322888959833321889823),(1738,10738720903),(1762,87421711687819),(1764,1842038771873669164),(1792,1823983689688825871),(1799,1058470167984726155),(1817,9150233632238566301712),(1822,136351656902713),(1823,1040455772226789511),(1826,16106922065),(1827,9664061455),(1849,297137952068374072137322389544),(1900,123155906789409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12941b886491679 0xb65c6800701ae 0x167c1c2872906e1 0x1c52a83f9005a) (w 0x30f41228ca1020e 0x11421d802906ae 0x1b0c0ac8081009a 0x7ec0a7800f0d96)) (q (w 0x9404c8161030a 0x28c2016c013000e 0x72400f8ca10166 0x940b08099005a) (w 0x9da00fc007001e 0x15dc214402583b6 0x940fc81a70bb6 0x2c72012c0070052))) (q (q (w 0x240e48085019a 0x15ac5018025000e 0x228445488a30be2 0x1b0c00f813f190e) (w 0x4c0a7800f0d96 0xc4451401f800e 0x53c012c56b1406 0x1c36182fd03f2)) (q (w 0x3c00f82090aee 0x28c00786c90026 0x1cc03a400f800e 0x56413b83111146) (w 0x6d40ab81f90632 0x3c003809f0596 0x7d40118ce48027 0xbfa00fc08b0196)))) (q (q (q (w 0x9dc0098a790302 0xb2c0d384e5003e 0xc6c44c8007013e 0x13cc00e4013801e) (w 0x254003800f0026 0x4c18d831d059e 0x3200ec007001e 0x7400fc1fb022a)) (q (w 0x3c003801309e6 0x762bb80248027 0xbf416c81f90c76 0x53c060813704f6) (w 0x4c0d181a50596 0x235a009c00f000e 0x19c0438aaf15aa 0x277c07886cb0766))) (q (q (w 0xc6c18e809f02c2 0xa604382708047 0x8c365811d0065 0xc7404f80130d86) (w 0x8e003800f0636 0x340ed80e101b9 0x8c0b789a102c2 0xc7404f84f30052)) (q (w 0x8e007831b000e 0x10a42bb81f90049 0x53c00986c3034e 0x9604f80070046) (w 0x7e4012801d0411 0x8c0a780130d86 0xbf400f4013800e 0x3c003801309e6))))) (q (q (q (q (w 0x2ba40c240138046 0x68404f821109ce 0xc6c003831d034a 0x4200ec013001e) (w 0xc641b58a5f00be 0xa041b480a10716 0x27c0d381bd0b86 0x1b1436483bd0636)) (q (w 0x4c0078007003a 0x13cc0fd800c8023 0x1c00781150022 0x25ac0284007803a) (w 0x4e442486cd11ae 0xc6c44c81a304f6 0x7436286c9000e 0x4e41ad8013001e))) (q (q (w 0x3c00e86cd04f6 0x1e00381a30026 0x3cc07c82df0019 0x83a003c00f000e) (w 0x3e44c88a7095e 0x612008c9e7000d 0x60c06a401383f2 0x7e2ac8006803b)) (q (w 0x154a011c40b10ed 0xb9c148807d0026 0x1c0d8856512da 0x4e42f889f10f2) (w 0x962b5897f04a9 0x17aa014c0b50939 0x582016c3cb02a6 0x21240ca81550872)))) (q (q (q (w 0x2d8419d85010286 0x228c41b871315c6 0xc645488a71142 0xb40b0824518a1) (w 0x32016cb4d02a6 0x45c45440358656 0x2fc135403d914e 0xecc021837d1496)) (q (w 0x4f420c8bd90c5a 0x14c40008ed9113a 0x1dc4365804189c6 0x4400384c911ae) (w 0x11dc20a85688087 0x1b743d4857b0c7a 0x1f841e1837d0db6 0x1124002812d0262))) (q (q (w 0x10c44d84c90aca 0x442988007191e 0x162443c88a30ba6 0x228c0208a968087) (w 0x235c3b886e5191e 0x11600380110083 0x14a42ba802309f5 0x8c441b884909ae)) (q (w 0x229c4548a9706b2 0x1b940b78007191e 0x1d943fd88d70ee2 0x149436380110a62) (w 0x8e0218879008a 0x3e000800f1139 0x15a41e1840f15d5 0x12ac224850b0262)))))) (q (q (q (q (q (w 0x228c107889b152e 0x1e043728c8f114e 0x1162b288d70f1a 0x4429880010046) (w 0x2be2011c043000e 0x5bc3638ed9003a 0x10200ec0110002 0x10e00380110d96)) (q (w 0x7454b83590061 0x235c3728879114e 0x14c43b287fb0f9e 0x8c02180070022) (w 0x14c436180268063 0x11401880110046 0x4429880010062 0x103454a4023800e))) (q (q (w 0x13e43db85010e1e 0xbec21f84430b76 0x13c469b803d072a 0x1b3444e84af0f2a) (w 0x1e043f786c9114e 0x7445488d70eca 0x186c2c480110a62 0x1b24366800e804f)) (q (w 0x21e401180270aca 0xf7421b400f8022 0xdf45758b190a9e 0x3e00780128047) (w 0x1b2c4538231152d 0x235c37280071092 0x7445487650ff6 0x252413940138022)))) (q (q (q (w 0xa44058817b06e6 0x10fc27d87d10766 0x1b2c5238529114e 0x1dc43f080410026) (w 0x4445488d70aca 0x4e007801d000e 0x39142a784a917ad 0x1e8c002401d8a62)) (q (w 0xd142bd83b90f52 0x1b1c45483c10cae 0x7444e86cb114e 0x323c451889b0a16) (w 0x1e043b886e50b12 0x14c400388d70f1a 0x10da009c0110026 0xdf40118bcb08ea))) (q (q (w 0x1dc400283c30726 0x1622488d70f1a 0x86c0a081d11451 0x9cc14d817b0396) (w 0x1b3476c8af91366 0x14454401d8002 0x112422386c50b12 0x1e3444d86e50a16)) (q (w 0x7429888d70f02 0x1c009807d17d6 0x2a2002c00f0022 0x227c03e810f0766) (w 0x1400885310002 0x16c298400f800e 0x160088005001e 0x217a007c2870c65))))) (q (q (q (q (w 0x6c0474005800a 0x2e444e401382da 0x2c2416b800c803b 0x7e472380248047) (w 0x2672013c3f7057a 0x32d441b8e450962 0x1fc2018c493113a 0x1407d803d854e)) (q (w 0x228c152801c8083 0x235c4b58007001a 0x13fc251838c803b 0x161c15e804f0066) (w 0x1b0c003801d0016 0x10400280fb1272 0x2f3c44e401d9132 0x38453940439152))) (q (q (w 0x116002800d1146 0x10c52580911195 0x62c62988490bc6 0x246ca80e7057a) (w 0x1b0c00282a7008a 0xca021c01d0926 0x11e003800d054a 0x13603f82d702d9)) (q (w 0x13402186c3008d 0x76002801d0926 0xaf415a81a50445 0x314c00e40478512) (w 0x1200ec0430b0e 0x292c019403d807a 0xaf462985e30067 0x10444c80450012)))) (q (q (q (w 0xa22020c6c3054e 0x9a021c00715d2 0x7400380430016 0x2401340418082) (w 0x76003801d0082 0x3d4013c0311131 0x3ec013404181c2 0x104006802781ce)) (q (w 0x11600e8005054e 0x40c4268e451235 0xaf46e281f9009e 0x1b0c0028041001a) (w 0x14013801d008a 0x7e40374027803a 0x6140058ae88083 0x7403781f9057a))) (q (q (w 0x116003802707ee 0x241fb80410579 0x1c00e8027008a 0x6140278032803b) (w 0x1b0c00680fd006e 0x3cc07c8005003a 0x269200ec01d000a 0xc3c0c08b47009a)) (q (w 0x5bc0b6801b0002 0x194444e4027800a 0x13fc27c83b30a02 0x228c07080d1106e) (w 0x14c400089b1001a 0x5bc0b6801b00ce 0x20c0b64033800a 0x2272020c8a302de))))))) (q (q (q (q (q (q (w 0x20dc29880010076 0x235c3c0804101c2 0x74019c0050066 0x229c1fa893a803b) (w 0x7400288a3113a 0x76019801d0b32 0x5bc0b680f30029 0xee364801c8067)) (q (w 0x13ac5f88bad11ed 0x21fa020c5430e86 0x1d0c1c680411826 0x140407585431c7a) (w 0x13fc27d85870946 0x3402782a71496 0x1060028007057a 0x229a022c2a70019))) (q (q (w 0xa440bd833b015e 0x21e40758e3d0a76 0xec02080050d8a 0x106c7194051803a) (w 0x4140c4843d102e 0x34025804d02da 0xec0208005057a 0x10644e80511132)) (q (w 0x3d441c886b1131 0x1402080e10076 0x144362892480a3 0x7407a88391132) (w 0x1402080e10076 0x233c278863480a3 0x38f407a883900a2 0x1401d804101c2)))) (q (q (q (w 0x3ec0024041803a 0x2264073803e80a3 0xec020800500a2 0x226441c8924807f) (w 0x3ec36280e700b7 0x74002803b007e 0x1201fc89d0082 0x17601f804181fa)) (q (w 0x1402e830115dd 0xfc403c405f807e 0x18e6e28a27031e 0x2bba034c0e91241) (w 0x235c4b5806900c6 0x1436486c50082 0x10602f803f003a 0x1457680fd0601))) (q (q (w 0x106020889c80bf 0x614074803700f5 0x3f45148a4b009e 0xfc0028007054a) (w 0x18c49040418082 0x3cc41c800d0156 0x25ac3c0800501d2 0x1b1402e803b11ae)) (q (w 0x3e400e803f0082 0x69a01dc005007e 0x94c21885c1001e 0x13fc0a085e11566) (w 0x3840688185168e 0xc04022801315d2 0x400e800700be 0xec0b7816d0036))))) (q (q (q (q (w 0x38402d400f800a 0x6c0008027008a 0x1b2401d816f02da 0x3e007801d000a) (w 0x3a4006807f0fed 0x6c007803f81e6 0x1401d816f02da 0x17842188508801f)) (q (w 0x10614384ff1566 0x1040f585531925 0x3445a38253034e 0x2bbc006887901c2) (w 0x4c574818503f2 0x3c2c282c71c1e 0x19c298801d000e 0xec0b7816d0036))) (q (q (w 0x26c4514400f800a 0x12c15e4041854a 0x16c070800d00bb 0x6c00e80270d92) (w 0x5bc0b6800f0082 0x1c002803b0002 0x5bc0b6801b007e 0x11a007c0050076)) (q (w 0x2d34006401b80ba 0xb4006401d9642 0x149c01e80f70d9a 0x58a00ec00f003a) (w 0xa140d181cd13d2 0x5b4574806703de 0x13fc1d985050326 0x74180804501a2)))) (q (q (q (w 0x9e0028007001e 0x13e4013808f1471 0x3c003804501a2 0x2bbc002801d0602) (w 0x76002801d0602 0x7b2013c6c7001d 0xcec013800f0d96 0xb600e80450572)) (q (w 0xaa419d803703d9 0x3cc013800d052e 0x76002801d005a 0xb641b8359114d) (w 0xf444c88790d96 0x1b3400a4037801e 0x74610803701e6 0x3200ac00f000a))) (q (q (w 0x760078005146a 0x22a201bc6cb001d 0x1f3c36688a10e26 0x54007801d0eca) (w 0x10a00ec027000e 0x2e00a801d0016 0x2a00ac02d10f1 0x5444c401d80a2)) (q (w 0x2c07c8037003a 0x11400d400b800a 0x6440b680e101ce 0x1c002800f01d2) (w 0xefc45140058016 0x226443c889f103e 0x160416a81008017 0x1b0c71e8539001f)))))) (q (q (q (q (q (w 0x14e200ac00515f2 0x1b0c71e8015150e 0x59a00ac00515f2 0x1e0c49780c310b6) (w 0xe340d483730936 0x1c2c0885f157a 0x105a00dc899000a 0x2a343c1401d95f2)) (q (w 0x70c16683730936 0x6c12182b1034e 0x20e400e858110be 0x1400380151132) (w 0x3a00acaf90d86 0x1b1400a400f950e 0x21e414e889e802b 0x1b1c00a401b90be))) (q (q (w 0x76629800c802b 0x142c082db05e2 0x14e41798314804f 0x1b1c0028af90986) (w 0x5436186c5004e 0x20dc7228178802b 0x217c003802d913a 0x1b24002800f1132)) (q (w 0xb60168898806f 0xdb40d385c31201 0x1604163867b0c0e 0x10fc03e83488077) (w 0xdc41c802d0076 0x217c00a800715f2 0x3e002800f1132 0x290433c83a1162d)))) (q (q (q (w 0x5bc09f81770a52 0x4400281e90b02 0x1b7c029400f801e 0x362c1b18797044e) (w 0xbe417a81b10dee 0x323c44f801b12aa 0x227443c88371152 0x540038af910be)) (q (w 0xc0c6402d801e 0x1c2c173871b0582 0x1bec1b1822712da 0xbd44b181b11b16) (w 0x323c44f801b05f2 0x1442f8879106e 0xe2e9800f000e 0x20dc44f831f0139))) (q (q (w 0x21e436588a70037 0xb400180010a62 0x69a001c007001e 0x70416c83af1916) (w 0x3441178279064a 0x16044dd8221049a 0x42007c0050366 0x32d40f2402d95f2)) (q (w 0x14c40008015001e 0x4401686cb0006 0x1e0421f850c8007 0x3e25a88d70bae) (w 0x38f44538005106e 0x7c29888790d96 0x7a00ac85f005a 0xa22016c85f0002))))) (q (q (q (q (w 0x140d9800714c2 0xe0018015005a 0x3d43618a870069 0x5600286c90b02) (w 0xb622f893f1001 0x4190820b1235 0xd600286c31c8a 0x24ec45140378d92)) (q (w 0x227445384c10002 0x82c275403b906e 0x1b1400080051742 0xdc45384c10076) (w 0xe3201bc89d106e 0x16041b982cd0042 0x12c40038031133a 0x391441b80371132))) (q (q (w 0xc644e80050d92 0x5b40ce80611135 0xc40b78b47061e 0x12c400180050d92) (w 0x20dc44e80371132 0x227425889568063 0x24145403b906e 0x1c3fb804d0aa2)) (q (w 0x1b247224009800a 0xc01880090076 0x2644e80371132 0x2445380570035) (w 0x227401b88990962 0x2643c8837000e 0x64c01740318d96 0x6c42d68065005f)))) (q (q (q (w 0x1c01681e9113e 0x72016c8a3000a 0x7a42c083290d5e 0xb444c801b0d8e) (w 0x21e40018005000e 0x1b3401888a70012 0xbc389401b8012 0x1b1c45487650f9e)) (q (w 0x226200ec8a1000e 0xc002801d001e 0x38f40048879106e 0x1b3400d8031114e) (w 0x3f400140098012 0xa5c577400f8012 0x240d980030037 0xcbc47e401d800a))) (q (q (w 0x2bbc019833b009e 0x140d9818502f6 0x35543e28852805b 0xbbc44d85770a0e) (w 0x228436188a9005a 0xc00288a3003a 0x3c44c84b10012 0x3e3648837113a)) (q (w 0x192c5a383670189 0x235c5b2896b103e 0x229c26080fd1132 0x20dc001889d001e) (w 0x6cc00d400f8012 0x1b1c007401b800a 0x22a40368712803b 0x1d943e788a1003a)))))))) (q (q (q (q (q (q (w 0x24001800f0036 0xe00786cd000e 0x341b88e3f034d 0x98c33c83c50282) (w 0xca463082070412 0x2402004c0050b02 0x2d240d3836b0b8e 0xa8c2c082090282)) (q (w 0xa3a007c5810652 0x9240e1800d1a2e 0x2d3c1b885c116ce 0x160417880070cf2) (w 0x2644480401b800a 0x26a409b81a70b86 0x160416382f10036 0x290200dc0050d8a))) (q (q (w 0x1b0c004401d8a5a 0xbe1e5828e805b 0xc645185ad00c9 0x2d3401587a1157d) (w 0x40b780030a5e 0x4409f86c3190e 0xae36280050b02 0x69c01580bb1135)) (q (w 0x90c7228c8f1146 0x1c2c086c50562 0x22740088531000a 0x391465a89888057) (w 0x319c362843f0766 0x12bc000852f09f2 0x1b0c4538531113a 0xce0088005027e)))) (q (q (q (w 0xde348891305c9 0xb04497812d02d1 0x15fc2ca80b70f6a 0xbdc17d8dc90f56) (w 0x2f242398d368077 0x1c9c47d89850efa 0x1cb412b8423083e 0xdc002803b04de)) (q (w 0x12bc00381b10b5a 0x16544e08d368077 0x1eac700857f0896 0xbec0028dc9033e) (w 0x1c0d8803705ee 0xf63b287ce806f 0x8ac1ef84bf1265 0x9bc01e8d050c4e))) (q (q (w 0xec03b8071006e 0x226c00384af0b5a 0x2274015889f0066 0x229c34d85310ba6) (w 0x4436288a30d86 0x2ea015c85f10f2 0x22742988e45191e 0x228c004889b0067)) (q (w 0x440158879000e 0x845b340098d92 0x19e41788371001a 0x160409f801d005e) (w 0xa0a006c0050022 0x301c206841306fa 0x12bc60786970f2a 0x34010c89b0a62))))) (q (q (q (q (w 0x22a443c8009114e 0x2644e80110056 0x1d0c4c287af0051 0x32d458987730eda) (w 0x14c40008007191e 0x21e4004889f113a 0x1b24451400d8022 0x7e454d400d801a)) (q (w 0x247c12c8d8f13ea 0x1e0c3bf89950ede 0x6c42988039191e 0x34003801110f2) (w 0x217c44e8009113e 0x3653280028013 0xa6002829302a6 0xae01486cb0011))) (q (q (w 0x31ec1fb8843113d 0xe7c2058cf90d3a 0x135c1b885910752 0x5bc003801d00aa) (w 0x2436688790a62 0x4409f80030052 0x14cc0c3401d800a 0x229c03581b10b5a)) (q (w 0x1400388a3113e 0x740f480030212 0x242ad86cd0056 0x4fc09e802910f2) (w 0x217c2e98011000a 0x12bc5d0889c8013 0x39ca00ec89d114e 0x2f643168b9103be)))) (q (q (q (w 0x323c72289050dde 0x1f3c3cb889d0a62 0x1b2445185f10eca 0x1dbc45486811142) (w 0x1c00886c30ad6 0xaea014c85f0012 0x60c2978c671216 0x4409f8c870012)) (q (w 0x1984594402b800a 0x7f46e487bb0ebe 0x15dc3708a670402 0x1c2c485d70cf6) (w 0xbe3b287ef000a 0x227c61381b10091 0x2a541c7802f0b06 0x14042958b890766))) (q (q (w 0x34dc21f84f909fe 0x229c450889d095e 0x25b44d58a090052 0x240038565130a) (w 0x1409f853110f2 0xae008802b1152 0xac44d80331145 0x1b140088879000e)) (q (w 0x22a40158020805f 0xa4453889d005e 0x8642f801110f2 0x4fc010818304f1) (w 0x32014c0050022 0x9b4117811913ca 0x1c12c80250352 0x25fc0fc8003000a)))))) (q (q (q (q (q (w 0xc2c11a400d8ad6 0xae0018005053e 0x8ba017c00504f1 0x3b4185802b002e) (w 0x8414984390006 0x1409f8009000e 0x5e0148011190e 0x8400b8273005d)) (q (w 0x5e0028011027e 0x33e41a140218d96 0x1dbc25385910816 0x11641d9856b180e) (w 0x14a452384fb087e 0x4409f816f0a62 0xa60038017000a 0x61c3818711057d))) (q (q (w 0x156c0848005012e 0x1b1c4548589027a 0xae00186cd1146 0x15d40d78a511815) (w 0x26c2128421040a 0x207c5db88f30816 0x226c451802b0a6a 0x26ac50488a11152)) (q (w 0x15ac4bf87650f9e 0x240b786c70052 0x4fc36688790a62 0x1c00b80050022) (w 0x33e41fb8bd28053 0x301c25385910816 0x5bc523843f08b2 0xa401087650f9e)))) (q (q (q (w 0x5c002813f0d9a 0xae00380110a62 0x44414882f11351 0xa42c180210056) (w 0x1400888790002 0x2642f8009000e 0x2400683f70049 0x1b3414981f9000e)) (q (w 0x1c03e801f02de 0x217c00b8009000a 0x36364802c8013 0x6a008c0270d9d) (w 0x24001801101d6 0x5e07580028023 0x1b0c00a800d001d 0x432006c009000a))) (q (q (w 0x1f3c02c800f831e 0x227445088a90eca 0x1b0c00380090006 0x38400c400d801a) (w 0x2200cc18f002b 0x22006c00d018e 0x8b400e401b802e 0x2274453801b1132)) (q (w 0x3600686c90d8a 0x7600480150005 0x1c073804d0515 0x60008003000a) (w 0x34002c16f0039 0x12bc555401d8d92 0xa44173889d0352 0x12c0d381850b86))))) (q (q (q (w 0x4c0b6813903b6 0x6044b68985042a 0x140008565114e 0x14c443c801d0022) (w 0x24003800d02de 0x2400c80028003 0x229c0d88030800b 0x360008879113e)) (q (w 0x34004800f0005 0x227401a800a801b 0x340008005000e 0x5c0114005800e) (w 0x2400180e101ce 0x1636480048017 0x229c20d84111919 0x226444e889f103e))) (q (q (w 0x400380050036 0xa444e740058016 0x4c0b6804b030a 0x227c0b788790362) (w 0x1c000800b000a 0x64400a40018012 0x1b3400480010006 0xc00480e90002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h39 h55 h59 h61 h75 h77 h95 h96 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1037,(R u39 Z1971 39),Z2773⟩,⟨⟨Z329,Z4045,Z329,Z329⟩,Z1215,(R u98 Z2148 98),Z3071⟩,⟨(R u75 Z559 75),Z1414,Z2329,Z3467⟩,⟨Z792,Z1766,Z2525,Z3722⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3908,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R Z1070 u81 81),Z2027,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z378,(R (R Z4074 u32 32) u96 96),Z378,Z378⟩,Z1264,(R u75 Z2205 75),Z3196⟩,⟨Z621,Z1453,Z2354,Z3531⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R (R Z2641 u119 119) u123 123),Z3764⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3935,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),Z2065,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1299 18),Z2242,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z675,Z1510,Z2379,Z3578⟩,⟨Z952,Z1872,Z2679,Z3805⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3970,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1167,Z2103,Z2977⟩,⟨⟨(R u75 Z539 75),Z4161,(R u75 Z539 75),(R u75 Z539 75)⟩,(R Z1363 u59 59),Z2275,Z3333⟩,⟨(R Z746 u11 11),(R u63 Z1572 63),Z2450,Z3642⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z2736,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u17 17),(R (R u39 Z1984 39) u55 55),Z2781⟩,⟨⟨Z340,Z4054,Z340,Z340⟩,(R Z1230 u96 96),(R u98 Z2157 98),Z3091⟩,⟨Z565,Z1424,Z2333,Z3488⟩,⟨Z804,Z1792,Z2594,Z3735⟩⟩,⟨⟨⟨Z159,Z3914,Z159,Z159⟩,(R u18 Z1081 18),Z2052,(R u128 Z2896 128)⟩,⟨⟨Z387,(R (R Z4078 u32 32) u96 96),Z387,Z387⟩,Z1271,Z2224,(R (R Z3200 u61 61) u64 64)⟩,⟨Z628,(R Z1470 u61 61),Z2359,Z3540⟩,⟨Z917,(R u98 Z1837 98),(R (R Z2646 u119 119) u123 123),Z3773⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3946 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,Z2076,Z2958⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4136,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u82 Z1316 82),Z2252,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z713,Z1533,(R u63 Z2388 63),Z3589⟩,⟨Z962,Z1888,Z2683,Z3813⟩⟩,⟨⟨⟨(R u39 Z307 39),Z3976,(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1180 u95 95) u119 119),(R Z2114 u97 97),(R Z2991 u50 50)⟩,⟨⟨(R u75 Z544 75),Z4167,(R u75 Z544 75),(R u75 Z544 75)⟩,Z1369,Z2285,Z3341⟩,⟨(R Z750 u11 11),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2459 u64 64),Z3680⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R Z2749 u119 119),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1052,(R u39 Z2015 39),Z2788⟩,⟨⟨(R Z350 u103 103),Z4060,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1235,Z2166,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u75 Z593 75),Z1436,Z2339,Z3495⟩,⟨Z810,(R u34 Z1800 34),Z2610,Z3745⟩⟩,⟨⟨⟨Z184,Z3919,Z184,Z184⟩,(R u18 Z1094 18),Z2056,(R u128 Z2903 128)⟩,⟨⟨Z399,Z4119,Z399,Z399⟩,Z1280,Z2230,(R u128 Z3216 128)⟩,⟨Z633,(R (R Z1494 u77 77) u95 95),Z2368,Z3547⟩,⟨Z935,Z1850,Z2654,Z3789⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3955,(R Z244 u77 77),(R Z244 u77 77)⟩,Z1146,(R Z2088 u33 33),(R Z2963 u125 125)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4140,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u82 Z1325 82),Z2257,Z3317⟩,⟨(R Z719 u77 77),Z1545,(R u63 (R u39 Z2396 39) 63),Z3613⟩,⟨(R Z967 u81 81),(R (R Z1901 u97 97) u103 103),(R Z2699 u114 114),Z3827⟩⟩,⟨⟨⟨Z314,Z4017,Z314,Z314⟩,Z1189,(R u34 Z2122 34),Z2997⟩,⟨(R u75 Z548 75),(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3439⟩,⟨Z778,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z2477 128),Z3686⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),Z2755,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,(R u39 Z2019 39),(R Z2805 u114 114)⟩,⟨⟨Z357,(R (R Z4068 u32 32) u96 96),Z357,Z357⟩,Z1248,(R (R Z2193 u11 11) u59 59),(R Z3121 u123 123)⟩,⟨(R u75 Z599 75),(R Z1445 u96 96),Z2344,Z3517⟩,⟨Z818,(R u34 Z1812 34),(R (R Z2620 u55 55) u59 59),Z3759⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3929,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),(R Z2060 u103 103),Z2922⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,Z1288,Z2236,Z3222⟩,⟨Z639,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2375,Z3572⟩,⟨Z948,Z1860,Z2665,Z3799⟩⟩,⟨⟨⟨Z282,Z3960,Z282,Z282⟩,(R Z1155 u55 55),Z2096,Z2968⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,(R u82 Z1332 82),Z2265,Z3324⟩,⟨Z723,(R u63 Z1566 63),(R u63 (R u39 Z2402 39) 63),Z3635⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),(R (R Z2721 u55 55) u61 61),Z3831⟩⟩,⟨⟨⟨(R u39 Z318 39),(R (R Z4035 u32 32) u96 96),(R u39 Z318 39),(R u39 Z318 39)⟩,(R Z1203 u32 32),(R u34 Z2134 34),(R Z3013 u114 114)⟩,⟨(R u75 Z555 75),Z1402,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3462⟩,⟨Z784,Z1754,Z2499,Z3716⟩,⟨Z1023,Z1955,Z2762,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1038,(R (R u39 Z1979 39) u55 55),(R Z2776 u50 50)⟩,⟨⟨Z331,Z4048,Z331,Z331⟩,Z1218,(R u98 Z2151 98),Z3085⟩,⟨(R u75 Z560 75),(R Z1415 u32 32),Z2330,Z3469⟩,⟨Z795,(R Z1770 u33 33),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3724⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3909,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R Z1072 u81 81),Z2028,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z382,(R (R Z4075 u32 32) u96 96),Z382,Z382⟩,Z1265,(R u75 Z2211 75),Z3197⟩,⟨Z622,Z1455,Z2356,Z3536⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z2642 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3936,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1119 82),Z2067,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4131,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),Z2243,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z681,Z1519,Z2380,Z3579⟩,⟨Z953,(R Z1877 u33 33),Z2680,Z3806⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3971,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1176 u95 95),Z2106,Z2978⟩,⟨⟨(R u75 Z541 75),Z4163,(R u75 Z541 75),(R u75 Z541 75)⟩,(R (R Z1364 u11 11) u59 59),Z2276,Z3335⟩,⟨(R Z747 u11 11),(R u63 Z1573 63),Z2453,Z3661⟩,⟨(R u82 Z997 82),(R u34 Z1924 34),Z2745,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u17 17),Z2011,Z2782⟩,⟨⟨Z343,Z4055,Z343,Z343⟩,(R Z1232 u96 96),(R u98 Z2160 98),(R (R Z3092 u59 59) u64 64)⟩,⟨Z584,Z1428,Z2335,Z3489⟩,⟨Z805,(R (R Z1794 u97 97) u103 103),Z2597,Z3738⟩⟩,⟨⟨⟨Z172,Z3916,Z172,Z172⟩,(R u18 Z1083 18),Z2053,Z2898⟩,⟨⟨Z393,Z4114,Z393,Z393⟩,Z1273,Z2226,(R (R Z3201 u61 61) u64 64)⟩,⟨Z630,(R Z1471 u61 61),Z2362,Z3542⟩,⟨Z922,(R u98 Z1838 98),Z2647,Z3774⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3950,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1130,Z2077,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4137,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),Z2253,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z716,Z1534,(R u63 (R u39 Z2390 39) 63),Z3591⟩,⟨Z963,Z1898,Z2692,Z3816⟩⟩,⟨⟨⟨Z308,Z3977,Z308,Z308⟩,(R (R Z1181 u95 95) u119 119),(R Z2115 u97 97),Z2992⟩,⟨(R u75 Z545 75),(R u75 Z1370 75),(R Z2297 u61 61),Z3392⟩,⟨(R u75 Z755 75),(R u98 Z1735 98),(R Z2460 u64 64),Z3682⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R (R Z2750 u119 119) u125 125),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,(R u39 Z2016 39),Z2789⟩,⟨⟨(R Z351 u103 103),Z4061,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1236,Z2170,(R u128 Z3109 128)⟩,⟨(R u75 Z595 75),Z1440,Z2341,Z3496⟩,⟨Z812,(R u34 Z1801 34),(R (R Z2615 u55 55) u59 59),Z3749⟩⟩,⟨⟨⟨Z185,Z3923,Z185,Z185⟩,Z1100,Z2057,(R Z2908 u119 119)⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,(R Z1282 u81 81),Z2231,(R u128 Z3217 128)⟩,⟨Z634,(R (R Z1495 u95 95) u125 125),Z2370,Z3553⟩,⟨Z937,Z1852,Z2655,Z3791⟩⟩,⟨⟨⟨Z275,Z3956,Z275,Z275⟩,(R Z1151 u55 55),(R Z2089 u33 33),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4153,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1328 82),Z2258,Z3318⟩,⟨(R Z720 u77 77),Z1546,(R u63 Z2398 63),Z3620⟩,⟨(R Z969 u81 81),(R (R Z1904 u97 97) u103 103),Z2700,Z3828⟩⟩,⟨⟨⟨(R u39 Z315 39),(R (R Z4019 u32 32) u96 96),(R u39 Z315 39),(R u39 Z315 39)⟩,Z1192,(R u34 Z2125 34),Z2998⟩,⟨(R u75 Z550 75),Z1394,Z2307,Z3445⟩,⟨Z779,Z1746,(R u128 Z2478 128),Z3688⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z2756,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3901,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1064,(R u39 Z2020 39),Z2859⟩,⟨⟨Z362,(R (R Z4069 u32 32) u96 96),Z362,Z362⟩,(R Z1259 u17 17),(R (R Z2195 u11 11) u59 59),Z3177⟩,⟨(R u75 Z600 75),(R Z1446 u96 96),Z2345,Z3521⟩,⟨(R Z826 u96 96),(R u34 Z1813 34),Z2623,Z3760⟩⟩,⟨⟨⟨Z194,Z3930,Z194,Z194⟩,(R u82 Z1109 82),(R Z2061 u103 103),Z2932⟩,⟨⟨Z404,Z4127,Z404,Z404⟩,(R u18 Z1290 18),Z2239,Z3223⟩,⟨Z643,Z1500,Z2376,Z3574⟩,⟨Z949,(R u39 Z1866 39),(R Z2670 u50 50),Z3800⟩⟩,⟨⟨⟨Z287,Z3964,Z287,Z287⟩,Z1156,Z2097,Z2969⟩,⟨⟨Z498,Z4157,Z498,Z498⟩,Z1337,Z2267,Z3325⟩,⟨Z724,(R u63 Z1568 63),Z2435,Z3637⟩,⟨(R u18 Z974 18),(R u34 Z1911 34),(R (R Z2722 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4039,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1211,(R u34 Z2135 34),(R Z3015 u114 114)⟩,⟨(R u75 Z556 75),Z1403,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3463⟩,⟨Z786,(R u39 Z1763 39),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3718⟩,⟨Z1025,(R u39 Z1959 39),Z2763,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3878,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1039,(R (R u39 Z1982 39) u55 55),(R Z2778 u50 50)⟩,⟨⟨Z332,Z4049,Z332,Z332⟩,Z1224,(R u98 Z2152 98),Z3086⟩,⟨(R u75 Z562 75),(R Z1420 u32 32),Z2331,Z3471⟩,⟨(R Z798 u32 32),Z1780,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3726⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3912,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1074 u81 81),Z2030,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z384,(R (R Z4076 u32 32) u96 96),Z384,Z384⟩,Z1267,(R (R Z2217 u111 111) u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨Z624,Z1464,Z2357,Z3538⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R Z2644 u123 123),Z3769⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3938,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),Z2070,Z2947⟩,⟨⟨(R u1 Z424 1),Z4132,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1306 18),Z2247,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z687,Z1520,Z2381,Z3582⟩,⟨Z960,Z1886,Z2681,Z3808⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3972,(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2109,(R Z2989 u50 50)⟩,⟨⟨(R u75 Z542 75),Z4164,(R u75 Z542 75),(R u75 Z542 75)⟩,(R (R Z1366 u11 11) u59 59),Z2281,Z3337⟩,⟨Z748,(R u34 Z1719 34),(R Z2456 u64 64),Z3665⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R (R Z2747 u119 119) u125 125),Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3883,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1048 u17 17),(R u39 Z2013 39),Z2783⟩,⟨⟨(R Z348 u103 103),Z4056,(R Z348 u103 103),(R Z348 u103 103)⟩,(R Z1233 u96 96),(R u98 Z2161 98),(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z588 u11 11),Z1429,Z2336,Z3491⟩,⟨Z807,(R (R Z1795 u97 97) u103 103),Z2598,Z3739⟩⟩,⟨⟨⟨Z173,Z3917,Z173,Z173⟩,(R u18 Z1087 18),Z2054,(R u128 Z2900 128)⟩,⟨⟨Z395,Z4115,Z395,Z395⟩,Z1274,Z2228,(R u128 Z3214 128)⟩,⟨Z631,(R Z1473 u61 61),Z2364,Z3543⟩,⟨Z926,(R u98 Z1839 98),Z2652,Z3784⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3951,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1135,Z2080,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1322 82),Z2254,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z717,Z1535,(R u63 Z2392 63),Z3595⟩,⟨(R Z964 u81 81),(R (R Z1899 u97 97) u103 103),Z2693,Z3823⟩⟩,⟨⟨⟨(R u39 Z309 39),Z3979,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1182,Z2117,Z2994⟩,⟨(R u75 Z546 75),(R u75 Z1375 75),(R Z2299 u61 61),Z3397⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R u98 Z1736 98),(R u128 Z2473 128),Z3683⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),(R (R Z2752 u119 119) u125 125),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3895,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1057,(R u39 Z2017 39),(R Z2801 u114 114)⟩,⟨⟨(R Z352 u103 103),Z4063,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1242,Z2172,(R u128 Z3110 128)⟩,⟨(R u75 Z597 75),(R Z1442 u96 96),Z2342,Z3500⟩,⟨Z814,(R u34 Z1802 34),(R (R Z2616 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨Z187,Z3924,Z187,Z187⟩,(R u82 Z1103 82),(R Z2058 u103 103),Z2912⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,(R Z1285 u81 81),Z2233,(R u128 Z3218 128)⟩,⟨Z637,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2371,Z3559⟩,⟨(R Z940 u17 17),(R u39 Z1854 39),Z2656,Z3792⟩⟩,⟨⟨⟨Z276,Z3957,Z276,Z276⟩,(R Z1153 u55 55),Z2091,Z2965⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,(R u82 Z1329 82),Z2259,Z3319⟩,⟨(R Z721 u77 77),(R Z1548 u96 96),(R u63 (R u39 Z2399 39) 63),Z3632⟩,⟨Z970,Z1905,Z2706,Z3829⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4033,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1198,(R u34 Z2128 34),Z3001⟩,⟨(R u75 Z551 75),Z1397,(R (R Z2323 u111 111) u125 125),Z3449⟩,⟨Z781,(R u39 Z1751 39),(R Z2483 u111 111),Z3697⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),Z2757,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,(R u39 Z2021 39),Z2872⟩,⟨⟨Z373,(R (R Z4070 u32 32) u96 96),Z373,Z373⟩,(R Z1260 u17 17),(R (R Z2196 u11 11) u59 59),Z3194⟩,⟨Z606,Z1447,Z2348,Z3524⟩,⟨(R Z828 u96 96),(R u34 Z1815 34),Z2624,Z3762⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3931,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),(R Z2062 u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z405,Z4128,Z405,Z405⟩,(R u18 Z1293 18),Z2240,(R Z3228 u125 125)⟩,⟨Z671,Z1507,Z2377,Z3575⟩,⟨Z950,(R u39 Z1867 39),(R Z2671 u50 50),Z3801⟩⟩,⟨⟨⟨Z288,Z3965,Z288,Z288⟩,Z1158,Z2100,Z2971⟩,⟨⟨(R Z509 u66 66),Z4158,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,Z2269,Z3327⟩,⟨Z726,(R u63 Z1569 63),Z2446,Z3639⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),(R (R Z2724 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4040,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1212,(R u34 Z2137 34),(R Z3016 u114 114)⟩,⟨(R u75 Z557 75),Z1404,(R (R Z2327 u77 77) u125 125),Z3464⟩,⟨Z788,(R u39 Z1764 39),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3719⟩,⟨Z1027,(R u39 Z1962 39),Z2767,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R (R u39 Z1983 39) u55 55),(R Z2779 u50 50)⟩,⟨⟨Z334,(R (R Z4050 u32 32) u96 96),Z334,Z334⟩,Z1227,(R u98 Z2154 98),Z3087⟩,⟨(R u75 Z564 75),Z1423,Z2332,Z3473⟩,⟨(R Z803 u32 32),Z1781,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3733⟩⟩,⟨⟨⟨Z146,Z3913,Z146,Z146⟩,(R u18 Z1077 18),Z2031,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z386,(R (R Z4077 u32 32) u96 96),Z386,Z386⟩,Z1268,Z2223,(R (R Z3199 u61 61) u64 64)⟩,⟨Z625,(R Z1469 u61 61),Z2358,Z3539⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),(R (R Z2645 u119 119) u123 123),Z3771⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3939,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),Z2071,Z2948⟩,⟨⟨(R u1 Z426 1),Z4135,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1308 18),Z2250,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z712,Z1532,(R u63 Z2385 63),Z3585⟩,⟨Z961,Z1887,Z2682,Z3809⟩⟩,⟨⟨⟨Z300,Z3975,Z300,Z300⟩,(R (R Z1179 u95 95) u119 119),(R Z2112 u97 97),(R Z2990 u50 50)⟩,⟨⟨(R u75 Z543 75),Z4166,(R u75 Z543 75),(R u75 Z543 75)⟩,(R (R Z1367 u11 11) u59 59),Z2283,Z3339⟩,⟨(R Z749 u11 11),(R u34 Z1723 34),(R Z2458 u64 64),Z3670⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),(R (R Z2748 u119 119) u125 125),Z3847⟩⟩⟩,⟨⟨⟨⟨Z88,Z3884,Z88,Z88⟩,Z1051,(R u39 Z2014 39),Z2787⟩,⟨⟨(R Z349 u103 103),Z4059,(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1234 u96 96),(R u98 Z2163 98),(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z590 u11 11),Z1430,Z2337,Z3493⟩,⟨Z808,Z1799,Z2604,Z3741⟩⟩,⟨⟨⟨Z174,Z3918,Z174,Z174⟩,(R u18 Z1089 18),Z2055,(R u128 Z2902 128)⟩,⟨⟨Z398,Z4118,Z398,Z398⟩,Z1277,Z2229,(R u128 Z3215 128)⟩,⟨Z632,Z1478,Z2365,Z3546⟩,⟨Z934,(R u98 Z1841 98),Z2653,Z3787⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3952,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1141,Z2083,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4139,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u82 Z1323 82),Z2256,(R u128 (R Z3316 u96 96) 128)⟩,⟨(R Z718 u77 77),Z1536,(R u63 Z2394 63),Z3596⟩,⟨(R Z966 u81 81),(R (R Z1900 u97 97) u103 103),(R Z2697 u114 114),Z3826⟩⟩,⟨⟨⟨(R u39 Z310 39),Z3980,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1186,(R u34 Z2119 34),Z2995⟩,⟨(R u75 Z547 75),(R u75 Z1381 75),(R Z2300 u61 61),Z3399⟩,⟨Z777,(R u98 Z1739 98),(R u128 Z2475 128),Z3684⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z2753,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,(R u39 Z2018 39),(R Z2804 u114 114)⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,Z1247,(R Z2191 u59 59),(R u128 Z3114 128)⟩,⟨(R u75 Z598 75),(R Z1443 u96 96),Z2343,Z3506⟩,⟨Z816,(R u34 Z1810 34),(R (R Z2619 u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z3925 u32 32) u96 96),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1107 82),(R Z2059 u103 103),Z2920⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,(R Z1286 u81 81),Z2235,(R u128 Z3219 128)⟩,⟨Z638,(R (R (R Z1497 u77 77) u95 95) u125 125),Z2374,Z3560⟩,⟨(R Z941 u17 17),(R u39 Z1855 39),Z2664,Z3794⟩⟩,⟨⟨⟨Z277,Z3959,Z277,Z277⟩,(R Z1154 u55 55),Z2093,Z2966⟩,⟨⟨Z492,Z4155,Z492,Z492⟩,(R u82 Z1331 82),Z2262,Z3321⟩,⟨(R Z722 u77 77),(R Z1552 u96 96),(R u63 Z2401 63),Z3633⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),Z2710,Z3830⟩⟩,⟨⟨⟨Z317,Z4034,Z317,Z317⟩,Z1201,(R u34 Z2131 34),Z3007⟩,⟨(R u75 Z554 75),Z1398,(R (R Z2324 u77 77) u111 111),Z3460⟩,⟨Z782,(R u39 Z1752 39),Z2488,Z3706⟩,⟨Z1021,(R u98 Z1950 98),Z2761,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z3903 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,Z2025,Z2875⟩,⟨⟨Z377,(R (R Z4073 u32 32) u96 96),Z377,Z377⟩,Z1262,(R u75 Z2200 75),Z3195⟩,⟨Z617,Z1452,Z2351,Z3525⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),Z2636,Z3763⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3934,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1114 82),Z2064,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,(R u18 Z1297 18),Z2241,(R u63 Z3246 63)⟩,⟨Z674,Z1509,Z2378,Z3577⟩,⟨Z951,(R u39 Z1868 39),Z2678,Z3803⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z3966 u32 32) u96 96),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1161,Z2102,Z2972⟩,⟨⟨(R Z510 u66 66),Z4160,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1343,Z2273,Z3328⟩,⟨Z738,(R u63 Z1571 63),Z2448,Z3641⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R (R Z2726 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨Z328,Z4041,Z328,Z328⟩,Z1214,(R u98 Z2145 98),(R Z3017 u114 114)⟩,⟨(R u75 Z558 75),Z1410,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3465⟩,⟨Z790,(R u39 Z1765 39),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3721⟩,⟨Z1032,(R u39 Z1965 39),Z2768,Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
