import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1865073 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 6863008549520194945170) (lf 139103322218709) (lf 3424633)) (node (lf 954848893111279762) (lf 16980091067) (lf 130307900137643) (lf 131951999451166)) (node (lf 1286173) (lf 50033081278475) (lf 1990839) (lf 15369453626)) (node (lf 8486285992611741450374) (lf 1761367) (lf 3522875) (lf 133056342933606))) (node (node (lf 13355835527) (lf 3825655859) (lf 106993846205060452603936802) (lf 86871619387416)) (node (lf 100615985504407) (lf 1432176570965278750) (lf 139104396091565) (lf 15033720928)) (node (lf 2080595991) (lf 7315497035) (lf 1121530463204868280) (lf 16107724912)) (node (lf 102816082649227) (lf 66526963769369) (lf 3408215) (lf 102816082649227))) (node (node (lf 94568470126730) (lf 66524279136281) (lf 57731273482279) (lf 138548666662936)) (node (lf 1677910037) (lf 1728707) (lf 1666395641519816786) (lf 119858445107246)) (node (lf 15100813469) (lf 794703) (lf 3260675) (lf 15369683030)) (node (lf 15906250925) (lf 1794139) (lf 3490145) (lf 15906250925))) (node (node (lf 10134659219) (lf 103916399648923) (lf 13282160193960349040680) (lf 138548935098396)) (node (lf 85232590957989897410068490) (lf 12027664488512300269574) (lf 112434528969722038816768052) (lf 123157516910646)) (node (lf 1876137) (lf 120410953375891) (lf 3522847) (lf 15369764960)) (node (lf 132503030849709) (lf 68725987057755) (lf 3539307) (lf 132503030849709)))) (node (node (node (lf 1597575) (lf 7852171315) (lf 8265136760400524181660) (lf 3539321)) (node (lf 1237015) (lf 12685058205) (lf 129758144315562) (lf 11677319203)) (node (lf 1279072875734867994) (lf 129206509478091) (lf 1117025763931635894) (lf 133053390143546)) (node (lf 7046766631) (lf 1540278906820018198) (lf 3547567) (lf 133056611369066))) (node (node (lf 204807) (lf 3691307031) (lf 8929260084949279064226) (lf 102264782405656)) (node (lf 100615985488019) (lf 12416589985) (lf 8855504637150434525356) (lf 16107044899)) (node (lf 88521357582479) (lf 14832738445) (lf 68726792364093) (lf 16913031292)) (node (lf 6862972516324592599178) (lf 123709622509721) (lf 3539287) (lf 6862972516324592599178))) (node (node (lf 113810124955787) (lf 12416639145) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 119309428007063) (lf 1679555) (lf 16443662563) (lf 126455514972206)) (node (lf 417827) (lf 925793) (lf 3449251) (lf 133055269191766)) (node (lf 3154468903) (lf 1558296054712647754) (lf 3342691) (lf 3154468903))) (node (node (lf 10403111059) (lf 103366643826858) (lf 136905372803241) (lf 100066161770526)) (node (lf 120407194837147) (lf 118211393151111) (lf 139104933028021) (lf 128655075131446)) (node (lf 1026919682631073954) (lf 8929206032956583854226) (lf 3260709) (lf 133055940280416)) (node (lf 16174686381) (lf 53332555702301) (lf 3441009) (lf 16174686381)))) (node (node (node (lf 1335443) (lf 16443154611) (lf 193520556802136) (lf 3391869)) (node (lf 30238247673863) (lf 16980091037) (lf 68727060930637) (lf 12482723875)) (node (lf 121508719763613) (lf 129206509461643) (lf 1693419988130267192) (lf 14362894422)) (node (lf 12416589993) (lf 14430134471) (lf 3342661) (lf 136355548954736))) (node (node (lf 9597722763) (lf 101717107859607) (lf 893029) (lf 119856968712216)) (node (lf 118208171532423) (lf 12617908384) (lf 202317723697256) (lf 16912449571)) (node (lf 87971601793166) (lf 113813078204559) (lf 1711436585126035516) (lf 15369617486)) (node (lf 8633913991695749628042) (lf 136904298930377) (lf 3473755) (lf 8633913991695749628042))) (node (node (lf 113811198697607) (lf 16711622837) (lf 15504007367) (lf 119857237147676)) (node (lf 972878685320454294) (lf 1876169) (lf 16309313747) (lf 136351119769646)) (node (lf 1466531) (lf 63227623530515) (lf 3490073) (lf 14630559834)) (node (lf 97318524477583) (lf 121510733439131) (lf 3457383) (lf 97318524477583))) (node (node (lf 14161240211) (lf 1548349) (lf 9150666052578913616040) (lf 113260301500446)) (node (lf 120407194820755) (lf 15638012103) (lf 9150688575524852891828) (lf 138550679928886)) (node (lf 100617059377319) (lf 16443416787) (lf 3211559) (lf 15705350250)) (node (lf 92484965266054652776169490) (lf 123709890978005) (lf 3391859) (lf 92484965266054652776169490)))) (node (node (node (lf 4764917767) (lf 12685058197) (lf 15101296800) (lf 3506557)) (node (lf 87421443301523) (lf 483359) (lf 132507057873069) (lf 13825761358)) (node (lf 8117414157133615939732) (lf 8634058123378647646346) (lf 16712114361) (lf 1876163)) (node (lf 1400875) (lf 66526963769431) (lf 3440975) (lf 138555109113976))) (node (node (lf 13624270987) (lf 12282388631) (lf 1941733) (lf 128653061865496)) (node (lf 7896026205551489900690) (lf 680003) (lf 16175169712) (lf 11677491246)) (node (lf 10805829785) (lf 13893157006) (lf 139104597409980) (lf 133054732320846)) (node (lf 12684992683) (lf 9150593986187843240088) (lf 3375457) (lf 12684992683))) (node (node (lf 1204243) (lf 9150418326558640242840) (lf 1044962122311188646) (lf 128653330300956)) (node (lf 50029859676187) (lf 1026937276964864194) (lf 2007157) (lf 13087719478)) (node (lf 1417379) (lf 102158438020455122562727954) (lf 3490077) (lf 131956025983066)) (node (lf 96768768688270) (lf 120960977617050) (lf 3391851) (lf 96768768688270))) (node (node (lf 15944596496403) (lf 11658617006051033448476) (lf 1630362445917274154) (lf 10604027934)) (node (lf 120409073868947) (lf 50033081294923) (lf 2040023) (lf 117660227125306)) (node (lf 127005875314855) (lf 14564368533) (lf 3162419) (lf 16644874360)) (node (lf 133603213615283) (lf 139103053766869) (lf 3309941) (lf 133603213615283))))) (node (node (node (node (lf 1138823) (lf 8929043885775664726162) (lf 123709890928797) (lf 3449251)) (node (lf 954862087250813074) (lf 139100906021045) (lf 129207851638955) (lf 133051511095326)) (node (lf 51129237069845) (lf 58829174300683) (lf 1892567) (lf 126456320278586)) (node (lf 8486322021408760414342) (lf 1540279456911474758) (lf 3244349) (lf 136354877866086))) (node (node (lf 11208417415) (lf 31339772796951) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 118208171548823) (lf 12685090993) (lf 132507057627309) (lf 1876131)) (node (lf 157232243359766) (lf 14832738507) (lf 2072701) (lf 16241942642)) (node (lf 129205167055019) (lf 123709622509781) (lf 3424599) (lf 129205167055019))) (node (node (lf 112160656171146) (lf 66524279119897) (lf 1612345848116297798) (lf 86871887822876)) (node (lf 31337759301653) (lf 1859779) (lf 1666395641519816754) (lf 123156980039726)) (node (lf 15100813465) (lf 925775) (lf 3293443) (lf 126458199326806)) (node (lf 15906349229) (lf 51133398278219) (lf 3514795) (lf 15906349229))) (node (node (lf 10403094675) (lf 103916399583387) (lf 136905372803303) (lf 10603487262)) (node (lf 87421711769747) (lf 12027736546106338197510) (lf 112434676543674628493180980) (lf 12214640694)) (node (lf 1482925) (lf 133605361344659) (lf 3178789) (lf 126458870415456)) (node (lf 11879702697) (lf 53332555816989) (lf 3285391) (lf 11879702697)))) (node (node (node (lf 1204363) (lf 7852171285) (lf 9298154428528259072156) (lf 3187075)) (node (lf 47830433718291) (lf 16980091061) (lf 129207784521898) (lf 11678277678)) (node (lf 1279072875734867988) (lf 129207314784459) (lf 2039929) (lf 136351925076026)) (node (lf 11879653543) (lf 14564384979) (lf 3178821) (lf 136355146301546))) (node (node (lf 335897) (lf 101717107957927) (lf 8929278099347788546210) (lf 13087473688)) (node (lf 118208171532435) (lf 103366442483872) (lf 9298226494919463764140) (lf 16107462768)) (node (lf 87421577519247) (lf 1062970472097464460) (lf 1711436585663037532) (lf 117661569302606)) (node (lf 8633913991695816810658) (lf 136904298930389) (lf 3359067) (lf 8633913991695816810658))) (node (node (lf 113811198697611) (lf 12416639129) (lf 15638257863) (lf 102265050841116)) (node (lf 828750302635278484) (lf 1745091) (lf 16443662547) (lf 128654538260526)) (node (lf 811043) (lf 1728595) (lf 3482023) (lf 136353804124246)) (node (lf 166029410254886) (lf 1558296054712647706) (lf 3359079) (lf 166029410254886))) (node (node (lf 12013723795) (lf 103366643826842) (lf 132506789159081) (lf 102265185058846)) (node (lf 102814874558611) (lf 127007486173319) (lf 139104664330421) (lf 131953610063926)) (node (lf 1368103) (lf 7852433429) (lf 3309861) (lf 136354475212896)) (node (lf 16174686377) (lf 68725987057693) (lf 3457393) (lf 16174686377)))) (node (node (node (lf 1597587) (lf 12685090997) (lf 123709890961569) (lf 3416479)) (node (lf 47830433718279) (lf 9298010295745849426076) (lf 68727060930605) (lf 12483584058)) (node (lf 121508719730837) (lf 129207314768011) (lf 1693419988130136120) (lf 14630469699)) (node (lf 15637815465) (lf 14430036119) (lf 3211591) (lf 138554572243056))) (node (node (lf 10403029131) (lf 12416639143) (lf 958565) (lf 123155503644696)) (node (lf 118209782210711) (lf 12349472928) (lf 132507057856689) (lf 16912769148)) (node (lf 87971601760398) (lf 13893189830) (lf 139104664395965) (lf 126457662455886)) (node (lf 1417261) (lf 123709622395033) (lf 3490139) (lf 1417261))) (node (node (lf 113811198828687) (lf 12416524441) (lf 15504007335) (lf 123155772080156)) (node (lf 972878685320454292) (lf 1745101) (lf 16309313715) (lf 138550143057966)) (node (lf 1859747) (lf 63228026216531) (lf 3522841) (lf 15369715802)) (node (lf 96218744414351) (lf 121510733373595) (lf 3506535) (lf 96218744414351))) (node (node (lf 14161436819) (lf 68723570860061) (lf 1925227) (lf 117658348077086)) (node (lf 102815008776331) (lf 15638143177) (lf 9298276040562678857908) (lf 12482797626)) (node (lf 96218610196615) (lf 14295916693) (lf 3309863) (lf 16107044965)) (node (lf 102816619602099) (lf 123709890977997) (lf 3424627) (lf 102816619602099)))) (node (node (node (lf 4765048839) (lf 16443220149) (lf 15101264032) (lf 3539325)) (node (lf 100615582834835) (lf 450607) (lf 139104127639757) (lf 14362632278)) (node (lf 8117414157133615939724) (lf 8634058124478159274122) (lf 16712016057) (lf 15436636262)) (node (lf 102816082665643) (lf 53332287348761) (lf 3457359) (lf 102816082665643))) (node (node (lf 11476885643) (lf 12282290327) (lf 2007269) (lf 131951596797976)) (node (lf 7896026202252887867526) (lf 811075) (lf 16175136944) (lf 13087653934)) (node (lf 123705863954585) (lf 113813011087502) (lf 139104597278908) (lf 136353267253326)) (node (lf 15906218155) (lf 9150562459341049888920) (lf 3408225) (lf 15906218155))) (node (node (lf 1812127763) (lf 1531963) (lf 1908841) (lf 131951865233436)) (node (lf 50029725442059) (lf 1630279) (lf 68727597867123) (lf 113261912113206)) (node (lf 1482915) (lf 133605361361107) (lf 3522845) (lf 133055537627226)) (node (lf 96768768655502) (lf 120960977551514) (lf 3441003) (lf 96768768655502))) (node (node (lf 29139004497941) (lf 12685107381) (lf 1630361895557480490) (lf 15369224222)) (node (lf 120409073868939) (lf 58829174317131) (lf 2039991) (lf 119859250413626)) (node (lf 100617059360903) (lf 16443482325) (lf 3277107) (lf 16913309820)) (node (lf 102816619585683) (lf 121510733455517) (lf 3252619) (lf 102816619585683))))) (node (node (node (node (lf 1204359) (lf 8929061900174174208146) (lf 139103322218701) (lf 3473785)) (node (lf 954862087519248530) (lf 139100906021037) (lf 129758144512202) (lf 136350046027806)) (node (lf 51131384569877) (lf 58829979607051) (lf 1892535) (lf 128655343566906)) (node (lf 8486322024707295297670) (lf 1540279456911474710) (lf 3162431) (lf 138553901154406))) (node (node (lf 13355901063) (lf 3825655831) (lf 133606435250403) (lf 95667712540696)) (node (lf 100615582834823) (lf 12685090977) (lf 9298240007368016167116) (lf 15436374118)) (node (lf 88521357615255) (lf 15906480331) (lf 68727329366077) (lf 16644595832)) (node (lf 129204361715851) (lf 123709622509769) (lf 3473751) (lf 129204361715851))) (node (node (lf 112161729912970) (lf 66524279021593) (lf 1612345848116297766) (lf 10940022812)) (node (lf 5972893717) (lf 1459221260487196738) (lf 1666395641519685682) (lf 11677769774)) (node (lf 1008894837821505688) (lf 794701) (lf 3326211) (lf 128657222615126)) (node (lf 8707709976289488486540) (lf 51133398212635) (lf 3539297) (lf 8707709976289488486540))) (node (node (lf 12013707411) (lf 102816351084699) (lf 132506789404873) (lf 10940039198)) (node (lf 87421711769739) (lf 113812943986823) (lf 139104664576213) (lf 15369420854)) (node (lf 1876141) (lf 8043744303020015894674) (lf 3195173) (lf 128657893703776)) (node (lf 132503030849705) (lf 68725718605853) (lf 3375473) (lf 132503030849705)))) (node (node (node (lf 1335435) (lf 12416622771) (lf 9298167940976408625308) (lf 3219847)) (node (lf 30238650343447) (lf 12684992669) (lf 1941613) (lf 12214255651)) (node (lf 121506840682651) (lf 129207314800843) (lf 66528306077753) (lf 138550948364346)) (node (lf 12416524455) (lf 14564384967) (lf 3195205) (lf 138554169589866))) (node (node (lf 1138699) (lf 101717107957911) (lf 827491) (lf 113259898847256)) (node (lf 118209782145171) (lf 12617973936) (lf 9298240007367613317292) (lf 16241680498)) (node (lf 720663361889681550) (lf 1695823) (lf 1711436585663037500) (lf 119860592590926)) (node (lf 8633859947400709554314) (lf 123709622493337) (lf 3391835) (lf 8633859947400709554314))) (node (node (lf 96217938911367) (lf 16711622839) (lf 15638257831) (lf 13087506460)) (node (lf 972865490711134356) (lf 1679561) (lf 16443662515) (lf 131953073193006)) (node (lf 1368227) (lf 50033618231379) (lf 3547567) (lf 138552827412566)) (node (lf 97318524510375) (lf 1558296054712582170) (lf 3408231) (lf 97318524510375))) (node (node (lf 14161207443) (lf 103366643761306) (lf 8855486620552901755048) (lf 10603749406)) (node (lf 120409073885339) (lf 8486466154191170060422) (lf 9298276040563618513108) (lf 133053121708086)) (node (lf 88858040197222780681601030) (lf 14564368595) (lf 3326245) (lf 138553498501216)) (node (lf 1080961229026328744) (lf 68725718556701) (lf 3482023) (lf 1080961229026328744)))) (node (node (node (lf 873787397950750854) (lf 12416622741) (lf 15101296856) (lf 3441021)) (node (lf 47832447000599) (lf 483383) (lf 139104396091627) (lf 1597603)) (node (lf 6936696433977169445004) (lf 8043708269824413548682) (lf 1693419987324829752) (lf 14631329882)) (node (lf 15637881001) (lf 972895731106496662) (lf 3342663) (lf 136355683172466))) (node (node (lf 10403045515) (lf 12416639127) (lf 1876195) (lf 15369175064)) (node (lf 6715326495144419672198) (lf 581699) (lf 16175169768) (lf 100067235512366)) (node (lf 87421510402190) (lf 113813011087502) (lf 139104127525053) (lf 128656685744206)) (node (lf 1351139265865949226) (lf 136904298930329) (lf 3539291) (lf 1351139265865949226))) (node (node (lf 927828394254614662) (lf 16711622825) (lf 127008828350631) (lf 15369207836)) (node (lf 1269787) (lf 1876173) (lf 16309182643) (lf 102266795671606)) (node (lf 10773348927599370633250) (lf 50033618214931) (lf 3277083) (lf 126458467762266)) (node (lf 792729753094504590) (lf 120410684874907) (lf 3178857) (lf 792729753094504590))) (node (node (lf 7748434236364146507923) (lf 68723570810909) (lf 1630362445917470794) (lf 119857371365406)) (node (lf 120407194820747) (lf 127557845983430) (lf 2040051) (lf 13087752250)) (node (lf 127005338443943) (lf 14832836821) (lf 3391789) (lf 16108003440)) (node (lf 100617462112403) (lf 139103322218715) (lf 3473779) (lf 100617462112403)))) (node (node (node (lf 10134610055) (lf 9002857885867424759956) (lf 1859683) (lf 3383707)) (node (lf 118207768879251) (lf 450591) (lf 139104127639725) (lf 14630469667)) (node (lf 8117414157133615890572) (lf 1679437) (lf 16711884985) (lf 15705071722)) (node (lf 129204361732267) (lf 66526426882073) (lf 3293523) (lf 129204361732267))) (node (node (lf 13624369291) (lf 828762948696850582) (lf 1892455) (lf 133051108442136)) (node (lf 7896026205551489900678) (lf 1630403) (lf 132506990739632) (lf 113261375242286)) (node (lf 15100813471) (lf 7583948877) (lf 139104060407996) (lf 138552290541646)) (node (lf 12685025453) (lf 9150593986187843141784) (lf 3440993) (lf 12685025453))) (node (node (lf 3422740499) (lf 11584825526706189451290) (lf 66528037642343) (lf 133051376877596)) (node (lf 50031738724379) (lf 56630687948871) (lf 68727597867093) (lf 117659958689846)) (node (lf 1417385) (lf 133604958691475) (lf 3359007) (lf 136354072559706)) (node (lf 96218677297294) (lf 120410617757850) (lf 3457387) (lf 96218677297294))) (node (node (lf 46731190542357) (lf 12685107373) (lf 130307900334283) (lf 126454441230366)) (node (lf 8043492070650799079562) (lf 58829979623499) (lf 1990887) (lf 123157785346106)) (node (lf 127005875364007) (lf 14832803989) (lf 3309875) (lf 128658296356966)) (node (lf 133603213631667) (lf 139103053766861) (lf 3375481) (lf 133603213631667))))) (node (node (node (node (lf 1335431) (lf 3825639475) (lf 139103322218653) (lf 3506553)) (node (lf 954862087519273109) (lf 139100906021021) (lf 129758144512170) (lf 138549069316126)) (node (lf 10478164998020038606868) (lf 120410416455883) (lf 1761463) (lf 131953878499386)) (node (lf 1384489) (lf 1540279456911376406) (lf 3350935) (lf 131957099724906))) (node (node (lf 13356032135) (lf 3691405351) (lf 8634112179769926238370) (lf 100065759117336)) (node (lf 118209782161559) (lf 12685025441) (lf 9298240007368016167084) (lf 15704809578)) (node (lf 88521357615247) (lf 15906611405) (lf 68727329235005) (lf 16912449603)) (node (lf 129205167022219) (lf 136904298930391) (lf 3490135) (lf 129205167022219))) (node (node (lf 96217938911371) (lf 12416639157) (lf 1612345848116068390) (lf 95667980976156)) (node (lf 10330573028832560988180) (lf 1646787) (lf 1666395090623021106) (lf 15369355310)) (node (lf 319523) (lf 925773) (lf 3350935) (lf 131955757547606)) (node (lf 1433647) (lf 50033349713947) (lf 3162467) (lf 1433647))) (node (node (lf 14161191059) (lf 846779546229620890) (lf 132506789404841) (lf 95668115193886)) (node (lf 102815008792731) (lf 127008023109831) (lf 139104664576181) (lf 126456051843126)) (node (lf 1876149) (lf 8929188018558074372242) (lf 3227941) (lf 131956428636256)) (node (lf 16174686383) (lf 53332555767837) (lf 3408241) (lf 16174686383)))) (node (node (node (lf 1597579) (lf 12685058227) (lf 1843297) (lf 3375485)) (node (lf 47830836387863) (lf 16980091053) (lf 68727060930667) (lf 12215148598)) (node (lf 103914386186389) (lf 120410416439435) (lf 1693419988130267224) (lf 13826023502)) (node (lf 15637749927) (lf 14564384919) (lf 3293509) (lf 133057014022256))) (node (node (lf 5033385995) (lf 12416639155) (lf 860261) (lf 117657945423896)) (node (lf 100615985488007) (lf 12617973920) (lf 1974385) (lf 16644333688)) (node (lf 87971601793174) (lf 183623744045126) (lf 1711436585662906428) (lf 123159127523406)) (node (lf 8633913990596238000266) (lf 136903762026649) (lf 3440987) (lf 8633913990596238000266))) (node (node (lf 113810124955783) (lf 12416622745) (lf 128108608413863) (lf 113260167282716)) (node (lf 972878684850667668) (lf 1745097) (lf 134706483585203) (lf 133052584837166)) (node (lf 1400995) (lf 63227757764691) (lf 3383707) (lf 123159932829786)) (node (lf 97318524510351) (lf 1558295504352788506) (lf 3424615) (lf 97318524510351))) (node (node (lf 12013756563) (lf 102816283967642) (lf 9150634525732254580904) (lf 13087522846)) (node (lf 102815008776339) (lf 14564270279) (lf 9298276040563618513076) (lf 136351656640566)) (node (lf 88859811120682653817520134) (lf 14832804051) (lf 3162407) (lf 15436914790)) (node (lf 1466419) (lf 68725718491165) (lf 3359091) (lf 1466419)))) (node (node (node (lf 1105927) (lf 16443187381) (lf 123709823844512) (lf 3473789)) (node (lf 47832447049751) (lf 483375) (lf 132507057873101) (lf 13825064995)) (node (lf 8117288054694580748428) (lf 8634004080183119200394) (lf 16712114393) (lf 15033983072)) (node (lf 1044936280432255142) (lf 1777753) (lf 3408207) (lf 138554706460786))) (node (node (lf 11476787339) (lf 100617327796375) (lf 1908965) (lf 126454038577176)) (node (lf 7895918115861830975622) (lf 614467) (lf 132506990739632) (lf 102266258800686)) (node (lf 10805829789) (lf 13893189774) (lf 139104597410012) (lf 131955220676686)) (node (lf 11879686315) (lf 136903761928345) (lf 3318163) (lf 11879686315))) (node (node (lf 927837190347636870) (lf 16711622809) (lf 15503777959) (lf 126454307012636)) (node (lf 17044376608779) (lf 1876181) (lf 1099011914909499570) (lf 12214362166)) (node (lf 1384611) (lf 63227757748243) (lf 3375389) (lf 128657491050586)) (node (lf 96768768688294) (lf 120960977617098) (lf 3359083) (lf 96768768688294))) (node (node (lf 1220629) (lf 68723570745373) (lf 1630362445917470762) (lf 123155906297886)) (node (lf 120409073901723) (lf 1663051) (lf 2040039) (lf 113262180548666)) (node (lf 100616656707719) (lf 16443449557) (lf 3522863) (lf 16242221170)) (node (lf 102816485367955) (lf 123709890977949) (lf 3506547) (lf 102816485367955)))) (node (node (node (lf 11208351879) (lf 1499191) (lf 63229100089443) (lf 85772107743256)) (node (lf 87421443301511) (lf 385055) (lf 139104396091597) (lf 14631067738)) (node (lf 1302559) (lf 630859) (lf 136904835801273) (lf 16107044931)) (node (lf 129205167038635) (lf 66526426865689) (lf 3359063) (lf 129205167038635))) (node (node (lf 13624500363) (lf 1515577) (lf 57731273482311) (lf 136349643374616)) (node (lf 1253401) (lf 1663171) (lf 1990771) (lf 117659421818926)) (node (lf 10805813401) (lf 7584096335) (lf 3162371) (lf 123159664394326)) (node (lf 11879686285) (lf 9150593986187708924056) (lf 3473761) (lf 11879686285))) (node (node (lf 5570453523) (lf 103916399648939) (lf 66528037642281) (lf 136349911810076)) (node (lf 85231410240267290920763402) (lf 56630687883271) (lf 68727597867061) (lf 119858981978166)) (node (lf 1482921) (lf 133605361377491) (lf 3440927) (lf 138553095848026)) (node (lf 11879702701) (lf 1810525) (lf 3506539) (lf 11879702701))) (node (node (lf 117108257235091) (lf 12685107357) (lf 130307900334251) (lf 128653464518686)) (node (lf 8043618171440365453450) (lf 58829979639883) (lf 1990871) (lf 12483076154)) (node (lf 127005338427527) (lf 16443416725) (lf 3326259) (lf 131956831289446)) (node (lf 133603213598867) (lf 139103053766813) (lf 3408249) (lf 133603213598867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15722e5c61d0b95 0xdc19b479b8c3a 0x1d8c22e876a8f3b 0x1e8606a826a8f3f) (w 0x17a23d1c6030c01 0x17f23d2c6010c06 0x180c2de479b8f36 0x143a3d4c6010f4f)) (q (w 0x172c2fe47ab88ba 0x1ebe1a4877e8f5b 0x17423d8c3490d01 0xc341eb47b38a96) (w 0x1ede16d83328f6b 0xcda3dcc61d0bc9 0x15342b047bb806a 0x1ef60d181dc8ac3))) (q (q (w 0x1efe3c883490ed5 0x9b23e0c3490eb1 0x7f413447c381aa 0x1d641f1865a8f8b) (w 0xb6c19d47c78692 0x199c0d1866a8f93 0x1f361a487068f97 0x7fc00a47cf8dfa)) (q (w 0x182c2bc47d182a2 0x1f4e05981348af3 0x1f56178844f08dd 0x1f5e28a87a50961) (w 0x12223ecc48f08ba 0x14e23edc1d90072 0x4ca3eec1b90376 0x125425a47df827a)))) (q (q (q (w 0x1f8e0a184188fc3 0x5a23f2c27f0e19 0xed406947e7849e 0x1f9614887e4876b) (w 0x1fa630886130b75 0x4c2051c0a30265 0x1a6c00a47eb80a6 0x14c36d47ed8e22)) (q (w 0x11c00a47ef8d6a 0x1fc635a86d90d1e 0x17023f9c54f0c1d 0x17b42cd47f58b86) (w 0x1fe60f582b28fef 0x19aa3f9c7f30ab9 0x18742d547fb852a 0x48a3ffc5b90ffb))) (q (q (w 0x1a7c00a47f38fe6 0x1ff4307469f8e2a 0x1acc39480148e2b 0x1a8438b80149003) (w 0x1bd434980148d43 0x20160de82929007 0x15b416285470b21 0x101420082d8900f)) (q (w 0x14f40e082b09013 0x94c3f3480b851e 0x1b04029872c8fcf 0x203e1fa8418901b) (w 0x204635080490e5d 0x204e39780530d85 0x52351c6a30029 0xf5a40ac0f101ea))))) (q (q (q (q (w 0x168a40bc2bf0582 0x206e2af88198c06 0x18742cf481d870e 0xe1c410c5fd103f) (w 0x1ee42ae48238a26 0x1b6434780148abb 0x92c05080ca8f73 0x15de2a68576904b)) (q (w 0xa3c413c1df0561 0xff61fe82d89053 0x1b8436e83990ddd 0x20b640f85b89057) (w 0x4d2417c6130c21 0x78c0b4483180a6 0x1a3c35a883384f6 0x20d60de86d50dca))) (q (q (w 0x1d0434d88330d7d 0x1f9a419c1bd0df2 0x9f4140877b0d66 0x1b4c0ef8168906f) (w 0x1f9a41cc77b0d66 0x1b54372868f04fa 0xa6c0ef86b68d1f 0x1a4c38086d50fce)) (q (w 0x207640e81228d27 0x20e641c81e30da5 0x1a6e3a0869b02d1 0x20ee0a7815104d1) (w 0x20f621c843b0a71 0x5a23f3c83b0fce 0x1f9c359c77b0d66 0x20e23f3c24f04a6)))) (q (q (q (w 0x77241dc6f10536 0x151c2b6483f8476 0xd40ee454782aa 0x9a4037822b002a) (w 0xe1a2b6c19b04da 0x11c09848418b3e 0x211604c812e9087 0x6dc134484781de)) (q (w 0x9aa424c27d055a 0x3dc09a484b8502 0x1b0c0d086a0909b 0x12402386bc909f) (w 0x3cc077869e90a3 0x68c0eb485381ee 0x215e023813490ab 0x3bc00a485981e6))) (q (q (w 0x68c244485b81e6 0x217e0f382ac90bb 0x16842d6c6130b59 0xed2431c3cb10c3) (w 0x202420c43b584ae 0x111c3d985a490cb 0xc8c20c4867870e 0x21ae0f482b090d3)) (q (w 0x44c042486d851e 0xbb2089c21906fa 0x184089486f857a 0x34c06884170227) (w 0x199c14c86b690e3 0xa7c14b866a90e7 0x43c042487390e6 0x4bc1bc821900c6)))))) (q (q (q (q (q (w 0xabc050882510e2 0x772087c24b0286 0xd4c3aa482582fa 0x117422348718f02) (w 0x1a2c35d801490eb 0x1c3c34c801490ef 0x1a0c20f867e8d33 0x21ee0d081d890f3)) (q (w 0x5340c0487d8096 0x21fe0c784ba8303 0x5c4440c1e303b5 0x22160f982689107) (w 0xbcc25d488784f6 0x152e2a585ea9113 0x17ae35f83990da1 0x194c3b683e50e9d))) (q (q (w 0x223630e85d69117 0xbac19c488f8bfa 0x224e22d84ba9123 0xa9413548958a2a) (w 0x5740b18258912f 0x226e09c86329133 0x17ba2f9c6030be5 0x123425c45ef8c3a)) (q (w 0x227e4498510913b 0xce2450c1950975 0xc8c18b48a385d2 0x203402983d907ba) (w 0x7ec13548a5838e 0xaf41608394914f 0x22ae446860e9153 0xcea456c5ef0bc9)))) (q (q (q (w 0x84c14948af85d2 0x22ce2fe85149163 0x185245ac3490e8d 0x1526300852f0a92) (w 0x12aa45bc4390955 0x22e623784b9059a 0x228445dc4bb086e 0x22fe0128338917b)) (q (w 0x9aa460c50704b1 0x17fa461c20d0426 0x4e405148c5905e 0x1f2617b87c88147) (w 0x9ac13781b90359 0x124027885b118f 0x14fe305853e9193 0x1a12465c3a10a25))) (q (q (w 0x184c2f848cd89b6 0x3c41b088a48be3 0x203435e804d0d32 0x17bc2fe480d90a2) (w 0x2322452c4c310a3 0x123425a48c983f6 0x19c4387880c919f 0x1e0c281874a901b)) (q (w 0x13dc27c874291a3 0x233434348d191a2 0x13d427c8748919b 0x1e5427f874a91a7) (w 0x14043a448d391a6 0x13fc37648d58dba 0xcda46ac8d50a0e 0x6dc15648d7861e))))) (q (q (q (q (w 0x6c40d688d984fa 0x7740ef81ae8363 0x175c23b48db83b6 0x20bc2f3454f8a9e) (w 0x23760f384ba8baf 0x1a8246fc0270671 0x6dc0d748e181e2 0x239646f81dc91c7)) (q (w 0x772473c36f0819 0x236c474c14d029e 0x23ae07b83d891b7 0x1602476c8ab08f5) (w 0x136c297454d8a9a 0x1cac27c873a8b03 0x232e12088ca91df 0x10a2478c053066d))) (q (q (w 0x4ca479c153086a 0xfac29548f5809e 0xec01e848a91ef 0x1dac120889a91f3) (w 0x23ee186833a9137 0x1da247ec30d066d 0x13e427f876b09b6 0x24061a1876691ff)) (q (w 0x240e01b80390915 0x1452482c3490e6d 0x125424349078f52 0x242e26c85369213) (w 0x762486c02703b5 0x125429b490f8346 0x244e1a4863a9223 0x245637084fb0ed5)))) (q (q (q (w 0x245e27d84f90db9 0x246627b84f50851 0x246e28085050851 0x13c029885b0351) (w 0x53c09781330076 0xff61fc83fc923b 0x4ba48fc9050e5d 0x13c43ee492180da)) (q (w 0xddc278492382c6 0x249e140826c924b 0x14ea494c1e70d01 0x1234485492b8422) (w 0x248c0d6490b8982 0x24b607c83d89247 0x762497c5ed0bb9 0x762498c1b9037a))) (q (q (w 0x8c0c149338316 0x24d60ec81dd0316 0x236c49bc03b03b9 0x176630985d89273) (w 0x24ee1fc835b07ad 0x14ec26b820f0401 0xdc41b3493d8a02 0x250612482ac927f)) (q (w 0x234a4a1c2810a71 0x9ba468c8d1083e 0xdec29e48d381ee 0xafc16083dc928b) (w 0x252609e812e928f 0x252e027805310ed 0x231a4a6c30d07b9 0x14ea463c26f029e))))))) (q (q (q (q (q (q (w 0xbc40cb494f8502 0x254e1fa88cc92a3 0xcd24aac48f0a61 0x180c2e74957809e) (w 0x2566173833a8b9f 0xf5a4adc3f305b1 0x3c409a495d87e6 0x12e40c9846e92bf)) (q (w 0xe9416c4961896a 0xec416c49638746 0x259e17782d892cb 0x144a4b4c32307b1) (w 0x242c23a496b873a 0x25b60d281dc9217 0x25be30b892f08f1 0x524b8c0530675))) (q (q (w 0xac2311c62b0c46 0x162a4b9c2b30426 0x14fe16280010a7e 0x31c03e80790052) (w 0x14cc10d84f292eb 0xa0413f840a8a67 0x55e0ab801492ef 0xb3416983bb0835)) (q (w 0x4c403487de92f3 0x25f613e826c92f7 0x106a403c80702a9 0xddc29b43b18762) (w 0x25464a882ec92ff 0x211a213c435084d 0xc3419949818276 0x14ea4c2c6bd1307)))) (q (q (q (w 0x14ec369498787ea 0x25a64b483dc9313 0x10a627f85030851 0x262e17c83010a7d) (w 0xf641eb803d062d 0x12ae19384aa931b 0x19a44c7c0f704d5 0x264614b829f0daa)) (q (w 0x9ba4c9c3530db9 0x265607b83dd0906 0x11d24cbc1eb096d 0x118c25d4999891e) (w 0x267609f82ae9337 0x267e1aa834d0a7d 0x26861d983ad05b1 0xf324b2c3ab12c9))) (q (q (w 0x12aa4d1c2ff01b2 0x269625d84b50382 0x16c24d3c5e50961 0x11ec1e485dd0bda) (w 0x84410d82688bbb 0x26ae1f083cc9353 0x1eea499c93303b9 0x1ffc20847bb807a)) (q (w 0x17da4d7c3cb135b 0x26c62d984c10b86 0xcba4d9c0e90261 0x16662d186030b32) (w 0xd0436149b5870e 0x26e61f086d2936f 0x1e9e2d187a70821 0xcfc36649bb870e))))) (q (q (q (q (w 0xb124dec6d3092a 0xe8420845918b22 0x26f61f089bc937f 0x16e424a89b90821) (w 0x167c19f861d0d9a 0x27061a086bc9373 0xaba4e1c18b0301 0x16ec20842918522)) (q (w 0x14ac4e2c6110c26 0x6ec0d449c787c2 0xa1c32349c98fa2 0x272e1f083e30da6) (w 0x2622420c61d1081 0x1af24e5c3e11396 0x271c36949cd936e 0x272a4e3c4d909ca))) (q (q (w 0x26f420849cb87be 0x11241148386937b 0x18742e9859f0453 0x273e2e085b90b86) (w 0xa7435a49bd937a 0x274e20a86c293a3 0x117422187ad0a29 0x4d24eac6c90d9a)) (q (w 0xdc4e449d78092 0xcca4e4c4d30916 0x276635d84ff05da 0x169a4edc3490d99) (w 0x69c3e849dd8b86 0x122c14a86b713bf 0x140435a86bb09ae 0x1adc42d826e93c3)))) (q (q (q (w 0x216e269847f052a 0x1ad414e866713c2 0x1a2c2f589c70a02 0x10524f0c48d0d76) (w 0x6a24f1c37706f6 0x83c12f82010016 0x6ec25688090a76 0x106a4f2c4d70916)) (q (w 0x904312813d075a 0x107414e89d50cce 0x1aec363868b13ca 0x2ea4f2c6b505a6) (w 0x23e409881350276 0x27244ef81a90016 0x272628084d70916 0x27224efc13b0835))) (q (q (w 0x126414e866710b6 0x1b4416e89e313ca 0x1afc27a89e10d86 0x276435e86bb09fe) (w 0x140435a86c90d82 0x277c333485b8d16 0xe5c1ce8625053a 0x1b0c28086b510b6)) (q (w 0x1afc27a86d113c2 0x274242dc6c109fe 0xf7440a86670a02 0x216e35d868b10b6) (w 0xcba4e3c48d138d 0x274a2cdc5ed0b36 0xdec1bb86c1138e 0x18940a18416938f)))))) (q (q (q (q (q (w 0x271c2f5839d0d86 0x13fc35f837706f6 0x4ba4e3c4f50da2 0xa7433349c98272) (w 0x277e19f86bc93b3 0x1f444f0c2950d6d 0x2ea4f3c6bb13c7 0x199c09a81310272)) (q (w 0x2c47c8039053a 0x140435a847d13ce 0x11f44e384d709fe 0xe409849e790b6) (w 0x1a2c40a89d893d3 0x278c26b48158d76 0x274a4f1c6bb06f6 0xf624f5c3970bd6))) (q (q (w 0x279c18989e3102a 0x216c23e85010d6a 0x216e1bb8414902b 0x278e19b80210665) (w 0x278c4ef49e78d7a 0x16924f6c6c30d9a 0x274a2f6c3870bda 0xf5c18686bd0682)) (q (w 0x271e1bb837b138e 0xab24e4c09f1391 0x5a44f7c1eb1142 0x122c0d481f904be) (w 0xc363868b09a6 0x10744de49f18932 0x1af416e89f109ae 0x140435a86c913c6)))) (q (q (q (w 0x13d44e385eb13da 0x1b0c40a84ff0d7e 0x24f436949bd8d82 0x1a2c1ef83e11396) (w 0xab41308134927b 0x12ec19c8195004a 0x9c43e149f183d6 0x18642d585311356)) (q (w 0x17042dc85c30c3a 0x13d42f586c10822 0x125436989e109fe 0x11f4240893d13b6) (w 0x123436189bd05ee 0x271c28086b5000a 0x279a2e0c6c1102a 0x140436489e505ba))) (q (q (w 0x271c27a86d10d7e 0x1f0e2e084ff102a 0x5a409e81eb0561 0x135c24581f904be) (w 0x8a249ec6c70d16 0x14c2114c5a10b9a 0x8a41f286130c22 0x9bc13880e70c8e)) (q (w 0x1074269847f04d2 0x199c24c848d127a 0x125436982dd053a 0x13fc35f85010d6a) (w 0x1f0c4f186bd13c2 0x271c28086b50d92 0x1f0e2e086c1102a 0x33249ec143055d))))) (q (q (q (q (w 0xa74333813b013e 0xe74312841506fa 0x140435a87c3072e 0x205427a86d10d7e) (w 0x1ad23e1c5c109fe 0x8fc15649ab93b2 0x16ac30e85fd0a2a 0x39c32383e5079a)) (q (w 0x70c13680d51356 0x1b1c29184ad0382 0x20244a745ab8d82 0x1aec36385ab0da6) (w 0x12b4404853a8b57 0x16ac1008163041e 0x1b1c34586cd08ba 0x80600286c90d76))) (q (q (w 0x2744333894b13e1 0x1b1c34581f902d2 0x16ae28080050006 0x27824dec1430835) (w 0x126428086b50b56 0x1b4428082d30402 0x26f4312420189ea 0x8042d5c397073a)) (q (w 0x11f4240831509ae 0x1aec2e087c305ee 0x13fc35f800305a6 0x20544e384f50da2) (w 0x122c13281a88403 0x9a435b45c189a6 0x8a23e1c27104e6 0xb7429886110c26)))) (q (q (q (w 0x11fc3e189e30d7a 0x12642e084d7083a 0x191c36185eb13da 0xf7c1fd83f10da6) (w 0x1a2c1ee83d71276 0x1ad400186c9091a 0x13d427f86bf0a02 0x8a61008815138e)) (q (w 0x26ea1fdc3970829 0xf7c4e48625012a 0xa7433380f707b2 0x1ad42f589e10d6a) (w 0x7ac15645c18d7e 0x1ad407b89d88c23 0x1b0c1f883d913c2 0xc3435e82dd0b82))) (q (q (w 0x1ad435f82010452 0x205428084ff09ea 0x1b42100c4fd0d92 0x278c176422989ea) (w 0xe9c20a45c18666 0x205609e88728f87 0x1ad249dc3430d79 0x26ee439829d03fa)) (q (w 0xeec14e813b0ccd 0xcfc36184150832 0x13d435a85c10d7a 0xc9c192850109fe) (w 0x80416c84970d9a 0x4ee27e86c70d76 0x1b34100c3490d85 0xb744dc8382867f)))))))) (q (q (q (q (q (q (q (w 0xc9c20a49b98d7a 0x1adc07b8666937b 0xa7409e8666938f 0x171c305858a93b3) (w 0x110c26e8423058a 0x170c2fe85d30f56 0xe0c2cf85a70c3a 0x21ca211c2dd08ba)) (q (w 0x1174221458b8502 0xcf619e84228b3f 0x108e2de88190709 0xcf22d3c9ad0791) (w 0x170436986bd13d6 0x1ae4192849b064e 0x11cc35d86c50d12 0x1b3436886bf0d92))) (q (q (w 0xdbc4ed89d2867b 0x1b1c19e82d906da 0x4ec1a584bf0d76 0xcf627a84ff09fa) (w 0xc4424580370675 0x1702176c2ed002a 0x16bc1e4849b85ee 0x26ba2d1c5a30c06)) (q (w 0x189433389c901aa 0x168c1c28095012e 0x1ad435d868b05da 0x17ac4dc83e10d7e) (w 0x1b044e986bf0d92 0xd741ad836d06de 0x125424b86d305b2 0x13fc27a84d1067a)))) (q (q (q (w 0x4ec1a584fd0a02 0x271a09dc6bb0d8e 0x1702176c295053a 0x277c35d833d8612) (w 0xd7619e82d886b7 0x1b32268c30b12b9 0x163c162435b86b6 0x168e09e841a8b1f)) (q (w 0x16ca2e3c45b0969 0x3ec1ee45b38b86 0x1a2e4dd86668c3b 0x25761f085bd0821) (w 0x167e364859f0d99 0x1806300860312b9 0x17b2301c3970835 0x167c4ea85d1044a))) (q (q (w 0x10641ba841a844b 0x2744333813d0b3f 0x17b619f85010ba3 0x39c4aec27f04d5) (w 0x26e622d84b6935b 0x4ec36389610bd9 0x21a424245ed89ea 0x894333841d027a)) (q (w 0xb742d586b5053a 0xd744b086c90d7a 0x13fc35f85010276 0x17b416c84f50da2) (w 0xd6a112c6c70d76 0xb6411286c312c2 0x4ec35d86c70bda 0x6a209dc4f509fe))))) (q (q (q (q (w 0x4ea112c25f0372 0x20841c1413b89fa 0x9ba1aec51506b7 0xb0c47945ab81aa) (w 0x109e0a984268bdb 0x612102c1510409 0x10ec2764185829a 0xd96160836489db)) (q (w 0x10aa278c43b09e1 0x544101442b82a6 0xda616083688407 0x6aa0d4c14f0351) (w 0x53c0d741ab829e 0x6b60a781ac835f 0xd9a18ac2bf0629 0x5340c143678582))) (q (q (w 0x1f5621b87d48307 0x13ca277c43b09dd 0xafc18c44f38876 0x12a621c84a88633) (w 0xc6a18bc2bf062d 0x10dc236431b857e 0x11c621b847088db 0x1292256c4390959)) (q (w 0x10e425344a58872 0x11be21b846e894f 0x24fa434c0491295 0x10ec49248f38582) (w 0x24660a98918924b 0x246a471c14f11c5 0xdec299491b82a6 0x10a60a984288a67)))) (q (q (q (w 0x892176c29b05d9 0x10bc230422582a2 0x118621984e2885f 0x7c2270c43309c1) (w 0x51c0b641498292 0x7c615c835882db 0xb8a0a3c14702dd 0xad4170416f856a)) (q (w 0x52e0a5842085c3 0xed2171c24b0d1d 0x20dc3f343598286 0x10861258692876b) (w 0x24d20d8c14f0361 0x12446b44e391d2 0x1a4e15e89508d1f 0x267a15bc2b71315))) (q (q (w 0x5642b647e78572 0x20de0a789228adb 0x2464c0111191 0x151400045438a86) (w 0x62a080008a8b 0x5522a0c56302a9 0x159c0aa45638aca 0x159e2b481548acb)) (q (w 0x6d20aac56b02a9 0x161415041b58aea 0xb162c682c48543 0x15420dac6130369) (w 0x170c2ac45518b86 0x154e2c485528ab3 0x15ba2adc5890ab5 0x182c15045698c16)))))) (q (q (q (q (q (w 0x158e30685628543 0x1592162c60d0589 0x178c00045658bf6 0x159e2f185668003) (w 0x150a2b5c5b70b39 0x16dc2c745438b6e 0x15d62c3857e8adf 0x522a2c5870a89)) (q (w 0x56c00a414d829a 0x54e0a9801482b7 0x520a7c14f0029 0x56400a415182a2) (w 0x15fe332801482b3 0x522c2c6a50029 0x1aac00a45878d5a 0x163632280148b13))) (q (q (w 0x522c7c6af0029 0x1c0b440158d4e 0x360068168800f 0x5a2008c01102d1) (w 0xaec0a541698d2a 0x1c64351414b885a 0x10b616184268577 0x1f52215c4350855)) (q (w 0xb0c48c459d831e 0x170e161891a8b6f 0x10a2299c43b0a65 0xb0c0a944298586) (w 0x5a638c816882a7 0x16122bfc66f0afd 0x1c8c2c345858e36 0x162639085888b0f)))) (q (q (q (w 0x163a2c6c64d0b19 0x1c7400a458f8e4a 0x178e14d8990802b 0x1ad22fdc0531191) (w 0xd6c3d5460b93b2 0x182c0fe881486b7 0x184e2d685968c1b 0x7040ae846f0975)) (q (w 0x19364b08645916e 0x199614a824d0d69 0x1a56006800702a1 0x422351c3df0831) (w 0x6b2352c61b0ab6 0x9a40b186a78076 0x202429984f304d6 0x9ac01d80fc8d57))) (q (q (w 0x1abe07e826a8d5b 0x1c660058071118d 0xe122bec5430af9 0x1c76289871b9042) (w 0x167a390c281130d 0x1aec36382d90c1a 0xdbc1bd860d89ae 0x1aec36382d9084e)) (q (w 0x253c36947d58276 0xdb41bb860c9193 0x4ec213860b082e 0x1aec36382d90a02) (w 0x1e8c28a460d8faa 0xf3415785af047e 0x26d23eac0d504c2 0x135a46bc9490112))))) (q (q (q (q (w 0xd9446b87d50d56 0x199c35b83971302 0xa7414a841b12f2 0x140435a84270c16) (w 0x1b3422e83df05a6 0x1b44363832712c2 0x1b2c36082ff09ea 0x170435e82dd0276)) (q (w 0x1afc35d860d0646 0x1062355c6c909fe 0x140435587d58c16 0x1aac1f987d48d57) (w 0x16c2306c5010c1a 0xe418c459b8b36 0x22da355c3390666 0x235e25a84bb0382))) (q (q (w 0x201a474c2f7066d 0x1b41b2491988be 0x248e2a989749237 0x46c03082190105) (w 0x6b249ac12f022e 0x9bc13e893f806e 0x14b24a5c13104d6 0x1c43b45d78bae)) (q (w 0x7a44a8c00d0022 0xabc1588253049e 0x1407f498b8d8e 0x267e140853c9323) (w 0xf22306c4fd0c19 0x20bc2e646138c26 0x1afc283860a936b 0x26ee38a83ca8c17)))) (q (q (q (w 0x271e1e588610709 0x27261a9839d011e 0x199c31280d90c16 0xf7c20d813d0286) (w 0x1b04201864706ea 0xb6430686cf07e2 0x182e36886bb0d8e 0x174238ec0950e39)) (q (w 0x1aec36382d909f6 0x16cc2e945d18c16 0xbfc16e84430792 0x94412a89508c17) (w 0x227429849d18d8e 0x3744dd852e93a7 0x199435b49d584e6 0xc43783388ccb))) (q (q (w 0x12e24ecc3190072 0x174420a49df8932 0x206e40d812293cb 0x279e05780a910ed) (w 0x12b24f5c3710a75 0x121424589ed8376 0x27ce04a838493e3 0x1c724fac01f0299)) (q (w 0x167c16c471d8482 0x27e635d86c713ef 0x3644e483e51191 0x144a464c13d0cce) (w 0x232440a45498a92 0x18944fc81410c8e 0xe8c1d683770d7e 0x1aec36382d913ca))))))) (q (q (q (q (q (q (w 0x183436786d10ba2 0x17c62f884c09193 0x1b224fdc08f0709 0x24bc2d249fd8a0a) (w 0xb7420f838308ea 0x26624ffc35305fe 0x136c20f87ab111e 0x1ed436589fd111f)) (q (w 0x1b3436886cf1276 0xbb435a83d705ee 0x1c843694a0187b2 0xddc4fc88151402) (w 0x18344f2839706da 0x174435d86c705b2 0x2072390c8c90d82 0x1584091481d85ba))) (q (q (w 0x107c23a89f98bc2 0x1ed44b086cb091a 0x199c047881d0d7a 0xbdc06a8419027a) (w 0x1afc1eb83d90c4a 0xe5c1d1836d075a 0x1f5428286c9082a 0x1aec36382d90e42)) (q (w 0x1b0430686cf0ba2 0xf944ea43a39192 0x174626d86d2875b 0x124e2498491100d) (w 0xacc15781bd03d9 0x1f5613882ae8e43 0x23260f4827d0561 0xb641d183ab13c9)))) (q (q (q (w 0x5ba1d1c6bb0d8e 0x27c20b7c5450b2a 0xf941e54545861a 0x86c29e459581b2) (w 0x86e10d84f093ab 0x26724d8c9b10791 0x86c29e49e58496 0x1b1c4a8421b8a6e)) (q (w 0x171e2e3850e8a6f 0x10424a8c37512fd 0x254410d497f8fea 0x2806417852a93e3) (w 0x233a501c48f0a55 0x233e287852b08b6 0x522212c4250909 0xc2c24242238446))) (q (q (w 0x27142974a05892e 0x280e26d8a02938b 0x133e29d84cf04d5 0x13ca211c4230821) (w 0xa2c29c4a07859e 0x282e1f584109413 0x80a506c2f7065d 0x9bc1368a0f841e)) (q (w 0x1f8617987e09423 0x284e1ed807106cd 0xb4c1f9830b09a2 0x285616e838289a3) (w 0x1b2238cc0730e31 0x67c2564a1789fa 0x34a50cc48b090a 0x44e15780d10226))))) (q (q (q (q (w 0x286e13e819f04d9 0xf6a10dc49f0435 0x2c0388a1d862e 0x2124c6c98d06ce) (w 0x287e06880d300c2 0x1214245832713d9 0x288612682ac93db 0x242a511c7e90a61)) (q (w 0xf641ed834b05ee 0x289624b84849217 0xebe1db83af05b1 0xf5a1dbc4970969) (w 0x150c2b94a139426 0xa1429e454382da 0x1bc1014573893a 0x28a61348a2784da))) (q (q (w 0x28ae16782d30745 0xf32516c3230f85 0x28523ffc4110ffe 0x3540974a2f86a6) (w 0xc9c19283d69463 0x28d607b826c9467 0x14e250bc2dd142d 0x9f41564a378942)) (q (w 0x28ee17b87b69473 0xf2251ec2f70665 0x207c3fe83831476 0x27b41698a129477) (w 0xbbc2e045458a8a 0xc1c5094a3f8666 0xbc02d816e9483 0xe0c1e483cb0032)))) (q (q (q (w 0x12345004019870a 0x280624e853882df 0x15124f9c39b13e5 0xd4c00c4545861a) (w 0x28961848a248033 0x164a3d4c7a90821 0xa2c29b4593858a 0xa041344a43851e)) (q (w 0x291e462850e948b 0x12c251dc3531475 0x9341574a4988b6 0x15bc2fc84e09497) (w 0x2936178833289c3 0x293e1b180f907b9 0x14da528c3250969 0xb3419e4a5383d6))) (q (q (w 0x1f844a882d8867b 0xc9432247e1892a 0x25464b083370c8b 0x258246bca5111ad) (w 0x7fc13746458c8a 0x34e10c80d294a3 0x16e440f87fd0031 0xbac19d40198822)) (q (w 0x17de4ee85f694ab 0x12a210dc2d30435 0xb9419c4a5785a6 0x29661a9838485cb) (w 0x4ba52dc3530705 0xd4c38e4a5d8152 0x21841c44a5f89b6 0x13e43684a618792)))))) (q (q (q (q (q (w 0x29061f98a4094c7 0x25941d383f31425 0x299e17786aa94cb 0x1682534ca43055d) (w 0x7a452945f18be2 0x27ee40c89fa94a7 0x14e2535c07306cd 0x9fc4394a6d8382)) (q (w 0x288c2084a6f826e 0x1a2c3674a2387d6 0x27161f589c48d17 0x29c60af816303d9) (w 0x522539c277100d 0x130426183510442 0x15042e485790296 0x9cc22f84930a8e))) (q (q (w 0x62c0f6414b84ea 0xd463d485148443 0x11c22a3c4db0a91 0x124a2bcc2f30326) (w 0x52a26fc4df09ba 0x144c28787ab04ee 0x136c2978a030a56 0x16ec41785b90bde)) (q (w 0x14c20a5c5bd0f46 0x9f44e845c989be 0x6fc0f646658cca 0x4e412589aa837f) (w 0x8c036814c94eb 0x29e61a086da94ef 0xd243704a7b8dc2 0x29fe1a486ea94fb)))) (q (q (q (w 0x2a0601a80e30f71 0x1b6a541c3430dd5 0xd043704a858686 0x2a261a087ee950f) (w 0x1b84545c04f14f1 0x2a3e0d1826e951b 0x1b6a548c33b0db5 0xe843774a938672)) (q (w 0x2a5e19d8a78952b 0x1b7254cc1a704dd 0x26405586270736 0x2a7602583369537) (w 0x1b94008800d0f71 0x2a8625d8a7e953f 0x26ba551c1e703ad 0x1c54f4aa587c6))) (q (q (w 0x113622681d6953f 0x2a9e25d818f03ad 0x143a554c1a304d9 0xdb41b24aab89b6) (w 0x115e22b81da955b 0x2abe499818303b9 0x2ac652d835310c5 0xf5a4adc37512b5)) (q (w 0x1bc2559c3db00e2 0x6bc0eb4ab58a7a 0x20bc44e852a956f 0x14c19c4ab98bfe) (w 0xdb61b6891a9577 0x246e21384d70a11 0x22ca38dc71b0a29 0x14ec37848b3903e))))) (q (q (q (q (w 0xb742cc8a2e957b 0xf3c43083828b33 0x2afe0fc826890c3 0x2af61ef83e51579) (w 0x1ee2560c0271575 0xc52561c0f301de 0x2b162458487064a 0xee61dc82cf0779)) (q (w 0xaba1dec6e5153d 0x9aa54fc289049e 0xc8c4b34ac783fe 0xaba4b3c3370672) (w 0x245c3774ac98512 0x11ba565c3a10736 0x112c17885c109f2 0x14543d684468897))) (q (q (w 0x941c980ba8f5b 0x2b360c781828727 0x29f2567c7a30f55 0x20bc2e44a7d827a) (w 0x172622e85150bfe 0xef2568c17503ad 0x9a2569c27d04f6 0x1ee256ac26d00de)) (q (w 0xef256bc0690f76 0x12e256cc24f04a6 0xd2433b4adb83ce 0x2b7e1fe83d895bb) (w 0x80a570c48d08ed 0x740a84ae38422 0x78425c4ae580d6 0x1eac42884c095cf)))) (q (q (q (w 0x2ba61a1881290a3 0x5424afc0ab12bd 0xd0c3974aeb80d6 0x1cda577c76715db) (w 0x2b32578c3490976 0x5ec46d4af388c6 0x53c0a681dc95eb 0xaf415f897095ef)) (q (w 0x228e02988a292e3 0xcdc173803f155d 0x3d447042e78672 0x2be6055812e91c3) (w 0x14ec29c83270811 0xad42c982e095f7 0x164e0f48a3885c3 0x11ec2e6c5d90b99))) (q (q (w 0x1a9429845d98892 0x2bfe462851095fb 0x1622580c1c30959 0x12e43834b038692) (w 0x2c1e1a486fc960b 0x1fb2584c36707b9 0xf6a585c0af0152 0x2c3630e836706de)) (q (w 0x2c3e001800b0175 0x1eaa588cb0b0269 0x40c4aa4b1389b2 0x2c560e084a88207) (w 0x2b7a462c8c50a59 0x251c16783f913d6 0x27ae55c851287f3 0x224255cc4db0742))))))))) (q (q (q (q (q (q (q (q (w 0x107c23b4adf809e 0x299e5338808962f 0x14b258cc2f110dd 0x83c1024b1b891e) (w 0x2c7e20f84c2963b 0x9a40dd84050951 0x289a590c5390a76 0x2c8425481630fba)) (q (w 0xc942454a278a72 0xd0c37b4b23890e 0x2c9e1a08766964b 0xa6c3344b298e6e) (w 0x1ebc3b14b2b853e 0x121c580826c8f5f 0x47c3454b019646 0x13ec385468b853e))) (q (q (w 0x1c2c34b2d8daa 0x1a597c777001a 0x1a52598c1e303be 0x6ba599c1e303be) (w 0x2cd615681d70372 0x1b8456c8143104d 0x92c14e829905c6 0x1c044c0867a966f)) (q (w 0x32451849818022 0x25dc1f28417079a 0x50c16a82d70caa 0xf32518c27f0782) (w 0x53c2c683e50b56 0x5a40068695000e 0x16ac518867a8b57 0x50c15883b504fe)))) (q (q (q (w 0x200a2d5c253049e 0x28c6380800d000e 0x1c0a7814d03ad 0x135a59cc169001a) (w 0x3243bb812f04c2 0x105c2c083a9155a 0x19ec32a897707ca 0x10ec16a82d70ef2)) (q (w 0x1ff43078b39086a 0x9c412b83c10b56 0x9fc1da829b0a6e 0xa5414e89811462) (w 0x93c129824b077a 0xaea064c1430562 0x4bc098809f008e 0x95e3a9867b01ee))) (q (q (w 0x15fc0a788d30d3d 0x95c0068695000e 0x14dc4c08a310192 0x5a414d829d052a) (w 0x94c127824b077a 0xa5440140c98286 0x27c02681328753 0xea61d487b88b57)) (q (w 0x234e37d82950dbd 0x21123fdc7fb0cd1 0xa6c4f0484581e2 0xb8c14b86b493c3) (w 0x1baa171c24b13c2 0x70c556c3430972 0x6e40ec81c70fde 0xac413e82e30496))))) (q (q (q (q (w 0x2cf61a187069677 0xa5437b83431609 0x1fec0ec80531676 0x6e40e182e3166e) (w 0xac4207824b04fa 0x3400a4b058286 0x2cde33f87710b56 0x10e400f800d02a5)) (q (w 0x217424581d703b2 0x21f43984b3b8346 0x95c2d582ff0576 0x2cec59b8b390cf6) (w 0x11c33d425785ee 0x2cde0d0800d03b2 0x14dc4c082571461 0x32414d829d052a))) (q (q (w 0x92c0a18b05077a 0x16aa064c253049e 0x95e003867b0272 0x95c59b82bb1671) (w 0x211a12bc3bd053a 0x95c008867b0272 0x26ba12bc3bd053a 0x2b542bf48478732)) (q (w 0x7640eb801f006a 0x2c160cd898184da 0x7640eb803513e9 0xa7436c819b13eb) (w 0x2cee1a989ae966f 0x9b40cd8ad5166d 0x66c1588139160a 0x93c125825704fa)))) (q (q (q (w 0x2cac53a425784a6 0x14da53ac24b0272 0x2cde569827d0536 0x92c12b8a750562) (w 0xac212bc253049e 0xb8e12b82e314ea 0x29d614e82990da9 0x1fec0e38a8903b1)) (q (w 0x2b640dc86e114ea 0x29d43fd81390562 0x92c064825705c6 0x2d061a086f6967f) (w 0x1fec0ec8b4380a6 0x4e415881b914ea 0x28c25a2ca750ff6 0x1bf45a28b478022))) (q (q (w 0xb8c59f82950e02 0x93c12580c904ae 0x77c35a40c984a6 0x92c14a829715b2) (w 0x4b40e78ad484af 0x99a171c09901de 0x4c40e7804702a2 0x2cfe17181690b56)) (q (w 0x2d1602983430d31 0x3cc0a7815104d1 0x5a41718b3f0b56 0x442bf42e383be) (w 0xb8c33d8b31001a 0x92c0ef83bd053a 0xa8c1548253049e 0xb8e06482570842)))))) (q (q (q (q (q (w 0x3324d5cb2b1355 0x28ac30680850766 0x9a4101833f013e 0x9b407980e710ee) (w 0x6dc56a898b1356 0xf9455a40858a6e 0x23d454240cd87be 0x1bac1368ac3013e)) (q (w 0xa6c56c81b71192 0x108417189ab010a 0x32415482a304ae 0x216129824f0496) (w 0x1fea064c0f304d9 0x2b544fa425794ea 0x10860088b3885c7 0x66c171c2e304d9))) (q (q (w 0x19bc33d84211317 0x2cae1a18670956b 0xdbc1b44b3980a2 0x342bf436987a2) (w 0x19ec008867b000e 0x14e41bd84f0967f 0x14425a5c53d1693 0x231428848a5914a)) (q (w 0x2d3e5958680969b 0x99a5a8c1e113e9 0x2d325a9c1d70456 0x75a5aac48f08ba) (w 0x3bc09a4b578466 0x144a5adc09916b3 0x1cc1ee47a98f52 0x121c0e1826896bb)))) (q (q (q (w 0x2d7e0cf85c3045e 0x9a21d6c3530759 0x6340eb4b618426 0x15ca5b2c19116c7) (w 0x15ce142849d1692 0x6ec5a4c22f04d1 0x2da62e5844496cf 0x9a2423c353108d)) (q (w 0xa145144b6b8406 0x2dbe1b7836496db 0xf744b48053062d 0x25164a284f096e3) (w 0x1dd25b9c7dd0376 0xd0439e4b758692 0x2de61a0873896ef 0x2b9a5bdc9011025))) (q (q (w 0xd0437e4b7d8942 0x2e06026813496ff 0x2e0e0cd893104d9 0x7525b0c20d16c1) (w 0x13ba5c2c191031a 0xd044824945928a 0xf841f18660920b 0x2e260798b40970f)) (q (w 0x1a625c5c0ef1681 0x2e245c58b8d8682 0x3cc07786a09713 0xd0c2c44b8b8dfa) (w 0x2e4628086ce971f 0x18c25c9c3a11549 0x18925cac75d0742 0x1b4436086471726))))) (q (q (q (q (w 0x2e5e09e8b7e9727 0x16e25ccc4bb1201 0x11c1d44b9b8a9e 0xa541de4b9d809a) (w 0xf8c3254a319462 0xa543804b9f8dfa 0x17125d0c011077a 0x25645424ba39246)) (q (w 0x79c0ee86eb0306 0xec01e8b8503b2 0x4c405580b10752 0x141c14b86b50266) (w 0x79c54143a9852a 0x1fbc10982b112b3 0xa5414b86b50752 0x125425b4b858a0e))) (q (q (w 0xa540d78a83174b 0x654158829316c6 0x2a045c2825903c6 0x11c3f780ab025e) (w 0x22641d4804d0fe2 0xa5c35a84f9010a 0x1ba21d4c2950a0e 0x12dc5d2848d162e)) (q (w 0x22343d1851508b6 0x2aea3f8c5b90b7a 0x12ec0ed86db0b3a 0x1bac35a8a890682) (w 0xaa409e86e10692 0x141c14a82970752 0x6340c143a989f2 0x2a060ec81d7009a)))) (q (q (q (w 0x27aa5a1cb4313c1 0x192c38683eb09b6 0xac40d78137092a 0x60c25c82130006) (w 0x2d0c0ed818d04b2 0x1c241a487071502 0x226411f84ff0a06 0xe8428386d513c2)) (q (w 0xea431484f90e16 0x79c3e649eb810a 0x141c36a89e113d6 0x23c459249eb8752) (w 0x106c20c89630646 0x1c0437a88dd0e0e 0x141c09e86d513c2 0x1c2c11f851508b6))) (q (q (w 0x21925a1c4f90752 0x1c0437a841b074a 0x27840298b2490cb 0xea44324b258daa) (w 0x15e420d4865827a 0x96410982b103ce 0x38c57c4579832a 0xac40ed8293173a)) (q (w 0x226412c81e3031a 0x1b544f0808509f2 0x2d8e283813d0752 0xb407289750c95) (w 0x22405580b11006 0xc7459281330262 0x1bd411f85a312c6 0x1a4437f87010de6))))))) (q (q (q (q (q (q (w 0x18242a980850c52 0x27ac37e813d1686 0x1c1a592c5070752 0x84c1588b2503ce) (w 0x1b544f0886516c6 0xea44f586fd027a 0x1bf409e86030a0e 0xac21d4c3a913d6)) (q (w 0x3bc57c486584c6 0xf744b4831693c3 0x27ae0588b8092d3 0x53c1b08b7112bd) (w 0x68407b894713d6 0x2de43b443618346 0x12dc4468ae092bf 0xf8c20887370b72))) (q (q (w 0x203432783a10692 0x2141a088ef0c5a 0x2e64397480d8702 0x20364af841f101a) (w 0x1ccc4afc3410ec5 0x1d92406c503101a 0x2034570c7350682 0x13e412c813d032a)) (q (w 0x6640e3811f010a 0x73c02983a90346 0x230c44b87d103f6 0x27ac0a780ab026a) (w 0x1d3a406c3a90342 0xd0438b4af98682 0x25c4592c70f027a 0x1d82406c80d1687)))) (q (q (q (w 0x9540034b638682 0x1f043a74b7184a2 0x247c48289008f83 0x17362e684489203) (w 0x1d8c3b4841f0bb1 0x11da2ecc2ff0682 0x12e420f848d0b9a 0x17363aa87c10eb6)) (q (w 0x107c208848d1735 0x1ce41d083e30972 0x1f063278733123e 0x1764477862d0e5e) (w 0x17360428ae10b9a 0x18b439787c10e59 0x222a2ecc08511de 0xf341ef853b0682))) (q (q (w 0xe8428a47c18b66 0x107c21f87690c7a 0x23444af8085047e 0x1f0430385df08f6) (w 0x140c27f838105fe 0x13fc1c085d915f2 0x85c2e68ae10a06 0x63401382591576)) (q (w 0x13e428181db02d6 0xe04042850709fe 0xea41b081a30332 0x17345a1814e8b9b) (w 0x3bc13182a9027a 0x68440680d5024e 0x105a2e6c1370752 0x213c1588977071e))))) (q (q (q (q (w 0xb2c164812f0682 0x73c0a7869910ca 0xd840e3804d00a6 0x106a2ecc1a113c2) (w 0x1c3c1a0884f071e 0x4cc058814f12e2 0x6842e689e10bb2 0x2a022e6c1c70752)) (q (w 0x13e4281825903c6 0x141c04285cd16c2 0x79c5c745cd8752 0xef414d89d08bb3) (w 0x1f0612a8251049a 0x4d2406c20304d5 0xcba477caeb00ae 0x1d3c44582ff0c26))) (q (q (w 0x1cb2309c7650e5e 0x230c406495f8682 0x1b0414d86de901b 0xcfc55c86ce9503) (w 0x8fc31286d30da2 0x13fc4064ab9810a 0x3cc1528ae18a0e 0xa6c3dc4af98752)) (q (w 0x136c46a4b4390ee 0x10442de87a30a26 0x141c57c8b4296f3 0xa6c3704af98b9a) (w 0xa6c53f4b818d86 0x6b40ca8ba5067e 0x7ec44c8b8104b2 0x214461826d04d6)))) (q (q (q (w 0xe845bc4b858016 0x192437786f107d6 0x21411f829b0c4e 0x1b4c1f58ab89733) (w 0x3bc4534ab98c8e 0x2e045cc8ab8914f 0x3bc5c28ac7114e 0x17341d4838115f2)) (q (w 0xa94154813709f2 0x13fc36748a7827a 0x16f43d1851309b6 0x1b441f583a10822) (w 0x8fc31286470da6 0x4dc27c85cd010a 0x2e161a0873a95f3 0x2e1c32883eb0ebd))) (q (q (w 0x2e6e1a48790970f 0x2e625d3c4db0f11 0x13e41c08af90a0e 0x141c5c04af9826e) (w 0x2be609e85cd15f2 0xf3417b88af1399 0xf8c20885b90ffa 0x189432386d10742)) (q (w 0x2d845b548af810a 0x104437587f10332 0x2b2c46a83e30692 0x189c32486ef0dce) (w 0x35409388af0536 0x140c5c08a81101a 0x21411f850709fe 0x4dc27c85cd0702)))))) (q (q (q (q (q (w 0x1409e82a50552 0x1fc61d48af9114e 0x143f880f715c1 0x1fc61d482a5114e) (w 0x9b2453c5071685 0x22be0798131006e 0x14e427f82171289 0x6dc0d681ed092a)) (q (w 0x2d844604ae18322 0xac40c888af15c2 0x13e42e680850502 0x2302570c3a90fe2) (w 0x2d84460c2b10322 0xea43f884f9010a 0x19245658aa495f3 0x2e045c9829b0c4e))) (q (q (w 0xd2c1c58369082e 0x141c54084ff01aa 0x1bbc5bc86f09733 0xa6c4e04b79847e) (w 0xeda5bccb8716f2 0x2e041d2896308de 0x2e641ca839716f2 0x2304283850302ce)) (q (w 0xac40c88381010a 0x6440db81ed035a 0x13e42e68af90562 0x240018ae113c2) (w 0x3dc099802111ea 0x1fc4058812f01ce 0xf942a343a58752 0x1bbc37888d5076f)))) (q (q (q (w 0xedc36748c18c92 0x2be632386d30da2 0xe541cb88c10536 0x141c27f8b991502) (w 0x3dc07383a504e2 0x2c4099812f0042 0x17341c08085047e 0xea43f889e109f2)) (q (w 0x80c13743a595c2 0x4c401b84ff1186 0x229c079812f0166 0x1fc44f085cd074a) (w 0xedc37643a58752 0xa6c32486ef0de2 0xe7452f43a995f2 0xb744e784108fe3))) (q (q (w 0xcdc20d86bd1702 0x13f420e84830d92 0xe7432383e509ae 0x1b4435a87f10d9e) (w 0x229e54086250da6 0xd945c98a2b1701 0x229e35f88a70696 0x135c367829b0dd9)) (q (w 0x1b32460c34b06a6 0x1afa4e7c6eb0536 0x2b8636e8a5f8536 0x102c45384190771) (w 0x4ec16682cf0a72 0x23041a9847f0d9e 0x2622453ca8115c2 0x229c4e383df07ca))))) (q (q (q (q (w 0x189432386d1073a 0xf32453ca8115c2 0xe1c2d085ad056e 0xcec37386db05ba) (w 0x11fc24186ed084a 0x23041a9834d06aa 0x1bbc1ce8abd138e 0x1b8c34686270c92)) (q (w 0x2b840d688a70536 0x39c06a8b0f0112 0x5c07b8a810256 0x9a403480bb004a) (w 0x83410b82511186 0x10961d2808502c6 0x106c1f28397138d 0x1b4c06a80e70c8e))) (q (q (w 0x4c45728266914f 0x4c4572826a9313 0xcfc1d8860c95cb 0x64412c85371192) (w 0x14da1d8c0850562 0x9a41588191036e 0x2b9403483b10406 0x21421283a5161e)) (q (w 0x13d41014b798d76 0x6dc4c4826900d2 0xac40c88259077a 0x10945bc829b0db2) (w 0x10961d28085161e 0x26260ca84bb067d 0x6544c4829b1541 0x1ac40684f504b2)))) (q (q (q (w 0x230c5c082a904d6 0x1e9c52c4989810a 0x1894367839b0f4f 0x4f409289889543) (w 0x22543684425884a 0x12ea44ac23f09ea 0xcfc44a8ab90a36 0x16f43d182a9026e)) (q (w 0xe94570839b0822 0xa6c312813d1702 0x14643ee4895810a 0x23bc1868837035a) (w 0x9ac4068037000a 0x28d41ee83f9026a 0x10945508a8101ee 0xd2c04a86bb0d8e))) (q (q (w 0x10442dc881f13e6 0x2e041d28ae10736 0x21414d8625027a 0x11843d44837912a) (w 0x13d42b586d10bf2 0x207c4f983c103e2 0x1f403d80790b72 0x10442e28553018e)) (q (w 0x25409e8b810736 0x191c11f83a515c2 0x21414d8625026e 0x20dc25f88950a46) (w 0x21a450b86bc83e3 0xe1c2128135158e 0xe6c20885b9103e 0x189404a813d1702)))))))) (q (q (q (q (q (q (q (w 0xe9457080850536 0xcec35e4461906e 0x49c1e682f7056e 0x1a24362846101aa) (w 0x31c03e80790ffa 0x154c01481370c8e 0xe1c16d823f0b8a 0xe6c20885b9103e)) (q (w 0x189404a813d1702 0xe9457080850536 0x23ca03ec1f11502 0x9ac0f8c4cf00e6) (w 0x1b4c07b83d90a76 0xf7c1f183eb1502 0x4dc14d864700fa 0x1f61d2813d1702))) (q (q (w 0x178c1ec81f10a75 0xfac54086f101ee 0x7c635a83df07c6 0x2e0403e8a8b0f71) (w 0x4d41368037027a 0x107c3734461884a 0x1ba444c847b09ee 0xf7418682f7035a)) (q (w 0x2b1c03988ef0dda 0x223436c8461000a 0x19240f884110b72 0x1f4313839b026e) (w 0x664135813d1702 0xe94570826d006e 0x11862128135010a 0xcb434686d70031)))) (q (q (q (w 0x133e04286270736 0x145450d87c10ddd 0x133c20f843f0dd2 0x1bb41a98a5b098e) (w 0x8fc0028ac711de 0x16e42f7881f0db2 0x7c420885bd0f46 0x189c1cd81370c92)) (q (w 0x7bc09e8b8100fa 0x2b84136803704d6 0x109409a8085074a 0x1ee20f8c4611502) (w 0x9b401b81f1151a 0x4f4212807d026a 0x7c60f48a8280fb 0xe0a230c59b0799))) (q (q (w 0xc0417c87e710c6 0x1bbc55e839d08c2 0x7c40038b71042e 0x1b94042862705ba) (w 0x64400b86e30d1a 0x9440db8b6a83e3 0x15a42ea44cf96e2 0x14540c4842f028e)) (q (w 0x16bc2bb87a30396 0x66425783cb0b6a 0x2d841ce81ed157a 0x9643778899042e) (w 0x13f43768353099e 0x2b8411f81f10dce 0x1ad40428627074a 0x5c07780d50dca))))) (q (q (q (q (w 0x1b7c07386491586 0x1b6c0c889ab01ee 0x2b0c21282b111ea 0x22c4e341479356) (w 0xc0417c82b70fce 0x13c36d82dd08c2 0xe7400b86e30d1a 0xb7417b8a908117)) (q (w 0x207c3fe8387079a 0x22401281090aae 0x1b9c1ce808b0266 0x15241d484dd09fa) (w 0x2dc41f286ef073a 0x9c4140827d0de2 0x3dc32486df028e 0x8fc06a8ac301ce))) (q (q (w 0x189c4d583a515c2 0x1baa045c6e5010a 0x11fc37389970b92 0x29444a584d709fa) (w 0xf941d4854909b2 0x1b8c34686d7047e 0x2c3c36c8aeb04e2 0xa04378827f0c92)) (q (w 0x1b45698195030e 0xe74098801d0176 0x109413e87c10dde 0x214313808b025e) (w 0x51e4d583a515c2 0x120c2a384d70dd9 0x9bc4a583df0a66 0x51c540892d07ba)))) (q (q (q (w 0x1f0403686ef073a 0x9f405d8aeb0de2 0x109400e82710502 0x22c0978131161e) (w 0x26ac1d28ae1047e 0x22e36c80850c4e 0xbdc15b89570d79 0x1ff41c383cd05b6)) (q (w 0xd541a685b9103e 0x1b141cd89c70822 0x21431280950d12 0x2a0406a83a515c2) (w 0x3cc43b801705da 0x26ac077808b0536 0x14e424a81ac828f 0x58c10b8b6103da))) (q (q (w 0x25dc15881910762 0x183416684190816 0x28ac17680f301ce 0x6264d5808b0536) (w 0xe7415884cf0da1 0xd4c45389c70502 0x25436381890d9e 0xe9457080850c4a)) (q (w 0xa6c079887701aa 0x22c1768a8101de 0x51e4d581471702 0x6244e882171249) (w 0xa04405853b082e 0xf941f186d31702 0x2a04323814707be 0xa6c4d582ed01ce)))))) (q (q (q (q (q (w 0x106419f41478116 0xb3416789970816 0x252c26b813b08fe 0x2be42a48a5109b2) (w 0x1b41ce83e5032a 0x1b4432386d30a6e 0x9f413d80bb15d6 0x9c4332827f0502)) (q (w 0x4c45878425003a 0xe94570823f025e 0xa6c31286bb1356 0xf040a380850116) (w 0x151c26b86ce8313 0x24b44ca83df0a66 0x1b4c036894b073a 0xa0405d8aeb0da2))) (q (q (w 0x109400e82710cca 0x1b040978131161e 0x1aec31281470312 0xe94570808b0536) (w 0x22e4d5823f010a 0x51e5a180371421 0xf744a5830d00ad 0x51c005806d00d6)) (q (w 0x26ac0978131003a 0x135c27a8a068313 0x29444a584830276 0x4bc03681ff149e) (w 0x9bc26a861c8277 0x2d0c01b803903e3 0x7413d81890276 0x4ee4d5812f0262)))) (q (q (q (w 0x51a0c4c8af15c9 0x2c01b803903e2 0x26ac0978131003a 0x1b44a6894a828f) (w 0x51c3dc8aeb00ae 0x624140813b0536 0x4bc0988947003a 0x106c370413b9356)) (q (w 0x51e27e8349147e 0x7c62f6833d1431 0xe74307881f14b1 0x7c427b86ef0b02) (w 0xf9437581470dda 0x2b4c324862703d6 0x9ec140883b04e2 0x28fc22889ec828f))) (q (q (w 0xcfc20d83330832 0x51c14d853703d6 0x278457080131502 0xa044d580990112) (w 0x22c159827b04fa 0x7c613d8b36828f 0x26ac4d6814700ad 0x252c5a1801315d6)) (q (w 0x4c575813b0312 0x26ac09789ab1686 0xade09889aa828f 0x108c26c84831181) (w 0x2a6c4e2826f1296 0xf9404489e115c2 0xbe64d5813b1502 0x106c19183750815))))) (q (q (q (q (w 0xbe432443018832 0xc045c0833f0536 0x51c09d883b03d6 0x2d0c0098aeb056e) (w 0x9ec140827f04e2 0xabc04582b303e2 0x4ee4d5812f0116 0x4c20a3c12f1355)) (q (w 0x51e4d58147003a 0x273a15bc3491701 0x4c402482f9950a 0x22c15981f103d6) (w 0xc064d581470276 0xc0419ec29b1275 0x7ac4e781310092 0x4ec04589ab0566))) (q (q (w 0x22c15781f1028e 0x23d419e82f88277 0x273a0a3c9cf1356 0x22c15981eb0686) (w 0xa6c35e42f983e2 0x102c20c43018db6 0x940958338867b 0x2d0c0a382f90602)) (q (w 0x4ec4d580f301de 0x7c404582b303d6 0x752045c08b055e 0xaba09dc2b104c6) (w 0x1c042814784f6 0x78c0ef863b0eea 0xd0c31641f183ce 0x8c09d81f10672)))) (q (q (q (w 0x4c42d58133004a 0x12a209dc08b009a 0x14e40d181f1864e 0xc065b082f98a76) (w 0x20d4159434d842e 0x189c0428355855e 0x22c0e3825b0753 0x19ec0a38b308763)) (q (w 0xa7431080850566 0x4ee045813b0762 0x2cfa1d8c0850565 0xec40f181df028e) (w 0xec60458621010a 0x96c1d8829d0751 0x32a1d4c08b038e 0x4c2032c26f00ca))) (q (q (w 0x5a457b43b181e6 0xabc0f181df04f6 0x109604583b10566 0x4b607780990259) (w 0x1a62217c085084a 0xacc02380530bb2 0x1186045808508a3 0x26415981cf00c9)) (q (w 0x214217846101de 0x7dc13340658116 0x77c0f1801104f6 0xd0c31d442f839e) (w 0x18cc4bc88b7096e 0x9bc0d1862d0682 0xa04008819504aa 0x14c158821304fa))))))) (q (q (q (q (q (q (w 0x3bc21782b313c2 0x2bac09744618c6a 0x11c31180ef08c2 0xea4032862b0116) (w 0x3bc09844618276 0x1941d88622899f 0x133c230813b0752 0x15fa032c3a908c2)) (q (w 0xef209dc7b9053a 0x1121d4cb3f053a 0xca608a81190652 0xec615881cf04d9) (w 0x22c073827f0262 0x13760d18ac488c3 0x4bc05d85cd08a1 0x19405f808b009a))) (q (q (w 0x8c09944518262 0x68c24545578f7a 0x155e02685568ad3 0x2b1415f886915ed) (w 0x68c2ab81530916 0x13f448d4557838e 0x79c1a187868ad7 0x8c19c81db0e6a)) (q (w 0x540268133004a 0x3dc079808b0aae 0xd04395455788a2 0x13f421584588b37) (w 0x2c8439e87d90e66 0xd0c397873b0af2 0x11cc03280bf0692 0xabc11f808b03ce)))) (q (q (q (w 0x10ac22c85088b93 0x17661d08b848bab 0x106c2ea836d0ad5 0x22c03280bf0af2) (w 0x17642e4436d855e 0x79c5948aef00ca 0x8c19c836d0116 0x114407b8133004a)) (q (w 0x134004855708e6 0x8340ef8b71074a 0x2cc413d82af042e 0x25dc157436d8116) (w 0x15e616b82d5082e 0x17265b188f10e61 0x2fc12c83bb0af1 0x59c22880f700ca))) (q (q (w 0xcf2168c2d705a2 0x77427a8263144e 0x1f7c058802305a2 0xb5416b83190b92) (w 0x79c0f1836d0876 0x114407b80f308c2 0x22c026855708e6 0xb4443289f485a3)) (q (w 0xb46045800908a2 0x4ac05d85cd0849 0xb4403280bf0116 0xd04387433d88a2) (w 0x2bdc3ef871712e2 0x22c0f38589168a 0xcf422880f305a2 0x9ec5b28420867b))))) (q (q (q (q (w 0xacc158826304fa 0xb4419e80f30576 0x133c168c08b08a2 0x2c4908968867b) (w 0xb34167840a86db 0x1146246885c884b 0xac2230c06b025d 0x11ce1408927039e)) (q (w 0x222a1d8c0ef0761 0x65457844cf970e 0x155e1a087310022 0x27dc2bcc4250831) (w 0x2dea2e6c9790b93 0x65412a85cd0976 0x105a2e6c0130022 0x1d8412c89770a3a))) (q (q (w 0x2fc0b082d505ae 0xdb41d8827b00ca 0xb4407780530346 0x22c19e81cf0566) (w 0x2fc0e385570b9a 0x9f423989e100ca 0xdb41d8827b04fe 0xb4407780530346)) (q (w 0x22c19e81cf0566 0xcf4230826e867b 0x1b82168c2d101de 0x1a0219ec677053a) (w 0xcf21b6c6eb053a 0x23343d443b18692 0x118634286830742 0xd2c1b185950dbd)))) (q (q (q (w 0x68c5b24473853a 0x135c27e82b3084e 0x1bb426c87d108e6 0x1ff441785810a5e) (w 0xe8420885b90b76 0x2c00980050116 0x9f413d83a904e2 0xa0437883eb00ca)) (q (w 0xac413f829d0c92 0x954159447385a2 0x1d41bf84f28a3b 0x13fc27e80bd1236) (w 0xdb22abc013000a 0x1bc437388dd16aa 0x208a2e6c6e90dde 0x1b7416d808f073a))) (q (q (w 0x136c2e6850308b2 0x2fc2ab842b0dda 0xa7437786f10026 0x11661c5841a8857) (w 0x20bc0918103018d 0x16841b685610aa6 0x22dc1c284b70b52 0x1b744bc808f073a)) (q (w 0x97c215834b08b2 0x21545b286e904c6 0x1bc413880bf0116 0x19413f86490502) (w 0xacc0ca818d047e 0x147437784730dc2 0x9f413d83a9053a 0x19ca081c2d10562)))))) (q (q (q (q (w 0x1e8c2818513073a 0x2d54296867d0c2a 0x19fc25d836d091e 0x1a0c4668b650346) (w 0x19a434282410d0e 0x13f433e442b832a 0xe7438d445996aa 0x13fc1a58673012a)) (q (w 0x109c33e84d708ba 0xdb422c84d909fa 0x2d940d1867f0976 0x19a434282410d0e) (w 0x40c21587d1032a 0xa0413d83a90a3a 0xb44158827104fa 0x2c002808b00ca))) (q (q (w 0x109a081c2b30026 0x135c0d1842789fa 0x4c563807115aa 0x2c07583288857) (w 0xbdc228867e8653 0xf941e68a030a56 0x1ff406a80f90cea 0x230c2ff882f0bfa)) (q (w 0x144c301867688a3 0xca432184511196 0x1a142158683119a 0x8fc1288217042a) (w 0x1a1c0fb827b03be 0x79c1b68065055e 0x77c0f183a904f6 0xb4404581030cd2)))) (w 0x8a3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(12,19109721485375914416294164928947306530),(50,102816552321048),(62,465521978879485025349021196442),(66,1515673),(69,102816552435872),(81,118208171548814),(100,846779545692659851),(102,71333560152741101678542877),(105,7969844721339317092505),(129,842273197688881299),(135,123707340349593),(137,995414277254021273),(150,6899802946929194852494),(157,819742003399049350),(163,102816686710944),(164,11289668611578937106450),(165,480499473734255572127530993747382554083357),(166,873790146729820294),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(170,14905419600110310195234),(171,873791246241448070),(172,873793445264703622),(173,873797843311214726),(180,107214464712872),(182,10846928735012546469894),(183,1878131345130946652),(192,1035923583082487942),(193,1035927981128999046),(194,1035927981531652230),(196,58639839069342331684733079),(212,837765199746654346),(213,1053944579064430763),(214,1053937981860438154),(215,1053944578930204810),(216,1053943479552794762),(218,1878060422268297258),(223,1080961229026295949),(248,1080994218402095276),(256,123156980178990),(257,1089971177462849682),(258,1089973376486105234),(269,9335169527061703000269),(272,1080961229026328743),(273,92484965279565451658190866),(274,851278747542053002),(276,133602340700206),(299,12483739806),(328,139100570255517),(336,1751932144508583966),(347,123157517549681),(349,125903880405126),(354,1769969634775760962),(360,102816552321183),(368,30226318708691662163992582),(369,7158183480145401471146),(370,113812943519879),(371,64987400576084182874284166),(374,120408201453623),(380,626471413208682846405227020459),(384,5132053817005529877757117913751724),(394,981897982156300426),(395,1053955576194228362),(396,1053962173263995018),(397,1053962173398212746),(404,56826413378878245958746259),(414,123157517418592),(415,131956429144110),(422,626470202364397343411522625708),(424,4464580493531446706232),(426,6789221562222119403566),(428,136904298406036),(429,299616552525258930575983132742),(430,36573843362474465589510200),(432,8080642281020750913695),(434,981902380739747986),(435,1089988771796639890),(436,1089992620019769490),(438,131953610440816),(457,896316391606640786),(465,1013422079767593006),(466,14429921439),(468,819754099772031134),(470,37783212025546253091168285),(471,9187505488733100589209),(472,123157517418609),(474,842274846687830140),(475,309521584070549424159142117405),(476,1117015867454570648),(478,819754099772031030),(508,9335079442422892560538),(509,15101296729),(510,9335079443522806939842),(528,8412526042313250930856),(529,3579082729849721864214),(530,1135028616763613340),(531,133606368108738),(532,15302680791),(533,73753440960891748728823955),(534,15705358563),(535,68915671597550781978534031),(549,8597115094535547404456),(550,1049465718582927530),(552,9298001286346229047326),(555,1040440927142142094),(560,5111781311525548190163159725883417),(566,1080992019110232232),(567,1117020816129196200),(568,1117024664621220008),(585,2535581007852255610587576606720034),(589,8486466158039527866443),(594,1135039063399416012),(595,1135039063399415980),(596,1080994218401956012),(597,9298226494919463903404),(598,1135039063399170220),(615,1135030266030686301),(616,8929282601297611768013),(622,71032730812578761746538634),(623,2535600817311215543855833111920674),(624,297140974715023048832253968436),(625,8486322025257252348046),(630,1135043461982863572),(631,1135043461982863540),(632,1117027414004367540),(633,1135043461982617780),(654,136901010202784),(665,136355885326525),(667,810743601982406702),(671,247613398103490317664657686534),(672,14315123789751604543522),(673,1338772745269375909803418336706566),(674,623994928667413969166757707983),(675,37783396492987540009615416),(676,37783396497491139636985912),(677,3481969),(678,3547451),(679,1860046026913366058),(680,3514649),(681,3547417),(684,3514653),(685,3547421),(686,3023135),(688,3547423),(689,14499591230488700059682),(690,14647165183078376472610),(691,14794739135668052885538),(692,1058470170803527855),(693,5030641769895663112414069523923122),(694,480377561656164984347566645382),(695,1824012830304206914),(697,76473708765686170228523181),(698,3350835),(699,3547439),(700,9298172442926029996188),(702,11326598117525976858630),(703,711649014735487006),(704,14020088512500852293692),(706,1035908187906162790),(707,1089951383434608754),(708,1080944184179867760),(709,139100905914526),(710,702641815480746012),(711,1116972981198831736),(712,1837523629186318402),(713,132503702012077),(714,12765709898993713274909),(716,34760417753075723381891146),(717,117661569392726),(718,136355079839911),(719,15101239456),(721,15101264031),(723,3579082731499056414794),(725,788217906391621767),(726,3416411),(729,3514715),(731,16711975139),(736,8486466158039662133442),(737,15302680759),(739,13873037040690272305240),(740,623990696873566422463388319900),(741,3383655),(743,3449191),(744,9297942706013082640430),(746,5030636815415349089777162376364198),(747,1661896989761962044),(750,32342381650910976496189482),(757,9150548926544216793134),(758,16242229475),(759,3383667),(760,1544798451580813394),(761,3449203),(763,3039575),(765,579418507454902000058190946447),(768,1697925785505718360),(769,15100805209),(773,2170475350252355925755882562535503),(776,132503769120937),(777,5111746643766496111466022850674758),(785,684627416971264024),(802,623996742093032377857938645192),(806,623996742093032377857938653384),(837,98417968562207),(839,120410416078987),(841,569517102945257209550647640198),(842,68915929865480813025755282),(844,927821796849270862),(845,963869287847886934),(847,981864992377716826),(848,1008886590141939808),(849,15100805213),(850,1715922039589806106),(851,1053937981860438171),(853,1053962173465329862),(854,539798683541831705747122258066),(855,539798683541831698600162377866),(857,1135006073687965820),(906,3121499),(908,1053958323832209555),(910,36574286084332234618626073),(912,1080965077316993184),(973,3088671),(974,113813010866315),(975,9150621011627119288416),(976,103366643826715),(977,3449209),(978,3088753),(979,34760196396652087829258262),(980,4464634536726975152184),(981,13872496542763753201752),(982,36573843430029008950460454),(983,131956832206950),(984,131951999328286),(985,3481959),(986,1058466873409683663),(987,13893189703),(988,819735405792378934),(989,13892804747),(990,1058448728514674830),(991,136355549806712),(992,136901614223532),(993,136904298954967),(994,1094478076094898346),(995,1080983767806124125),(996,113808983547975),(997,8670739917045080899614),(998,131953878376506),(999,131956429242426),(1000,8965991420966902775942),(1001,968374535870169230),(1002,12349341757),(1003,4464621031976212299832),(1004,37783396483988588098945080),(1005,8707921645472109117579),(1006,139104596893867),(1007,123705729663118),(1008,76473450479740094625972418),(1009,15101296793),(1010,103914385932346),(1011,247615514129579597171806781446),(1012,3121505),(1013,932341340871843994),(1014,963850593868234838),(1015,6715330993791345016878),(1016,37783396492986990186651673),(1017,209459045679126),(1018,3514721),(1019,3481935),(1020,132503500562592),(1021,102266796490782),(1022,3383643),(1023,3579082731499056349210),(1024,1134987379708313724),(1025,837749804301860922),(1026,9298010295745849467036),(1027,247613398103490327562007412770),(1028,9335079445721964413122),(1030,73146948904731627220058258),(1031,139103322202272),(1032,67705712620638843091812430),(1033,8264857495984155508782),(1034,123707541799073),(1035,14765744323),(1036,3449175),(1037,188568324751382),(1038,31133086873890274500886550),(1039,3383639),(1040,3088727),(1042,1040432130981970062),(1043,103365838479520),(1044,139099966382240),(1045,9150593984536427307062),(1046,2892119),(1047,3416445),(1048,932341340804694166),(1049,7896057741189812011054),(1052,1135006074023149614),(1054,16980418748),(1055,824254950485975182),(1056,1860035030454681622),(1057,788217906391629963),(1058,986376289995923603),(1059,36574249231379233229168666),(1060,102816686686381),(1061,139100771729562),(1062,986391133402873998),(1063,67706745750898610778406958),(1064,299616552599090951114170499154),(1065,842260551895662682),(1066,1058448728581857446),(1067,788217356300238987),(1068,842269348257251467),(1069,134705275699413),(1070,1062978718233223343),(1071,132503769120943),(1072,27506309415048039130251290),(1075,31435871735624143372337174),(1076,932332543839166510),(1077,132503769030816),(1078,139104395567264),(1079,1035945575462789254),(1080,8929260079443331440723),(1081,12483674270),(1082,13208413754460270542886),(1083,783706608773414958),(1084,8929278060856559296542),(1085,842269899086741643),(1086,932347939015483531),(1087,132502963691687),(1088,96218610188430),(1089,100617059377294),(1090,846779546565255338),(1091,102816619602090),(1092,132505715417264),(1094,3383659),(1095,309521584070648513799190675530),(1096,127007485706375),(1097,16174678121),(1099,842274847090548890),(1100,1116994424628682904),(1101,74961665682618988334882871),(1102,16174678125),(1103,13873037007704923471928),(1104,132503567728809),(1105,968387731083485319),(1106,36574286205938771480215602),(1108,118761685803158),(1109,3121515),(1110,3039601),(1111,846779545021571211),(1112,9298010295746184970396),(1113,1544801199621603384),(1114,131955757424726),(1115,1135037413930401964),(1116,41875712501564385303954501244332376232),(1117,623996742093032377854448730280),(1118,623996742093032377855052742828),(1119,113809588076679),(1121,102816753819802),(1122,1697925786780926012),(1123,8633918497494601515146),(1124,132503701921952),(1126,9298275992726473170974),(1127,940948077775826444075420844120),(1128,65977879126102),(1129,119859251167322),(1130,7651115062),(1131,1135039612953886923),(1132,102816686645419),(1133,8633913992245169733770),(1134,16175136943),(1135,113810661818503),(1136,8265127720761850642528),(1137,1053944579265749130),(1138,932341341542793351),(1139,9298167940976341516444),(1140,13892698187),(1141,990912328639144095),(1142,1715930288477519914),(1144,113813010899103),(1145,1103514963975757970),(1146,932333094467453063),(1147,14020088509751603503133),(1148,129207784136843),(1149,1058466322848465038),(1150,129207314800782),(1151,1008924522420543584),(1152,16107962574),(1153,129207784038539),(1154,16107815009),(1155,1589837195895308344),(1156,1139543212648317098),(1157,7505387898412236316570225952514146),(1158,896313094615187591),(1159,1058448728581857422),(1160,1139544862318485724),(1161,131951596675096),(1162,123153356161078),(1163,16710811702),(1164,20106865608529699711243525526577840162),(1165,5030641767175432444328564204421298),(1166,62569069276470813987692694),(1167,131956429406286),(1169,589385676642052962123636704885187606134794),(1170,1117027414004408500),(1171,139100771664026),(1172,797233351916126238),(1173,1139531664621740211),(1174,990912328639144083),(1175,3481963),(1176,103915594293390),(1177,96218677321870),(1178,544757696257681158551681302668),(1179,788221204657979531),(1180,8633913992245169840270),(1181,113261375529006),(1182,123707676098713),(1183,1053937981860438159),(1184,103366375375017),(1185,139104597409979),(1186,9150688575525389566132),(1187,14698438810),(1188,123705729695894),(1191,139104597278907),(1192,5111781311226121239412233649848462),(1193,614086269717349195008330063902),(1194,14020088508102268911676),(1196,819752450705186870),(1197,68917073748282960992862402),(1198,102816283861146),(1199,119860592648282),(1200,9150670557827942875336),(1201,8412728726839155589314),(1202,9187505493132019597506),(1203,68916926156312123845132430),(1204,8634062630277010899082),(1205,13872496542762007986201),(1206,1058442130840731787),(1207,1715930838837313578),(1208,113812541137055),(1209,12148146336),(1210,381132868086438622484051445136945460723722),(1212,9150598488137598763160),(1213,1013397887760097422),(1214,102815948423322),(1215,235851754471512),(1216,56826413396900891677933598),(1217,129207314800838),(1218,8670956111825212129326),(1219,1139544861244612796),(1221,7158183480145401471149),(1222,4908922546521090517159659309727938),(1223,986391685037965471),(1224,8043618171440365387911),(1225,7896026181907895705654),(1227,132506990739625),(1228,13356005721448725102666),(1229,136905372786864),(1230,103366442328217),(1231,139104060407995),(1232,8412728726838417309849),(1233,104576031414278396255133725),(1234,9298244509318241878237),(1235,226506979508328),(1236,134702725243050),(1237,12215238814),(1239,3579082731499056414746),(1240,35063091961364546388115530),(1241,986376289995956366),(1242,3121511),(1243,123156979900462),(1244,132506990280809),(1245,1715922041670615066),(1246,130307229155533),(1247,1585333595798208537),(1248,113261375397934),(1249,1035925232752582790),(1250,4612208489316382900253),(1251,27808651554922487624187926),(1252,299616249518986732073845473305),(1253,73751374862455614747664430),(1254,123159128162350),(1255,131953610571888),(1257,14020610960294868123708),(1258,1139545411738632373),(1259,932332544376094859),(1260,579425459663930110101102878920),(1261,131953073070126),(1262,3514711),(1263,132506923172013),(1264,968376734960574611),(1265,13893189767),(1266,103366375219353),(1267,6752292044734167334958),(1268,914318695958003851),(1269,968370137823658119),(1270,9298240006267967611082),(1271,16174776489),(1272,9335169527061367455961),(1274,7158129430352400441490),(1275,8412728719691323293856),(1276,199563441029142),(1277,15532554874664910053401),(1278,100616991719470),(1279,284758853980834210783664201807),(1280,1139544861915447469),(1281,114852565094406983399596124),(1282,1085496717980950733),(1284,139104597409973),(1285,1585335794821431325),(1286,183632065585222),(1287,1089975025887764626),(1288,8929066404872709161106),(1289,8929215044004330766538),(1290,12618036865563303231567),(1292,76171182131347189529133243),(1293,129205167038618),(1294,70730278001249820706291850),(1295,65289816507438526505386137),(1296,136901815623856),(1297,4612172460519363936285),(1298,1085496717980852429),(1300,8929070911221921120426),(1301,123709353738286),(1302,1121520016703463627),(1303,103367400792108542938767439),(1304,6863008549519725232274),(1305,130306826453197),(1306,986391685037899935),(1307,1139544862318100653),(1308,102816686669997),(1309,124829228345221518832894039),(1310,13893156939),(1311,8486479672687170502850),(1312,73148314107924214735036621),(1313,1139514621251878958),(1314,139100771729578),(1315,1715937986267119704),(1316,202325776801900),(1317,136901815623840),(1318,128106997825737),(1319,1094495119531794579),(1320,1094477525197996179),(1321,1085466478122483758),(1322,1040445326933213319),(1323,1080994218402029740),(1324,12618090910408166268950),(1325,12618090910408166268998),(1326,824246703410593939),(1327,117659421818935),(1328,27808651550416138681237526),(1329,118209177911342),(1330,5050919223205353798890578637308098),(1331,42041582015113887117391614792538095810),(1332,9334881259297256505390),(1333,1089988771796639923),(1334,1139544858761240749),(1335,103915527086237),(1336,131953543487662),(1337,20771215883096574306925910076298641437),(1338,12483739679),(1339,950366185211486346),(1340,113261912268854),(1341,123159128227894),(1342,819743653538701366),(1343,131953609941046),(1344,119858982666330),(1346,113261912399926),(1347,123157516771382),(1348,6715330993792620085294),(1351,1058448728716075162),(1353,891812791307583542),(1354,9150404769024406110233),(1355,7453376418569966592054),(1356,1058448728715903115),(1358,113813010899083),(1359,99516541018265),(1361,132502896591014),(1362,3579078226249758515226),(1363,1085464278964977833),(1364,1058449279075868826),(1365,13872514559911175979096),(1366,1062949579429371958),(1367,8486322025257252274310),(1368,34760011924706101771681818),(1369,120960977551507),(1370,465521978694990563564387024926),(1371,70729023428980979902234762),(1373,113812742463647),(1375,1094478076094881962),(1376,932341341341606023),(1377,6899902026121131114550),(1378,8670987648019868237962),(1379,1094478076094660755),(1380,101167217770653),(1381,819708464468508697),(1382,1049465169229701254),(1383,15532703509397612847192),(1384,1040428282691272873),(1385,851283146125410358),(1386,103366643761299),(1387,7637771786870221488182),(1388,833265998165647414),(1389,16175169711),(1390,123155906437150),(1391,127007485845639),(1392,117659959410774),(1393,1103514961828012178),(1395,132506990272685),(1396,8264857495985296506926),(1397,873796744135131270),(1398,123159127662688),(1401,9187564044322872811654),(1402,70729023460506175280332935),(1403,7158124910807975280774),(1405,76473561110659443088392348),(1406,4612172457768705564698),(1407,1715937986267119672),(1408,76171182131347188388020378),(1409,1080944184179867745),(1410,56826413396900891879260190),(1411,123157785485370),(1412,73148092724476231900414098),(1413,7896030709700805869654),(1414,599229175598864247485581377675),(1415,963870386017198219),(1416,64684283573870651220508758),(1417,13873054991866326212696),(1418,1080994218401956017),(1419,13355960682703672369194),(1420,1049465171377447046),(1421,14020088509751939129404),(1422,1089975026156200082),(1423,13651113095330943262770),(1425,129207784546474),(1426,113262785208479),(1427,131956428636239),(1428,131956429406320),(1429,113260301787166),(1430,102262634922038),(1431,8929034874177625145458),(1432,1026919682966675591),(1433,68915929865480813361356946),(1434,70729023465010326878339210),(1436,6457072073163609612318),(1437,34760196396652087829258266),(1438,131953878229050),(1439,810742502202261534),(1440,113262180704314),(1441,819750799492071558),(1443,8412553066109837049914),(1444,846779546699489450),(1445,9335169527061367193780),(1446,37783396497499936803749944),(1447,131955221053470),(1448,72844938756707061037490322),(1449,465521978879489530049099808922),(1450,309521584107542001946609549368),(1451,833266548190077098),(1452,842260551560224910),(1453,842260551761551502),(1454,986399381082292371),(1455,8670996638175283568813),(1456,102816753819818),(1458,101716571013289),(1459,8744603470485026955437),(1460,1860043827621675046),(1462,76473487157030168680571050),(1463,995415378779332754),(1464,1121521663957368967),(1465,76473708765660331235451051),(1466,16108003425),(1467,138552290541665),(1470,139104395583661),(1471,123157785206842),(1472,123157517549664),(1473,842269349196808334),(1474,136353267253345),(1476,7600774715930231709754),(1477,8264857502583775559738),(1478,927821796849270881),(1479,1080944184179867727),(1480,100616991817774),(1482,9150566928848098377817),(1483,837758052047904826),(1485,136355548954721),(1486,6863008546770073567375),(1487,8264979100320718872634),(1488,6863008549519725232275),(1489,480495319227352653815356830507021778468874),(1490,1139543212648366256),(1491,8929278042715825545322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1865073,get4 s1865073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1865073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c629c81f10a75 0xabc0d18459842e 0x1b9a239c27b15aa 0x183c281888d162e) (w 0x3344e4852b0dba 0x1ba425386df091e 0x6640d180d501f2 0x1bc426d8ad504d6)) (q (w 0xca43768649053a 0x85c10a86ef0856 0x9ec1b6806504a2 0x11cc228829d03ee) (w 0x77c0f381e30752 0xd5404582d10206 0xea42398451053a 0x40c0ef81e703c6))) (q (q (w 0xb4404581c704b6 0x71c12d835480cb 0x1b6a081c29d0116 0x1f6437383431122) (w 0x1ba41a486e10c06 0x68c0d081cf029e 0x8fc36c806516c2 0x79c1b682510dde)) (q (w 0x1bc2194c2d10116 0x22c0f383290602 0x40c10b8163053a 0x40e13d82b104f6) (w 0x6840a780511509 0x1b640328b6503b6 0x6340ca84bb06da 0xb4404582b115a6)))) (q (q (q (w 0x71c12d8355053a 0xea2180c29d0116 0x40c18081df03c6 0xaba081c2d10116) (w 0x19c2180c27b069a 0xbdc194c34313c6 0xd36307888d08f2 0x13fc1aac3d116dd)) (q (w 0x1a0c21383d189ae 0x19fc33783df1406 0x85c10688c30832 0x94434283490cee) (w 0x19bc032814f069a 0x1a1c24781990342 0x9ec157867f0602 0xdb40ef81e30752))) (q (q (w 0xb44081808b03ce 0x9ec157820d04d2 0x22c0ef81e30752 0x1f2c134434d85a2) (w 0x96c157820d069a 0xea413d8103038e 0xb4404581df03c6 0x53c59c81da869b)) (q (w 0x6340eb866f0342 0x2cfc0ca84bb06da 0xac4159827d04f6 0xb440328103069a) (w 0x8c0ed40658116 0x78459f408b803a 0x70458242d183ca 0x19ec2e1434d8386))))) (q (q (q (q (w 0x9141218492884f 0x76c01b81ae88a3 0x6440c6815d16ca 0x155e22e84b088e7) (w 0x176103805d0445 0x2442103c2810559 0x19c2111c49513aa 0x7ac25d45cd8682)) (q (w 0x95410345d988d2 0x17e623484ba8bc7 0x81a306c1e50975 0x125429c461d83d6) (w 0x21cc145885e8c57 0x6b2332c7fb048e 0x9ac01d80fd0856 0x6b2387c1f904d2))) (q (q (w 0x9a4135803b11ba 0x26aa38dc539092a 0x1f2e0f9820d10be 0xf32405c4d70d05) (w 0xa0c38d482385fe 0x20d621284148e37 0x1a0241bc0ed07b1 0xe7438e483b8686)) (q (w 0x218e16684708e3b 0x1884403c02b100d 0xfb413b82750fc6 0x19e4336866307de) (w 0xd4c53047e387be 0x222e0ef81d890cb 0x18a22f5c5eb0d85 0x1afa44ac70b073a)))) (q (q (q (w 0x13ec28386d1073a 0x1a12453c6b50c4a 0xe6c1ce876b0b46 0x168c31948c1872e) (w 0x2304310863f0732 0x18ba460c299072e 0x1cfa465c6270a0e 0x19cc3a583a10b46)) (q (w 0x1b82477c3970a0e 0x244612b8acb0b46 0x232e1cb88cb11de 0x23be377839d0c4d) (w 0x96c14c88c11195 0x244431348c1852a 0x96c1cb88c109f6 0x70c25c48c1852a))) (q (q (w 0xe641ce86329197 0x18fc1cd876a9223 0xe8431749119222 0x92415949218e7e) (w 0x354084494b83c6 0x3c407a814c929b 0x2444490874a92af 0x25de4da84449243)) (q (w 0x26260ef828f0559 0x75a4cac1c30841 0x5c459f49ad806e 0x274605080d0936b) (w 0x2141cb86b50272 0xe5c06983bc93ab 0x78c0ef89d1010a 0x275409c82af0566)))))) (q (q (q (q (q (w 0x21414a8297072e 0x34c59f43bd9182 0xabc15981e303be 0x19ca069c0850286) (w 0x13ec28386850732 0xe5c069867713ab 0x21cc14c87fb1182 0x19ca069c25b077a)) (q (w 0xa2459f40a7814e 0x12c17343bd851a 0x1f6e0d287da85cf 0x2cfa3fdc9ad03b5) (w 0x2cfa460c1eb03d2 0x131a4d6c25504a2 0x17de1a98a590bee 0x64e0c9818f03b5))) (q (q (w 0xcda4f9c0ab15ed 0x19fa503c2cd0632 0x2d4a50bc29d027a 0x92412384210336) (w 0x11c43d4a27855a 0x298612d8b8890f7 0x10d421681750841 0x1a8453081349507)) (q (w 0x2d640a689710fbe 0x2984079813494c3 0x5344b8869894c3 0x9b40d08aea9517) (w 0xf642674a8d84d6 0x9fc1574a9187be 0x2a861fb84189537 0x46408e80330089)))) (q (q (q (w 0x46627582d88067 0x26604c809f0f71 0x170a04fc4350b6d 0x10d4214411d886a) (w 0xb061608a768853 0xda2081c10314e9 0x10e4255436980e2 0x16de0598b0a8957)) (q (w 0x2a7a2e1c24b15b1 0x28404c4a75827e 0x1a5600886948133 0x28c253bcb9d04ad) (w 0x1f4c5884a319742 0x112e15e844a8fa7 0x15ca54fc16516bd 0x4c2fd457382c6))) (q (q (w 0x138621984e08bf7 0x259a173c00305cd 0xb5c1fc496786ea 0xc060b1830087f3) (w 0x137a249c4310925 0x205c4c644318862 0xeae1d58a6489bf 0x2e605c80050179)) (q (w 0x1214243803f0629 0x1a560b48694817b 0x1f2a0ffc1ff0855 0x6ec254442b841e) (w 0x524017857c8f97 0xf2402d80930412 0x296426384c10796 0x2202049c41f06a6))))) (q (q (q (q (w 0x68434a813b02e6 0x8264d5826d1706 0x3e41ec8533158d 0x9ec279453389ea) (w 0x68c503457d8502 0x1ee456185331356 0x9ac134803b0996 0x14ce36d82e5099a)) (q (w 0x114e22984d30bd9 0x220601e83d30631 0x124a4c6c701168d 0xf942c04a6587da) (w 0x24c64988a309573 0xf62552c3531549 0x37459d4abd87be 0xc4c84ad981a6))) (q (q (w 0x168c4b384189323 0x1bac1a486e1027a 0x1b944b881db03ce 0x1b6c4ac81da95cb) (w 0x95c14b86b515ca 0x2a1a572c29504b6 0x28c44b98aef827a 0x12ec0ec81bb0326)) (q (w 0x25641a186eb0972 0x96c12b82970d6a 0x113c5664af1852a 0x634498444f804e) (w 0x29f415982b112e6 0xce422784bb0dd6 0x2bc436d82970d6a 0x2b9412d8257052a)))) (q (q (q (w 0x4cc56b81309263 0x24c40f386eb14fa 0x2bc436d8339004e 0x1ad412d825715ca) (w 0x2652498c295052e 0x25cc25c84bb032a 0x4f437582b30562 0x2a244ac86e10686)) (q (w 0x1ad437289310fde 0xa5414b825b04ae 0x70c21085368fdf 0x24c625d84b9086e) (w 0xacc15889730492 0x25fa4cac7ef052e 0x1454369860707d6 0x91c29b86d10942))) (q (q (w 0xa5c11f8249049a 0x11d24bfc7ef01a6 0x1b0444688170936 0x34c2088ad90b72) (w 0xa5c364841f0d7e 0x110c00d816c8937 0x11d42ed85cf088a 0x205c2b885c105ee)) (q (w 0xf8c1f386c1058a 0x1b24367841f0936 0x61c23585010a0e 0x125452185050d96) (w 0x9c451186d30a6a 0xd1435e897f055a 0x1ae436186470682 0x1fbc14a80d30d8a))))))) (q (q (q (q (q (q (w 0x123425d845b026e 0xa5c4ca813d0972 0x5c40238ab6858b 0xa2c15643459106) (w 0xd14210849b848e 0x193a1a2c4a1092a 0x9cc511497f8682 0x34c5bb897f1487)) (q (w 0x2a260dd81ae94fb 0x23c40ec8481007e 0x23142874ad780a6 0x1da448a84db15cb) (w 0x1fbc14a80d30a02 0xa563b6848d08b6 0x245630785cb088d 0x1db432982730529))) (q (q (w 0xb141a28ad714fa 0x12ec25c8437091a 0x1fbc12d813d026e 0x34c5214295932a) (w 0x75c3fd8a88858b 0xef411982ac868b 0x21cc3f7834502e2 0x1a1c162864304b6)) (q (w 0xab2329c299091a 0x29f62108a43848e 0x17021dec67b077a 0x15fc24080130a0e) (w 0x11ac028804b03ae 0xef4441817108ce 0x194c1a084990ce2 0x12ec3f782c50c86)))) (q (q (q (w 0x96c43984b9091a 0xb1614c82950d0e 0x141c02a8b190665 0x83c11e801d0a0a) (w 0x10821dec2ad0526 0xef2329c249048e 0x76c0eb87fb0902 0x20d64c18834877b)) (q (w 0x19cc29882dd1229 0x1fbc20a850707be 0x123425d845b0532 0xbcc41a86710972) (w 0x9cc27d859d08de 0xa4c0af86870c86 0x5f433e816b055a 0x126433d8653077a))) (q (q (w 0x21cc3f784bb0972 0x22da24cc29904b6 0xab423781c3059a 0x5f40b8823309f6) (w 0x1fbc12d8873068a 0xb1433b81410932 0x12e425d89950532 0x5c421042c5852a)) (q (w 0x128424a8665068a 0x21cc33d84b9058a 0x1fbc14c825b052a 0xb1617f8598852b) (w 0x2f224cc3e1108d 0x166621a82d50872 0x8fc12685150da1 0x92412385368b3b))))) (q (q (q (q (w 0x10dc21c84b68ccb 0x24561a284b8906b 0x2c724cac1c315cd 0x1400e823d0a02) (w 0x2b5e0718a5c9513 0x21ba578c48f08ed 0xcda57ccabb140e 0x13ec3f74b05807e)) (q (w 0x2b661f18ad89617 0x1b0c36786bf0d82 0x27d2588c2970c8e 0x14143f74b178076) (w 0x2cfc02682ba9633 0x2c7612382490ca6 0x1cea590c3430e65 0xa5c5744b378686))) (q (q (w 0x2ca414a890515d3 0xa540298b29827a 0x1ec259cc2b303b6 0x8f23d8c299052a) (w 0x97452c81ef0112 0x16d42d7854d1032 0xf3a12ec7ef01a6 0xd4c06e825d147a)) (q (w 0x66434989830cea 0x19dc0a0864304e2 0x76c54480550f62 0x1a0c28386731632) (w 0x75c0dc81af0a02 0x1fbc15687fb04b6 0x97659c82990566 0x23342a283ad0ce9)))) (q (q (q (w 0x97459f828b0d0e 0x1ec433b81410c86 0x2a24159811d00aa 0xab40dc81af03b6) (w 0x1a0c3fd825b03ae 0x1fbc28386730a02 0xa6459c82951616 0x2234578868684bb)) (q (w 0x19fc4a285fd0fba 0x6e40dd851510f2 0x19f459f845d033a 0x34c14c86810d0a) (w 0xeb60cc8b0b052a 0xb5421c80f10179 0x6e432981af163a 0x2ca402982b1025e))) (q (q (w 0x91c11a83ad00a6 0x140412e823f0492 0x76c0eb87fb023a 0xa543f7829904b6) (w 0x4f4593425d9632 0x11744598386875b 0xd2439743cf85ba 0x8cc12e454d8686)) (q (w 0x1d3a3d8c2b30fde 0x141c078873f14b6 0x2a44ee87691062 0x111c0a685d30a02) (w 0x23c40ec82db007e 0x1cbc40989711576 0xa5c3cf87630686 0x5ec0b58b0b01a6)))))) (q (q (q (q (q (w 0x4f43f7825d02fa 0x1e3a409c3490f62 0x1d1c3ac8ad90a02 0x2a4418850701e2) (w 0x23c40ec803f0b12 0x196c3b3890500a6 0x9740bd82951026 0x1ec409b813d0fde)) (q (w 0x22ce26d89c49027 0x2cfa51ec0d304e6 0x26241568ad98516 0x2b664c48ad895e3) (w 0xa6414a8813169d 0x1eac21884b0963b 0x10c622e85e50bfa 0x1fbc46685010d05))) (q (q (w 0x29942974b298532 0x1eac2ff882f0a5a 0x9c456c86871652 0x8fc1228243055a) (w 0x198c336817101a6 0x2c2c34282950d02 0x1fbc12e817d0cfa 0x50432181430c42)) (q (w 0x299640982990f62 0x19fc1f289830ce9 0x2ca41398b550a92 0x34c3d682db0d0e) (w 0x1eb614c868508ba 0x1eb40b8823315e1 0x5ac0a0864314ca 0x5f433e8b0b0f62)))) (q (q (q (w 0x204c34087ef04ba 0x2b7458e8299052a 0xa6414a88130d02 0xf7c2c08b9084bb) (w 0x4f415882710832 0x20bc12d88730fde 0x1b3422e85150bfe 0x2c2c12e86d1052a)) (q (w 0xa5419f80d3052e 0x1fbc4fe829704ba 0x19923d6c29704ba 0x1ec615982b1051e) (w 0x1b4c3d888150401 0x1b3412d87ef0f5a 0x80614b825d052a 0x121c242803f0351))) (q (q (w 0xcfc09e82b28353 0x5b62b8816c8f5b 0xa54100823f0f59 0xa5c12e825b10e6) (w 0x97609b82908403 0xaba148c2a30a71 0x4dc56442958cca 0x1fbc069859c8ae3)) (q (w 0x30c085459d852e 0x260c35e82dd070e 0x268420582ef0c4a 0x12d44d284970746) (w 0x143c22d84190b46 0x18542ad881f0f46 0x14bc2a3861b0c1e 0x1b4435f84db0d46))))) (q (q (q (q (w 0x140427d85070d9e 0x29a415786d304e2 0x1b1c069813d1456 0x191c35d8b190d92) (w 0x19940f585370ae2 0x21cc3f7820103d2 0x1b42061c29704b6 0x140427d86cf147a)) (q (w 0x191c53486d30f5b 0x19940f585370ae2 0x21cc3f7820103d2 0xa5c06186c304b6) (w 0x1fbc14b87ac8f63 0x30c36187ad8da6 0x7ac29b85710c8e 0x8043f781e90cca))) (q (q (w 0x204e14b825b10e6 0x8f240ac04f05c9 0x6040ad89a183ea 0x1aec34789e7102a) (w 0x2c441fe89c1134b 0x1b1c40985010a0e 0x30c36186bb1632 0x19940f585370ae2)) (q (w 0x21cc10087ef03d2 0xb62409c29704b6 0x13ac24f84df134a 0x14ec29e85010a0e) (w 0x88c33286bb0d8e 0x26960f481eb0a6e 0x269428085071621 0x14dc2b880c31632)))) (q (q (q (w 0x1fbc0f4866503d6 0x21cc3d88201054e 0x1eb4409829704b6 0x15c432380c30d86) (w 0x7a433281eb0a6e 0x80412d88730fde 0x62c11e40c3852e 0x2a452e872100de)) (q (w 0x259c2fe88690b3a 0x21cc10080d31476 0x1b0435d86c704b6 0x141c35f85010d9e) (w 0x1fbc27d86d108ba 0x30c3668b190d92 0x106449d83df052e 0x4f406186cd0b46))) (q (q (w 0xcfc12d8873052e 0xcfa2cec2970186 0x15a2d1c2970186 0x24d44348a890062) (w 0x3a44d9810f14ba 0x14dc149818b07ee 0x203c53881bd027a 0x2e42074c13d055e)) (q (w 0x191c36982730a8e 0x10641ef83f707ea 0x3a411f824d0da2 0x16742d1813d1456) (w 0x8043f780d30186 0x30e14b825b10e6 0x2bda074c3e30ffd 0x20c2139c0a9015e)))))))) (q (q (q (q (q (q (q (w 0x14c3dd803f107e 0x9cc099429791e2 0x25c413987de8b3b 0x2bc34c45a380a6) (w 0x4f42d187df12f6 0x4c411d89368f5b 0xa5c576813d0fbe 0xd2406187ef008e)) (q (w 0x1ec61a187ac852f 0x1bc3ffc2470479 0x1a640548a5d0022 0x1340e883430e62) (w 0x1fbc09e85a30f62 0x30c0f181df052e 0xd4c43045a38402 0x23840bd89388f63))) (q (q (w 0x3543d8874f061a 0x9cc16d82f71062 0x2bb44b88abb11e2 0x168c3b48ae90e7e) (w 0xd2406180d304b6 0xa5c3f785070a02 0x1eac4a98674852f 0x10544ee85fd14b6)) (q (w 0x111c17785d30b96 0x74419c82db10de 0x140fa823d02d6 0x77c59f824701a6) (w 0x8041a1867103c6 0x1a0c1a486770186 0x117428386730a02 0x141433e84fb0d0a)))) (q (q (q (w 0xbbe14c82970fde 0xc3c1868af50afd 0x12c2bf4447866e 0x101c29d45a380a2) (w 0x136446686430516 0xd4c3d8835b01ba 0x111c16d82f70cea 0x96c2d18339066e)) (q (w 0x78c0ef8b3f01a6 0x30c10083430ce2 0x141433e83490cee 0x13ec34285010d06) (w 0xa5c3f785070ce6 0x282446644078532 0x12c43d5848d09b2 0x169440f854b0bfa))) (q (q (w 0x78c0ef8b3f01a6 0x140434182010186 0x19f427d868508ba 0xa6414b87ef0a0a) (w 0xfd44478686888f 0xccc1ec867f05ee 0x296416d86751306 0x1a40368447070e)) (q (w 0x19cc20382ef0112 0x141c33e86830d0a 0x34c282850109f6 0x19dc1a186710fde) (w 0xa5e14c8349052e 0x12b2177c051117d 0x2bda203c4871646 0x5a4598800d0022))))) (q (q (q (q (w 0x1612223c1df03c6 0x77c598800d0022 0x1dbc12385d383c6 0x34008858e8f63) (w 0x934407c779000e 0x204e0c881df048e 0x20fe3a78a590e7d 0x136c3a648618ed2)) (q (w 0xf4c24248bf8e92 0xc344f148e1892a 0x3c42c4817b11b6 0x24d60f3805301ea) (w 0x1e3c3c888470e8d 0x140427d850707c6 0x14c19687ad0ece 0x804061829703ce))) (q (q (w 0x24d43ac87bb0fde 0xa5c0f3825b0cb6 0x3543f782010186 0x4dc072859c8f5b) (w 0x25c402987ef0f5a 0x374074459d8186 0x196c17b830f0eb2 0x4f409b83370ece)) (q (w 0x167409a813104e6 0x1fbc069805312e2 0x80406181e7052e 0x1cdc1d6813081bb) (w 0x80406181e701ba 0x30c023830f852e 0x440fa87fe875b 0x7442c480a90b3b)))) (q (q (q (w 0x1fbc1d6830f009a 0x79c3ba81e303be 0xc3e14b82010186 0x744095859d0b11) (w 0x1dd40f181df009a 0xf8c558412b83ce 0x196c3c7876705ba 0x14043ef87470eb2)) (q (w 0x2a428380f101c6 0x2c643bf80d30b12 0x4ac06a80dd0e6e 0x30c14b81e7061e) (w 0x2c9a1d6c7ef0402 0xeb4057859d8fbe 0x37439b87ef0256 0xa5c10080c303ce))) (q (q (w 0x167439b412b861e 0x79c095804701ba 0xeb614b82010186 0xf34286832112e9) (w 0x1e441f2852f0a62 0x9c414584fb0f26 0x154c2d6882f055e 0xe1c43385a90b42)) (q (w 0x49431d874705ba 0xeb404480a10166 0x7743ac865b02d6 0xec07a80e5048e) (w 0x4ac0168047001a 0x37439b830f01aa 0x1c7c3ba87730efe 0x79c0ef81e30d52)))))) (q (q (q (q (q (w 0x8043f780d31632 0xa5c49482970186 0x2ce14c82010186 0x91c15282491569) (w 0x30e059866b03ce 0x75c069c25f0479 0x28e413d842102e2 0x79c41a80c310be)) (q (w 0xcca06ec0b30cd6 0x19144de85c1071a 0x20d402a84b90c9a 0x4ae009800503ce) (w 0x19c23b84d710f1 0xe5c30780cf111a 0xb4c51185310afa 0x9c425c864d091a))) (q (q (w 0x11ac234825f0332 0x75c0d1842d0cfe 0x108425d84670cfa 0xfac41a827b1472) (w 0x190c0f382070d0e 0x2cc335885f04fe 0x4ac19e827f028a 0x12ec234846b08ce)) (q (w 0x20d413d8a390842 0x1fec0eb81a310be 0x2cc335820703b6 0xd72100c0dd03ce) (w 0xd2c33982dd073a 0x233434184d709fe 0x90444e8b4d09b2 0xd0419e81430c42)))) (q (q (q (w 0x19f410085a30ce2 0x11a4233842d0d0a 0x12ec0d1825f08b6 0x37433481d703b6) (w 0x1084103868704e2 0x19ac42f827b1472 0x21fc0f388350166 0x217c51c827b0842)) (q (w 0x2cc33581e7106a 0xa5e0d189808403 0x3ac07c84cf08c1 0x2ad410b88c303fe) (w 0x66c4d684bb032a 0x214310823f15aa 0xa660f380b30cd6 0x15fc00781a105c5))) (q (q (w 0x2cc33581e70532 0x226457981d68533 0xe843d4430f8336 0xc3e18784ba8643) (w 0xa6619e82a50531 0x140cd8b5104d9 0x3b433a435d8012 0x10441f583e10c86)) (q (w 0x145446186070fea 0x116c0ca83a1156a 0xd744d684bb0d0a 0x188411f86870532) (w 0x2cc33582a5010a 0xd4214cc33d03ce 0x1c6c29d845b07be 0x2cc335823f042e))))) (q (q (q (q (w 0xd4604286210742 0xd421d6c8a104b1 0x1a144508ab50856 0xcf415281e7135a) (w 0xd46059866b0532 0xd44286c4a10971 0xc3a14cc1e70532 0xe2c4de430f86ba)) (q (w 0xbfc33a83d71426 0x14442fe888d08f2 0x12343428683119a 0xcca1a8c32505a6) (w 0x13f41a886710896 0x12ac166832508de 0x2d840cc8adb116e 0x12ec22d81950842))) (q (q (w 0xa5c33f823f106a 0xa9414c830f135a 0x2cc33580dd010a 0x14221a8c20103ce) (w 0xb6423282f1072a 0x1c3c07e83690026 0x261c0d084130802 0x85c5b088c30a76)) (q (w 0x79c41a81950842 0x12ec178c141054a 0xc3c4d68297093e 0x37404282a50532) (w 0x19ac1a8820103ce 0x3760f384b90166 0x19415988c90ca5 0x3f2100c1e7106a)))) (q (q (q (w 0x2d8446181a100d2 0xfd425d81950842 0x79c1c78415106a 0xe3c20a430f8172) (w 0xd4425584b886a3 0x21406e80b9061e 0x5040f382a5052e 0x19ac10080c30532)) (q (w 0x1a405a42998166 0xa640cd835d04da 0x37404282a50186 0x30e059866b0402) (w 0xcf41f584ff08c1 0x11ac342812b0482 0x12ec2fc819308ce 0x1a1c0058aa70346))) (q (q (w 0x28e413d8b3f040e 0x217c13f864303ce 0x2e431086690186 0x2cc335820101ba) (w 0x21f42e6833c8173 0x22c05a813b0286 0x2cc335820101ba 0x2334405429983ce)) (q (w 0x10b41cc89c509b2 0x12ec2fc84670d0a 0x2740d1833d0ce6 0x1b405c8aa70286) (w 0x80406e829900d6 0x2cfc103868704e2 0x190c0f38a3904f6 0x19ac061885f04fe))))))) (q (q (q (q (q (q (w 0x23344e240b98166 0x140449086770d06 0x11ac056809b0256 0x68c2bf846908ce) (w 0x5c40eb87fb0976 0x190c04580b91106 0x9ec13f8687167e 0x217c51c820704e2)) (q (w 0x19ac10080dd0186 0x51205cc1e70166 0x17e4233846b0256 0x2a9c44181a30976) (w 0xa0413d827f0022 0x79c41a8a2704fa 0x5c44c640c38016 0xa94144828d166a))) (q (q (w 0x8c448a40dd8166 0x2c0f380dd10be 0x8c40ce81d681bb 0xa660f388350ca6) (w 0xd4c21183e10fc9 0x1ed428086fb0e12 0xa344c6888300aa 0xa6442f82890222)) (q (w 0x2c0f3808b01ba 0x30c31486f90736 0x224034806d015a 0x1bf40a280b30136) (w 0x2cc04d80690186 0xa6424a83bc815b 0x12ec0eb8345033a 0x50411d81e70972)))) (q (q (q (w 0x1a404d80c3015a 0x119c0d1812a815b 0x2a9c23584690326 0x79c42f820715a6) (w 0x12ec44b80c38016 0x95c05c829d03ce 0x376056806b00d2 0x1bc4234882b1445)) (q (w 0x217c103827115a6 0x1b840f38085013a 0x11a454a8a22813b 0x81c1388ad30de2) (w 0x225c095c1e710be 0x12e4246809d0c4e 0x192406e86e10976 0x1a40f380b9053a))) (q (q (w 0x2574056825700d6 0x1ac03480ad04ae 0x40c4ca8652813b 0x79c41a82b30562) (w 0x1fec0cd8802815b 0x2cc329823103ae 0x3760f3808b106a 0x27406e899510bd)) (q (w 0x1fea081c0b9015a 0x22c05988030476 0x2e4056809d03ce 0x119c164864c8463) (w 0x68c0ab846b08d2 0x5c40eb87fb0976 0x8c4103827b0842 0x20d406e885f0206))))) (q (q (q (q (w 0x2b404e81e70116 0x50c53d40dd8172 0x95c3dc80b510fa 0x79c045809d01ba) (w 0x27605c80ad053a 0x274a05ac87d14f1 0x1bc409f864907d6 0x21442f8271040e)) (q (w 0x2b412b81430dc2 0x3760f380b9053a 0xb6451980d90dbd 0x1dc033807f020e) (w 0x12ec25c846b019e 0x156c3fa8411072e 0x4c06e861b0c32 0x2d404e88350276))) (q (q (w 0x1bc409f864907d6 0x217c1388ad3040e 0x95c0a186e1010a 0x79c05c829d015a) (w 0x76c0288a7880cf 0x1b84569806702e6 0x79c042814310be 0x2e414e8257015a)) (q (w 0x268c1ed86de80cf 0x14c4322860f0ffa 0x1bc4374848d0956 0x1b6c41a84b9053a) (w 0x19141ed4077853a 0x1dc1ef83e50dbe 0x17e4324846b08ce 0x9fc13181970de2)))) (q (q (q (w 0x20d413882a50502 0x75c0d1815d015a 0x2e414e81e704ae 0x1fe450885e80ef) (w 0x5cc0ed805100ee 0x26f445b407783ce 0x230c07e84b9130e 0x85c0028003072e)) (q (w 0x140c45c40b584b2 0x25d44c3808f0dba 0xbec17f83030dbe 0x1b8c34686d7106a) (w 0x123455640cf8dd2 0x154c44680cf08f2 0x2d428a86090bfa 0xd0419e81410c92))) (q (q (w 0x68c37484bb08b6 0x189c05681d70332 0x96410b86ef047e 0x79c41a835d16e2) (w 0x1dc569885f00ce 0x2d605c829d04ae 0x11bc16682f1116d 0x12ec067c1e70972)) (q (w 0x68c543885f03ce 0x2d40bf801f03b2 0xd745b8809d015a 0x2b4c42f81e7106a) (w 0x2e414e825700ee 0x12ec172846e816b 0x1b6c02881db02fe 0x217c1ae8b71016a)))))) (q (q (q (q (q (w 0x79c41a807715a6 0x1de12b80b9053a 0xe1406a834b00e9 0x17f42b0881f0246) (w 0x23bc04785150c12 0x51406785030dba 0x27405684bb08b6 0x85421580670c4e)) (q (w 0x4412886ef047e 0x68409d81e7106a 0x2b4c42f819b00ee 0x2d605c829d04ae) (w 0x10ac05a80eb04d5 0x79c41a8ad30022 0x4ec0cd80b9053a 0x2d603b82570342))) (q (q (w 0x95c0f3827f00fd 0x4ac061833c80ff 0x12ec25c8195091a 0x79c05a807f0c92) (w 0x2e414e80670c4e 0x1dc12b81a10276 0x95c01a826c80cf 0x12ec2268acc80ff)) (q (w 0x21fc56940b583ce 0x1fe14e807f0187 0x79c03380b503ad 0x1fc0eb406780ee) (w 0x19c0d181e703b2 0x2b5203fc0b904ae 0x75c03f813b0186 0x95c03b80670346)))) (q (q (q (w 0x19e05c829d03ce 0x79c0e3827b1261 0x194c163856c80ef 0x1dc510885f08de) (w 0x5ec0b881e7106a 0xd402a407782fa 0x75c03b84ba80ff 0x108203bc1e700ce)) (q (w 0x8f205ac27d04f6 0x217c12f80b502e2 0x20d403b819b0ca6 0x1de033809d03ce) (w 0x1c2c44a88930a1d 0xe6451140c38166 0x1e8c06181430dfa 0x136c246852d0c2a))) (q (q (w 0x1c2438584b90df2 0x13ec283864b0e1a 0x2634144828b0a02 0x5c405c80ad03ce) (w 0x9c403b80b300ce 0x19c119885f132a 0x194c0dd8ae6815b 0x30e0f388350173)) (q (w 0x1a4c25c84810665 0x7d40d7898d019f 0x141411e81b90a0e 0x14440180c310be) (w 0x1fec0ed81d70166 0x2a2402a40c383ce 0x79c3fd81db10be 0x19c03b80ad0186))))) (q (q (q (q (w 0x19c41a80b9013a 0x1de0f380ad03ae 0x276460829f0a6d 0x26aa056c06904d5) (w 0x15fa05cc07709f6 0x1a9c13540c3853e 0x9ec0b1888701bb 0x30e06188768207)) (q (w 0x1afc095c0d9108d 0x1b4436086470d86 0x8f20fac29f0d9e 0x8c600280690302) (w 0x273414f85cd0ced 0x8f400f802711f6 0x50c09f80fd014a 0x8c40618103055e))) (q (q (w 0xec0af82470a0a 0x221c215827b04d6 0x8ce03b89ab10e6 0x125414cc3f5133d) (w 0x13b41f8885a85cb 0xfc41bc841485e3 0xb94178821d0102 0xabc05c80ed028a)) (q (w 0x9ac11881030a02 0x21cc215850504f6 0x1dc4d5815f048e 0x126433942338466) (w 0x1a1c34286750cee 0x126436942e58d06 0x1b4436086c30d7e 0x88c172829f0d9e)))) (q (q (q (w 0x8cc07e8141021a 0x40c06a803b0462 0x1404283888704d6 0x91c21582af0a0a) (w 0x26ac439815f04f6 0xab2119c0b900ee 0x136c3d4823f14a6 0x1b0c36989cb0742)) (q (w 0x1b3c31286d10d82 0x8fc3d442f189de 0xab446683a107c2 0x188434286750cee) (w 0xa7c46086830d0e 0x2e403b887305e2 0x12545a542f18466 0xbee11980b905e2))) (q (q (w 0x2502181c495133d 0x140417d430f83d6 0x21cc4d5827f027e 0xe8451142fb80ee) (w 0xd4628089aa868b 0x7ac04e435d80ee 0x276119807703d2 0x1c00680110185)) (q (w 0x141c28081f48187 0x27544e241f59356 0x19dc2808683119a 0x26ac0fa86870c86) (w 0x29c31041f5899e 0x23344e283a10732 0x1a1432186770d06 0x9c40fa40a78d0e))))))))) (q (q (q (q (q (q (q (q (w 0x2e417d809d055a 0xd7417841f580ee 0x7d60fa8085054a 0x7d417dc4950971) (w 0x277c06141f5813a 0x1dc11989ab0492 0x291a1aec09d106a 0xf944668581073a)) (q (w 0x190c34186210ce6 0xa7c34386850cea 0x12ec22d846b0746 0x50405c84b9092e) (w 0xab413882070286 0x20d41ae8a390186 0x7d42838233013a 0x140403b88731356))) (q (q (w 0x30a0fac0771356 0x7d415988c90492 0x1dc4d58873106a 0x2cfa061c09d0466) (w 0xd7633281f5853e 0x21cc15988c90492 0x27411980771356 0x1dc1ae89aa86f3)) (q (w 0x222420a435d8466 0x1284251840b0746 0xa7c0a08a2b0972 0x145430086d2871f) (w 0x12ec25c845b0942 0x8fc1c786c30742 0xa7c31286c10da2 0x27405c8077010a)))) (q (q (q (w 0x227a1c7c35d06f2 0x233429586150f46 0xf9413481fd0d06 0x12340dd84a10d0e) (w 0x21cc0a086430972 0xa9411f809d1356 0x1a1403b835d06f2 0xef61c786750172)) (q (w 0x136451b850105e1 0xbc603b89ab0f52 0xf8434384a10a79 0xe8433a82f107be) (w 0x188405c86850cee 0xa941ae838f077a 0xbc61bc823f010a 0x28e40fac1f50a6d))) (q (q (w 0x8cc03b887305e2 0x141c35f42f1813a 0x1ff42ca8353071f 0xa7c26d852f0c1e) (w 0x1b4c3238b9107ca 0xef614f86d10d82 0x19cc43c83530981 0x17bc28285070cfa)) (q (w 0x1a0c466852f0c1e 0x1a1c32183e50a02 0x9c453783bd0cea 0xbc412482ad040e) (w 0x1dc4d588730186 0x30e1bc809d0172 0x116c310839d0a1d 0x29c25d86730286))))) (q (q (q (q (w 0x130c0f7823d0a0e 0x183c30a85ef0f46 0x1a0c46686851356 0x29c44e852c814f) (w 0x1a0c33e88cd10f2 0x21cc10380b90d0e 0x2741568a6f04e2 0x17aa053c07706f2)) (q (w 0x12e2178c8a70286 0x28ac1d183bb137a 0xbc44e286c30286 0x136c28384bb08d6) (w 0x1b4436986470d9e 0x26ac10f80a7053e 0x9c443982070172 0xde404e82ad14de))) (q (q (w 0x1dc4d5850500ee 0x1b22053c09d10fe 0x1b4a1dec67d053e 0x19da1f8c687053e) (w 0xe741cc86210286 0x116c2468ae48817 0x233420584bb0972 0xa7c34286830ce6)) (q (w 0xde415682710172 0x141c04e820707e2 0x10ae03b88731356 0xe8c225c46b0975) (w 0x17ac4e2444d89a2 0x1b3c26d844d0d86 0x141c21586d10c8e 0x30c05c89ab014e)))) (q (q (q (w 0xde41568a6f04e2 0x274439820707e2 0x1dc4d5850100ee 0x1dc4398a3903ea) (w 0x28da053c09d0466 0x12e205cc4a1128a 0xa94124835d16ce 0x21cc4d5809d014e)) (q (w 0x1ea203bc37900ee 0x144a04ec3a107d6 0x2fc30a87a3114e 0x2fe48c8510814f) (w 0xfb41f78275100d 0x123c053852b0a5a 0x1dc3668a9f0d96 0x1ae4362868907e2))) (q (q (w 0x26ac33281b3043e 0x29e0a0864710e6 0xac4061c1b71691 0x26ac332887304fa) (w 0x1a8c2a340a7814e 0x1404367860303eb 0xfc44d582af04e2 0x25d406b81228467)) (q (w 0xfbc28386bf011e 0x1b1434482710a92 0x18242a985610d72 0x414296435d8a26) (w 0xd3c03d84930a56 0x4160478385018e 0x61c28086cf071e 0x1b341ae82ad03da)))))) (q (q (q (q (q (w 0x18242a986b90d12 0x17fc41785fd103e 0x9d448c435d8a26 0x14b425883ed07de) (w 0x141c4d543798a56 0x1afc0158104871f 0xd74424868b071e 0x17fc2a9881f105e)) (q (w 0x21cc28986090bfa 0x199c03b86cd1356 0x1afa082c6b90d12 0x191c082839d071e) (w 0x29c1f882330282 0x1b3c1cb81f4814f 0x9ec13f8501143e 0x2140a182af04e2))) (q (q (w 0x29c31241059456 0xfc44d58873020a 0x4162ae8122814f 0x123c20f89770a59) (w 0x17f41f28a3a83eb 0x15143d586c10467 0x1b3428382f10d7e 0xd7636786d1043e)) (q (w 0x23c16e88410861 0x1af428386bf073a 0x1ae434486cd06ba 0xb821c7c1870da2) (w 0xc7c1a1839d073e 0x110c23a87ab0036 0x18542e5888d0f46 0x107c0fa852d0c1e)))) (q (q (q (w 0x11741c786cb091e 0x1b344d583bd0bda 0x1b44362866707e2 0xd4428286cf04e2) (w 0x50c32385370c4a 0x28e41598a6f04f6 0x1b44053823f055a 0x1dc43989ab09f6)) (q (w 0xc7e28289aa85c3 0x17fc41786a30a5d 0x287c1cb83518f56 0x50c157827104fe) (w 0x180c1a8438f9456 0xc7c1de8271054e 0xfc427d86d105c2 0xd4603b86cd1356))) (q (q (w 0x14b2215c4930961 0x179c417845114e6 0x11741f683ef0856 0xe7c228442b8486) (w 0x20bc3d1852b0f56 0x1b2a218c5e70bd2 0xd0c24786bd06ba 0x191c21584310962)) (q (w 0x18941a882af0282 0x1a240af8187071e 0xef422e86b90d8a 0x8fc18f85ed0d9a) (w 0x26ac27d86d1014e 0xd461f8807710e6 0x12c424784870d95 0x1894122842b0862))))) (q (q (q (q (w 0x7040a081430c8e 0xd440f68721036e 0x1ae436286890bda 0xb8418f83bd08ba) (w 0x13ec36880a7047e 0x1dc36689ab07e2 0x13041e18a02814f 0x26ac28080a685c3)) (q (w 0x1b4426d86ce814f 0xfc405384fb0a02 0x262c32940a79356 0x111a18fc2a9054a) (w 0xd461588269039e 0x1dea1aec4350ca5 0xe3e3bc877709b6 0x163c40084db165d))) (q (q (w 0xe3c003800d0022 0x129402181c4877b 0x75411582688087 0x77c0cd8b56838b) (w 0x92428083bd0787 0xfc60538247049a 0x194a1e1c3c3014d 0x10ae12687791026)) (q (w 0x17bc41782e11331 0x14442fe85ff111a 0x1dbc3b8845d083e 0x1dd43bb877b0ea6) (w 0xc7c151835085c3 0x92412381690ca6 0xb840d184868547 0x10ac11782a30872)))) (q (q (q (w 0xf0c1f8823f00ee 0xb8605385010bda 0x1c006801102a5 0x1a541514153886a) (w 0x91c12483c3014e 0x11dc0cc82688547 0x123c5aa841f04e2 0xf3c39885450ee2)) (q (w 0x1a6c446839d011e 0x1444283822f0bfa 0x8fc170876f08ba 0x9240a98b3f07e2) (w 0x1dd41e1842b048e 0x1ddc042863500ee 0xa8c3bd80a70a02 0x7cc34a40a78a0a))) (q (q (w 0xa8e0ef8a3882a7 0xb863c984db0f1d 0xc7e32f83e50eb9 0xab21a8c6a512a9) (w 0xf0e13d8887039a 0x1a121f8ca170dd1 0x188434386830fe2 0x12c2215c29d0cea)) (q (w 0x107c22e84c3115a 0x15942c182788863 0x183c29680b306f2 0x152c258845f0bde) (w 0xa7432442798bea 0xd241b644438c86 0x114619e844d80ee 0x117e12b80650282))))))) (q (q (q (q (q (q (w 0x11ae13b84618886 0x11be33a829d0dbd 0x125e14e84d50dd9 0xab412a871d0d09) (w 0xd7c59983a90ce6 0x1884334868303f2 0x17cc26284970cf6 0xd2c03984790bb6)) (q (w 0x6640cd81ef05ee 0x9b413583db07b2 0x95c03281431356 0x116c290435f902e) (w 0xfac3f1833c892f 0x205c171449988c2 0x12c41d584968947 0x17d413c854b0dde))) (q (q (w 0x205c1eb834b098a 0x1b94371868d0dae 0x224437342798dda 0x266436d841f00a2) (w 0xa742fa892f0686 0xc5c43185d4892f 0x140c27b80510042 0x107c373817f03ba)) (q (w 0x9e417b84970986 0x2ccc0fc82110dda 0x7bc25182a903c6 0x3ec40b83f104d2) (w 0xa74372806501f2 0x9e64b284148043 0x1b6c3778497860e 0x1794307834306f2)))) (q (q (q (w 0x1b5c17b8479111a 0xa7437286e30d1a 0xdcc1b8821c86f3 0x13b427c8a1286e3) (w 0xdc4040821d0996 0xaa4598837907ae 0x50c40b81010a46 0xdc60cc829d0dca)) (q (w 0xbdc028890d0675 0x22341a184790db6 0x2dc437780bf0bfa 0x9941b882ad047e) (w 0x1b9401081990336 0xa7436b868d0dc6 0x3ec07c813b0932 0x1dc1b689ab06be))) (q (q (w 0xf7c13a846b04e2 0x14a429383ed07de 0x1941f883e508de 0x11841f5833d04ae) (w 0x12b421484d08043 0xd7e0d1885d0916 0xdc6595829d1509 0xea40fc835f061a)) (q (w 0x9b44fa81df03c6 0x840d1826915aa 0xf9419e846f102e 0x26ac29183df07d6) (w 0x9c403b836d04ae 0xdc41b6402188c2 0x136c377435f80ee 0x233434143718dda))))) (q (q (q (q (w 0xde61b8829d06e7 0x125a1ebc30d06bd 0x256436d4497857e 0x126414e8b2a8933) (w 0x126603b836d1356 0x125c44889630a11 0x105424c8051060e 0x59c0fc8b61055a)) (q (w 0x4ec1e982bf1356 0x9a456a826d01f6 0xea224bc25704e2 0x26ac028888b1266) (w 0xb5459982e28947 0xf5c24b84a3062e 0x2b5413680fb0276 0x9c44d5825704d2))) (q (q (w 0x148c1bc43d7857e 0x2dc41dd84ff06f3 0x50c59882ad092f 0xb54166819b00ca) (w 0xc5c1f9841505a6 0x26ac0d0814f0346 0x872251c2bf04ae 0xd9a24bc4d9092e)) (q (w 0x7e41ec83790f86 0x204251849704ca 0x11840808271029e 0x14ac0cd82bf0286) (w 0xbdc23c888d0c1e 0x1941f8848f0332 0xb34010807706da 0xfcc20a82d305aa)))) (q (q (q (w 0xf5c0d081a3062e 0x9aa040c2571356 0x20407c892d00e6 0x684138831707e6) (w 0x26ac12b83d70346 0x9540f182ac8103 0x7dc1bc83a905ab 0x13644d5825703fe)) (q (w 0x25945248520892f 0xde4101880d02ce 0x136403b836d04ae 0xea40b082088947) (w 0x53c02884a303f2 0x66c0d08265092e 0x1940d183f1091e 0x26ac03b836d04ae))) (q (q (w 0x135c27e842c8413 0xea40b382788947 0xf4c251837905aa 0xc1c104826b07aa) (w 0x183c29584d90102 0x123c23c888d0bca 0x6640d1819b07e2 0x95c03289ab07ae)) (q (w 0x84138807706da 0x3f2040c2bf05ee 0x9ac10e81a100c6 0x1f9c339406384d2) (w 0xf2406c80db0cc6 0x11e42ef85b3079a 0xfc400b831d145a 0x6840d1814f0632)))))) (q (q (q (q (q (w 0x95c03289ab0332 0x5e23782bf05ee 0x9b4104c03d01f9 0x18c24b8017043b) (w 0x40412b83a904a2 0x10cc040802108c2 0x9c416a852509b2 0x2b5410440179356)) (q (w 0xde2031c19b12fa 0x4040408063002e 0x95c4d5827108c2 0x87656a821c8413) (w 0x5c10484ff0775 0x105449786170a56 0xb4c191848f08f2 0x68c18c83f1059a))) (q (q (w 0x18c10e81990342 0x1dc1b689ab0102 0x84230810104e2 0xbdc12b80650286) (w 0x1b6c14e8670802f 0x20647786dc80c7 0x82614e842b0ce5 0x144c1cf8347017d)) (q (w 0x188433486850482 0xdb433686630cf2 0x95c032814300ee 0x1dc1a1836c817f) (w 0x123c42e83f084f3 0x28a21a3c065091a 0x26ac12b83a90336 0xf5e526846c873f)))) (q (q (q (w 0x10ae51f82bd0665 0x26a4219c1cf066d 0xab41eb842b0a42 0x13e427b839f04a2) (w 0x26ac16a835f09ea 0x5c138807704ae 0x19f414e86e687af 0x21bc527842488db)) (q (w 0x117428844258a12 0x22343d1847711a2 0xde4295860f0c2a 0x1dc1b6838109fe) (w 0x10ac2128414892f 0xab411f846d092e 0x6640d181cf07e2 0xccc025813b15aa))) (q (q (w 0x19429189e3066e 0x84230810104e2 0x1dc1b68017068e 0x4061eb82571356) (w 0x2fc2ca89930dd9 0x11ac291846f0412 0x1940a1846104ea 0x18543d1860f0ffa)) (q (w 0xd1c1eb83790a56 0x26ac03b836d002e 0x9aa010c02104ae 0x295205fc0f916ba) (w 0x2fc010420980a2 0x140c54e82090276 0x5c138810109fa 0xf3a00bc2571356))))) (q (q (q (q (w 0x19cc1208095073a 0xdb431086690d0a 0x5c1af402180ee 0x4060d182e2802f) (w 0x1ba200bc01708a1 0x17b2104c67f053a 0x1440fc81dd02fe 0x2b54171813b1666)) (q (w 0x10d44d5825704d2 0xad422e84e0868f 0x1114297820b06d6 0x1ecc30781070892) (w 0x16d42d887fd0ab6 0x12fc52880d5079a 0x5ac23685ed0276 0x75c568817307ca))) (q (q (w 0x9fc15383a90886 0x11bc1a3827d04f6 0x5c0328311061a 0x217415f82f70922) (w 0x12340d18487083a 0xdb4247820904ae 0x152083c9ab00ee 0x7640eb87db02e6)) (q (w 0x9f413d82a70752 0x26ac12b81a300ca 0x82c24c82e28417 0x68c42e82bf020e) (w 0x26ac246848f0412 0x41e03b836d04ae 0xb0c15f82c91431 0xcd622a83348417)))) (q (q (q (w 0xc4402585ed03ba 0xea4134834703f2 0x77c0f182a7080e 0x1dc4d5820b00ca) (w 0xf9457e431184ae 0x294406a80f908de 0x110c09d8ad10bda 0x9fc02884070752)) (q (w 0xb8c0ec827d04f6 0x82c1af831110fa 0x1dc12b89ab0a46 0x1aaa188c107002e) (w 0x13cc16782d310de 0x1c427a84d709fe 0x148c3e88a5101f2 0x764028813b0026))) (q (q (w 0xc440eb8a8310fa 0x9f413d83a915a2 0x1bb21b5c9ab04ae 0x82443c841f053a) (w 0x11bc1f2835087af 0xdb412b80d501f2 0x1a0a1f8c01700ee 0x42406c83c7098e)) (q (w 0x186c307855b0bde 0xf7423783e512aa 0x5c03b836d05ee 0xf94496846e883b) (w 0x2662212c25707be 0x2554307888d083a 0x9bc0f78073084a 0xdb41b583d707e2)))))))) (q (q (q (q (w 0xc44104801700ee 0x21f40ec80510276 0x2b44236827f0886 0x95c13e827b0752) (w 0x14409d8ad51356 0x95c4d5887d03b2 0x110c0a083b086d7 0x156c4a6826c87af)) (q (w 0x82400b89550c36 0x117c22182a70622 0x19403b836d06d6 0x144472431184ae) (w 0x2b5413680fb0276 0xa9c18883e508de 0x110c4d5825700ca 0x11b2188c36b08be))) (q (q (w 0xc441af436b90f2 0x38400085548623 0x11741208b4c81c3 0x1dc1b683790d0a) (w 0xfc63348107002e 0xf541c689651235 0x22444f18339060e 0x3e440b813b00a2)) (q (w 0xf7c1f2841508de 0x110c37281a30342 0x18c18882650282 0x194226833d0686) (w 0x26ac03b836d04ae 0x14429983ba871b 0x3e4276813b09fe 0x1054237851706ee)))) (q (w 0xd441ef83e5071a 0x5c29180d504c6 0xc440d182090342 0x50c0a084431356) (w 0x95c032834300c6 0x113419e807706da 0x277 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(11,100066162352189),(12,19109721485375914416294164928947306530),(16,614082943732224494152010293278),(25,66498447197157976790245524),(33,41875550224947326936498484848213852298),(46,1378133375638200343),(49,113261912768590),(50,12550848672),(51,132503366394014),(59,1974430),(62,465521978879485025349021196442),(63,927828395059961990),(64,9150548930945954291766),(66,1515673),(69,96768768532615),(73,2268352339660451890939053325606752926706107784534572679193),(76,716156463526002742),(78,37783396497493886268317721),(79,2040035),(81,118208171548814),(83,76170628512829654730784814),(86,846779546229465235),(89,59),(90,8412566580757278351528),(92,76473708765689468830515373),(94,8707921672962785788108),(95,986399381686542483),(97,6936818046562217631917),(100,846779545692659851),(102,71333560152741101678542877),(103,328071252449644970427858370765883822096518),(105,57128644887837744104259734),(110,70729097265498520043225259),(112,1825580289944514906483508019019782),(116,3579078226249221644314),(128,8670843516337842946223),(129,8633918500243850543278),(130,202861975912470),(131,100066162352237),(135,123707340349593),(137,995414277254021273),(140,76473598022154291630325941),(142,1859767),(149,299616249703458678613349752861),(150,6899802946929194852494),(157,819742004002922550),(163,102816686710944),(164,11289668611578937106450),(165,480499473734255572127530993747382554083357),(166,873790146729820294),(167,873792345753075846),(168,873796743799586950),(169,8412557571359201657000),(170,14905419600110310195234),(171,873791246241448070),(172,873793445264703622),(173,873797843311214726),(180,107214464712872),(182,14462490573459618586630),(183,1878131345130946652),(192,1035923583082487942),(193,1035927981128999046),(194,1035927981531652230),(196,58639839069342331684733079),(201,128104850071694),(212,8707921672960638042284),(213,1053944579064430763),(214,1053937981860438154),(215,1053944578930204810),(216,1053943479552794762),(218,1878060422268297258),(223,1080961229026295949),(226,465521978879489530049099808910),(248,9335151511563211866284),(250,2535588437306359771240771785031718),(255,9003105586046356021395),(256,132503701938336),(257,1089971177462849682),(258,1089973376486105234),(259,139100771778736),(260,128655075557482),(261,1135039063264878779),(269,9335169527061703000269),(270,65893947393870761792094364),(272,1080961229026328743),(273,1139543212648267957),(274,851278747542053002),(276,133602340700206),(280,569508035411287266775788642451),(281,933469356144545766751951577117),(299,12483739806),(302,139100570247325),(313,58639654547857848767987850),(316,12215107663),(328,1139544861982531761),(330,6936800026115655860270),(331,71031328720401077892268062),(332,1139540463198101691),(336,1751932144508583966),(337,102816686661805),(347,123157517549681),(349,125903880405126),(352,116009685147786),(354,34760565381073157921366095),(360,8892141388779454971934),(362,136901815558313),(368,9298249016208954138736),(369,7158183480145401471146),(370,5111781311527983705383521352925210),(371,968387731553378443),(374,120408201453623),(375,113811198763143),(376,74961296806285408341508142),(380,626471413208682846405227020459),(381,139104396075184),(384,9335133468024087371936),(385,1139543212648267963),(391,132503769112745),(392,100066967928957),(394,981897982156300426),(395,1053955576194228362),(396,1053962173263995018),(397,1053962173398212746),(399,9150566931049000927325),(400,4464634536726974890009),(404,909813995208056862),(410,8523418192982236782734),(414,123157517418592),(415,131956429144110),(418,37783396461465089517789209),(419,562087346904911179260213051530),(422,8744598960287524306974),(424,37783101309053561758523418),(426,995413179554291858),(428,136904298406036),(429,299616552525258930575983132742),(430,8375655076012326510764),(431,13825917086),(432,8080642281020750913695),(434,981902380739747986),(435,1089988771796639890),(436,133055739748507),(437,73148646198839541597233182),(438,131953610440816),(440,9150675031733708955702),(441,9298276038908713017374),(444,9150675031735923613813),(455,1135043461781430389),(457,896316391606640786),(463,8929070908473007734942),(465,1013422079767593006),(466,14429921439),(468,819754099772031134),(469,616567287988934789903635005634),(470,74962292980016535538368664),(471,9187505488733100589209),(472,123157517418609),(474,842274846687830140),(475,309521584070549424159142117405),(476,1117015867454570648),(478,76171477310752275358351477),(481,6899911046516270555303),(487,299615645461891783585207615510),(488,73753441132047226266411154),(491,819743653471592476),(504,614091406212961781712825860121),(508,1139531116543705242),(509,15101296729),(510,9335079443522806939842),(515,9298240006267967209642),(517,5940563227002027040798),(528,8412526042313250930856),(529,3579082729849721864214),(531,124806851969054),(532,1859799),(534,15705358563),(535,68915671597550781978534031),(536,299616552599090953863553671218),(537,932356185419800747),(545,100066162606108),(547,1026919682966675598),(549,132504641470633),(550,12215107681),(551,128106460790951),(553,15235178663),(555,1040440927142142094),(556,76473413581726355199271084),(559,12215107741),(566,126456052301926),(567,119858982535258),(568,1117024664621220008),(569,1053944579802652841),(585,309519165997517728723721584674),(588,113261912924318),(589,139100503318704),(595,1135039063399415980),(596,1080994218401956012),(598,1135039063399170220),(615,1135030266030686301),(622,71032730812578761746538634),(623,599233709292125307270466224332),(625,8486322025257252348046),(632,1117027414004367540),(633,1135043461982617780),(646,139104395591853),(654,136901010202784),(667,810743601982406702),(671,247613398103490317664657686534),(672,14315123789751604543522),(673,1338772745269375909803418336706566),(674,623994928667413969166757707983),(676,37783396497491139636985912),(677,3481969),(678,15034073201),(679,1860046026913366058),(680,3514649),(681,3547417),(683,1657391190910009447),(684,3514653),(685,3547421),(688,3547423),(689,14499591230488700059682),(691,14794739135668052885538),(692,1058470170803527855),(693,5030641769895663112414069523923122),(695,1824012830304206914),(696,101167217762461),(697,9335169527061300076717),(698,3350835),(699,3547439),(700,9298172442926029996188),(703,711649014735487006),(704,14020088512500852293692),(706,1035908187906162790),(707,1089951383434608754),(708,1080944184179867760),(709,139100905914526),(710,702641815480746012),(711,1116972981198831736),(712,1837523629186318402),(713,132503702012077),(716,129207985979598),(717,117661569392726),(719,15101239456),(721,7637740263321761865758),(723,3579082731499056414794),(725,788217906391621767),(731,824246153117778006),(736,8486466158039662133442),(737,101716369547318),(739,13873037040690272305240),(740,623990696873566422463388319900),(741,3383655),(743,3449191),(744,9297942706013082640430),(745,8486529193589360418918),(747,1661896989761962044),(748,16712081577),(750,32342381650910976496189482),(753,1139547607473193129),(758,16242229475),(759,3383667),(760,1544798451580813394),(761,3449203),(763,34760233285634986286137366),(764,136905372336297),(765,70729798241776068778418319),(773,2170475350252355925755882562535503),(774,132506721837225),(776,132503769120937),(777,5111746643766496111466022850674758),(782,1139543209426747561),(785,684627416971264024),(789,1139544862318485692),(802,623996742093032377857938645192),(809,8412548564159745613996),(818,833266548055834670),(839,120410416078987),(841,569517102945257209550647640198),(842,1026919683100868776),(844,927821796849270862),(845,963869287847886934),(847,981864992377716826),(848,1008886590141939808),(849,15100805213),(854,539798683541831705747122258066),(855,539798683541831698600162377866),(857,1135006073687965820),(906,3121499),(908,1053958323832209555),(910,4464634531228745654297),(912,1080965077316993184),(973,3088671),(974,113813010866315),(975,9150621011627119288416),(976,103366643826715),(977,3449209),(978,3088753),(979,34760196396652087829258262),(980,4464634536726975152184),(981,13872496542763753201752),(983,131956832206950),(984,8486335540454650929254),(985,3481959),(987,13893189703),(988,819735405792378934),(990,1058448728514674830),(991,136355549806712),(992,136901614223532),(994,1094478076094898346),(995,1080983767806124125),(996,113808983547975),(997,1080994218401956011),(998,131953878376506),(999,131956429242426),(1000,8965991420966902775942),(1001,6752224487990373728342),(1002,12349341757),(1003,4464621031976212299832),(1004,37783396483988588098945080),(1006,139104596893867),(1007,123705729663118),(1008,76473450479740094625972418),(1010,103914385932346),(1012,3121505),(1013,932341340871843994),(1014,963850593868234838),(1016,37783396492986990186651673),(1017,209459045679126),(1018,3514721),(1019,3481935),(1020,132503500562592),(1021,96768768655499),(1022,3383643),(1024,1134987379708313724),(1025,837749804301860922),(1026,9298010295745849467036),(1028,9335079445721964413122),(1030,73146948904731627220058258),(1031,1116991675178483832),(1032,67705712620638843091812430),(1033,833266548257185912),(1034,113812943659143),(1035,14765744323),(1036,3449175),(1037,188568324751382),(1038,31133086873890274500886550),(1039,3383639),(1040,3088727),(1041,12765628834750780792858),(1042,1040432130981970062),(1043,103365838479520),(1044,139099966382240),(1045,9150593984536427307062),(1046,2892119),(1047,3416445),(1048,932341340804694166),(1049,7896057741189812011054),(1050,16175112368),(1051,990912328639144093),(1052,1135006074023149614),(1053,131951999180830),(1054,16980418748),(1055,846818694760842776950768074774),(1057,788217906391629963),(1058,986376289995923603),(1059,36574249231379233229168666),(1060,102816686686381),(1061,139100771729562),(1062,986391133402873998),(1063,67706745750898610778406958),(1064,299616552599090951114170499154),(1065,842260551895662682),(1066,1058448728581857446),(1067,788217356300238987),(1068,842269348257251467),(1071,132503769120943),(1072,846824135148410040490903928854),(1074,34760011924705551143452694),(1076,932332543839166510),(1077,132503769030816),(1078,139104395567264),(1079,1035945575462789254),(1080,8929260079443331440723),(1082,13208413754460270542886),(1084,8929278060856559296542),(1085,842269899086880907),(1088,1053963822531436699),(1089,100617059377294),(1090,846779546565255338),(1091,102816619602090),(1092,132505715417264),(1094,3383659),(1095,309521584070648513799190675530),(1098,9150422813659485626426),(1100,1116994424628682904),(1101,74961665682618988334882871),(1104,132503567728809),(1105,968387731083485319),(1106,36574286205938771480215602),(1107,783709904019308590),(1108,118761685803158),(1109,3121515),(1111,846779545021571211),(1112,9298010295746184970396),(1113,37783396492990288788684829),(1114,131955757424726),(1115,1135037413930401964),(1117,623996742093032377854448730280),(1118,623996742093032377855052742828),(1119,9298249001915302977622),(1121,102816753819802),(1122,1697925786780926012),(1123,8633918497494601515146),(1124,132503701921952),(1125,132503836164269),(1126,9298275992726473170974),(1127,940948077775826444075420844120),(1128,65977879126102),(1129,119859251167322),(1130,7651115062),(1131,1135039612953886923),(1132,102816686645419),(1133,8633913992245169733770),(1134,16175136943),(1135,113810661818503),(1136,76473450479738995382902939),(1137,1053944579265749130),(1139,9298167940976341516444),(1140,13892698187),(1141,990912328639144095),(1142,1715930288477519914),(1144,113813010899103),(1145,1103514963975757970),(1146,932333094467453063),(1147,14020088509751603503133),(1148,129207784136843),(1149,1058466322848465038),(1150,129207314800782),(1151,1008924522420543584),(1152,16107962574),(1153,129207784038539),(1154,16107815009),(1155,1589837195895308344),(1156,1139543212648317098),(1157,7505387898412236316570225952514146),(1159,1058448728581857422),(1160,1117015863091470423),(1161,131951596675096),(1163,16710811702),(1165,5030641767175432444328564204421298),(1166,62569069276470813987692694),(1167,131956429406286),(1168,1117015867252736089),(1169,589385676642052962123636704885187606134794),(1170,1117027414004408500),(1171,139100771664026),(1173,1139531664621740211),(1174,990912328639144083),(1175,3481963),(1181,113261375529006),(1182,123707676098713),(1183,1053937981860438159),(1185,139104597409979),(1186,9150688575525389566132),(1187,14698438810),(1188,123705729695894),(1189,100617059377312),(1191,139104597278907),(1192,5111781311226121239412233649848462),(1194,14020088508102268911676),(1195,8080547694432385982598),(1197,68917073748282960992862402),(1199,119860592648282),(1200,9150670557827942875336),(1202,9187505493132019597506),(1203,8412710712440109154446),(1204,8634062630277010899082),(1205,13872496542762007986201),(1206,1058442130840731787),(1207,1715930838837313578),(1208,113812541137055),(1209,12148146336),(1210,381132868086438622484051445136945460723722),(1212,9150598488137598763160),(1213,1013397887760097422),(1215,113260167438364),(1218,8670956111825212129326),(1219,1139544861244612796),(1220,139100570378413),(1221,7158183480145401471149),(1222,837768498281513018),(1223,986391685037965471),(1224,981886983818403975),(1227,132506990739625),(1229,136905372786864),(1230,103366442328217),(1231,139104060407995),(1232,6789226077373867409555),(1235,226506979508328),(1236,134702725243050),(1237,12215238814),(1239,3579082731499056414746),(1240,35063091961364546388115530),(1242,55314997863460324179689502),(1243,123156979900462),(1244,132506990280809),(1245,1715922041670615066),(1246,130307229155533),(1247,1585333595798208537),(1249,1035925232752582790),(1250,4612208489316382900253),(1251,27808651554922487624187926),(1252,299616249518986732073845473305),(1255,131953610571888),(1256,7969822202790015131801),(1259,932332544376094859),(1260,579425459663930110101102878920),(1261,131953073070126),(1262,3514711),(1264,968376734960574611),(1266,103366375219353),(1268,914318695958003851),(1269,968370137823658119),(1270,9298240006267967611082),(1271,16174776489),(1272,9335169527061367455961),(1273,532372856252041408883350126726),(1274,7158129430352400441490),(1275,8412728719691323293856),(1276,199563441029142),(1277,15532554874664910053401),(1279,284758853980834210783664201807),(1280,1139544861915447469),(1281,114852565094406983399596124),(1282,1085496717980950733),(1283,8634058125027780444298),(1285,1585335794821431325),(1286,183632065585222),(1287,1089975025887764626),(1288,8929066404872709161106),(1289,8929215044004330766538),(1290,12618036865563303231567),(1293,129205167038618),(1294,70730278001249820706291850),(1297,4612172460519363936285),(1298,1085496717980852429),(1300,8929070911221921120426),(1301,123709353738286),(1303,103367400792108542938767439),(1304,837769598330044584),(1305,130306826453197),(1306,986391685037899935),(1308,102816686669997),(1309,124829228345221518832894039),(1312,73148314107924214735036621),(1313,103366375415984),(1314,139100771729578),(1315,1715937986267119704),(1317,136901815623840),(1320,1094477525197996179),(1323,1080994218402029740),(1324,12618090910408166268950),(1325,12618090910408166268998),(1326,824246703410593939),(1327,117659421818935),(1328,56523739179598271273353350),(1329,118209177911342),(1331,42041582015113887117391614792538095810),(1333,1089988771796639923),(1334,1139544858761240749),(1336,131953543487662),(1338,12147990681),(1339,837769597994287247),(1340,113261912268854),(1342,68915708518061078327165096),(1343,131953609941046),(1344,119858982666330),(1348,57128607994349596349423751),(1349,52896666536813259746492494),(1350,58639839069350577686372486),(1351,1058448728716075162),(1352,9298167934925336166493),(1353,891812791307583542),(1355,7453376418569966592054),(1356,1058448728715903115),(1357,102816686538909),(1358,113813010899083),(1359,1058448729185902765),(1360,123709756276893),(1361,132502896591014),(1362,34760196392146838866862106),(1364,1058449279075868826),(1365,13872514559911175979096),(1367,8486322025257252274310),(1368,34760011924706101771681818),(1369,120960977551507),(1370,465521978694990563564387024926),(1371,70729023428980979902234762),(1372,114852565094406981922816029),(1373,113812742463647),(1374,120410617364573),(1375,1094478076094881962),(1376,932341341341606023),(1377,6899902026121131114550),(1378,8670987648019868237962),(1379,1094478076094660755),(1380,101167217770653),(1381,819708464468508697),(1382,1049465169229701254),(1383,15532703509397612847192),(1384,1040428282691272873),(1385,851283146125410358),(1386,103366643761299),(1387,824246703410618515),(1391,127007485845639),(1392,117659959410774),(1393,1103514961828012178),(1395,132506990272685),(1397,873796744135131270),(1399,819743653538422838),(1403,7158124910807975280774),(1404,38884584370724171464149310769110007942),(1405,76473561110659443088392348),(1407,1715937986267119672),(1408,76171182131347188388020378),(1409,1080944184179867745),(1410,113810930253963),(1411,123157785485370),(1412,73148092724476231900414098),(1414,599229175598864247485581377675),(1415,963870386017198219),(1417,13873054991866326212696),(1418,1080994218401956017),(1419,7158129430351393734795),(1421,14020088509751939129404),(1423,13651113095330943262770),(1424,126457662546022),(1426,113262785208479),(1429,113260301787166),(1430,102262634922038),(1431,8929034874177625145458),(1432,1026919682966675591),(1433,68915929865480813361356946),(1435,136353267253361),(1438,131953878229050),(1439,810742502202261534),(1440,113262180704314),(1441,819750799492071558),(1444,846779546699489450),(1445,9335169527061367193780),(1453,842260551761551502),(1456,102816753819818),(1458,101716571013289),(1460,1860043827621675046),(1462,76473487157030168680571050),(1465,76473708765660331235451051),(1466,16108003425),(1467,138552290541665),(1470,139104395583661),(1471,123157785206842),(1472,123157517549664),(1474,136353267253345),(1477,8264857502583775559738),(1478,927821796849270881),(1479,1080944184179867727),(1482,9150566928848098377817),(1483,837758052047904826),(1485,136355548954721),(1487,8264979100320718872634),(1489,480495319227352653815356830507021778468874),(1490,1139543212648366256),(1491,8929278042715825545322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1865073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e436e89fb0bb5 0xf6417b834b0716 0x1054237839707b6 0x66408383df07ca) (w 0x26ac18881a30412 0x189c0a084430cd2 0xcf412b80650286 0x1b721bbc13b089a)) (q (w 0xb6c1c8834b0712 0x11e417b833307ba 0x48440f888d08de 0x25541a8860f01b2) (w 0xd0c031813b06ee 0x41c00b807706da 0xc440d182090332 0x50422186691356))) (q (q (w 0x95c032844d067a 0x140c27f836a8243 0x50c31080950ce6 0x68c03283eb067a) (w 0xa744d582570622 0x13e41f8413b8242 0x19cc281846d09fe 0xcf40a18621012a)) (q (w 0x255422f844307d6 0x5c03b836d00ca 0x95c18881a30412 0xd46090829d1356) (w 0x504221813b0211 0x22341a48477067a 0xd4430d860f0ab6 0x5c03b836d00ca)))) (q (q (q (w 0x68c1048199020e 0x4ee4d582570622 0x156c00b80c10215 0xec2060c3510c36) (w 0x95c032836b8286 0x37a1bbc07706da 0x3842aa83c50182 0xddc31080910002)) (q (w 0x183c4468479005e 0x2cc09d805b06a2 0x68c1048199020e 0x19b44d582570622) (w 0x6090829d0cc6 0xe144ba824111a1 0x26ac18881a30412 0x433c86630cda))) (q (q (w 0x48414e89dd0aa2 0x1564085405b84ae 0x11dc1e3805b018a 0x183c446847905fa) (w 0x1dc1b6801712aa 0x68c10481070332 0x4244d582570622 0x42202dc0170ab2)) (q (w 0x19b4059805b01c2 0xa7400b85590cc6 0x1e4085405b8242 0x16e00b855900b6) (w 0x16a017c02f0211 0x11e42ac802f0052 0x5c4aa860f111a 0x41c0cc807706da))))) (q (q (q (q (w 0x95c18881a30412 0xdb403283d71356 0x1482014c25700ee 0x13f41bc402f8326) (w 0x1f642ff867d0a26 0x1ec2b78155036a 0x142c120802b018e 0x41c00b807706da)) (q (w 0xc440d182090332 0x198c33689ab04ae 0x4090829d0cf2 0xcac183835e8003) (w 0x4342841512ca 0x11bc40b804107f6 0xfbc1f283ed067a 0x154401483df07d6))) (q (q (w 0x68c0cd84a70342 0x1dc4d582570622 0x48414e867b0a46 0xeaa000c45f0886) (w 0xa7433d841509ea 0x11b2014c8170242 0x90428a84fd08ba 0xfec014868506f2)) (q (w 0xfac1f2833d08de 0x255429682f707be 0x181c2ef861908f2 0xdb422f84430002) (w 0x664083801700ee 0x95c18881a30412 0x6090829d1356 0xa7400083770c41)))) (q (q (q (w 0x5dc11e40018242 0x13ec1b9401783da 0x3ac13340298a02 0x109c243404184fe) (w 0x2cc33581a3069a 0x40c4248b3e80b7 0x15fa03cc0b30cd6 0x22344d34091806a)) (q (w 0x21e4060c45d08ee 0x13ec342867f091e 0x251429c80c58d0e 0x2cfc0dc819f0376) (w 0x92403b82470d02 0x19ac28285010cfa 0x116206fc1990166 0x8403140e182c6))) (q (q (w 0x13f427f846d0b82 0xc94193853b09e2 0x12a416682d30592 0x434389ab00ce) (w 0xc643db8386820f 0xcf407c881f080a 0x14543d485a30bfa 0x117404a839d00c6)) (q (w 0x11b413586730042 0xf7c27e84cd09fe 0x14e44cf84d9128a 0x1a140ed87fb020e) (w 0x2ad40ae85e3031a 0xa94343829701c2 0x19a4033836d0552 0x19ac4d580650002)))))) (q (q (q (q (q (w 0x214310823f0166 0x92413e8b3e8043 0x8bc06f826916c2 0x2cc335802109f6) (w 0x18e28386728043 0x15ca06fc621073a 0x41e13e819f0f8a 0x2cfa084c39d14b1)) (q (w 0x1f2c29c410b850a 0x11c412c82cd042e 0x295c2784121832a 0x2da209dc1f11696) (w 0x144445285fd044e 0xdb4334845d10f2 0x7c4273868309b2 0x26241d480670502))) (q (q (w 0x4343820703c6 0x26ac01080b30cd6 0x267c51984a882ab 0xd2c1a9846f07ea) (w 0x19f428186730e3a 0x9041a4833d02aa 0x1364342836d0cd2 0xa040f884e70d06)) (q (w 0x78c4c483a900ce 0x840008687040e 0x26ac059866b0346 0x5541b5862082ab) (w 0x19ac033836d00ca 0x8720aac9ab0166 0x2a741a341b587a6 0x122c16189ab0932)))) (q (q (q (w 0x14ec032810d036a 0x19c4d481f104da 0x78c4c483a90502 0x19ac0008687040e) (w 0x8264d580210166 0x68c104415582aa 0xea40aa84e903e2 0xa04103898903c6)) (q (w 0x26ac00080670d0e 0x55601080b30cd6 0x20ec104c2d103ad 0x7742d18b2a843b) (w 0xa5e27d8154844f 0xb461f289bb0b01 0xb4434382830215 0x19cc0b8868306a6))) (q (q (w 0x8f432186750a02 0x1a407580f90a0e 0x2b54137827101aa 0x7ec14b86850042) (w 0x3ae059866b02aa 0x9a2085c58b15a9 0xd4c168431183f6 0x1404339868305a3)) (q (w 0x35407c85070cea 0x1a1c188827104de 0x3ac02086430216 0x554059866b03f6) (w 0x19aa020c2970d0a 0x101a075c0b304fe 0x5dc03c807704fa 0x19d407d857f02f6))))) (q (q (q (q (w 0x1a14010868705a2 0x47406a8271052e 0x141c33985010d06 0x9bc075864302aa) (w 0x1e602080b30cd6 0x162c14182851369 0x554059866b00f2 0x168c00e807e80f3)) (q (w 0x1fe020858b03ba 0x7d2048c01d0121 0x1174062867f0392 0x1dc13e8681080e) (w 0xa404881dd0cce 0x1e411e807f0d0e 0x474280867d0d06 0x1a140aa80210a0a))) (q (q (w 0x9bc1388041052e 0x1a0203cc0b30cd6 0x54c0b88209044e 0x7cc020867b050a) (w 0x2cc335807902aa 0x1e40f9821c80ff 0x19c4059866b02aa 0x10c2020c0410b46)) (q (w 0x19f433f80eb891e 0x1a0402088250f7a 0x7cc0f786850412 0x1a0c03f88cd0d0e) (w 0x19ac0aa807903fa 0x1a02020c2970166 0x1ecc222845d15ce 0x70c43c84c30bea)))) (q (q (q (w 0x5f40a9867d00b6 0x2334020816b02e2 0xa5c342867b00fe 0x1e40fe868303de) (w 0x106059866b02aa 0x141403b85ed080d 0x14140aa405b82aa 0x17bc26188790cfa)) (q (w 0x19fc247852d0c1e 0x1a1c466868100b6 0x1042c5807704fa 0x1e40f781fd0d06) (w 0xa5c0aa80b30cd6 0x11740fa404184e2 0x1a0459f81790cfa 0x19ac03b827d04f6))) (q (q (w 0x5ac13881550166 0x2214335405b89b6 0x1e602081550166 0x117403fc0770d01) (w 0x9a2085c2970d0a 0x5f6059866b0082 0x2d2a0fac48f0961 0x81c104c13b0382)) (q (w 0x17d42a581f50d0e 0x8433f88790986 0x1043e28683052e 0x1e4059866b02aa) (w 0x1dc340817d03de 0x102c031417d8216 0x12c42f487a30f56 0x845a582af091a))))))) (q (q (q (q (q (q (w 0x1043e282970d0a 0x1e4059866b02aa 0x18e08580770d02 0x1e620381c1090d) (w 0x10f42f68021055a 0x19ac0aa80410f8a 0x18c0be80770166 0x6c2b1816c80c7)) (q (w 0x18c282867c8037 0x474245406382aa 0x136429d810d036a 0x1a0c03188cd04da) (w 0xa5c0aa80410f8a 0x82415780b30cd6 0x9a40f98021040e 0x1f143418063119a))) (q (q (w 0x19ac0aa8041052e 0x182a020c4af0166 0x10403f406386a6 0x1a0409d80c48083) (w 0x19ac0d1819b0332 0x19f427d80410166 0x19c203fc1550a0a 0x11ec16e82f70676)) (q (w 0x66440f888d070e 0x42433a410b8082 0xf7c2fe892d103e 0x1a1c01485490a26) (w 0x1a141ce80b30cd6 0x552014c15509f6 0x734110416d8a02 0x10401082ad036e)))) (q (q (q (w 0x151433a417d80ee 0x160416e83e50ce2 0x17fc2e5882f10ea 0xacc20587ab0bfa) (w 0x19f42f685070ce6 0x16c0c581790cfe 0x190c34388cd167e 0x6e413f828104f6)) (q (w 0xa5c342817d04e2 0x84059866b02d6 0x1dc340804102aa 0x124a02dc16d0d06) (w 0x20bc1c2852d069e 0x90c2fe85ff103e 0x188406f80290f56 0x198c336806d0136))) (q (q (w 0x19f404480770d02 0x141c33986850a0a 0x55427d88cd0d0e 0x19d41a58abc8053) (w 0x20bc08483850b02 0x1eac2fe85ff103e 0x15fc052862101be 0x233459f81870052)) (q (w 0x98c140827b0d0e 0x1dc340804104e2 0x8f4044816d0d06 0x19f4059866b1092) (w 0x19cc27d86850a0a 0x554010805b0a0e 0x2d2c0a082e48053 0xcec47d848101fa))))) (q (q (q (q (w 0x78c0d683430ce2 0x1dc340804102be 0x354156884902da 0x15fc01282af0122) (w 0x19ac014826b00d2 0x13ec283823d0166 0x37e0aa802100b6 0x19ac06281a303d9)) (q (w 0x1a0402081990166 0x554282867d00ee 0x5e603b81ec818b 0x42c26c85fd0f55) (w 0x68c33f81f110f2 0xe7406f80c502f2 0x15fc01280a50c42 0x9ac15680690122))) (q (q (w 0x19f434286730052 0x13ec28380891092 0x5b402d823d0a0a 0x55401080b30cd6) (w 0xa603b86810082 0x54c0cd8a1b0361 0x10413280210cf6 0x2cc33581550052)) (q (w 0x7f403b807e80b7 0xa4020825f03e6 0x1fe059866b02aa 0x1eaa048c81f0211) (w 0x1a1c46686750466 0x12043388b4b061a 0x50432183290686 0x19cc20583490cee)))) (q (q (q (w 0x141c157867d0d0a 0x1fc0d6850509f6 0x1a0c2bf805b02ba 0x7f40f981fb04be) (w 0x84059866b0052 0x1dc340804102aa 0xd0c19b86708043 0xdc01f80770d02)) (q (w 0x1602010c0410042 0x105a014c4110fd2 0xaca01bc1430226 0x9aa020c2530286) (w 0x23b42c0405b8506 0x3d44f483dc80ff 0x2a40578622818b 0x34008862281bf))) (q (q (w 0x42e31a80070c6a 0x4400680070029 0x66c56a41138ee2 0x44003814e82db) (w 0x34003869882f3 0x2d0a0bec7310022 0x4c007800909f6 0x7f65c686a083eb)) (q (w 0x18a10ec0b30d6d 0xa6c36a4063883e 0x2c22110c21d0166 0x3dc0d6800b007e) (w 0x10240a28221146a 0x97403b422786ea 0xebc4b2853b044e 0x148427a84f909f6)))))) (q (q (q (q (q (w 0x10e424a849f0966 0x217c15781f50a72 0x200a0fac2ad03d2 0x53c13482278166) (w 0x5a4008800d000e 0x7d421d84e90d2a 0x7d615681e90c22 0xa3c119c0b31319)) (q (w 0xa0e145825d8502 0xa5e21b84390969 0x7d62ec828303e9 0x1c0c37d82c50df1) (w 0x1d3a141c7050e12 0x1f02162c72f05fe 0x5a40a6814f1546 0x12840068011000e))) (q (q (w 0x7d412a82510872 0x53414884b6829b 0x5360fa851b0a32 0x18ba0fac8350841) (w 0x1a82046c097011a 0x25e0068011000e 0x18a4335808f0df1 0x189c04786dc8523)) (q (w 0x1d8404b408d811a 0x440038584812f 0xaba172c76f001a 0x4459743298516) (w 0xcf614f80208657 0xd1e05980650ded 0x1cfa1a6c13d0261 0x62409743518692)))) (q (q (q (w 0xdae2a785fc8313 0x14b21b9c30d1565 0xac21bbc4771156 0x854019437983ce) (w 0x85605986f88067 0x166a1c5c2d31481 0x12ea1c6c73f00a6 0x83442f439188ca)) (q (w 0x14d425c420d841e 0xeae56684ba8753 0x32e10982190195 0xb621d7c01f1599) (w 0x83c49543b18896 0xf16127893c841f 0xf1e0ca8ba508e5 0x12e4444832705b1))) (q (q (w 0xfcc4b2841a87ab 0x2244a443d78832 0x1a8c2c043ed81aa 0xfce046867287e3) (w 0xf421bac37507a9 0xf1a038c4d700e2 0x1fec55b43c783ca 0x249420a43d182e2)) (q (w 0x136c33043d5930e 0xe645c243fb8cba 0x102e1a48792880b 0x76a202c4050821) (w 0xae41c4441580a2 0x1440ee42b5856a 0x25fc1f58b768713 0x1bc2202c405082f))))) (q (q (q (q (w 0x60008155053a 0x55620883e112bd 0xe0404680950c41 0x5a40068178883b) (w 0x37606e826882f3 0x1d62195c7770655 0x1d62212c79307c2 0x1642213c65b01b2)) (q (w 0x5221f3c3e907ce 0x1407e405f80be 0x119c25d41498006 0x1cec1cc8aaa87d3) (w 0x442c6442b8e72 0x1622218c00d000e 0x10d600680070022 0x10ee3c683e10ead))) (q (q (w 0x1a52221c1b702f1 0xa0441e813b03d6 0x112e14780b88893 0x4e4226c0650441) (w 0x1dc19f44519356 0x11660f482ac88ab 0x4400680070d3d 0x10d63ba843488bf)) (q (w 0x1cea230c1e90a19 0xd04232c62d0742 0x11ae0bc826888cf 0x104222fc75308bd) (w 0x5e4522446788ce 0x11be41e815308db 0x11c632083a10f31 0x124620883e116ed)))) (q (q (q (w 0x124e3c983eb0cb5 0x11c2212c3490849 0x119e248846707c2 0x18da238c2490ff1) (w 0x2a9439c44918736 0x125e395864f0e5a 0x1a743ac814b0eb5 0x1c4c3ae86510ebe)) (q (w 0x1d2c45f852e8297 0xdf404144998e9a 0x112a041c1150236 0x12540d4411582c6) (w 0x45628281150bda 0x20dc13583f914d5 0x55208dc0ed07fe 0x556233875f172a))) (q (q (w 0x1c2a1bec4250821 0x7cc08143ff8166 0xef43d5876e8207 0x7cc21a880f02a6) (w 0x116614784588897 0x7c2233c2490c39 0xa3c50044a394da 0x1296147849d128a)) (q (w 0xfa2253cb9f0df5 0x7040f644ab83d6 0x12c61a48434895f 0x1e3c3c382e1163d) (w 0x12d62478ba68967 0x1e043be84db1635 0x280a25bc77f0f0a 0x161c2c6801507d6)))))))) (q (q (q (q (q (q (q (w 0x10c2262c8010b12 0xd2424944318caa 0x28e40cf80788927 0x132e1cc89c4833f) (w 0x13461ed88e707b9 0x1356186848b04c6 0xb4c18589ed1425 0x138658f876e8617)) (q (w 0x40c11188e101f9 0x9ac0bc82310076 0x20f42c98153148a 0x7ac11942238502) (w 0xabc159828d0463 0x6a2274c1370ae2 0xab429581e9091a 0x27142dd8271105e))) (q (q (w 0x1c2c1f584db137e 0x18a4386864b0e12 0x13ec49084e90166 0xcf420781c70a0e) (w 0x13b628085050bda 0x130c260857b00bd 0x90c13b85ef0ace 0x1ea44e285b9048a)) (q (w 0x107c1f584db137e 0x1c0c32587090e16 0x1a4437f870d0e0a 0x248427480b30c52) (w 0x1414276850709f6 0xcf4207821f0a02 0x90e05987cc80bf 0x90a274c3391209)))) (q (q (q (w 0x123c511405f80be 0x8f400f89c289db 0x141453a82b3040a 0x4e4050813315ae) (w 0xacc065880489df 0x4e428084ef055e 0xcf40e3805f0142 0x13be0788a5c80bf)) (q (w 0x1c2c32584db0139 0x2cc314870d0e12 0x8fc19e81370a23 0x140402f824d0496) (w 0x1466146886a8a2f 0x145c12482470466 0x934280851100be 0x90c02f823f0496))) (q (q (w 0x16dc3d3869e80bf 0x145e05480890b0e 0x146e0b581990395 0x42c40783bd0641) (w 0x1a5c049872c8a43 0xb7439a87390c5a 0x108c1c382b510e2 0x17bc3fe881f0b36)) (q (w 0x220215ac4110b72 0x14c2d145258646 0x19e03389aa8a4f 0x107206fc0a101bd) (w 0x2cc150441d843e 0x14a63b785d28543 0x1292070c21301c1 0x7c544421382c6))))) (q (q (q (q (w 0x2b603580ac894b 0x29a01bc253006d 0x58c05c40a7867a 0x1f603e89aa8173) (w 0x9b208dc2870235 0x1d440a541b5836a 0x24e05980928297 0x192129c13d12f5)) (q (w 0x91c1e1407d80fa 0xdd641a8374850f 0xad2185ca050615 0x22cc40042b5899e) (w 0xf0e2c3858d0b1e 0xfc19d8b0d0569 0x5e434983c3034e 0x9c4153827b106a))) (q (q (w 0x8ec11c826f04d6 0x4dc282825b043e 0x103c28084fb1242 0x49409480890272) (w 0x164c19e80a9015e 0x8b4135423b80be 0x17c092823b054a 0xc3420b423b867a)) (q (w 0x1dba15ac3df07b6 0x130c0e5850f0882 0xcac40783bd02f2 0x7ac0f781f30332) (w 0x164c156826b04da 0x16e42f785c50aee 0x2dda20bc5bd0f46 0x10ac39e44418a62)))) (q (q (q (w 0x10ae2878341117e 0x1c0cb845b170a 0x135441a8057003e 0x240c20b82a704f6) (w 0x14142f6830b0b26 0xad420885bd0f46 0x4dc07b823b026a 0x17c28084fb1242)) (q (w 0xcf409c840f038e 0xad601c8b0c832f 0x130e16988b70971 0x544027896906ce) (w 0x9bc15381fb056a 0x251c0cb893f04da 0x71c28080f7026a 0x17c2c9823b067a))) (q (q (w 0x89400f823c832f 0x9ba112cac500ae 0xf0c0fd823d0a36 0x71c4818225009e) (w 0x10442e285770bda 0x9c409a840f099e 0x10ac24689b8844b 0x16f43d18b850882)) (q (w 0x133c20885bb105e 0x1241e1442b881e 0x9bc0fd842b009e 0x9c41538225127e) (w 0x8ec2828135082e 0x65c26784110b26 0x140427d8921026e 0x4e420781c700be)))))) (q (q (q (q (q (w 0x5ac0e54049867a 0x2b140cc8265047a 0x10442e285770bda 0x1a52112c40f099e) (w 0x221c24382690872 0x8f446f8180882f 0x7ac112841704ca 0x8ec28285ed055a)) (q (w 0x248409b81970b26 0x103c0e3850109f6 0x12407981270272 0x1a112c05f067a) (w 0xf0c11e883502ee 0x984153827b0857 0x248409b822504e2 0x4e4207850109f6))) (q (q (w 0x3bc07985930476 0x89602f833d0092 0x44c19583bd09c1 0x9a40f581ef0d2a) (w 0x10aa21cc593055a 0x10e41388261054e 0x3bc1128103035a 0x16e42f7804901e6)) (q (w 0x164c0cb84cf0822 0x13ec49081370a0a 0x103c0e3805f0a02 0x12611d833d0272) (w 0x17c0cbc22f04d5 0x11aa112c049054a 0x8ee41a822f153e 0x2542130c341092d)))) (q (q (q (w 0x14840b28261140e 0x3dc07984cf0476 0xa9411280d5024e 0x8fc12482470552) (w 0x248409b85050092 0x103c02f850109f6 0x12f2024c33d0272 0x141c0244225864e)) (q (w 0x10c4265869a8093 0x7ac359880f077a 0xacc138827f04f6 0x10c211dc8c9055e) (w 0x53c13342619416 0x20c00e822d0062 0x9fc56b8131025e 0x181c3fa826101ce))) (q (q (w 0x203c1de89210a26 0x91c2e181690d66 0x87c11d823f0492 0x103c19e850109f6) (w 0x141c02f80491192 0x1f4c1cd85168063 0x23da024c0af01be 0x1acc1de8431091e)) (q (w 0x53a06fc113086a 0x24120b4c0af0152 0x5a409a822d809e 0x14142f68b01034e) (w 0x17c018820b0a02 0x15dc0e5423b867a 0x133c0b584110b8a 0x15c0fd8545047a))))) (q (q (q (q (w 0x5a409a823b029e 0x82c5808199034e 0x17c28085ed026e 0x24840188505038e) (w 0xcf427d840f0272 0x14c425a82e082d7 0x1dfa0e5cb9b0a5e 0x7bc1a487910966)) (q (w 0x72c138826b0477 0x16e42dd85ef105e 0x102c20784cf06fa 0x6c401f8b0c84c3) (w 0x984054823904de 0x4e4490850502d6 0x71c207850109f6 0x17c018833d026e))) (q (q (w 0xdbc1698a1c864f 0x544027896906ce 0x251c15a81b104de 0x2c2fd805685a7) (w 0xc9c09a82d3000a 0x140409b816b04c2 0x24840e3805f0062 0x103c19e813909f6)) (q (w 0x8ec134416b8a0a 0x17bc41781cb04e2 0x104420585b90b76 0x4e427d81b11242) (w 0x3dc26780f30a02 0xcf409b805f02d6 0x14140e38031081e 0x53c00b82ac8477)))) (q (q (q (w 0x67c203826304ca 0x5e28285ed0416 0x49407980ef0476 0x17c018850102d6) (w 0x1e1a0b5c1c7067a 0x1aa43a3877f0126 0x1e3c31d871f0477 0x207c3fe85ef0692)) (q (w 0x248420885b90296 0x18ea130c40f099e 0x24841a4878f0476 0x17bc3fe881f081e) (w 0x26bc15c85050b72 0x3dc267837d0296 0x103c490821f01aa 0x140409c8137032e))) (q (q (w 0x93419e805f0062 0x12c20cbc16b054a 0x2a7c290423b9436 0x65c11d80f7099e) (w 0x91c124823f026e 0x14040b5824d0272 0x103c19e805f0062 0x1d1c170896a82d7)) (q (w 0x9820cbc63b0f22 0x8ee018821f0a0a 0xc420587d50395 0xc41be85bb105e) (w 0x3420e5c40f099e 0x8ec05081cb072e 0x24fa068c16b067a 0x4c4155826d036e))))))) (q (q (q (q (q (q (w 0xb4a0e5c0e704fe 0x34407b813114ba 0x17c19e81c70396 0x1e5a068c4fb02d6) (w 0x52c24687a70a62 0x20bc24482710932 0x16ec0d38039115e 0x28449084110a2e)) (q (w 0x4c4097801d0112 0x161a01cc40f099e 0x214c2c787ed108e 0x28607780f301aa) (w 0x71c05080af002d 0x3bc079840f099e 0xc40b580d10072 0x9ba00bc05f067a))) (q (q (w 0x7415a816902a2 0x251c098812f14ba 0x13ec00b403981ee 0x17c0b580391536) (w 0x65a00bc501067a 0xdf42de87a30692 0x2862078921047e 0x2b5c04181bf0561)) (q (w 0x91c12480e704fe 0xc405040838496 0xe400b824b049a 0x140419e805f02d6) (w 0x8b458140178a0e 0x69c0f58239026a 0x7cc0fd844902a6 0x20f4493826b036e)))) (q (q (q (w 0xc619e80170502 0x7040d6844904d1 0x17e14081031696 0x2e6c3aa85570eb1) (w 0x16fc3fe854b079a 0xbdc3e384110b72 0x123411e82650916 0x29c40f68b4b0316)) (q (w 0x17b406a840f1242 0xc8c27584088143 0xc0c0bc84850a72 0x28448481eb092a) (w 0x17c08385050bda 0xc409280f701e6 0xa0441e840f038e 0x81c19e8139026e))) (q (q (w 0x5e2018c4fb002e 0x2a9432d40a18376 0xd243c787590e8e 0x9b40a980d50942) (w 0x24840508269146a 0x924123824d1696 0x103c09b81390062 0x5c140883d067a)) (q (w 0x34634a846c8063 0x17c1248247020e 0x22bc15782b11496 0x71c140883d0062) (w 0x822018c017067a 0xb344b0405f94e2 0x14f429c837b0812 0x28ec5a0410782ce))))) (q (q (q (q (w 0x2cc37c87090df6 0x129a0a5c4110b72 0x52e207814b0166 0x2cc3d185c70e15) (w 0xf7c26c84110b7a 0x26820b5c53d0a72 0x205440181810152 0x71c0598b410d1e)) (q (w 0x59c0b5849f05b2 0x52c1fc89470466 0x17c22c850503d6 0x4e44908137038e) (w 0x5c156840f067a 0x454121416b8062 0x5c0e3816b0303 0x17bc049416b8062))) (q (q (w 0x26fc2dc881f0ffa 0x1c2c31486fb094e 0x1bcc38187090d22 0x248405987050df2) (w 0x141410f8093881e 0x17bc1d4890a832f 0x6fe381841f111a 0x17cc1c2805d098d)) (q (w 0x116c2ed85151032 0x123425d857508ea 0x12e41f382f70696 0x10441ef83db07b2) (w 0x107c0df85b90bfa 0x1c2437f870b0c96 0x1c1437c86f30e06 0xa9c0cb80b30a0a)))) (q (q (q (w 0x4e4490816b0486 0xc419e8137081e 0x71c0c0405d802e 0x2e4119416b802e) (w 0x91c15282430303 0x5c0b5805d0492 0xc4121405d8062 0x255c29a881682d7)) (q (w 0x8f40c78177132e 0x65c15680f1040a 0x4e409b815f03d6 0x45419e805d024a) (w 0x71c018801702d6 0x248409b814a822b 0xc419e840f0272 0x14ec10d81188297))) (q (q (w 0x2d0208cc16707fa 0x1bd44018119102a 0x3c4119828b0166 0xcf402e814b01ea) (w 0x5c0b584590062 0xa940c0405d822a 0x5ac02e8249048e 0x248202ec031002e)) (q (w 0x8ca08ac39713a2 0x52e1248119848e 0x1164159828b0461 0x9241194177855e) (w 0x5ac0a581768303 0x21b400b803100ba 0x5e00b805d02d6 0xc61458a711485)))))) (q (q (q (q (q (w 0x45200bc4fb002d 0xca202ec9210496 0x140400b4115848e 0x123c3b240178a0e) (w 0x1d3c2678a3a8297 0x123c39787650a8a 0x18142a585570686 0x1e7c3b1850f0bfa)) (q (w 0x1da426d8505023a 0x4e4488876b026e 0x5c3b3876d0e7e 0xe0a0b5c501027a) (w 0x2c15a41778be2 0x63e0bb834b12d2 0x133c16283530bb9 0xfc58683370e9e))) (q (q (w 0x8e4350826f0332 0x4a409280af0152 0x14143b1841f0e7e 0x1edc16241978ed2) (w 0xd4c4d8817705ee 0x136c39f874f099e 0x5de3b4841f0eda 0x1a3c2fd804f0d41)) (q (w 0x1cbc16e818e837f 0x5dc07b884d037e 0x1cfc3b2841f032e 0x1d8c3b6876909b6) (w 0x2a6435041778a0a 0x49405780a90472 0x143c21f84c08153 0x16bc3d185f3031f)))) (q (q (q (w 0x65e1a983cb1562 0x17bc3d1818f14b5 0xd4c3078615103e 0x8bc3088152831f) (w 0x63c2c0827104d6 0x133c0cb80d51436 0x1db426d87610e9e 0x20420cbc5050ec6)) (q (w 0xc3402784d5017e 0x5bc2cb41bf865a 0xbdc167832f12c2 0x2a441ec83dd081a) (w 0xf6c3fb8a0c82df 0xd9c1c1836f0b4a 0xb74002816f0696 0x240c0df872f00ae))) (q (q (w 0x65c07b884d0616 0x1d8409b81770152 0x136c39f81391222 0x4743b5876d0ed2) (w 0x15e09e85050ec6 0x15c0b7c0b30df9 0x5ac00b813d038e 0x92410340578a02)) (q (w 0x40c233809682d7 0x1cba0bbc2810172 0x207c3a78a2f1476 0xf720cbc53b07be) (w 0xfe451a83670902 0x8f40fd819701ee 0x12bc0c584d90152 0x1e8c10387ab00be))))) (q (q (q (q (w 0x1f5c2f285e9047e 0xa045a5848d0aae 0x1cfc09c89110ed6 0x1e7c01887630ed2) (w 0x5bc282813d0ece 0x263c083405f827a 0x5dc24a8b4b03e6 0x141402f816f0502)) (q (w 0x5c09e8137038e 0x15e19e850100ae 0x2840dd844902d5 0x2d2c41e892704d6) (w 0xfd41ea405f8502 0x11dc0e484448153 0x13ec02b4107883e 0xe2c58a899e80af))) (q (q (w 0x2234083416b87ea 0x123c2ab85e50b96 0x4bc47a8b8a820f 0x207c39788610112) (w 0x1eac1ad85fd05ba 0x1da439f874f06a6 0x1dac12d803900ba 0x1db426d816f0ece)) (q (w 0x1d8a02ec76b0ed2 0x15c00b805d0a0a 0x4be123814680bb 0x5bc23888c9012e) (w 0x17602b805d002e 0x1d5a0a3c41f0bed 0x41c41786591572 0x136c3d5845d0bfe)))) (q (q (q (w 0xf940c7858082ef 0x136c0bb865b0eb2 0xd0c51d873282ef 0x1d5425b83e50c1e) (w 0x5de0bb86570efe 0x18e4083c45d020d 0x5dc1ce86370c76 0x5dc39289f682ef)) (q (w 0x69c0b4891c82ef 0x5dc1058407017a 0x15e425682710bda 0x5de39189f6817b) (w 0xe42bc8979017a 0x65e39489f6817b 0x9fc0b08579017a 0xe4157872104fa))) (q (q (w 0x15c02e8979038e 0x117c1ce83b6817b 0x9f40858431101e 0x30c0f641bf84e2) (w 0x8fc01c81bf0562 0x2f404182470492 0x65a061c1c700ae 0x1ddc0bb41978ef6)) (q (w 0x20c2bc81970186 0x25e40e38039017a 0x172205ec05700ba 0x30e3a087111536) (w 0x1d0406180830b91 0x1744bc80bd0e22 0x2f60e380570072 0x30e20d859f0775))))))))) (q (q (q (q (q (q (q (q (w 0x141405e41778af2 0x5205ec05d021e 0x1bea00ac585020e 0x2cc30786290122) (w 0x2cc38640918b02 0x1c220dfc091032f 0x41c3a241c18166 0x7263a687430e8e)) (q (w 0x7040e483f7037d 0xffc044841907be 0x2b5c10281a9047a 0x29c40c584ad0526) (w 0xacc3908271037a 0x1740878979055e 0x71c2f680bd00ae 0x2cc14186f68317))) (q (q (w 0x2bc47a841b072e 0x1c1a00ac057002a 0x39400a41bf8166 0x252200ac05715ae) (w 0x6fc0bb8015046a 0x15c02e810f0316 0x2f40cb80bd07fe 0x7260878176802b)) (q (w 0x7b425781b7090d 0xa3411941cb8562 0x540e481cb040b 0x17b405e805700ba) (w 0x62c1238249038e 0x1c0c0838704802b 0x6fc1ff81970166 0x297400e8158820f)))) (q (q (q (w 0xf4c18981311292 0x7b425781b70912 0x65e44a86f882b3 0x22c40dc81c3090d) (w 0x10641fb81590562 0x5408380c3058e 0x71c02b805d021e 0x62c12485ed017a)) (q (w 0x5628280bd0382 0x192a05ec54b0aad 0x10c2083c6fb07ca 0x35407383cb07ca) (w 0x1ff408480891292 0x25ac1a985fd103e 0xef4407845f0d36 0x91c19586b30216))) (q (q (w 0xfb41e54159847e 0x183c40f87fd0212 0x1a6c1f283530b02 0x1acc085880f08be) (w 0x9fc13d84310656 0xe40ac82af04e2 0x56608784711192 0xac412381e90465)) (q (w 0x540ac8471055e 0x8ca0c5c05700ba 0x15c15981bd08e2 0x2bc25287de837f) (w 0x6fc2b88176815f 0x540ac818b021e 0x5da0c5c05d00ae 0x11c412382330a32))))) (q (q (q (q (w 0x17400a8159021e 0x56a0bbc18b00ae 0x30c1b382c7018a 0x6f455082930b3e) (w 0x43c15782b3015e 0xbcc06140c589de 0xac40e1841b097a 0x314123823303d2)) (q (w 0x11c4087815902ee 0xcf402b805d002a 0x9f413d880e802b 0x30e4ad841880bb) (w 0x3160ae811d0351 0x5ba00ac4fb0029 0x299c4f84159802e 0x14d420c41778952))) (q (q (w 0x58420d8177018a 0x316157828f0502 0x314277868f1005 0x1bd438383430dee) (w 0xa040578979038e 0xa040ac80b3055e 0xcf402b8015055e 0x2bc087833c815f)) (q (w 0x54157828102b2 0xa04147823300ae 0x15c00a8115055e 0x2840a98a44815f) (w 0x20f45a58209093a 0x100427884a2818b 0x10640e381ed0426 0xac4062801702de)))) (q (q (q (w 0x15c08a80af0492 0x2bc124825d002a 0x5e02b8015022a 0x11c4436846f0465) (w 0xa0411940af822a 0x5c4368471015e 0x13ec02b8015022a 0x1d141ce8638802b)) (q (w 0x340088226802f 0x140400a4007800e 0x155c3d287aa801b 0x136c24782f10023) (w 0x1b3436886cb0d92 0x57c0f188390d9e 0x15e0948144802b 0x1fb42c783990785))) (q (q (w 0x15c057c09b0d42 0x97c13f823d0116 0x220c3fd81d7035e 0x9c40ae833f02e2) (w 0x342828015055a 0x1eaa02bc249043e 0x136c2478159918a 0x1b2c36986c9114e)) (q (w 0x5de36786cd0da2 0x29640c5c0d91035 0x14c20d4c4db0ebe 0x123c1f280d90fe6) (w 0xfec0d487970eb6 0x11dc247875e8353 0x1e5a0dfc41f14b2 0x223441781bf1636)))))) (q (q (q (q (q (w 0x143c2fe85ff103e 0x1d620d4c45d0352 0x1e4c213865b05a2 0x36416841bf8f1e) (w 0x1e0432b87550383 0x7043ab41c98f0a 0x72e3c4878d0cb2 0x18f432081c10c61)) (q (w 0x72c0d4839d0c3e 0xdda0d4c1bf0392 0x1d143a1848f083e 0x22fc3a687490e8e) (w 0x6a60d48020837f 0x111406b82df0a85 0x20642e78123070e 0x11ec2f085db0ac2))) (q (q (w 0x107c35887270cc2 0x25ba06bc45d111e 0x35c3c284b7091e 0x1e4c20f807e81af) (w 0x160203fc0d70efe 0x1e3422e84db148e 0x1fe03f877d0f0e 0x190420f88ed12a9)) (q (w 0xe7400b863b0c6e 0x255203fc1bf00fe 0x1e3c3c4848f12de 0x1fc01040d78f2e) (w 0xf741ef82f701ae 0x1640df81a9125a 0xf7c1ec831e80b3 0x11dc446860f12aa)))) (q (q (q (w 0x1e2c3c1848f083e 0x1643ca87990f22 0x22404580b700da 0x66412f8263047a) (w 0xa4c0bb817103ae 0x15c0208141027a 0x141400a82ad04e2 0x5740af800d043e)) (q (w 0x261200ac249030e 0xe1c1a186c105b6 0x1eac2fe881f0212 0x1b24333839d011e) (w 0x50c282813d0c4a 0xcfc36886bf09b6 0x78c41c86cf0d9a 0x10600a815f001a))) (q (q (w 0xa4437d83e10121 0x1be43f287090dfa 0x15141ff82710166 0x129409f813700aa) (w 0x75c3fd81a30526 0x57c19f817103b6 0x17b412482ad02ba 0x191c0e086c080af)) (q (w 0x215202cc6cf0da6 0x151449d407f82e2 0x1b4435f866700b2 0x4f4149807f0d9a) (w 0x342f680570282 0x9c400a815d02be 0x14141248041055a 0x8f41328830802b))))) (q (q (q (q (w 0x25c40e681a102d2 0x15e11b82668083 0x5ec5458a6101e6 0x14c02081dd0622) (w 0x12438b4041865a 0x4d2024c12504e6 0x73c024823d04ca 0x15a024c1cd0342)) (q (w 0x7740bd8a61024a 0x11c02681fc80af 0x104024831100ae 0x24c37e40418552) (w 0x87c05980410093 0x4dc2678139026e 0xb240fd81508083 0x49c026804304ce))) (q (q (w 0x10e0cd81c5008e 0x15e11f8521012d 0x15c02180b30091 0x87c0208a43055a) (w 0x133c006833f002a 0x63a020c139026e 0xcac22f80df0732 0x77c294869b077a)) (q (w 0x8f404d86ae8093 0x7cc024876080af 0x15a024c1df02a6 0x12413481cd0342) (w 0x1be409587088093 0x12437e864b0df6 0x133c3df80b30042 0x48a024c2a9028a)))) (q (q (q (w 0x8f4044826b01aa 0x112c1348021039a 0x17142de85610f46 0x1dba02bc9210822) (w 0x1dec3bb877501d6 0x2460f78153071e 0x1a405b802509d1 0x7340e7823d04d6)) (q (w 0x15c21d809104d2 0x123c26d801080af 0x1da43b387650ec6 0x248402b80938eda) (w 0x1efc49080930486 0x77c1548049027e 0x1ea41a482e08093 0x107c4284057884a))) (q (q (w 0x1d8c3a784db06a6 0x1cfc3b487670eca 0x108a02bc0570eda 0x1d741a9808f07c2) (w 0x1d2c3cc86850c7e 0x248402b87950ed6 0x124156823f0496 0x3419f80150082)) (q (w 0x73c0b4884c8083 0x3dc51a89470342 0x24c0a280b30f9a 0x54c04887708093) (w 0x1f34076826b00af 0x248404980490166 0x294262404983be 0x9ac11e81a101f2))))))) (q (q (q (q (q (q (w 0x37c2258287110e 0x16ec2de882f0f46 0x2464ce82ad03be 0x1f3404884930821) (w 0xe6445a4091933a 0x29411e40918122 0x9a414380f9109e 0x25c37e815304d6)) (q (w 0xab40ef80910ec2 0x5402480b3067e 0x3419f82ad0082 0x10c25840498f7e) (w 0x10e11f81450a22 0x3b4136819b0961 0x10e02180b30f9a 0x1acc085809d0861))) (q (q (w 0x91c0214091877a 0x9a2021c24b0552 0x229437e81ef0336 0x136c3cf841f0166) (w 0x1da43b387650ec6 0x8fc02180970eda 0x10402487bf048e 0x1414006833f002a)) (q (w 0x10e0d184168083 0x10c024c0b30f9d 0x24e2f682ad03be 0x35e0d1820b05c5) (w 0x1bf2075c0b30f9a 0x2cc0758097153e 0x5404982a9048e 0x1414006833f0082)))) (q (q (q (w 0x123c1ce80108083 0x1b24312809389b6 0x1b4436586d30d7e 0x8f2075c6cf0d9a) (w 0x7340d080fd00d2 0x155a076c26904d6 0x207439e40fd820a 0xbbc59080fd091e)) (q (w 0x107c1b540fd8112 0x1d243a187ab091e 0x3f607e88bf0e9a 0xcec17b89f908f5) (w 0x1d1c20f881d0e6e 0x22407e877f0f1e 0xbbc39a40fd804a 0x3f43a2877d103a))) (q (q (w 0x123c06040fd8112 0x18f432080c1883e 0x3043a141058c6e 0x4141ce874d0e92) (w 0x1d1c1ce863a8183 0x2dc07e80170182 0x73c06a80f9047a 0x9a41358199039a)) (q (w 0xab4151805701da 0x3407580a70042 0x50c09e8141002a 0x27e423b40178082) (w 0x9a4135819901aa 0x123c3bc82a302a6 0x1d2c342863f011e 0x1e2c3c1841f014e))))) (q (q (q (q (w 0x5c3ca87990f22 0x50c00a800d01d6 0x1c0a00bc041027a 0x1c3438487070126) (w 0x2cc38286290df2 0x50c00b83ff00af 0x67c0f640178082 0x24c15180428127)) (q (w 0x35a049c0a7055a 0x1bda060c04303be 0xe1c37d82dd0a8a 0x1eac2fe881f14b2) (w 0x1c0c148839d09b6 0x1be438687090e0e 0x2cc2f6870b0c52 0x17b400b809301af))) (q (q (w 0x10409e8143002a 0x132c35940178a0a 0x25c218869b077a 0x9c413f827b04fa) (w 0x192c1cc84ec8083 0x1be438687070dfa 0x812049c0b30e0a 0x9c402080930512)) (q (w 0xe6445940938f7e 0x1c3438486fd0c96 0x9c405980410df2 0x9f40d184068083) (w 0x4fc09b80d681d7 0x24c07583ff0082 0x3419f85050bda 0xb92020c017002a)))) (q (q (q (w 0x14b430a87a30f56 0x10d4085848f073a 0x44c34d83bd0d66 0x24e138827b04fa) (w 0x123c44a84db02b1 0x1c3438487070e06 0x15a07ec7050df2 0x1741ff40578126)) (q (w 0x3ac29b405780ae 0x15c06b827b04fa 0x9f429b40578bda 0x15a06bc21d04f6) (w 0x1040a1813d0a0a 0x560068015002e 0x136c2a082450139 0x1b3c36286890d86))) (q (q (w 0x99a00bc27504ee 0x75c0ec822b024e 0x12e441a84210376 0xc3c42f81e7048e) (w 0x271415080168083 0x1b0c312864709b6 0x47c02086cf0da6 0x217c22a4017843e)) (q (w 0x1b4202bc24b0272 0x15c09b8041002e 0x5402b892100ee 0x144437e4017801a) (w 0x8fc03b81370166 0x15c00b821d10be 0x191a00bc00d002a 0x1b3c36986c31166)))))) (q (q (q (q (q (w 0x75c09480d28083 0x20d405a81711106 0x1b4202bc2a7054a 0x15c0a240418082) (w 0x5400689210082 0x10600b827f04e2 0x97c11e808b015d 0x2d40b881d70ff6)) (q (w 0x9c409c8455106a 0x10413f82a7054a 0x10600b8015001a 0x1c3437e8a230c95) (w 0x9c425c848d0166 0x5c0208921054e 0x33c0d74057802a 0x75c3fd84a500aa))) (q (q (w 0xa3421081711106 0x20d402b81370512 0x10410e8505054e 0x5400b82a5001a) (w 0x5c09c8076802f 0x4f403b4017802a 0x25a00ac015002e 0x8fc12388130122)) (q (w 0x5e0ef81e3055e 0x106075809300b9 0x5e2f681e3002e 0x92404b8091101d) (w 0xac4159827d047e 0x2b3a00bc01712e6 0xef429486150732 0x10d404b80df101e)))) (q (q (q (w 0x78c13d80eb1066 0x92c15982af0546 0x96c19f85ed002e 0x10d43ec8112802f) (w 0x1ec449088390182 0x91c0c8881303be 0xabc15889e5047e 0x14142f6801704fe)) (q (w 0x5e006833f002a 0x15e0ef81e30231 0x122048c2890465 0x9c42c04017802e) (w 0x17fc053882f055e 0x10643d5803907be 0xe8c26d839d0af2 0x1b4c35f86c90c4a))) (q (q (w 0x3436786cd0da2 0xe600a801712f2 0x10d434d839d0fb1 0x1ec408988390216) (w 0x30411f82471026 0x2be0ef81e3055e 0x17b401c81e30082 0xe62828015001a)) (q (w 0xecc33380c300b1 0x1b4406b8037021e 0x5c00686bb0d8e 0x5412582af04e2) (w 0x123c2eb8556806f 0x17b429480eb0226 0x9ec0f1843504e2 0x1741de8505037a))))) (q (q (q (q (w 0x20cc41c803703c6 0x92c15781bd04f6 0x96c00a800d0072 0xe604180a6806f) (w 0xe428285ed015d 0xdc13f82af13ca 0xde00b8015001a 0x203c28280eb0125)) (q (w 0x92c124866506ba 0x25cc15882b304fa 0xde00a800d006e 0x1eac2ff882f07e1) (w 0x1c1c381889509b6 0x2cc37c870d0e12 0x15c1578271002e 0x3401b821d0a0a))) (q (q (w 0xe601b83ff002a 0xd5c16f83ef0a7d 0xe141c38581069e 0x17f42ff881f105e) (w 0x200c26d802d0f56 0x1bfc37986910c96 0x1be438687090e0e 0x2cc381402d8166)) (q (w 0x29420d8397005a 0xa4c06580890136 0x92c157827103be 0x77c0f180170122) (w 0x3401b821d0a0a 0x5401c824b055e 0x5c0598b2c802f 0x3f200bc037043e)))) (q (q (q (w 0x6e42f680b3090e 0xffc14982710386 0x25cc01b8181051a 0x5c159824b0562) (w 0xa5200bc505002a 0x25cc0fa402d81ae 0xb6238802d03ce 0xb40f488cb0561)) (q (w 0x14040068015002e 0x5e1468826802b 0x1a62016c1410f5d 0x141c00a4037971e) (w 0xd4c06c89c6802b 0x2a429d86c107be 0x189401884f1011e 0x50c51586470042))) (q (q (w 0xbc419f8141027a 0x87c00686bf0d9e 0xc628380150502 0x4bc15782490189) (w 0x5414080310562 0x4f420440318a02 0x88c27583d30646 0x12540868539090a)) (q (w 0x16c08182470606 0x2e42378153022a 0xa04187883d0bda 0xc600a80310a02) (w 0x17c05081270389 0x81c52182491696 0x8f201cc281107a 0x54c02d8287024a)))))))) (q (q (q (q (q (w 0xaa40ef81e30412 0xe6140883d0072 0x1e1c39b89ff0eb1 0x4459b40418e8e) (w 0x15c020878e80af 0x14f424682ef005a 0x24840a2811b021a 0xa0425184d9016e)) (q (w 0x2c0c427402d80d2 0xe40e3802d014a 0x8f403488870342 0x82402d82a9050e) (w 0xc40f181df02a6 0xb600a8281107a 0xfd426f8a330a79 0xb40a080ed02d6))) (q (q (w 0x13ac11e806911e6 0x128c0a9805b050e 0xaa40ef81e30412 0xc401c8281107a) (w 0x2845a4402d802a 0x81c52182491696 0x54140883d005a 0x10c0f1807e805b)) (q (w 0x82201cc2810426 0x141c01682b1025e 0xc42f680390502 0x2df453e402d802a) (w 0xb201cc30f03ce 0x20f401880390a02 0x32016c0150502 0x36016821d0a0e)))) (q (q (q (w 0xb4018c13d0091 0xacc0f182328073 0x26240168039022a 0x8ca020c00d002a) (w 0x91c12480391052 0x3401680150082 0x1060f183d08073 0x14f408483f50df5)) (q (w 0x442fe848d103e 0xa2c0f884d90a1e 0x1c244c48041131a 0x6a021c70708ba) (w 0x31c1c3844500f6 0x154c40f85cb0056 0x1c30485fd0366 0x8fc12382490a2a))) (q (q (w 0x18a414881970086 0x1240a081430c96 0x1c0c382841f08ba 0x1c2438386ff0d22) (w 0x2cc38587010df2 0x71c0168015043e 0x122003c039001a 0x2c4c29d401b805a)) (q (w 0x272440f83df0bfa 0x42015c10901b2 0xfd426c853d091a 0xa9c01586fb130e) (w 0x50432581430c52 0x10e0c581088057 0x10c37d83f506e5 0x1fec252805502ae))))) (q (w 0xa2c21081711106 0x194c37a8701055a 0x18a4148864b0056 0x1be438487070e06) (w 0x2cc010870b0e02 0xb40a181410426 0x540038039001a 0x78036)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16912924830),(3,614091408353108402369941741656),(6,136354878382254),(8,4464634545524142039128),(10,16913465527),(11,96218878574749),(12,19109721485375914416294164928947306530),(13,1117024664420090039),(16,1294366),(20,37783396492990289057349692),(22,136354878415031),(23,75264635254997322713866382),(24,131953878900895),(25,544755279439176704206725972125),(27,1080977170065604742),(32,8633913996643820470441),(36,16107962554),(45,1139513522210095258),(49,284758551638698843234070356047),(50,12550848672),(51,16174727326),(56,9003105606939358675099),(59,1974430),(60,9298240006267967250602),(62,6936818046562150498458),(64,9150548930945954291766),(66,1515673),(69,96768768532615),(70,963870386016215063),(75,1008905284121591904),(76,716156463526002742),(78,37783396497493886268317721),(79,2040035),(81,118208171548814),(86,103366643605651),(89,59),(90,8412566580757278351528),(94,1914096369670127719),(95,986399381686542483),(100,846779545692659851),(102,71333560152741101678542877),(104,9335079424828491792552),(107,103915527143470),(110,8633923006042299809964),(112,1139542662825058485),(116,3579078226249221644314),(128,8670843516337842946223),(131,8043618171438351753274),(132,103367622207080622914215958),(138,139100503318688),(142,1859767),(144,42041865998561619709307541753622257816),(150,6899802946929194852494),(157,626472622208523650349258932396),(163,284758551601751309691830812694),(164,981871590655615111),(165,8634085101539662078048),(166,16980582641),(167,873792345753075846),(168,873796743799586950),(170,106394770402113085169139809),(173,873797843311214726),(182,846779546028318867),(183,15033909344),(188,1026919682631098536),(190,927840490828922958),(193,1035927981128999046),(194,1035927981531652230),(196,7158183480144327598234),(201,128104850071694),(203,9150548933144977547322),(213,1053944579064430763),(214,1053937981860438154),(215,1053944578930204810),(216,1053943479552794762),(218,66800641758581733673123996),(248,9335151511563211866284),(255,9003105586046356021395),(256,132503701938336),(257,1089971177462849682),(259,139100771778736),(260,626472622208523650349258932401),(262,132503299317935),(263,139102986346675),(266,14362820694),(272,12483739822),(274,1085495068377850032),(276,133602340700206),(281,102266662387880),(297,123705729638542),(299,12483739806),(316,12215107663),(331,1974501),(332,1139540463198101691),(347,123157517549681),(349,125903880405126),(352,116009685147786),(360,309521584070549423609386082330),(362,136901815558313),(369,7158183480145401471146),(371,968387731553378443),(374,120408201453623),(375,113811198763143),(380,626471413208682846405227020459),(381,139104396075184),(384,9335133468024087371936),(385,1139543212648267963),(394,981897982156300426),(395,1053955576194228362),(396,1053962173263995018),(397,1053962173398212746),(400,4464634536726974890009),(410,8523418192982236782734),(415,131956429144110),(418,37783396461465089517789209),(419,113261912784974),(422,123705729695886),(424,123159664533590),(426,995413179554291858),(428,136904298406036),(431,13825917086),(432,8080642281020750913695),(434,981902380739747986),(436,133055739748507),(438,131953610440816),(440,9150675031733708955702),(442,1085489020795371696),(444,132503769047200),(452,932341341542989959),(454,8265105211560075321430),(456,132506654941360),(457,896316391606640786),(463,8929070908473007734942),(466,14429921439),(469,8892366571509669748870),(470,74962292980016535538368664),(471,1049465169229701263),(472,72846193301954303540723881),(474,842274846687830140),(476,1117015867454570648),(478,76171477310752275358351477),(482,123707676074137),(483,9335137971074227364009),(487,299615645461891783585207615510),(491,9187505493132153733280),(500,132506654736553),(505,7896026205551489368087),(514,106394770402106484743479383),(522,932341891634348167),(526,711652309847171095),(528,8412526042313250930856),(532,1859799),(534,15705358563),(535,68915671597550781978534031),(536,810742502202245148),(537,932356185419800747),(545,1026919682966642856),(547,1026919682966675598),(550,12215238816),(551,128106460790951),(552,12215238809),(553,15235178663),(555,1040440927142142094),(560,16980517037),(562,9150512885652569923662),(569,1053944579802652841),(584,8486186877131357364311),(589,139100503318704),(593,9335151511563211866289),(596,1080994218401956012),(597,16175128745),(609,9298244509316966383788),(615,1135030266030686301),(616,76170591763467142023053466),(622,71032730812578761746538634),(625,8486322025257252348046),(632,1117027414004367540),(633,1135043461982617780),(646,139104395591853),(654,136901010202784),(658,128657693171867),(659,932341339932188702),(667,810743601982406702),(678,15034073201),(692,1058470170803527855),(693,5030641769895663112414069523923122),(696,101167217762461),(704,14020088512500852293692),(716,129207985979598),(723,3579082731499056414794),(725,788217906391621767),(736,8486466158039662133442),(744,9297942706013082640430),(758,16242229475),(759,3383667),(764,136905372336297),(774,132506721837225),(777,5111746643766496111466022850674758),(789,1139544862318485692),(802,623996742093032377857938645192),(841,569517102945257209550647640198),(842,1026919683100868776),(844,927821796849270862),(845,963869287847886934),(848,1008886590141939808),(854,539798683541831705747122258066),(857,1135006073687965820),(906,3121499),(908,1053958323832209555),(973,3088671),(974,113813010866315),(976,103366643826715),(977,3449209),(979,34760196396652087829258262),(987,13893189703),(988,819735405792378934),(990,1058448728514674830),(991,136355549806712),(996,113808983547975),(997,1080994218401956011),(1000,8965991420966902775942),(1006,139104596893867),(1007,123705729663118),(1008,76473450479740094625972418),(1013,932341340871843994),(1016,37783396492986990186651673),(1018,3514721),(1021,96768768655499),(1022,3383643),(1024,1134987379708313724),(1025,837749804301860922),(1028,9335079445721964413122),(1030,73146948904731627220058258),(1036,3449175),(1039,3383639),(1040,3088727),(1041,12765628834750780792858),(1044,139099966382240),(1045,9150593984536427307062),(1046,2892119),(1047,3416445),(1048,932341340804694166),(1050,16175112368),(1054,16980418748),(1055,846818694760842776950768074774),(1057,788217906391629963),(1058,986376289995923603),(1061,139100771729562),(1065,842260551895662682),(1067,788217356300238987),(1068,842269348257251467),(1071,132503769120943),(1074,34760011924705551143452694),(1076,932332543839166510),(1079,1035945575462789254),(1085,842269899086880907),(1094,3383659),(1098,9150422813659485626426),(1100,1116994424628682904),(1101,74961665682618988334882871),(1104,132503567728809),(1105,968387731083485319),(1108,118761685803158),(1112,9298010295746184970396),(1113,37783396492990288788684829),(1117,623996742093032377854448730280),(1118,623996742093032377855052742828),(1121,102816753819802),(1123,8633918497494601515146),(1127,940948077775826444075420844120),(1129,119859251167322),(1130,7651115062),(1131,1135039612953886923),(1132,102816686645419),(1133,8633913992245169733770),(1134,16175136943),(1137,1053944579265749130),(1140,13892698187),(1141,990912328639144095),(1144,113813010899103),(1148,129207784136843),(1149,1058466322848465038),(1150,129207314800782),(1151,1008924522420543584),(1152,16107962574),(1154,16107815009),(1155,1589837195895308344),(1159,1058448728581857422),(1161,131951596675096),(1163,16710811702),(1165,5030641767175432444328564204421298),(1167,131956429406286),(1168,1117015867252736089),(1169,589385676642052962123636704885187606134794),(1171,139100771664026),(1174,990912328639144083),(1175,3481963),(1183,1053937981860438159),(1185,139104597409979),(1188,123705729695894),(1189,100617059377312),(1191,139104597278907),(1194,14020088508102268911676),(1200,9150670557827942875336),(1202,9187505493132019597506),(1203,8412710712440109154446),(1204,8634062630277010899082),(1205,13872496542762007986201),(1206,1058442130840731787),(1208,113812541137055),(1209,12148146336),(1212,9150598488137598763160),(1219,1139544861244612796),(1220,139100570378413),(1221,7158183480145401471149),(1223,986391685037965471),(1224,981886983818403975),(1229,136905372786864),(1231,139104060407995),(1236,134702725243050),(1237,12215238814),(1243,123156979900462),(1246,130307229155533),(1247,1585333595798208537),(1250,4612208489316382900253),(1255,131953610571888),(1259,932332544376094859),(1260,579425459663930110101102878920),(1261,131953073070126),(1262,3514711),(1264,968376734960574611),(1269,968370137823658119),(1271,16174776489),(1273,532372856252041408883350126726),(1274,7158129430352400441490),(1283,8634058125027780444298),(1285,1585335794821431325),(1287,1089975025887764626),(1288,8929066404872709161106),(1290,12618036865563303231567),(1298,1085496717980852429),(1300,8929070911221921120426),(1304,837769598330044584),(1306,986391685037899935),(1309,124829228345221518832894039),(1314,139100771729578),(1320,1094477525197996179),(1327,117659421818935),(1328,56523739179598271273353350),(1329,118209177911342),(1336,131953543487662),(1339,837769597994287247),(1340,113261912268854),(1343,131953609941046),(1344,119858982666330),(1349,52896666536813259746492494),(1350,58639839069350577686372486),(1351,1058448728716075162),(1352,9298167934925336166493),(1353,891812791307583542),(1355,7453376418569966592054),(1360,123709756276893),(1364,1058449279075868826),(1367,8486322025257252274310),(1373,113812742463647),(1375,1094478076094881962),(1376,932341341341606023),(1377,6899902026121131114550),(1379,1094478076094660755),(1380,101167217770653),(1381,819708464468508697),(1382,1049465169229701254),(1384,1040428282691272873),(1385,851283146125410358),(1386,103366643761299),(1391,127007485845639),(1392,117659959410774),(1393,1103514961828012178),(1397,873796744135131270),(1399,819743653538422838),(1403,7158124910807975280774),(1404,38884584370724171464149310769110007942),(1405,76473561110659443088392348),(1407,1715937986267119672),(1410,113810930253963),(1411,123157785485370),(1414,599229175598864247485581377675),(1415,963870386017198219),(1419,7158129430351393734795),(1423,13651113095330943262770),(1426,113262785208479),(1432,1026919682966675591),(1433,68915929865480813361356946),(1438,131953878229050),(1453,842260551761551502),(1456,102816753819818),(1458,101716571013289),(1462,76473487157030168680571050),(1465,76473708765660331235451051),(1466,16108003425),(1470,139104395583661),(1471,123157785206842),(1472,123157517549664),(1483,837758052047904826),(1489,480495319227352653815356830507021778468874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1865073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x50c00380b3032d 0x1e280802d0036 0x20a408a894b0465 0x340168015000e) (w 0xbec02040078a0e 0x2df441a849b0842 0xb4003800d03ce 0x1e9a003c505002a)) (q (w 0x25c457b400d87c6 0x6e0738188802b 0xc5a015c03f0f39 0x52016c8571062) (w 0x3ec586401580a6 0x10dc46b40398016 0x223423a40418c8a 0x15e20e83f28087))) (q (q (w 0x14aa02cc1e902f1 0x4d202ec6f106e2 0x1744367405f961e 0x1fe0d08aae80f7) (w 0x20e12980bb0fbd 0xacc15888991161 0x68c03c890e811f 0x24e12885708123)) (q (w 0x208a04dc0b115d5 0x1d9a050c9550e2a 0x66c34a40a58296 0x29e136826b03f2) (w 0x6a054c7d1118d 0x16c200dc27f026e 0x7e43d040af817a 0xa043568a44816f)))) (q (q (q (w 0x1660f580588173 0x15e04680570cd1 0x236310829d0c4d 0x108205ec01f0305) (w 0xeaa060c25504a2 0x30e0eb81d9003e 0x3160eb83af03b1 0x75c00f84f70305)) (q (w 0x944514401f83b2 0x302063c2070502 0x66c1038281107a 0x2c58b40c7818e) (w 0x33e07b83da8197 0x34e1c4804b02a1 0x36603582ef02a1 0x37e07c806d12d1))) (q (q (w 0x42426d882112d5 0x3b61dd89bc81d7 0xe6c505882d070d 0x3ee0bf8a6081f3) (w 0x6b207ec3230629 0x6dc01583190866 0x6b449f8b048057 0x4165b08a288207)) (q (w 0xe2084c06b141d 0x15aa01cc1ad007e 0x6aa085c4d7023a 0x7844c540398072) (w 0x6b449f805e821f 0x9f40ef82e280bf 0x9f434d41138336 0x4f41a8411584f6))))) (q (q (q (q (w 0x76405e81d68233 0x46e5b98104817b 0x19414e81190ce5 0x142208cc2150dba) (w 0xe44404411d8a16 0x4640f387468257 0xb8c5688114825f 0x4fe10a8711025e)) (q (w 0x49c09280fb03b5 0x454106826b00ee 0x4bc1f4869b12e6 0x1d1c10a813f0336) (w 0x79c061413f8232 0x47609f811c8187 0x17e406081150559 0x30c0f387410336))) (q (q (w 0x1d1c10a811d0e96 0x30e570813f0232 0x85434d828113dd 0x1d1a08ec1190e8e) (w 0xd5209fc11908c2 0x12540d6810b03fe 0x16c4a1894f0076 0x4740fc84e7148a)) (q (w 0x1c440a68281027e 0x85406181190e8e 0x4f41c681928077 0x1940338ae1022a) (w 0x16e08c8747042a 0x3040d184fd1175 0x217c08782e3032a 0x1d043888ae103ce)))) (q (q (q (w 0x85406181190e8e 0x282a01dc05b0076 0x4bc52f405b920e 0x12ec3a340678dba) (w 0xee033803b0232 0x32c4fa80ef00a9 0x93c42f405583b2 0x1b8441588b280cf)) (q (w 0x192437686f10dde 0x2cc03286d48187 0x170419189d8821f 0x2b4c01780c2822b) (w 0x9c40888281054a 0xf4c26c826b06c2 0x1bc427b8370805f 0x22c0ae87dd0306))) (q (q (w 0x136447181af11b6 0x44406c802e8223 0x1b94016805312ce 0xfc18b83d30db2) (w 0x12e453f402d8646 0xb40d681bb036e 0x30a016c03f0dc2 0x2baa017c2710502)) (q (w 0x30e3de8a8f0046 0xac415781910885 0xe1c16e8a9281b3 0xf7c20885b9103e) (w 0x13f426686e7129e 0x1b841cd80250112 0xec575801d069a 0x1b64140826b0136)))))) (q (q (q (q (q (w 0x128a00ec0990c4e 0x2660b1805f041a 0x264061849514e1 0x80c57182070a72) (w 0x1b6400e809b101a 0xa04135806b124e 0x7401f8a96803b 0x249c135806b0726)) (q (w 0x4f437081290502 0x2c7c374401d8272 0x9b413581a703de 0x1bbc1b8858104e2) (w 0x13fc27c88d50dce 0x26658783810a06 0x58c02f8abb12d1 0x17c1868a7880bf))) (q (q (w 0xe1436f834b07ba 0x26c1c9803b0f4e 0x22436c806b0406 0x16ec4178099103e) (w 0x2b2c50585b90bde 0x4f437083eb0c4e 0x7437881370c92 0xb202fc6ed0272)) (q (w 0xf7447586db11f6 0x1b7c1a582db05ba 0x1e9c1c283870dce 0x14bc377891709ee) (w 0x17c13582710052 0x207c1f581290112 0x282c2dd882f0b72 0x1b8409c86271596)))) (q (q (q (w 0x1bb409b8649027a 0x9b2016c01d0de2 0xb6016826f0212 0xe1c16e82db1525) (w 0x12fc27e88d50dce 0x282c2dc881f005a 0x4a4044801d0de2 0x1b8456581370c92)) (q (w 0x7609c8627027a 0x4c2016cacb0821 0x14c5618831003a 0x1ae177883080bf) (w 0x14001813701fd 0xbbc099806b0133 0x14c47e80530f7a 0x2b0446d409b9582))) (q (q (w 0x42604d80530006 0x1bb437584f50081 0x11ec23c841f091e 0xf3437885b1125e) (w 0xc9417b853d019a 0x98c0158337022a 0x1b9c1c481db0332 0x192417482eb004e)) (q (w 0x39c36f8abb140e 0x26c374810901ee 0x1b64001806b01aa 0x2cc36a402b80a6) (w 0xbd2015c02b00be 0x43a020c8090826 0xac53c405f827a 0x16e2015c05f0dc2))))) (q (q (q (q (w 0x1a02fc4111476 0x38409d400789f6 0x1c5c00d800080d7 0xf3200dc5230a02) (w 0x29400d84cf015e 0x267c4b0876d0ece 0x149418c82cd064a 0xbdc3b080d5007a)) (q (w 0x13f43b184f50ed6 0x9457c401b8e9e 0x2e040298abb026a 0x13fc28084fd0002) (w 0xc6c1918325133e 0x21ea04dc01b0632 0x1940008b81054e 0x26c01f826d124e))) (q (q (w 0x291200dc5010036 0x134c216894308fe 0x8204dc4fd0992 0x2b442f640a5853a) (w 0x3260d380c8815f 0x1b2c36481470d81 0xaca066c6cf0d7e 0x230c0bc41098272)) (q (w 0x25407c4111831a 0xe6c04a838681f3 0x2a341538456822b 0x3041564025804a) (w 0x4660ec80b50336 0x2ea08ec8f10041 0x14c4b88af705ce 0x1d7a094c13905de)))) (q (q (q (w 0x4be328863101f2 0x30c55d802515f1 0x964b88053024a 0x2d455d817510dd) (w 0x24b420682cf05ae 0xa040ed8025060e 0x2ac03680ad054e 0x14c09480050016)) (q (w 0x87c032813d026e 0x206408a8912804b 0x1b609783cd0b5e 0x6c04a88650ed1) (w 0x133c03686330e9e 0x149418c8325133e 0xec0ed87bd03ce 0xbdc16d82e9004e))) (q (q (w 0x2bdc55d80d5043e 0x4d442c80f701de 0x4dc09e8139004a 0x14c4b8821f00ca) (w 0x9609e8b068037 0x1b605981e70e0e 0x4cc01e80231005 0x14c059806d0fd6)) (q (w 0x15c414480328047 0xc2401287eb01fe 0x77401f88e3061a 0x1c0422381df0046) (w 0x2cc0f3870700a6 0x1fac03481328047 0x94c583402580a6 0x1c1c02980230067))))))) (q (q (q (q (q (q (w 0xca011c0b303ce 0x2cc0f3870700a6 0x14c1a680488067 0xbbc099404983ce) (w 0xf407f8803026e 0x8c019804907a6 0x200a011c0b300a6 0xfc0ed80b31582)) (q (w 0xce029802303b2 0xce4383844f0975 0xcc12986fd0692 0x47400d802303b6) (w 0x87c01080b300a6 0xd1c09e891e8037 0x116c02d4023843e 0xa04019c73d0976))) (q (q (w 0x26fa01ec0b30dee 0x85c3fa853b07be 0x65428a817d0c0e 0x226401984bb08b6) (w 0x1194120803d10be 0x1cbc09b864f0e76 0xd1c09c862d027a 0xce01181e7043e)) (q (w 0x217c34c816d0181 0x17e408c80b5009a 0x79c43d87310066 0x6c01180b30dee) (w 0xd14368401b8042 0x12ec25c8469091a 0x114431280d704e2 0x3a2011c21f0536)))) (q (q (q (w 0x1b041cd80f90f92 0x35409380f70076 0x8c156807d074a 0x4dc32384510c4a) (w 0x1adc032813d0d86 0x8e14d821f0166 0x114431287b701f1 0x4f436181370c8e)) (q (w 0x2cc14d86b700ca 0x1ec04e4033843e 0x13fc27c86d10482 0x1b4c10f84510c4a) (w 0x2dc367403d8536 0xc3436087a701d2 0xa9c1f5803305ee 0x8c0f481eb0a6e))) (q (q (w 0xf401d80950da6 0x4dc323813d0d86 0x189405986b700ca 0xe6c14d821f08a2) (w 0x1144312803d0076 0x4f436181370c8e 0x87c05986b700ca 0x90419040338536)) (q (w 0x18ac1ef86d109b2 0xcc1818281029a 0x4f436184510c4a 0xa6c35b821f00ca) (w 0x4f436189db0166 0x87c05986b700ca 0xc3406740338536 0xf61ef83e31502))))) (q (q (q (q (w 0x7ac06e81f90a6d 0x8c01fc1e9054e 0x27403d8349139e 0x191c22886250482) (w 0x19409e86c3026e 0xcc10f80b30d6e 0x332024c29b0da6 0x7bc04a839b146a)) (q (w 0x13e406e803b0206 0x7a436184510c4a 0xcc01f84f7054e 0x1b4419f86d30046) (w 0x1adc032813d0092 0x1af410f80b30536 0x298c57040238536 0x1144312839b0742))) (q (q (w 0x1adc032813d0d86 0x5344ed40498166 0x28a402c820880b7 0xbdc02140598502) (w 0x104420f83370b72 0x14e41ef86c9091a 0x844107850310d2 0x1640b180dd03ee)) (q (w 0x1b0c36386cf00b6 0x1243658065027a 0x1adc14083a5055a 0xfc4ed40438166) (w 0xe941568043007f 0xa04032813d0d86 0x1ada021c0b30d6e 0x2e8a01fc0b3007e)))) (q (q (q (w 0x3a420882fd060a 0x35407b86c107c6 0x90401f820700fa 0x189436286b90d12) (w 0x1b0c09b864708a2 0xa043658065027a 0xa6c02480b30d6e 0xec04a8229043e)) (q (w 0x114431280330086 0x236201fc29b043e 0xbb451a803900fa 0xfc367800d1502) (w 0x124021803b012a 0x1b0c01980230502 0x189409b813d0c8e 0x1adc35e845100ca))) (q (q (w 0x2cc10f829b0036 0x1c35a400d8042 0x1c228401b801a 0xce152807c8047) (w 0xa9c1a485f9139d 0x1b840d8826d15a6 0x2cc36a810f0066 0x17c36f40398016)) (q (w 0xfa021c30d007f 0x273c0a68a2509a2 0x27c3708acb0692 0x10c27a86ed122e) (w 0x245c3768039007a 0x2cc36a8acb09ea 0x4f437080230c4e 0xe608781370c92)))))) (q (q (q (q (q (w 0x9ec043837f09ad 0x294456380750906 0x233a01fc00b0fa2 0x273c3f086f106e2) (w 0x10c57083950692 0x169c1a5803f0dda 0xc3418483310dbe 0x1b9405986d505ee)) (q (w 0x20bc37783a10db2 0xb42de87a30b76 0x125402e403f8c4e 0x12141a4848d139e) (w 0xbc05f40438852 0x142421e80190dbe 0x1b5425f80430dba 0x1b8434686d70166))) (q (q (w 0xa9c34983328033 0x13f4563818515a6 0xfc00c86ed09fe 0xf401685bb105e) (w 0xe8401981370c92 0x8c31380390dde 0x7409a813d0dc2 0x1b6c08780b30daa)) (q (w 0x66010800d000e 0x1bb413880290de1 0x2a413689271522 0x1b6400c81b10e32) (w 0x2cc36a8033026e 0xe437783a10016 0x1b8401186270db6 0x84003810f027a)))) (q (q (q (w 0x744eb4019801a 0x2cc36a80190f72 0x3400386db021e 0x7409a40198042) (w 0x2cc36a8019009e 0x1c006810f0db6 0x23a407440198042 0x3dc09386df1596)) (q (w 0x1b84324801901aa 0x43c313813d026e 0x8c00386d50db6 0x6600680210166) (w 0x64006802b0041 0x12c3dc400d800e 0x83c08681b48033 0x761408a45124e))) (q (q (w 0x304070818d04b1 0x7340d182ad010a 0x122c0f840238502 0x2ccc1088453003a) (w 0x8c5228ad505c6 0x4089828100ee 0x77456a80188047 0xc943e540198712)) (q (w 0x9ac19b8525133e 0x7c40ed84470422 0xa614081130346 0x3544b5879b0245) (w 0x13fc56388d500ae 0x189c377813b097e 0x8fc04280c101c2 0x1440e787b9055a))))) (q (q (q (q (w 0x68c0f884d90052 0x1dc01180190342 0x44c08782810dca 0xa7c35a811f0002) (w 0xa7436c80b30daa 0x1c006829d0db6 0xaf415f833a801b 0x8e234860c8033)) (q (w 0x2db2016c1e507d1 0x2b409a402f82c6 0xe603b836c8067 0x32a01ec2790019) (w 0xd04006400f801e 0x2e00580de807f 0x32021c3430019 0xa1408d4049879e))) (q (q (w 0x5cc0ea404f82c6 0xb0c26b4051809a 0x26c03840598216 0x16e140826b129e) (w 0x176140883d01a1 0x1c12b894f0001 0x1a603c81d880bf 0x95a036c0070001)) (q (w 0x34c0ee4071800e 0x3bc0138a8a80eb 0x25431b40798f7a 0x1ee50a83850dce) (w 0x12a203ec4030761 0x5245084087937a 0x4f40324005800a 0x27600380a50137)))) (q (q (q (w 0x2afa04fc5230809 0x12c03f40a984f6 0x2b343fd404b8006 0x6e40d784bb0006) (w 0x217c0f385f9017a 0x2414231809e8007 0x240203fc00d065a 0x18cc3f8876b08c6)) (q (w 0x27e006832d00fe 0x3403d84910ec5 0x1fc04f86e08157 0x1ff440c85b90156) (w 0x4e426783c90b5e 0x1b41e0813d026e 0x200a03fc3530a46 0x27e0988843009a))) (q (q (w 0x2e02055c03f0df9 0x113409e80ad8682 0x1c006852300da 0x2f615380b4816f) (w 0x2c409980990269 0x2abc0d288028133 0x1c0598a770132 0x1a405485ec817f)) (q (w 0x68c48781e7088e 0x10bc05780bc80d3 0x13743508aa914a2 0x68c023804d024e) (w 0x56a057c599027a 0x111c0bf80c915aa 0x243c3de8069054e 0x4f42cc8717015e)))))))) (q (q (q (q (q (q (q (w 0xcb403680650346 0x2c3a034c007001a 0x1c15783c5074a 0xd6438540af827a) (w 0x1c01d80bb05a2 0x9c4072864b01aa 0x111c3ef80af0432 0xd341298803001e)) (q (w 0x1a438086fd00da 0x2cc29183c1007e 0x10c38340af816e 0x3c064c1e70187) (w 0x1b41a682531006 0xfc03480b30dfa 0x3e29183c1016e 0x18a4385823f01d5))) (q (q (w 0xec049c0930ae2 0x26459889910b56 0x13f4384800f0116 0xd3409e8701000e) (w 0x1a437e87df0112 0xfc05983c1016e 0x24a007c52300da 0x22c59889910b56)) (q (w 0xd3409e8701015e 0x2fc01d87df0112 0x1a437e8253001e 0x1b405b803f0166) (w 0x24e00383c10a46 0x225411f80490e0d 0x2cc42d58ac903ce 0x6940a780ff0116)))) (q (q (q (w 0x1c2427a870b09c6 0x1c0c05f803b0126 0x1f7c1298089001e 0x1bd43808007069a) (w 0x2dc03486fd027a 0x1b401f80b30782 0x79c59e400f8a46 0x1c1c03e81168117)) (q (w 0x1144a4804900c2 0x22544bc80e3012a 0x226414982590c52 0xac44b9823f010a) (w 0x13fc01d808b0566 0x13d427e870b0e06 0x1b5437a8701001a 0x2cc036813d000e))) (q (q (w 0xec3f88628808b 0x1c2436a83a5010a 0x11c0038a77008a 0x2cc37e800f00da) (w 0xf0405b803f00d2 0x324159400f8a46 0x1b409e870b001e 0xfc03480b30dfa)) (q (w 0x3e29183c1016e 0x1474060819d003d 0x4f4007808b0566 0xfc03487010dfa) (w 0x148c03680b30782 0x3e05b8007001a 0x255406d89230c35 0x3411287070142))))) (q (q (q (q (w 0x1c1437986ff0d22 0xec04a823f001e 0x1b540428629074a 0xe5c13881070c96) (w 0xac420d8965063a 0x944518801703be 0x4f405b800704aa 0x1c0429183c100da)) (q (w 0x4f420c80b30dea 0x106a00bc52300da 0x1b409e80170a3e 0x5e05980ab0a46) (w 0x2cc02188dd0e0d 0x118c001401f816e 0x5c00f8b3d000e 0x2cc00780b7001a))) (q (q (w 0xacc09e80aa8007 0x1b4021870703ce 0x5e05980b70a46 0x11cc2108b9712e5) (w 0x2264061870103ce 0x2cc0018017010a 0x1c291806d001a 0x1532001c00f016e)) (q (w 0x19409e800d065a 0x148c03680070006 0x133c031807e802f 0xc032813d026e) (w 0xf04291806d000e 0x16200fc00d05fe 0x83410b80ef06ca 0x108442f80a704a2)))) (q (q (q (w 0x246a021c1e7017a 0xb7412f86130696 0x13cc3b180c510be 0x57c255819508d2) (w 0x4dc006832d0086 0x12ec08983810ec2 0x1c032813d0e2e 0x44c26181e700da)) (q (w 0x1c032813d0e2e 0x12ea021c1e700da 0xf040218769003e 0x1d9c0f3800f0eca) (w 0xc032813d007e 0x5c291806d000e 0x2bfc297400f816e 0x11a43b5889b11fe))) (q (q (w 0x217c25d8271017a 0x79c007803b074a 0xfc37087610ece 0x4f409b84cf016e) (w 0x1b4003800300ca 0x3e00b83c10a46 0x116c01f88dd0ecd 0x19409e8017001e)) (q (w 0x1b400380b70006 0x19c210400f8a46 0x1da200bc835017a 0x1c376809d007e) (w 0xc0200fc0b30e12 0x68c2b48a29003a 0x79c0ed401d800e 0x1160f381088087)))))) (q (q (q (q (q (w 0x7a02cc4fd003d 0x13d400f406189fe 0x964016813a80c7 0x1f44425402d809e) (w 0xeb2027c127009a 0x304003805b042e 0x994156883d0226 0x1efa033c28105c6)) (q (w 0x1a62af87a312d6 0x1f625482cd01d9 0xb6c1c3829d0101 0x1a403e899f0082) (w 0x13641718121047e 0x40403381f109ca 0x20f408980c10076 0x48c2af8819055a))) (q (q (w 0x15c06a82810562 0x1c0468021000e 0x10541af402189fe 0x74c010884b0fa2) (w 0x1c14082e30342 0x174273805a8043 0x20f4088818d04ca 0x13c01040418502)) (q (w 0xb8c0d0804103b6 0xa0415882ad0226 0x13e09e89008043 0x148c08983b50041) (w 0x19ba02bc281055a 0x2a434a405b853a 0x2c92033c26916ca 0x76c14e866f0a4e)))) (q (q (q (w 0xab441e80670082 0x1b6400982810562 0x16a020c057000e 0x1c36c88990272) (w 0xac402b84f50082 0xbe2020c281055a 0x77c02e80a909ce 0xa0402081e703c6)) (q (w 0xb0c15f85688083 0xcb403c833880af 0x741e980fd024e 0xa0455488f90ad2) (w 0x74419a405b929e 0x17b402b81a300ea 0xd4229896c80cf 0xa040d182691552))) (q (q (w 0x141fa8900806b 0x5440bf87bd024e 0x17b423e8067006a 0x9a456a805700b6) (w 0x7c455481a3021a 0xa040038943129e 0x78c02e83010082 0x79c480400583ce)) (q (w 0xd409e803c806b 0x1740f38301000e 0x64014403583c6 0x73401a8281107a) (w 0x17400289a9039e 0x2e2002c1e703c6 0x4f409589870026 0x253c14082b1107a))))) (q (q (q (q (w 0x2bec07b80768027 0x5fc57b40198596 0x51409380ef03b6 0x253c08680130032) (w 0xb410688c3042e 0x148c1da81a10562 0x31c08281a300d6 0x10400282ad000e)) (q (w 0x1406385090502 0xba002c041000e 0x1c02080050336 0x1400389aa800b) (w 0x32009c0070136 0x1400cc007015a 0xcb400640058026 0x1bc2668ae28027))) (q (q (w 0xb625f85088053 0x1bbc04e803f0ed5 0xc386402f800e 0xd605988d30007) (w 0x13c2020c4d7003d 0x1f4400f405d897e 0x1a61b1801e80cf 0xda2037c4bf0bd9)) (q (w 0x12fc1cf4075897e 0x1f625f83bc80f3 0x41203fc4bf1451 0x12fc00e4081897e) (w 0x1ae25f806a803b 0x16a00fc021003d 0x3c3b64021897e 0xdd41ca405b8e9e)))) (q (q (q (w 0x81c10b894f00ea 0x20d445d801f0842 0x13405189eb03ce 0x44c27c817302fe) (w 0x240400480b1004e 0x13405887df1146 0x2402189008013 0x13405887df1146)) (q (w 0x24401480208013 0x79c13480610852 0x240d1890f054e 0x13405881330a0e) (w 0xefc454400993d6 0xfc02d401f8596 0x12ec25580c506c2 0x79c41a8007016a))) (q (q (w 0x312010c201027a 0x1c23180c10336 0x962013c1e7106a 0x228446e80271186) (w 0x80409c802110be 0x2bea010c1e7000e 0x22840bc402980ba 0x249c103850d1186)) (q (w 0x860f388350042 0x14c418804b13e5 0x1c480800912e2 0xda025c5030042) (w 0x4f4023805313c2 0x84004804b069a 0x4f416a80288043 0x53c06c81790596))))))) (q (q (q (q (q (q (w 0xaec003807f0336 0x49400f40298502 0x7e163813d0272 0xde14083790601) (w 0x56c01b84f9003d 0x214c00788010052 0x2407980f701ce 0x26030802101de)) (q (w 0x27743fa8155107d 0xc37d401f9242 0x2cc06140038166 0xa61d280708043) (w 0x194209803f0dc1 0x2cc00286d4806f 0xa0416a8078807f 0x53453f404b8012))) (q (q (w 0xfe01f83a70dc2 0x1b40878aef0019 0x14000403f807e 0x114409e83b880bb) (w 0x1b54087805d0056 0x2bbc4d5402b8166 0x1b9a030c10f001a 0x136424680110a06)) (q (w 0x401c805f133e 0xac01b80610012 0x2cc36a803f0dde 0x1740384001872e) (w 0xae00480048023 0x1b9c05980a50e06 0x3c4004037800e 0x210a01fc12d10a6)))) (q (q (q (w 0x21640798b0f0272 0x10c44e2809680bb 0x76c0ba807d0d66 0x2484138827b054e) (w 0x94c5ad84f70066 0x3bc0298025026e 0x141402e8adf002a 0x960038064802b)) (q (w 0x540f38033809e 0x20c4804053800a 0x17e00381db02fe 0x17c09c803f0261) (w 0x1c02e81db02fe 0x1e9c3ae403f802a 0x8fc303805b0a2a 0x2c42f801f099e))) (q (q (w 0x12ec05d80bd08b6 0x4f409b8921106a 0xfc100899b002e 0x5d40bf80fb0112) (w 0x5402981db121e 0x2e003803b000a 0x49c1f488c30841 0x79c41a885f0562)) (q (w 0x5c25580b4802f 0x19200bc1e7106a 0x54019401f809e 0x16002800b002e) (w 0x26da005c0570201 0x6c28286b5013a 0x27a00ac11f000a 0x2aa00bc139108a))))) (q (q (q (q (w 0xce09e801b8166 0xfe07880f51005 0x5840b3809d1461 0x14e00386e502ca) (w 0x14c3b0829716e9 0x46003801080a7 0x2f202dc0530169 0x14c1eb405d80a6)) (q (w 0x96012816e80a7 0x3dc4b482c10269 0x10c007887b0e9e 0x2404009816f03ce) (w 0x2402021c0130eda 0x17e402d405f8026 0x1cc002898f005a 0x1d3c4b4811300d2))) (q (q (w 0x5bc0f3800f0012 0x13409386a100be 0x1c5c3b68043008e 0x3e0098025000e) (w 0x3e007802b02dd 0x9ba009c0070071 0x174028805500ce 0x21ec00580570346)) (q (w 0x96006832d00ca 0x28c201cc0850089 0x4f44b982b3078e 0x79c03b84610036) (w 0x2a84047401b800e 0x79c003813d00a6 0x1bd400d800316fe 0x1dc01c800d0166)))) (q (q (q (w 0x1c00a802c8007 0x560ae8009038e 0x1ec26c834b0081 0xbc40f87a30a1e) (w 0x10b42dc85bd04be 0xfa4202845b018a 0x54012800f11ba 0xcb442f80231242)) (q (w 0xac01c81e7001a 0xec0328137027a 0x1c03b80030012 0x162007c1e71142) (w 0x2444c88bd000a 0x9c25d40058016 0x3c02e885f000a 0xe400180650056))) (q (q (w 0xe03b800703ce 0x16226813d0031 0xe00380770006 0x26aa005c13d00be) (w 0x4a002c007000a 0x3e00280090692 0x7c403582170095 0xc00380810336)) (q (w 0x4e004806d0502 0x3c37080870531 0x1bc00e80131312 0x29414080010a06) (w 0xc003800900da 0x78c5184001800a 0x1c15782b30516 0xc01040059312)))))) (q (q (q (q (w 0x12000c001001f 0x95c0148035009e 0x1c006832d0442 0xada000c0010006) (w 0xc4d589cf027a 0x4e003800100ca 0x400980090079 0x4e40024001800e)) (q (w 0x260038221010a 0x4008801f001d 0xc003800d065a 0x1c00580648003) (w 0x162005c007007a 0xcc12b400f8002 0x23a008c0070016 0x1bf409e8aa10116))) (q (q (w 0x3401f80170692 0x88403180030e0e 0x4003803504ae 0x122006c0b30016) (w 0x90401d8013832e 0x4cc31480890162 0x1b5400187070b56 0x18c385800f0e06)) (q (w 0x3402680b30002 0x1c005822104ae 0x2c12b80030062 0x4c385400d800e) (w 0x25411f80030e0e 0x4400280290076 0x95c00486290daa 0x402c80370166)))) (q (w 0x34003800b0442 0x94412a8a308003 0x4441480050002 0x1c0058221001a) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h31 h55 h59 h61 h95 h96 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s1865073 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1282,Z2367,Z3860⟩,⟨(R Z507 u66 66),(R u96 Z1530 96),Z2736,Z3977⟩,⟨Z671,Z1867,(R u127 (R u123 Z3057 123) 127),Z4058⟩,⟨Z966,Z2170,Z3596,Z4155⟩⟩,⟨⟨(R u65 Z127 65),(R u31 Z1342 31),Z2511,Z3919⟩,⟨Z544,(R (R u31 Z1574 31) u32 32),Z2794,Z4000⟩,⟨(R u31 Z736 31),(R u34 Z1911 34),(R Z3123 u128 128),Z4096⟩,⟨Z1063,Z2242,Z3718,Z1063⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1404,Z2598,Z3939⟩,⟨(R u4 Z567 4),(R u98 (R u65 Z1694 65) 98),(R (R Z2933 u59 59) u61 61),Z4024⟩,⟨(R u96 Z819 96),(R u40 (R u8 Z2020 8) 40),Z3323,Z4117⟩,⟨(R u82 Z1115 82),Z2276,Z3762,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1479,(R Z2670 u36 36),Z3960⟩,⟨Z644,(R Z1768 u36 36),Z2989,Z4041⟩,⟨(R u82 Z909 82),Z2103,Z3467,Z4134⟩,⟨Z1212,Z2332,Z3809,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1297 18),Z2377,Z3864⟩,⟨Z512,(R u96 Z1538 96),(R (R Z2750 u119 119) u125 125),Z3981⟩,⟨(R (R Z695 u6 6) u16 16),Z1881,(R u123 Z3068 123),Z4062⟩,⟨(R u18 Z974 18),(R (R Z2196 u47 47) u59 59),Z3620,Z4159⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R u31 Z1358 31),Z2538,Z3924⟩,⟨Z550,(R u96 Z1649 96),Z2802,Z4009⟩,⟨Z755,(R u98 Z1949 98),Z3197,Z4102⟩,⟨Z1070,Z2256,Z3724,Z1070⟩⟩,⟨⟨Z341,(R u96 Z1425 96),(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨Z601,(R u98 Z1731 98),(R u123 Z2940 123),Z4028⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u8 Z2031 8) 40),Z3333,Z4121⟩,⟨(R u31 Z1140 31),(R (R Z2297 u47 47) u61 61),Z3774,(R u31 Z1140 31)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),Z2691,Z3964⟩,⟨Z648,Z1790,Z3004,Z4045⟩,⟨(R u82 (R Z916 u66 66) 82),Z2115,Z3493,Z4138⟩,⟨(R u96 Z1223 96),Z2344,Z3828,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1323 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3874⟩,⟨Z520,(R u96 Z1542 96),Z2767,Z3985⟩,⟨Z713,Z1894,(R (R Z3093 u59 59) u64 64),Z4082⟩,⟨(R u82 Z1007 82),(R u123 Z2210 123),Z3641,Z4163⟩⟩,⟨⟨(R u65 Z221 65),Z1375,(R u34 (R u18 Z2560 18) 34),Z3930⟩,⟨Z556,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4015⟩,⟨(R (R Z774 u95 95) u111 111),Z1997,(R (R Z3201 u61 61) u64 64),Z4107⟩,⟨Z1075,Z2266,Z3738,Z1075⟩⟩,⟨⟨Z345,(R u96 Z1433 96),(R u123 Z2634 123),Z3951⟩,⟨(R Z616 u68 68),(R u98 Z1737 98),(R u123 Z2952 123),Z4032⟩,⟨(R u82 (R u65 Z864 65) 82),Z2074,Z3437,Z4125⟩,⟨Z1161,Z2309,Z3789,Z1161⟩⟩,⟨⟨(R u65 Z450 65),Z1500,Z2699,Z3969⟩,⟨Z657,(R u98 Z1828 98),Z3015,Z4049⟩,⟨Z948,(R u98 Z2151 98),Z3500,Z4144⟩,⟨Z1256,Z2356,Z3835,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1331 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3878⟩,⟨Z539,(R u63 (R u31 Z1569 31) 63),Z2783,Z3994⟩,⟨Z720,Z1903,(R u123 Z3101 123),Z4090⟩,⟨Z1023,Z2229,Z3683,Z4167⟩⟩,⟨⟨(R u65 Z233 65),(R u123 Z1383 123),(R u98 (R u82 Z2586 82) 98),Z3935⟩,⟨Z561,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4020⟩,⟨(R u96 Z809 96),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3225 u125 125) u128 128),Z4111⟩,⟨(R u82 Z1107 82),Z2272,Z3758,(R u82 Z1107 82)⟩⟩,⟨⟨Z406,Z1444,(R Z2643 u119 119),Z3956⟩,⟨Z622,(R u98 (R Z1745 u66 66) 98),Z2965,Z4037⟩,⟨(R u82 Z902 82),Z2089,Z3456,Z4129⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3803,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z460,(R Z1521 u32 32),(R (R Z2724 u55 55) u61 61),Z3973⟩,⟨Z663,Z1854,(R u127 (R u123 Z3050 123) 127),Z4054⟩,⟨Z952,(R u98 Z2158 98),Z3553,Z4150⟩,⟨Z1268,Z2361,Z3848,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1285,Z2368,Z3861⟩,⟨(R Z509 u66 66),Z1533,Z2745,Z3978⟩,⟨Z678,Z1868,(R u127 (R u123 Z3061 123) 127),Z4059⟩,⟨Z967,(R (R Z2191 u47 47) u59 59),Z3601,Z4156⟩⟩,⟨⟨(R u65 Z128 65),Z1344,Z2513,Z3921⟩,⟨Z545,(R u96 Z1643 96),Z2795,Z4004⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 Z1936 98),Z3177,Z4098⟩,⟨Z1064,Z2250,Z3719,Z1064⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1410,(R (R Z2615 u55 55) u59 59),Z3940⟩,⟨Z568,(R u98 (R u65 Z1695 65) 98),(R (R Z2934 u59 59) u61 61),Z4025⟩,⟨(R u96 Z822 96),(R u40 (R u8 Z2021 8) 40),Z3325,Z4118⟩,⟨(R u82 Z1120 82),Z2281,Z3763,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1481,Z2678,Z3961⟩,⟨Z645,(R Z1769 u36 36),Z2990,Z4042⟩,⟨(R u82 Z910 82),Z2109,Z3488,Z4135⟩,⟨(R u96 Z1213 96),Z2333,Z3823,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1308 18),Z2380,Z3866⟩,⟨Z516,(R u96 Z1539 96),(R (R Z2752 u119 119) u125 125),Z3982⟩,⟨(R (R Z697 u6 6) u16 16),Z1886,Z3071,Z4063⟩,⟨(R u82 Z997 82),(R u123 Z2199 123),Z3632,Z4160⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1369,Z2539,Z3927⟩,⟨Z551,(R u96 (R Z1653 u95 95) 96),Z2804,Z4010⟩,⟨Z761,(R Z1955 u104 104),(R (R Z3198 u61 61) u64 64),Z4103⟩,⟨Z1071,Z2261,Z3733,Z1071⟩⟩,⟨⟨Z342,(R u96 Z1426 96),(R u123 Z2628 123),Z3945⟩,⟨(R Z612 u68 68),(R u98 Z1732 98),(R u123 Z2941 123),Z4029⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3335,Z4122⟩,⟨(R (R (R Z1152 u7 7) u24 24) u55 55),(R (R Z2299 u47 47) u61 61),Z3784,(R (R (R Z1152 u7 7) u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),Z2692,Z3965⟩,⟨Z650,Z1791,Z3010,Z4046⟩,⟨Z917,(R u34 Z2137 34),Z3495,Z4139⟩,⟨(R u96 Z1226 96),Z2345,Z3829,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1325 82),Z2474,Z3875⟩,⟨Z521,Z1551,Z2768,Z3986⟩,⟨Z716,Z1898,(R (R Z3094 u59 59) u64 64),Z4083⟩,⟨(R u82 Z1009 82),(R u123 Z2216 123),Z3644,Z4164⟩⟩,⟨⟨(R u65 Z225 65),(R u123 Z1376 123),(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨Z557,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2898,Z4016⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3222,Z4108⟩,⟨Z1076,Z2267,Z3739,Z1076⟩⟩,⟨⟨Z346,(R u96 Z1437 96),(R u123 Z2635 123),Z3952⟩,⟨(R Z617 u68 68),(R u98 Z1739 98),(R u123 Z2953 123),Z4033⟩,⟨(R u82 (R u65 Z866 65) 82),Z2076,Z3439,Z4126⟩,⟨Z1167,Z2311,Z3791,Z1167⟩⟩,⟨⟨(R u65 Z452 65),Z1510,Z2700,Z3970⟩,⟨Z658,(R u98 Z1839 98),Z3017,Z4051⟩,⟨Z949,(R u98 Z2152 98),Z3505,Z4145⟩,⟨Z1262,Z2357,Z3837,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1332 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3879⟩,⟨Z541,(R u63 (R u31 Z1571 31) 63),Z2787,Z3996⟩,⟨Z721,Z1904,(R u123 Z3106 123),Z4092⟩,⟨Z1051,Z2230,Z3684,Z1051⟩⟩,⟨⟨(R u65 Z237 65),(R u123 Z1387 123),(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨Z562,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4021⟩,⟨Z810,(R (R Z2010 u111 111) u119 119),(R (R Z3226 u125 125) u128 128),Z4112⟩,⟨(R u82 Z1109 82),Z2273,Z3759,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1447,Z2647,Z3957⟩,⟨Z627,Z1746,Z2966,Z4038⟩,⟨(R u82 Z903 82),Z2096,Z3458,Z4130⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3805,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z471,(R u96 Z1527 96),(R (R Z2726 u55 55) u61 61),Z3974⟩,⟨Z664,Z1855,(R u127 (R u123 Z3051 123) 127),Z4055⟩,⟨Z960,(R u98 Z2160 98),Z3559,Z4152⟩,⟨Z1273,Z2362,Z3854,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1286,Z2369,Z3862⟩,⟨(R Z510 u66 66),Z1535,(R (R Z2747 u119 119) u125 125),Z3979⟩,⟨Z690,Z1872,(R u127 (R u123 Z3062 123) 127),Z4060⟩,⟨Z969,(R (R Z2193 u47 47) u59 59),Z3606,Z4157⟩⟩,⟨⟨(R u65 Z129 65),(R u31 Z1347 31),Z2525,Z3922⟩,⟨Z546,(R u96 Z1644 96),Z2800,Z4006⟩,⟨Z751,(R u98 Z1937 98),Z3195,Z4100⟩,⟨Z1065,Z2254,Z3721,Z1065⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1414,(R (R Z2616 u55 55) u59 59),Z3942⟩,⟨(R u4 Z580 4),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2935 u59 59) u61 61),Z4026⟩,⟨(R Z825 u72 72),(R u40 (R u8 Z2026 8) 40),Z3327,Z4119⟩,⟨Z1126,Z2285,Z3764,Z1126⟩⟩,⟨⟨(R u65 Z440 65),Z1490,Z2679,Z3962⟩,⟨Z646,Z1779,Z2997,Z4043⟩,⟨(R u82 Z912 82),Z2112,Z3489,Z4136⟩,⟨Z1215,Z2339,Z3826,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1316 82),Z2381,Z3868⟩,⟨Z518,(R u96 Z1540 96),Z2753,Z3983⟩,⟨Z701,Z1892,Z3086,Z4064⟩,⟨(R u82 Z998 82),(R u123 Z2204 123),Z3633,Z4161⟩⟩,⟨⟨Z194,Z1370,(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨Z554,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2805,Z4012⟩,⟨(R Z771 u95 95),Z1958,(R (R Z3199 u61 61) u64 64),Z4104⟩,⟨Z1072,Z2262,Z3735,Z1072⟩⟩,⟨⟨Z343,(R u96 Z1427 96),(R u123 Z2629 123),Z3948⟩,⟨(R Z613 u68 68),(R u98 Z1735 98),(R u123 Z2942 123),Z4030⟩,⟨(R u82 (R u65 Z859 65) 82),Z2065,Z3339,Z4123⟩,⟨Z1156,(R (R Z2300 u47 47) u61 61),Z3786,Z1156⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),Z2696,Z3967⟩,⟨Z654,Z1796,Z3012,Z4047⟩,⟨Z938,(R u98 Z2145 98),Z3496,Z4140⟩,⟨(R Z1231 u72 72),Z2348,Z3830,(R Z1231 u72 72)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1328 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3876⟩,⟨Z522,(R u63 (R u31 Z1566 31) 63),Z2781,Z3992⟩,⟨Z718,Z1900,(R (R Z3096 u59 59) u64 64),Z4084⟩,⟨(R u82 Z1011 82),(R Z2218 u111 111),Z3651,Z4165⟩⟩,⟨⟨(R u65 Z231 65),(R u123 Z1377 123),(R u98 (R u82 Z2577 82) 98),Z3933⟩,⟨Z559,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4017⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2006 u104 104) u111 111),Z3223,Z4109⟩,⟨(R (R Z1100 u6 6) u24 24),Z2268,Z3741,(R (R Z1100 u6 6) u24 24)⟩⟩,⟨⟨(R Z348 u72 72),(R u96 Z1438 96),Z2636,Z3954⟩,⟨Z618,(R u98 Z1740 98),(R u123 Z2954 123),Z4034⟩,⟨(R u18 (R Z900 u2 2) 18),Z2077,Z3446,Z4127⟩,⟨(R Z1176 u95 95),Z2320,Z3793,(R Z1176 u95 95)⟩⟩,⟨⟨Z455,Z1519,(R (R Z2721 u55 55) u61 61),Z3971⟩,⟨Z659,(R (R Z1850 u68 68) u104 104),(R u127 (R u123 Z3045 123) 127),Z4052⟩,⟨Z950,(R u98 Z2154 98),Z3528,Z4146⟩,⟨Z1264,Z2358,Z3839,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1337,Z2488,Z3881⟩,⟨Z542,(R u63 (R u31 Z1572 31) 63),Z2788,Z3997⟩,⟨Z723,Z1905,(R u123 Z3107 123),Z4094⟩,⟨Z1053,Z2233,Z3704,Z1053⟩⟩,⟨⟨(R u65 Z238 65),(R Z1388 u95 95),Z2594,Z3937⟩,⟨Z563,(R u98 (R u65 Z1689 65) 98),(R (R Z2911 u104 104) u128 128),Z4022⟩,⟨(R u96 Z813 96),(R u40 Z2014 40),(R (R Z3227 u125 125) u128 128),Z4113⟩,⟨(R u82 Z1113 82),Z2274,Z3760,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1472 u61 61),Z2652,Z3958⟩,⟨Z628,Z1763,Z2977,Z4039⟩,⟨(R u82 Z906 82),Z2100,Z3460,Z4131⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3806,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z472,(R u96 Z1528 96),Z2732,Z3975⟩,⟨Z666,Z1860,(R u127 (R u123 Z3055 123) 127),Z4056⟩,⟨Z961,(R u98 Z2161 98),Z3560,Z4153⟩,⟨Z1274,Z2363,Z3858,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1290 18),Z2371,Z3863⟩,⟨(R Z511 u66 66),Z1536,(R (R Z2748 u119 119) u125 125),Z3980⟩,⟨(R Z694 u16 16),Z1880,(R u127 (R u123 Z3063 123) 127),Z4061⟩,⟨Z970,(R (R Z2195 u47 47) u59 59),Z3613,Z4158⟩⟩,⟨⟨(R u65 Z130 65),(R u31 Z1352 31),Z2537,Z3923⟩,⟨Z548,(R u96 Z1646 96),Z2801,Z4008⟩,⟨Z752,(R u98 Z1948 98),Z3196,Z4101⟩,⟨Z1069,Z2255,Z3722,Z1069⟩⟩,⟨⟨Z340,(R u96 Z1421 96),(R (R Z2619 u55 55) u59 59),Z3943⟩,⟨(R Z588 u16 16),(R u98 Z1730 98),(R (R Z2938 u59 59) u61 61),Z4027⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u8 Z2027 8) 40),Z3328,Z4120⟩,⟨Z1129,Z2294,Z3765,Z1129⟩⟩,⟨⟨(R u65 Z441 65),(R Z1494 u95 95),Z2680,Z3963⟩,⟨Z647,Z1789,Z2998,Z4044⟩,⟨(R u82 Z914 82),Z2114,Z3491,Z4137⟩,⟨(R u96 Z1217 96),Z2342,Z3827,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1319 82),Z2435,Z3873⟩,⟨Z519,(R u96 Z1541 96),Z2755,Z3984⟩,⟨Z703,Z1893,(R (R Z3092 u59 59) u64 64),Z4080⟩,⟨(R u82 Z1000 82),(R u123 Z2206 123),Z3639,Z4162⟩⟩,⟨⟨(R u1 Z212 1),(R u123 Z1371 123),(R u34 (R u18 Z2557 18) 34),Z3929⟩,⟨Z555,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2859,Z4014⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z1984 u7 7) u47 47) u55 55),(R (R Z3200 u61 61) u64 64),Z4105⟩,⟨Z1074,Z2265,Z3737,Z1074⟩⟩,⟨⟨Z344,(R u96 Z1432 96),Z2630,Z3949⟩,⟨(R Z615 u68 68),(R u98 Z1736 98),Z2948,Z4031⟩,⟨(R u82 (R u65 Z862 65) 82),Z2067,Z3341,Z4124⟩,⟨Z1158,(R (R Z2302 u47 47) u61 61),Z3787,Z1158⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z2697,Z3968⟩,⟨Z656,(R u98 Z1827 98),Z3013,Z4048⟩,⟨Z941,(R u98 Z2148 98),Z3498,Z4142⟩,⟨Z1235,Z2349,Z3833,Z1235⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1329 82),(R (R Z2484 u111 111) u128 128),Z3877⟩,⟨Z531,(R u63 (R u31 Z1568 31) 63),Z2782,Z3993⟩,⟨Z719,Z1901,(R u123 Z3100 123),Z4086⟩,⟨(R Z1021 u68 68),Z2223,Z3682,Z4166⟩⟩,⟨⟨(R u65 Z232 65),Z1381,(R u98 (R u82 Z2583 82) 98),Z3934⟩,⟨Z560,(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),Z4018⟩,⟨(R u96 Z806 96),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3224 u125 125) u128 128),Z4110⟩,⟨(R u82 Z1103 82),Z2269,Z3756,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z349 u72 72),(R u96 Z1439 96),(R u123 Z2640 123),Z3955⟩,⟨Z620,(R u98 Z1742 98),(R Z2963 u125 125),Z4036⟩,⟨(R u82 Z901 82),Z2080,Z3451,Z4128⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3801,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z459,Z1520,(R (R Z2722 u55 55) u61 61),Z3972⟩,⟨Z660,Z1852,(R u127 (R u123 Z3049 123) 127),Z4053⟩,⟨Z951,(R u98 Z2157 98),Z3543,Z4148⟩,⟨Z1267,Z2359,Z3840,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1341,Z2499,Z3918⟩,⟨Z543,(R u63 (R u31 Z1573 31) 63),Z2793,Z3998⟩,⟨Z724,(R u40 (R u34 Z1906 34) 40),Z3117,Z4095⟩,⟨Z1058,Z2239,Z3716,Z1058⟩⟩,⟨⟨(R u65 Z239 65),Z1394,Z2597,Z3938⟩,⟨Z565,(R u98 (R u65 Z1692 65) 98),Z2912,Z4023⟩,⟨(R u96 Z815 96),(R u40 Z2019 40),Z3317,Z4115⟩,⟨(R u82 Z1114 82),Z2275,Z3761,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1478,Z2665,Z3959⟩,⟨Z639,Z1766,Z2978,Z4040⟩,⟨(R u82 Z907 82),Z2102,Z3463,Z4132⟩,⟨(R u96 Z1210 96),Z2329,Z3808,(R u96 Z1210 96)⟩⟩,⟨⟨Z489,(R u96 Z1529 96),Z2733,Z3976⟩,⟨Z669,Z1866,(R u127 (R u123 Z3056 123) 127),Z4057⟩,⟨Z962,(R u98 Z2163 98),Z3561,Z4154⟩,⟨Z1280,Z2365,Z3859,Z1280⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
