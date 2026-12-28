import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2570530 : Store4 := (node (node (node (node (node (lf 90119) (lf 15906218155) (lf 122610110881943) (lf 3227973)) (node (lf 1225023082331250700) (lf 16443154611) (lf 1135028616763703500) (lf 128652524994576)) (node (lf 119307817394313) (lf 139100905906333) (lf 1067481769849749676) (lf 128654538260526)) (node (lf 1859747) (lf 5436448781) (lf 1139544861982818492) (lf 15704342629))) (node (node (lf 13355786375) (lf 1071953480082866342) (lf 53332287332377) (lf 3473751)) (node (lf 5570453523) (lf 31339772813337) (lf 958565) (lf 10201464856)) (node (lf 120407060603027) (lf 581699) (lf 134706483585203) (lf 105565599039546)) (node (lf 100617059377319) (lf 1712209) (lf 3326217) (lf 100617059377319))) (node (node (lf 1138699) (lf 91882494649641645356941328) (lf 122610379350227) (lf 3285391)) (node (lf 1237015) (lf 103916399583387) (lf 130857454583974) (lf 10469900316)) (node (lf 103914654638235) (lf 14430052551) (lf 9298262528114529304756) (lf 15369502784)) (node (lf 7046897705) (lf 133605092925651) (lf 3260709) (lf 7046897705))) (node (node (lf 95117487743115) (lf 133602945179827) (lf 68725987057755) (lf 3416479)) (node (lf 118209782145171) (lf 95509714816837451367415836) (lf 130307900137643) (lf 15704342563)) (node (lf 2342934) (lf 15638012041) (lf 745531) (lf 128657222615126)) (node (lf 129205167055019) (lf 14832836821) (lf 3359031) (lf 129205167055019)))) (node (node (node (lf 1204359) (lf 15906349229) (lf 122609976533143) (lf 3342663)) (node (lf 97317584773263) (lf 31339772698647) (lf 1135028616360984732) (lf 85772107743256)) (node (lf 972861642219094152) (lf 9298023808193998979228) (lf 1958063) (lf 102266795671606)) (node (lf 1482915) (lf 14832738507) (lf 3187075) (lf 16241279077))) (node (node (lf 11208417415) (lf 1450033) (lf 119311441764505) (lf 3244381)) (node (lf 10403111059) (lf 35737953542169) (lf 2007269) (lf 10940022812)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 134156727763122) (lf 12483035194)) (node (lf 12282306727) (lf 7583965257) (lf 3244315) (lf 12282306727))) (node (node (lf 5033385995) (lf 97318524493969) (lf 121510733439131) (lf 3506545)) (node (lf 5838675991) (lf 103366643761306) (lf 1908937) (lf 12214255651)) (node (lf 121506572230797) (lf 117661167575174) (lf 1999064) (lf 138551351017536)) (node (lf 11879653513) (lf 120410953375891) (lf 3211559) (lf 11879653513))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 53332555767837) (lf 9663963152)) (node (lf 963870386017198226) (lf 139101174472891) (lf 1071986469458690218) (lf 16241279011)) (node (lf 106113677861009) (lf 6107521035) (lf 8389500989) (lf 14630518874)) (node (lf 8633913991695816810658) (lf 16443416725) (lf 3211577) (lf 8633913991695816810658)))) (node (node (node (lf 1335443) (lf 1360113478899417126) (lf 972895731106496662) (lf 3440975)) (node (lf 114910844559497) (lf 1396146124410372118) (lf 1585320401323098192) (lf 102264782405656)) (node (lf 1946378259) (lf 175926223011888) (lf 13577312604388730732592) (lf 119858981978166)) (node (lf 1482925) (lf 15906611405) (lf 3326211) (lf 15704391786))) (node (node (lf 9740205152083657170950) (lf 62126769446959) (lf 14564368537) (lf 3473761)) (node (lf 14161240211) (lf 1531963) (lf 16040927431) (lf 105563585773596)) (node (lf 1286173) (lf 1745101) (lf 16980549875) (lf 12483166266)) (node (lf 11745419399) (lf 62128917192781) (lf 3408159) (lf 11745419399))) (node (node (lf 10403045515) (lf 864788446912544936) (lf 122610245001371) (lf 3252619)) (node (lf 3691175943) (lf 35738222026797) (lf 7315742795) (lf 12885426211)) (node (lf 8117288054694580748428) (lf 7047159881) (lf 1024107) (lf 15704342595)) (node (lf 1400875) (lf 1089988771796639890) (lf 3359023) (lf 1400875))) (node (node (lf 96216999387275) (lf 8929043885775664726162) (lf 105181121517887267174711324) (lf 102264245534736)) (node (lf 31337759301653) (lf 139100906021037) (lf 1941613) (lf 100067235512366)) (node (lf 105563922038928) (lf 120410282221707) (lf 139104664527069) (lf 14630649946)) (node (lf 4094009387) (lf 12617969311018801217558) (lf 3350935) (lf 4094009387)))) (node (node (node (lf 2617434119) (lf 97318524510375) (lf 53332287348821) (lf 3162451)) (node (lf 7674638256168252850316) (lf 100617260679318) (lf 16309379299) (lf 119856968712216)) (node (lf 6107127819) (lf 12953551008) (lf 7852679251) (lf 128655075131446)) (node (lf 1368103) (lf 183623811153990) (lf 3514795) (lf 16912449648))) (node (node (lf 110511187435657) (lf 35737416572945) (lf 6241869899) (lf 3211625)) (node (lf 99516339658901) (lf 3959840795) (lf 16040648871) (lf 10469769244)) (node (lf 51131384569869) (lf 1630279) (lf 139104664576181) (lf 117660629778496)) (node (lf 3288670247) (lf 1728595) (lf 3522847) (lf 3288670247))) (node (node (lf 13624369291) (lf 63225610002451) (lf 990912328639266970) (lf 3219847)) (node (lf 118207768879251) (lf 68723839311925) (lf 131407546245323) (lf 14630469667)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 942171) (lf 119861129461846)) (node (lf 129204361732267) (lf 5973385237) (lf 3522863) (lf 129204361732267))) (node (node (lf 95667176464522) (lf 3825639445) (lf 121510733389981) (lf 119856431841296)) (node (lf 88520954929289) (lf 106115557073053) (lf 139104127639725) (lf 117659421818926)) (node (lf 417827) (lf 1679437) (lf 139104597410012) (lf 15704342624)) (node (lf 7315365933) (lf 122610110882003) (lf 3522881) (lf 7315365933))))) (node (node (node (node (lf 286739) (lf 12685025453) (lf 119311441649815) (lf 3260741)) (node (lf 1225023082331250696) (lf 12685058197) (lf 995415378645057692) (lf 9664593936)) (node (lf 720660063086346376) (lf 7084401006900703232156) (lf 1135037413527748780) (lf 11677859886)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 1958111) (lf 15705350250))) (node (node (lf 10134610055) (lf 1071953480082866318) (lf 53332287234073) (lf 3539287)) (node (lf 10403094675) (lf 35737953558569) (lf 1876195) (lf 133051108442136)) (node (lf 102814874558603) (lf 614467) (lf 133605898215603) (lf 12482797626)) (node (lf 96218610196615) (lf 6510223437) (lf 3457297) (lf 96218610196615))) (node (node (lf 1812045835) (lf 106114751783085) (lf 122610379350219) (lf 3375473)) (node (lf 1677910035) (lf 102816351084699) (lf 130857051930790) (lf 133051376877596)) (node (lf 121506840682651) (lf 118210990497927) (lf 16443580633) (lf 128655746220096)) (node (lf 11879653543) (lf 133605361361107) (lf 3309861) (lf 11879653543))) (node (node (lf 95118293049483) (lf 102816485367955) (lf 53332555816989) (lf 3383707)) (node (lf 118209782145159) (lf 106115557187765) (lf 131407411962027) (lf 15704809578)) (node (lf 88521223381137) (lf 1663051) (lf 13946297028757492023354) (lf 14362214486)) (node (lf 129204361715851) (lf 16443449557) (lf 3424567) (lf 129204361715851)))) (node (node (node (lf 1335431) (lf 15906218125) (lf 999917878962176198) (lf 3162443)) (node (lf 97316510998665) (lf 11437233557518980268054) (lf 14967070935) (lf 10939990040)) (node (lf 972865490711134344) (lf 1581121) (lf 62129722499121) (lf 105565330604086)) (node (lf 1417385) (lf 15906480331) (lf 3195139) (lf 16242221170))) (node (node (lf 13355901063) (lf 35737416622125) (lf 14564384969) (lf 3318163)) (node (lf 12013723795) (lf 35737953443865) (lf 16040927459) (lf 95667980976156)) (node (lf 120409073868939) (lf 1679561) (lf 133605831098546) (lf 12483076154)) (node (lf 11342766215) (lf 7584096337) (lf 3391773) (lf 11342766215))) (node (node (lf 10403029131) (lf 106114751783057) (lf 121510733373595) (lf 3539313)) (node (lf 47832447000599) (lf 102816283967642) (lf 1908905) (lf 12215148598)) (node (lf 103914654638229) (lf 5436416071) (lf 16376463576) (lf 14362001475)) (node (lf 15637815465) (lf 133605092909203) (lf 3309863) (lf 15637815465))) (node (node (lf 112711552966797) (lf 133602945163411) (lf 68725987057741) (lf 10939924496)) (node (lf 963870386017198214) (lf 103916399665309) (lf 1071986469458493610) (lf 16241680498)) (node (lf 88521156264080) (lf 7181262859) (lf 8389369917) (lf 14630559834)) (node (lf 8633859947400709554314) (lf 1761367) (lf 3277113) (lf 8633859947400709554314)))) (node (node (node (lf 89070240874630) (lf 166029477404714) (lf 999917878962077846) (lf 3457359)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 193520556802136) (lf 105563317338136)) (node (lf 1946378251) (lf 175926222979120) (lf 1657386792527724592) (lf 12214599734)) (node (lf 1876141) (lf 14832738445) (lf 3350935) (lf 133056611369066))) (node (node (lf 84122371432583) (lf 62125695688721) (lf 14564270233) (lf 3490145)) (node (lf 14161436819) (lf 4094124083) (lf 16040927399) (lf 10469531676)) (node (lf 51129237069837) (lf 1876173) (lf 16443662549) (lf 133053390143546)) (node (lf 12282290311) (lf 62128917192777) (lf 3440927) (lf 12282290311))) (node (node (lf 11476787339) (lf 797232803100295312) (lf 999920078253867210) (lf 3449251)) (node (lf 5838659591) (lf 35738222026781) (lf 7315742763) (lf 12886237248)) (node (lf 8117414157133615939732) (lf 5973286921) (lf 1024091) (lf 917571)) (node (lf 58827831894059) (lf 1089990970819895442) (lf 3440943) (lf 58827831894059))) (node (node (lf 96216999387271) (lf 8929061900174174208146) (lf 139103053766869) (lf 105562780467216)) (node (lf 10330573028832560988180) (lf 139100906021021) (lf 68727060930667) (lf 102266258800686)) (node (lf 1335331) (lf 129207314768011) (lf 139104664527037) (lf 133055537627226)) (node (lf 7315234859) (lf 1540279456911474710) (lf 3375425) (lf 7315234859)))) (node (node (node (lf 4764917767) (lf 131403519221931) (lf 48934106603545) (lf 3277139)) (node (lf 7674638256168252833928) (lf 12282282134) (lf 1089999767986790562) (lf 10201333784)) (node (lf 6107389979) (lf 106115489988768) (lf 7718199347) (lf 12214730806)) (node (lf 30239724216359) (lf 22415016010) (lf 3547567) (lf 138554706460786))) (node (node (lf 110512261177481) (lf 62126769446953) (lf 51133398212635) (lf 3309929)) (node (lf 117108525703317) (lf 3959775259) (lf 130857454813382) (lf 10469810204)) (node (lf 10478164998020038606868) (lf 5839069255) (lf 16980549845) (lf 119859653066816)) (node (lf 3825541159) (lf 50033618231379) (lf 3178789) (lf 3825541159))) (node (node (lf 13624500363) (lf 92487031319405306755432466) (lf 999919527894007962) (lf 3309947)) (node (lf 100615582834823) (lf 35738221912093) (lf 131407546245291) (lf 14631067738)) (node (lf 19193348118) (lf 15638077641) (lf 942139) (lf 14362083414)) (node (lf 102815948431499) (lf 14564368595) (lf 3244337) (lf 102815948431499))) (node (node (lf 95667176464518) (lf 93091568025198314593337364) (lf 139103053766813) (lf 9664462864)) (node (lf 119307817394327) (lf 139101174472877) (lf 130307900154029) (lf 119858445107246)) (node (lf 1368227) (lf 6241755211) (lf 139104597409980) (lf 917600)) (node (lf 11879686315) (lf 119311441748167) (lf 3547567) (lf 11879686315))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906250925) (lf 122609976631495) (lf 3293509)) (node (lf 88520417992845) (lf 16443220149) (lf 1135028616763703452) (lf 133050571571216)) (node (lf 7969714099905612644488) (lf 9298023808194401697964) (lf 1958123) (lf 133052584837166)) (node (lf 1384611) (lf 6241755149) (lf 1949918) (lf 917605))) (node (node (lf 11208351879) (lf 1071953480082833550) (lf 12691760790363645214744) (lf 3211609)) (node (lf 12013707411) (lf 35737953558553) (lf 1908965) (lf 138548666662936)) (node (lf 120407060603019) (lf 680003) (lf 134156727894226) (lf 117660227125306)) (node (lf 11745435815) (lf 7583965261) (lf 3490065) (lf 11745435815))) (node (node (lf 2885787659) (lf 97318524526737) (lf 122610379350171) (lf 3457393)) (node (lf 1677910023) (lf 103366643826858) (lf 1908841) (lf 138548935098396)) (node (lf 86322065875085) (lf 13490512007) (lf 16376463576) (lf 12885819456)) (node (lf 11342766217) (lf 120410819158163) (lf 3326245) (lf 11342766217))) (node (node (lf 112710479093899) (lf 133603213615283) (lf 68725718605853) (lf 83572547584016)) (node (lf 819738705199775878) (lf 106115557187757) (lf 131407411765419) (lf 917539)) (node (lf 106113677893785) (lf 6107537483) (lf 2072701) (lf 133055269191766)) (node (lf 129205167022219) (lf 14564368533) (lf 3522871) (lf 129205167022219)))) (node (node (node (lf 1204363) (lf 8707709976289488486540) (lf 8191327264458147414166) (lf 3342667)) (node (lf 97317584773261) (lf 1396146674501828646) (lf 14967062742) (lf 95667712540696)) (node (lf 972865490711117960) (lf 35738222010417) (lf 1657386792527921232) (lf 12214362166)) (node (lf 1482921) (lf 13758980237) (lf 3227907) (lf 16912449637))) (node (node (lf 13356032135) (lf 35737416622121) (lf 119311441666201) (lf 3375457)) (node (lf 14161207443) (lf 11511025036863824265240) (lf 15638225095) (lf 100066027552796)) (node (lf 837755303000948874) (lf 1745097) (lf 2007157) (lf 15369453626)) (node (lf 100617059360903) (lf 6510223377) (lf 3522845) (lf 100617059360903))) (node (node (lf 11476770955) (lf 106114751766673) (lf 122610245066955) (lf 3309941)) (node (lf 3691175955) (lf 1548349) (lf 15638012073) (lf 12482723875)) (node (lf 121508719763613) (lf 5973286983) (lf 1900760) (lf 14630469699)) (node (lf 15637749897) (lf 133605361344659) (lf 3326247) (lf 15637749897))) (node (node (lf 918828891648401546) (lf 133603213598867) (lf 53332555702301) (lf 95667175669776)) (node (lf 963870385950048390) (lf 139100906021045) (lf 1062978719843958954) (lf 16912449571)) (node (lf 105563922071704) (lf 99740291233316286277107722) (lf 68726792364093) (lf 15369715802)) (node (lf 8633913990596238000266) (lf 48934106488855) (lf 3326265) (lf 8633913990596238000266)))) (node (node (node (lf 1105927) (lf 166029477404710) (lf 999917328870719638) (lf 3490127)) (node (lf 7674566190327676371080) (lf 12282380454) (lf 193520556802128) (lf 10201096216)) (node (lf 3959660571) (lf 106115557105825) (lf 1657386792259289136) (lf 12214640694)) (node (lf 1876149) (lf 15906480269) (lf 3449251) (lf 138554169589866))) (node (node (lf 110511187370119) (lf 35737416605713) (lf 977398781112287384) (lf 3514795)) (node (lf 29139004497941) (lf 4094124075) (lf 15637995687) (lf 117658213859356)) (node (lf 51131384569883) (lf 1876181) (lf 16443662517) (lf 138550948364346)) (node (lf 6715398561535624495238) (lf 62128917192721) (lf 3473695) (lf 6715398561535624495238))) (node (node (lf 13624270987) (lf 864788446778294416) (lf 999920078253867162) (lf 3162491)) (node (lf 5838921751) (lf 68723839311931) (lf 59930564976683) (lf 14362001443)) (node (lf 8117414157133615939724) (lf 14564270279) (lf 1024059) (lf 16241279043)) (node (lf 90068884532266470469812234) (lf 6241820755) (lf 3457327) (lf 90068884532266470469812234))) (node (node (lf 783705509597364358) (lf 1482805) (lf 121510733455517) (lf 9664225296)) (node (lf 88520954929301) (lf 106115557138589) (lf 110016382146554406048989228) (lf 105564793733166)) (node (lf 319523) (lf 119860459298954) (lf 139104664395965) (lf 138553095848026)) (node (lf 7315267629) (lf 1540279456911376406) (lf 3473729) (lf 7315267629)))) (node (node (node (lf 10134560903) (lf 131403519221927) (lf 53332287348809) (lf 3359063)) (node (lf 1812127763) (lf 100617260679318) (lf 860261) (lf 15369175064)) (node (lf 85232590957988797898440714) (lf 12953452704) (lf 134706483716307) (lf 133053121708086)) (node (lf 10846892702916925472774) (lf 22415016006) (lf 3383707) (lf 10846892702916925472774))) (node (node (lf 110512261243017) (lf 62125695639569) (lf 6241869851) (lf 3342697)) (node (lf 954862087250813074) (lf 103916399648939) (lf 130857454813350) (lf 15369207836)) (node (lf 10478164998020038606860) (lf 5839052807) (lf 16980549813) (lf 12885688384)) (node (lf 3825606697) (lf 63227757764691) (lf 3195173) (lf 3825606697))) (node (node (lf 7453250302387237781643) (lf 102816619602099) (lf 1810525) (lf 3342715)) (node (lf 118207768879239) (lf 68723839311917) (lf 130307900334283) (lf 1335392)) (node (lf 19193348118) (lf 15638143177) (lf 876635) (lf 14362124374)) (node (lf 129205167038635) (lf 14832804051) (lf 3277107) (lf 129205167038635))) (node (node (lf 95667109314694) (lf 12685058227) (lf 139103053717661) (lf 9664503824)) (node (lf 119307817394325) (lf 139101174472861) (lf 139104127393965) (lf 11677728814)) (node (lf 1400995) (lf 6241787981) (lf 139104597278908) (lf 16241279072)) (node (lf 12684992683) (lf 119311441748119) (lf 3178821) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 12684992653) (lf 122609976631447) (lf 3342661)) (node (lf 114908697059465) (lf 1499191) (lf 1135028616763637916) (lf 138548129792016)) (node (lf 972865490711134356) (lf 9298010295745849426076) (lf 16040943791) (lf 138550143057966)) (node (lf 1417379) (lf 14027432139) (lf 3162371) (lf 1876080))) (node (node (lf 13355835527) (lf 1071952929991475342) (lf 14564384981) (lf 3277145)) (node (lf 14161191059) (lf 31339772715033) (lf 1941733) (lf 10469269532)) (node (lf 120409073885339) (lf 696393) (lf 134156727894194) (lf 119859250413626)) (node (lf 100616656707719) (lf 6510223433) (lf 3424537) (lf 100616656707719))) (node (node (lf 2885902347) (lf 106114751783081) (lf 121510733439179) (lf 3482023)) (node (lf 3691192343) (lf 103366643826842) (lf 1621353596925313064) (lf 11678277678)) (node (lf 103914386186389) (lf 14430036103) (lf 1999080) (lf 133053792796736)) (node (lf 15637749927) (lf 133605361377491) (lf 3162407) (lf 15637749927))) (node (node (lf 95118293082253) (lf 102816619585683) (lf 68725987057749) (lf 85771570872336)) (node (lf 963853893275631750) (lf 106115557187741) (lf 1071986469458690250) (lf 1335408)) (node (lf 106113677893777) (lf 7181393995) (lf 8389501021) (lf 138552827412566)) (node (lf 6862972516324592599178) (lf 16443482325) (lf 3178809) (lf 6862972516324592599178)))) (node (node (node (lf 1335435) (lf 1433647) (lf 999917878962176150) (lf 3359055)) (node (lf 97317584773257) (lf 1396146674501828630) (lf 53332555800657) (lf 100065759117336)) (node (lf 1269787) (lf 175926223011896) (lf 1657386792527921200) (lf 117659958689846)) (node (lf 1876137) (lf 15906513101) (lf 3293443) (lf 16913309820))) (node (node (lf 7305658333200028598407) (lf 35737416622097) (lf 14564384921) (lf 3440993)) (node (lf 12013756563) (lf 11511056563710483300376) (lf 15638225063) (lf 102265050841116)) (node (lf 981870491076804746) (lf 1876169) (lf 13724904574675183108148) (lf 128655343566906)) (node (lf 12282355879) (lf 7583965201) (lf 3359007) (lf 12282355879))) (node (node (lf 13624254603) (lf 106114751733905) (lf 122610245066907) (lf 3342709)) (node (lf 5838659603) (lf 35738222026805) (lf 1925227) (lf 12483584058)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 1024115) (lf 786499)) (node (lf 1044931881915957384) (lf 981902380739747986) (lf 3162411) (lf 1044931881915957384))) (node (node (lf 918828892453707914) (lf 6863008549520194945170) (lf 68725987057693) (lf 100065222246416)) (node (lf 1253401) (lf 103916399599773) (lf 1071985919098699946) (lf 16912769148)) (node (lf 105563922071696) (lf 129207314784459) (lf 14020088509751603462204) (lf 128657491050586)) (node (lf 1417261) (lf 1540279456911474758) (lf 3277117) (lf 1417261)))) (node (node (node (lf 4764803079) (lf 166029410254886) (lf 1777753) (lf 3539279)) (node (lf 7674638247921714299016) (lf 12282380438) (lf 193520556769360) (lf 117657945423896)) (node (lf 6107144219) (lf 12953551024) (lf 1990771) (lf 15369420854)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 3482023) (lf 16241279088))) (node (node (lf 92919001391241) (lf 62126769446957) (lf 1794139) (lf 3539297)) (node (lf 86321931657363) (lf 4094124059) (lf 16040878247) (lf 119857237147676)) (node (lf 51131384569877) (lf 125358554317000) (lf 139104664576213) (lf 12885450816)) (node (lf 1384489) (lf 14027423944) (lf 3490079) (lf 1384489))) (node (node (lf 11476885643) (lf 1466419) (lf 999920078253801626) (lf 3187075)) (node (lf 100615582834835) (lf 35738221977629) (lf 7181262891) (lf 14362632278)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 942187) (lf 16912449603)) (node (lf 102816082665643) (lf 6241853525) (lf 3506479) (lf 102816082665643))) (node (node (lf 79174434898054) (lf 4094107701) (lf 139103053766861) (lf 117657408552976)) (node (lf 119307280507029) (lf 139101174472885) (lf 139104127639757) (lf 11677491246)) (node (lf 352291) (lf 128656552321162) (lf 139104127525053) (lf 1876064)) (node (lf 4094009357) (lf 1540278906820018198) (lf 3506497) (lf 4094009357)))) (node (node (node (lf 11208302727) (lf 792729753094504590) (lf 53332287348761) (lf 3424599)) (node (lf 5570224147) (lf 35737953558581) (lf 893029) (lf 128653061865496)) (node (lf 102814874558611) (lf 106115489988768) (lf 134706483716275) (lf 138550679928886)) (node (lf 10846928731713944436742) (lf 22414966854) (lf 3260681) (lf 10846928731713944436742))) (node (node (lf 900812294115631238) (lf 62126769446929) (lf 6107521051) (lf 3309933)) (node (lf 954862087519248530) (lf 103916399648923) (lf 127558517047462) (lf 128653330300956)) (node (lf 88521223397525) (lf 12027664485213765386246) (lf 16443416757) (lf 12885729344)) (node (lf 3825541129) (lf 102158438020455122562727954) (lf 3227941) (lf 3825541129))) (node (node (lf 86321394720907) (lf 100617462112403) (lf 53332555817045) (lf 3391869)) (node (lf 118209782161559) (lf 68723839311901) (lf 130307900334251) (lf 1335397)) (node (lf 2342938) (lf 14564270217) (lf 876603) (lf 15369683030)) (node (lf 102816082649227) (lf 16443416787) (lf 3375413) (lf 102816082649227))) (node (node (lf 1187857) (lf 12148170901) (lf 139103053652125) (lf 15369109520)) (node (lf 119307280490633) (lf 139100905971869) (lf 1135037413930598572) (lf 15369355310)) (node (lf 1466531) (lf 7315529805) (lf 139104060407996) (lf 16912449632)) (node (lf 11611234445) (lf 122610110881991) (lf 3195205) (lf 11611234445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7633d82330df9 0x1e7e119823f0de9 0x1e7c33682310ce5 0x1e861d583988f3f) (w 0x17cc3d1c6630b5d 0x174e32985d28f4b 0x17e23d3c6630be5 0x16642fb45f98b36)) (q (w 0x12ea3d4c5b70626 0x10b419b47ab8932 0x1eb633185d0885b 0x5843d7c7a30c59) (w 0x1e9e3d385d08f63 0xcda3d9c6630c85 0x166c2dc47b5872e 0x16923dcc15f0f6f))) (q (q (w 0x78411345a58c6a 0x1ef60e882c88f77 0x17440af8213021e 0xa5a2cec59d0b5e) (w 0x6b414d45af84d2 0x43c16445d181b6 0x1f0611883128f7f 0x1f0e3b884630d81)) (q (w 0x1f162ea86470b69 0x104a3e3c3b5092d 0x157c39347c981ba 0x46c0af47cb8aba) (w 0x1f3e0e982128f9b 0x1f460bf826d0025 0x1f4e111805509d5 0x5823eac7c502bd)))) (q (q (q (w 0x8042bd47d7818e 0x6bc25e47d983fa 0x1f76217854c8fb7 0x5823efc5310a51) (w 0x1f8e18887e18f4a 0x1f963a482e70e69 0x1f9417e82f30e41 0x1f9e36b80128fcb)) (q (w 0x17dc3f4c6350c65 0x184e32386128fd7 0x175c30ac6350c29 0x16562ca85e28fdb) (w 0x56c3f7c7af0929 0x484092801282b7 0x1c9c2a987348fe3 0x1ca4179877e8fe7))) (q (q (w 0x1b3c3f887268feb 0x1b6e36d80128fe3 0x1fc4093811f0246 0x1fde37780128fe3) (w 0x4a369c6d30025 0x1b3c00946dd8dba 0xca42c986068d9f 0x10a421647f98b8a)) (q (w 0x10b61e3840a8853 0x17822eac5970ba9 0x1fee2f985e18cc6 0x1ff625384a90af1) (w 0x16cc30fc6530c3d 0x1872400c3f50fff 0x16542d9461d8cc6 0x201605480ec9007))))) (q (q (q (q (w 0x1762365c6cb0025 0x11dc19b459b8b36 0x201e30e862c8bb3 0x16da32fc6610cbd) (w 0x10bc2a445998b32 0x20260e381968b6f 0x60c2f486590b79 0xb8c12381968bd3)) (q (w 0x1c943af86d70df2 0x90c0cb480b8406 0x1d7c36b8196901b 0x203e2fe83288daf) (w 0x204625384a90af5 0x1bbe3c786ef032d 0x164e0c185930b89 0x15222e2c051044d))) (q (q (w 0x91c40648138a62 0xc5c0fd82c4901b 0x14d4404481585ca 0x5ec2a4854d0952) (w 0x128c25485269013 0x206617482c6902f 0x206e16380570589 0x85440ec7ad0c59)) (q (w 0xc42410c495103f 0x77c36e48238fd6 0x78411048258dfa 0x20a60f084ea904f) (w 0x1a82415c5310a4d 0x1264274482d8a2a 0x198e331860e905f 0x14c42a248318c5a)))) (q (q (q (w 0x20d630985b49067 0x174c2f14837873a 0x5ec0bf82948ba7 0x20e613e82948bc7) (w 0x1dba41dc80102c1 0x1f2e3e5872f0ac2 0x178c0d788391019 0x6bc28484c08bc7)) (q (w 0x20f60d78226901b 0x20fe16a82d30d89 0x210636182d30e65 0xab23d4c7a902c1) (w 0x171416445e98bd2 0x4a2e2c58303be 0x9fc05f48438d8e 0x211e23c8150908b))) (q (q (w 0x212635c81170ed1 0x212e25184a90a49 0x213610a87c502c1 0x213e171825d0589) (w 0x214625284a90a8d 0x214e06b8267052d 0x126a42ac5970c89 0x1da242bc05909d6)) (q (w 0x119635c877f08ca 0x21660fe820909d5 0x24a42dc22f0625 0x103242ec04d00a6) (w 0x174c10b440d8852 0x217e32b85868ba7 0x21860c180050b76 0x218e10987a70621)))))) (q (q (q (q (q (w 0x161e2c485870009 0x1ef20f6c1fb03d9 0x1642774589859a 0x1ecc307486580ae) (w 0x165e2cb85f48c1f 0x19123d9c3e70905 0x11cc2ec45978b2e 0xa3a322c4530bb3)) (q (w 0x219e18787fb8ff6 0x15e2434c12908a9 0x88a435c57f050a 0xf42436c1fd0406) (w 0x13c42bf486f87be 0x186632b861890e3 0x15f2305c6570c15 0x14ec2be487385d2))) (q (q (w 0x21de114851290eb 0x21e6381822f0d05 0x21e243dc20f0462 0xf1c22d48798f3e) (w 0xa4016841490fb 0x22061f0833690ff 0x1532441c2570595 0x72c2a64885898a)) (q (w 0x22262ea8212910f 0x17f2345c68b0025 0x17f6194800510be 0xa720c2c1850025) (w 0x9a4165485f84d2 0x223617282c89117 0xc623fcc7f90305 0x15e2447c31d0406)))) (q (q (q (w 0x13342a2489187c6 0x15d414283089127 0x63c01d8336912b 0x22661aa8348912f) (w 0x121a411c8230925 0x1922242c4850662 0xdbc22b44878c6a 0x10a43e4463588ee)) (q (w 0x226e1f385248f93 0x151244ec41f0925 0x103a44fc4cd0856 0x20ba450c41506aa) (w 0x1ffc1f9482f8a0a 0x1ebc24948a382ba 0x1174453c15d114b 0x1152454c453021e))) (q (q (w 0x572455c45b0712 0x9a429548ad8192 0xd941b485fc915f 0x17f6104857886d3) (w 0x1154229805906ed 0xa3c40181609163 0x22d616f830e9167 0xfd4403c807092d)) (q (w 0x22e60b28318916f 0x22ee14082850589 0x57c45ec7af092d 0x2002460c3ad117f) (w 0x200645680c9083e 0x18ca461c4f709cd 0x9a42934487890e 0xe6641883988c67))))) (q (q (q (q (w 0x200c14748c5892e 0xfcc3ff81609007 0x232645e815c918f 0xc72465c3ab0a19) (w 0xeac38148cd849e 0x1aae0ab86aa919f 0xa6a468c5330a49 0xb9c45c48d3834e)) (q (w 0x181e303832891ab 0x43c0ae48d78746 0x236e17e88b891b3 0x1f4246ec49911a1) (w 0x340f348df83ca 0x1ebc0ae48e184de 0x18dc2fc88b491c7 0x17962fd85e491cb))) (q (q (w 0x239e205802b081d 0x23a628684870921 0xeac3d0860f0a19 0x23ae20b854c8c1f) (w 0x12543d7c7af02bd 0x23be1d5851291db 0xb40d488df11c1 0x65c26584bb097a)) (q (w 0x149429584ef0502 0xe2c27d84990a0a 0x1bfc36388dd066e 0xeac40383ee91c3) (w 0x23c606a815c900f 0x18be317861f07e5 0x1532479c5050b09 0x13ec0cb48f58996)))) (q (q (q (w 0x23de1ef8535066e 0x12f247cc8f50a92 0x149a47dc4cb0352 0x152247ec53504c2) (w 0x13dc298833707b6 0x23e620b88f891ff 0x124a300c6010651 0x154c38349018c5a)) (q (w 0x1bfc47088ff1207 0x9fc13e86aa920b 0x23dc0cb846f0a4e 0x12ec26284cb11d2) (w 0xee427888070672 0x23fc38385050932 0xeac36386ff11c2 0x1bf427d839511f2))) (q (q (w 0xf0c22086f9066e 0x241437d844f078e 0x238437f86c711e6 0xb41a446ab8e06) (w 0x238625d8807897a 0xca247bc5310af1 0x16e40b046058c0a 0x12522dcc5fb0182)) (q (w 0xe6a418c39b1062 0x4ac22d44398872 0x2396472849291f3 0x13a4273805b06e9) (w 0x241630a839c91ff 0x79a483c2e7058d 0x240a484c2bd03fa 0x14ac02d89090afe))))))) (q (q (q (q (q (q (w 0x1bec1c486c7105e 0x1bfc46e833706de 0x1414355849909ce 0x242608782ca8d8f) (w 0xc4a485c3390739 0xa414a490d854a 0x20dc0af490f852e 0x21160528844906f)) (q (w 0x6d2139c17f04e5 0x12a42a041b582f6 0x126e0c0849a8a83 0x79a138c17f04e1) (w 0x5f40f441e782fa 0x7ae0be81ea83d3 0x1402137c17f04dd 0x129c2814501894e))) (q (q (w 0x13fe25384fe8a07 0x21e243ec48b10f9 0x5f40f648798616 0xcfe190833e83db) (w 0x7521b6c32306d9 0x127426341d582ee 0x14be250852e898f 0x13d212dc17904b5)) (q (w 0xc941df44f5893e 0x67e0ba819e877f 0x234a0cec1750339 0x60442b48d381b6) (w 0xda6191836890af 0x122c7c58f0009 0x162c00245918b22 0x162c680048b17)))) (q (q (q (w 0x60a2c6c5bb0305 0x16fc0c145bb8b7a 0x16fe2e081828b7b 0x9ea0c1c5c30305) (w 0x17fc194427b8bbe 0xca630183288b83 0x158a2e1c65b0ac5 0x19542b145df8cba)) (q (w 0x16ae33085aa8ac7 0x168a2d3c6530b4d 0x17ec2d645a38c8e 0x171e32b85c68b5b) (w 0x158a2e7c6570b9d 0x19642c545638cae 0x16ee32c85ba8b17 0x122e0c6590b81))) (q (q (w 0x19442de40058ca2 0x17ee32886008b7b 0x16fa2cfc6410b3d 0x190419445bf8c82) (w 0x163e315858e8653 0x16822ffc62b0c09 0x17c42e645a18be2 0x17b62f885ec8b9b)) (q (w 0x4a2c8c5f10b21 0x624009417b82f6 0x6060c080128313 0x4a0b9c1730025) (w 0x5fc009417d82fa 0x61e0c3801282ff 0x4a2f8c6df0025 0x1b9c00946018dd6))))) (q (q (q (q (w 0x181635480128c07 0x4a315c6e30025 0x2c0cb40138cd6 0x3e00781968017) (w 0x126a008c011032d 0x15c42b41978946 0x3c005817e8937 0x191e02b81ea8c83)) (q (w 0xb2c16381fd03d5 0x194e00680b10ca3 0x14aa32ac3dd1135 0x57a32bc52707be) (w 0x196e1cf8659906a 0x19762be82090a01 0x58406980cf0b21 0x19ae16e85928cc3))) (q (q (w 0x1aa616a85970621 0xf3a36fc8550a25 0x2cc1e746e3815a 0x4400588428dcf) (w 0x66426046eb801e 0x19641cd4857898a 0xa5244dc3af0cb3 0xba42bf4911895e)) (q (w 0x245606488a29227 0x21da48bc3470829 0xf7c2be487789e2 0x246e179857c9233) (w 0x13bc48ec2010a05 0x24860608412923f 0x1432491c0cb07e5 0x5ea492c57909e2)))) (q (q (q (w 0x17fc31d4927804a 0x13d42ff863e8c77 0xc64101825289eb 0x19742bc463f863a) (w 0x14ec2bc465d8a76 0xc4c2cb85149253 0x24ae12b82c68b2f 0xe6a375c6ff0dd5)) (q (w 0x11fc19b492d8756 0x24be2bf847d88fa 0xb1a448c3e11121 0xd0425d49318502) (w 0x1eae28287aa9267 0x18b449ac6630735 0x24e624c84e6926f 0xf04292493b8a0a))) (q (q (w 0x14e4293493d8a6e 0x25060d4829a927f 0xfbc1fa809f077d 0xfbe1c58376813f) (w 0x1bfc19b83c30d8d 0x17ec31484709287 0x17ee17a800e88e3 0x18f2314c10f02bd)) (q (w 0xdbc4a149458b26 0x25260208586928f 0x252e095837308b1 0xb2426284df0975) (w 0x253627885770a1a 0x140a4a7c3630735 0x1aac10089518656 0x141424c893909de)))))) (q (q (q (q (q (w 0x130c1ab84bc92a7 0xb2c17881ea92ab 0x256617482c892af 0x208a317c62f0925) (w 0x11bc249495b85a6 0x24e41c488fe92bb 0x9f4138495f8932 0x258e16582c912c3)) (q (w 0xf424b2c1230591 0x194a4b3c4570162 0x77416446538166 0x115a4b5c2e512d3) (w 0xddc22b496d86c6 0x25c6134829492df 0x25ce23c8475066d 0x139c27783911239))) (q (q (w 0x182e305880e923b 0x131a4bac3430825 0xb40da463b8c76 0x125a016c4bd0976) (w 0x105c2a44977882e 0x10ac213833692f3 0x24ce264893292f7 0x25f625d835511c1)) (q (w 0x25fe2198431066d 0x1a3408780c91191 0x105c1ed843108b2 0x260e3f484969303) (w 0x114a4c2c4c90a99 0x21642bf496792ce 0x122c479498789f2 0x262e1f6839c9313)))) (q (q (q (w 0x24924bbc3ab12ed 0x151a492c4c50a86 0xdbc461498d8a7a 0x13e4178857e9187) (w 0x14f4176857c931f 0x264447a86ea9323 0x26142ec4993931e 0x9c24c9c6ff1326)) (q (w 0xb144cac2c9015e 0x1bcc4c986fa932f 0x1c1c2ab87010ab6 0x1efa4c9c7050a9e) (w 0x3242a388c90ae6 0x260419b84330d1a 0x1bfc27b84dd09be 0x263c37584cb082e))) (q (q (w 0xa5c37844dd9322 0xf441f980ad01aa 0xb0415e84590772 0x198c30e894f09d6) (w 0x15fc44884970c5a 0x1c0c4be83ab09ba 0x1bac20b85050996 0x137637c8991131e)) (q (w 0x13723dfc0c9116d 0x77427544dd9312 0x23cc4a686eb0886 0xa44378898d0352) (w 0x146c28284c10332 0x187442a83f311b2 0x18c406487b70bca 0x1a3437c86370c5a))))) (q (q (q (q (w 0xd7421584910e06 0x176446783550866 0x264c20b84dd08ba 0x155c38386f30e02) (w 0x1bfc37e854f0ab6 0x125226ec6fb0e0a 0x1564382468d8756 0x12d420844dd89ba)) (q (w 0x152414d83df0dd7 0xb1a378c0df0a9a 0x1502379c2eb04ba 0xc042bf4891850a) (w 0x1aa428a48cf89f2 0x236627e857e8d53 0x14344a6c9830c91 0x260e1ff84ba9303))) (q (q (w 0x1b1a4c9c36f1275 0x14141aa897d07f6 0x15221fdc7ab0932 0x251c4a946c78a6a) (w 0xf3429549478992 0x1aac4af88f692a7 0x23da4ccc5050992 0x1bfc355899b8bb2)) (q (w 0x267e2648544933b 0x5724d0c4f10af5 0xe2c22949a3818e 0x11dc47b49a58722) (w 0xeac27888e8934f 0xd742ec870311ee 0x151c20b86ff098a 0x23a61d588c88dff)))) (q (q (q (w 0x36c4d4c1b30535 0x122c4d2897a9357 0x253449249a5878e 0x151c20b87030756) (w 0xac28f84c28e07 0x26b613482c6924b 0x1c024d7c3fb09b9 0x264c4a149b18aa2)) (q (w 0xd744d886fb0d56 0x14a2355c4dd0aa6 0x26ba4a1c53504ca 0x1aae38389b10d56) (w 0x1374355899907f5 0xd741fd4993886e 0x1aac4c986fb133a 0x157438043fb89ba))) (q (q (w 0x26944d343fb87f6 0x1bfc37e499392f6 0x1bec26e86ab0a62 0x117438143fb87f6) (w 0x1aac29886fd07f6 0x251c37d43fb89ba 0x1bfe19c87aa8d57 0x1c1c2a886ab0e01)) (q (w 0x13741fd89030a9a 0x15ec17984828d57 0x1aaa381c53111ee 0xfee26e83fb1026) (w 0x137629286e70a4d 0x248a355c2e5062d 0x197419b46e7883e 0x176449483368cbb)))))))) (q (q (q (q (q (q (q (w 0x57c08986609207 0x248e24385128cc3 0x120a494c97308ad 0x8ec2c94947865a) (w 0x3540b04237846e 0x1314114850e8477 0xc624ccc547062e 0x1934297499d82ce)) (q (w 0xe24440464d8bfe 0x269626284c09103 0x116a4d3c3c111a1 0xb2a4d7c3cd0252) (w 0x132c2a349b184da 0x26d624385149367 0x15224dbc3b50f8e 0x31c45949b98a7a))) (q (q (w 0x26f6102857a9377 0x15024dfc229062d 0x270e2a389c187c6 0x1b24e2c2850a8d) (w 0x131428a49c7871a 0xa4056817a9393 0x27360d882249397 0x7562c685cf03a9)) (q (w 0x1c622e7c1e50591 0x74410949cf8aba 0x239623788e493a3 0x274e16f846f1045) (w 0xb2a4eac6370929 0x126427749d783c2 0x276e2aa870893b3 0x16324eec5510e31)))) (q (q (q (w 0x60a4efc22b045a 0xb2a4f0c22b045a 0x1b2a4f1c2c904fa 0x279638b8011001e) (w 0x27924f3c1270591 0x43c46049e58016 0xf6c29249e988b2 0x71c11049eb87c6)) (q (w 0x27be039822493db 0x27aa4f8c1e10591 0xf6c1e749f38932 0x27de13e857c93eb) (w 0x7b611281ed044d 0x27e622b80b108a5 0x12f241dc0c91075 0xf6c37149fb834a))) (q (q (w 0x27f613282c48dc7 0x13bc274838b06e9 0x279638b89e493ff 0x2806179811f02a5) (w 0x15fa501c2f50631 0x126448f4a05840a 0xd7419b491f9272 0x126428289f312fa)) (q (w 0x1b2c3e889529273 0x99429a852692a7 0x281e0d2822093e7 0x282617282e313c9) (w 0x282e16480af0589 0x1df2506c11702bd 0x15542a7872904d2 0x28462ec8454941f))))) (q (q (q (q (w 0x852509c1990985 0x285e2cd8a158332 0x115250cc28104e1 0x5fa50dc33707c2) (w 0xa041374a1d8156 0x14aa50fc52b0a4a 0xa042954a21878e 0x2182511c3c70a4a)) (q (w 0x9bc295486183e2 0x258a511c3c71446 0x22ac50d4a2583be 0x289e0d7829a9437) (w 0x28a60be817b044d 0x12ec26181c70369 0x28b61a384c29457 0x120a517c341066d))) (q (q (w 0x15f42bd8a318722 0xa440e888829467 0x2436118890c9107 0x104a3d3c7a70421) (w 0x2242209c35d06ae 0x8242814a358aea 0x9401384c2946f 0x103c1a08a1a9473)) (q (w 0x255c1634a1b882a 0xf441ee845692af 0x24645084a3b91f2 0x84248cc32d08e6) (w 0x13ac3b74a3d8332 0x29062988632947f 0x9f427682bd04dd 0x13dc2bc857b0712)))) (q (q (q (w 0x111c15e84ec9487 0x151a276c5790af6 0x2cc521833706ba 0x27ac29885270a4a) (w 0x9bc2768702948b 0x27ac5228195094e 0x149c29280b31486 0x13b629885490a62)) (q (w 0x1c0e274838b09dd 0x2602521c3af0a29 0xc7418449818756 0x24dc24b4a4582a2) (w 0x3541f949378756 0x1cc408a86c0948f 0x1ca408a86b89493 0x1dfa525ca491302))) (q (q (w 0x293e3948a4d8aaa 0x1d8c52387ff11e1 0x13145258a4f1302 0x1c6c4c087128fff) (w 0x99413f81570ffe 0x1314265864104fa 0x129c278839509f6 0x110449d891f12fa)) (q (w 0xfe426e844d089e 0xee427688f30a0a 0x105c29385250166 0x31c3d447ff93d6) (w 0x1ffe3ff8548923f 0xb22525c0d51165 0x28de38184e9146e 0x2946342824b0e8d)))))) (q (q (q (q (q (w 0x1e2c007800b0c01 0x13c422e891294a7 0x91c121864094ab 0x3c00586ce94af) (w 0x5ec1104a598e5a 0x296e007800b02fa 0x249a458c5831161 0x249e111822100a2)) (q (w 0x249a52cc01114b1 0x4452d4a5d9416 0x297652e82c894b7 0x112622483dd07a5) (w 0x2c00780110da5 0x36c14e4a5f8e82 0x7f41634a61835a 0x2cc22d4a638596))) (q (q (w 0x299e4aa834894cb 0x130a534c4990979 0x9c41624a6b8672 0x29be178899694db) (w 0x15ec538c3910a01 0x8042804a738afa 0x29de27c84e894eb 0x21b60eb886d0591)) (q (w 0x29e623084630d89 0x29ee39484630d5d 0xdda53ec3670735 0x130253fc45b1156) (w 0x11bc3ba4a818a0a 0x244a541ca790d6e 0x14c42bd4a858402 0x2a261718318950f)))) (q (q (q (w 0x15f42bd81e114e1 0x2a2e17682c494e3 0x11923ddc5070f75 0x239c07244659506) (w 0x28e44e64a83881e 0x2a360d189ee939b 0x9240d18073043d 0xe3c1ad83b6843f)) (q (w 0x8c0148224951f 0xa5450e85831523 0x17642414a938536 0x22ec02b82c6952b) (w 0x279a54bc281050a 0xba418b49e785e6 0xd4c00b80309533 0xeb40418497073a))) (q (q (w 0x14f4176857a802f 0x2a6e09384548063 0x12f254ec2ff0af9 0x1fb410a4a9f8996) (w 0x2a8e22e857e9543 0x9ca552c4c9066d 0x2a9e14085210166 0x25a554c2810529)) (q (w 0x107c34f4aab86c2 0x107c3be4aad8ef2 0xbec18b4aaf8d46 0x14c1104ab18486) (w 0xa5405582729567 0x141c2c24ab58536 0x78e0f187d2956f 0x1b23e9cab30449))))) (q (q (q (q (w 0x5642bf804b072a 0x71c1124ab382a6 0x69452d4ab98396 0x10d42a24abb8946) (w 0xcbc2548335094a 0xb240ef8a1c957b 0x14242c24abf858e 0xc8419d863a9583)) (q (w 0x21c4289463b893a 0x2a7629c8a9c90e3 0x1c6a561c3b50e35 0x13c0374ac58756) (w 0x2b2608a86ac958f 0x43229fc53f066d 0x10d2565c97f0172 0x1b8a566c32b0662))) (q (q (w 0xf9c51a46e387fa 0x11260588448946b 0x10b2027c04f138d 0x141c414442d8916) (w 0x190600886409053 0x126a4e3c509140d 0x141c0f1449b8946 0x1286250864c83c7)) (q (w 0x2462326c41f0f7d 0x65456547bf866a 0x1bc621386f09233 0x1e603c800700f5) (w 0x1ee074800901d5 0x257a074c00d1449 0x122c50d40eb8a0a 0x281e3968a5892bf)))) (q (q (q (w 0x201a41ec5091079 0xc5a403c7ab0932 0xeb43434a2585ee 0x2b2e1d6866694b3) (w 0xccc47fc4a711fd 0x2b462aa8766959f 0x1a0a569c00f02f5 0x16c0f34ad5875a)) (q (w 0x131a56bc4e909ce 0x12dc2934945928a 0x2b6e0e18ab495b3 0xa5a56ec3af0cf5) (w 0xa5256fc5470502 0x2b8e1308ae1835e 0x2b9627487030a05 0x130a514c0111451))) (q (q (w 0x2a40974a6794ce 0x1be1ca806e95cf 0xb1a574c0a9058d 0x64442786478c8e) (w 0x37c14b4aeb85c6 0x2bbe245858495db 0x602578c2010589 0x128c005800f0022)) (q (w 0x2bd612e864095e7 0x1aaa57bc01102f5 0xf7c2a04af98486 0x2bf61d7868495f7) (w 0xc5a2f7c5bf0bdd 0x1640974aff848e 0xb1a580ca0b0592 0x2972532c12914ca))))))) (q (q (q (q (q (q (w 0x248a581c1e10a0e 0xf1c2924923876a 0x2c1e1e388e6960b 0x44608981110b21) (w 0x2bd2584c12708ad 0x2c2e16582c905de 0x13aa586c073044d 0x93c57a4b0f8a0a)) (q (w 0x9a41624b11849a 0x2c5657a890e9627 0x9a44b88029052d 0x2c6657a8296962f) (w 0x39a58dc029034e 0x13145214b1d8806 0x2c862258b00963f 0x2c8e29d83e10a91))) (q (q (w 0xa6a592c0db0211 0x1532012c0250046 0x15021adc35b06b2 0x89a593c26904ba) (w 0x80c3e94b29835a 0x2b9410284e89657 0xa6c0d48af4965b 0x6a45334b2f852e)) (q (w 0x3ec20080e69663 0x72c0e1854d0536 0xb1c18b831915ea 0x270e4e1854c9667) (w 0x249a59ac247138d 0x132c4e14b378252 0x2cd60f08b349673 0xd2259dc2ed058d)))) (q (q (q (w 0x16c43e4b3d8916 0x443454b3f80ae 0x1a74005869d001e 0x17f62fe857c8d17) (w 0x1fe24e6c5831399 0x12541c281f7037e 0x20404183110626 0x10642d185f30c5a)) (q (w 0x23042da87a3083a 0x1fe25a0c3ad02be 0x7dc0df83530832 0xc4c24b8495070a) (w 0x18b404080830622 0x16d43d185a30be6 0x3c005862a8107 0xa6a0dfc7830022))) (q (q (w 0x75c50541f78342 0x44005817c86a7 0x97e12f82949687 0x2d1614d80db02d5) (w 0x57c3e681150d6d 0x2d262988546968f 0xb125a5c3670ed1 0xba42bd4b4d85d2)) (q (w 0x2d460598a7e969f 0x2d4e2ad85570e5d 0x2d5606a80c70d2d 0x181436e84630db5) (w 0x2d5e00780110016 0x3c008800b0db9 0x1a44064872496b3 0x1a3c064870e96b7))))) (q (q (q (q (w 0x1f143e64b5596aa 0x3c0094b5d8426 0x2d663bb8b5896bf 0xc6240ec81d0425) (w 0x445294b6185ee 0x84c3f6839a96c7 0x122c1e38a1a8fdb 0xd5c1ae842c9437)) (q (w 0x1954256842c86af 0x21f41ab83371102 0xf1c24584551156 0x2d9e3d8868c96cb) (w 0x2c4a53bc1dd14ed 0x8c41884b6983ba 0x2db6152830e96d7 0x2dbe10f824516b1))) (q (q (w 0x140a5b8cb1b0535 0x2ba40bd4395872a 0xa5c0148285152e 0x1dea5b9c281052a) (w 0x8a44264b758462 0x17544e84b77862e 0x2de65ba821293a3 0x1d6a5bdc22f0f51)) (q (w 0x15125bec48b01aa 0x1d122a2c4a9094a 0x9423cfc87b0f3e 0x21ee04c80950392) (w 0x24325bfc2690a51 0x7aa3fdc2a50ff6 0xc6a271c50909c6 0x68c112431b849a)))) (q (q (q (w 0x2e060e98b5c8347 0x17fa5c1c1e114b9 0xb643354b8588ce 0x2c564698b148cd7) (w 0x2e1e12282490dad 0x2e2623584670c0d 0x1d8a5c2c46b1709 0x7044a24b8b8462)) (q (w 0x2e3e05d83d0971b 0xecc2868351092d 0x130c0158a669723 0x144c2b384949727) (w 0x17dc3f485f510aa 0x130c51c8348972b 0x43c3d74a3992aa 0x182419f4b97892a))) (q (q (w 0x11bc35a4b998b22 0x2e761e685289737 0x126454fc1a5153d 0x2e8636b8b9f8a0e) (w 0xf3a5d1c23f1485 0xa421e7c52b0cae 0xbd445c46578332 0x2e9e0b3831c974b)) (q (w 0x1e8c5d4c62d0d19 0x161e06885869757 0x15f25d6c7a302c1 0x8145434baf8a62) (w 0x12542788aa29763 0x21543f48aa38a26 0x23da5d9c5f50bee 0x15843ac4bb589e2)))))) (q (q (q (q (q (w 0x1e8c0af4bb788f6 0x11042944bb98be6 0x17cc3d189a29777 0x14c45db857c977b) (w 0x2efe2658b48976f 0x1c945e0c55b0ec9 0x2f1608a815e9787 0x2a1a5e3c3ab02b5)) (q (w 0x156c3b0876509f2 0x2b443924bc98abe 0x2f2e144816095a3 0x161a5e6c97d11e9) (w 0x13dc4cd4587819a 0x13b25e7c43312fe 0x1d843b284ed8932 0x15f25e8c55f0ab6))) (q (q (w 0x2f443924bd38bb2 0x2cc1374bd195a2 0x2f5e0b4831e97ab 0x2f665408197097d) (w 0x1d8a5edc7c50425 0x18942124bdd8d1a 0x81427545c18b82 0x285414d462583f6)) (q (w 0x17cc06087ad142b 0x1f8a5efc3110fc6 0x2a4450e4be18182 0x6bc51382950fa6) (w 0x2a4e3e98a929523 0x110c1c481e306e9 0x13ac54388f70406 0x11f20f1c4f903b2)))) (q (q (q (w 0x204c5a48baf06ba 0x2b8c0f18ba097c7 0x11f454a41e38b0a 0x15ec2be84f71646) (w 0x263429e827d0992 0x6bc57081e3156a 0x22120f1cbd10ebe 0x26dc33b4a95882e)) (q (w 0x2d245c38417098a 0x26de1148ae31026 0x2a444db81971725 0x1d8c0f181af144e) (w 0x2b443ad8bd10df2 0x26de01c810883c7 0x24fe24c8261127d 0x218a571c0c10211))) (q (q (w 0x11745da4b9383a6 0x105c26288230a1e 0x20ba5d0c8131692 0x21545d04bb583fa) (w 0x2e8616683110bea 0x23d25f2c3ab092d 0x2e845e04be792ee 0x2b440f187630462)) (q (w 0x2e8639287390eb6 0x2fa635a81150e49 0x126449f88fb0dad 0x2fb620b88f497d7) (w 0x2fac5e04bef8926 0x21d25e0c72517a2 0x2f0243ac33708fa 0x2b443928ba11792))))) (q (q (q (q (w 0x2f061d585149743 0x1d8411882cd1725 0x8c45c94bc98e4a 0x2fae39287611727) (w 0x105c2c084f11301 0x1314264854908fa 0x23ec36b898d0a7a 0xb4c35a8bb7032e)) (q (w 0x1d8c5e4875f17d6 0x1606392875b17a2 0x24ba5f5c97d0a99 0x24be3af8beb0992) (w 0xc4c2878b911719 0x1eb43f485f30c86 0x255443a4b8d8bae 0x13f45c682110332))) (q (q (w 0x2edc0cb892f09e2 0x2e4c16982cf0d6a 0x74c5e4858103de 0x1d8c1188ba10ec2) (w 0x1b543af875d03c6 0x2b4439c875b0e4a 0x1324219854c83c7 0x160628481e28423)) (q (w 0xb343b1823110c5 0x1c942c086f903a6 0x1ce40f185050ec2 0x24be442851490eb) (w 0x2e345c8ca3d1569 0x15fc2be84f10a7a 0x166c5c84b8d8462 0x1a342648637131a)))) (q (q (q (w 0x2f8c5c6845d08fa 0xb4416982cf0d6a 0x8c41d58bb30622 0x1be40e988750ec6) (w 0x1d7428287610b02 0x2f4439286d50ebe 0x78c56887390eb6 0xb464a784ea83c7)) (q (w 0x2ad22c0c1a11569 0x30414d48758a7a 0x259a5c6c1610332 0xc125c8c53b09b2) (w 0x8bc1094b938172 0x154c3b74ba18e92 0x153c3b94bb78aa2 0x2fc64ee871e9793))) (q (q (w 0xa7c15182350305 0x20a5f9c30f0622 0xb7416c85930472 0x12545c48b8517e6) (w 0x8ec3d1862d0be6 0xc442c482128473 0x2fd63d884968b13 0x2fde58581d715e9)) (q (w 0xb2414d81d11479 0x584166810f0182 0x166c3db831102be 0x2fe61178a3d8bf2) (w 0x25925fdc1ad1525 0x153c3a3496583be 0x2ffe1f5848c97fb 0x153c06085af0d09))))))))) (q (q (q (q (q (q (q (q (w 0x300631b87b702c2 0x125c601c3ab0d05 0x5ec14e4c019802 0x2bd4008800b001e) (w 0x301e0ff8156980b 0xc22604c2ef1616 0x302e16382cb03fa 0x1600285a90239)) (q (w 0x18dc08ec7b70475 0x11bc606c4930b53 0x15bc2a7852e981f 0x164c2ff864f06fe) (w 0x8ac151829f13c2 0x5843e282168a5f 0x66406081d10c9f 0xa5414b82cb0f8b))) (q (q (w 0xc242e786009823 0xb222e7c18b11a6 0x30561048c138402 0xc2442c83730919) (w 0x124a60bc1e50592 0x155c3ca47af8f5e 0x306e0d482949833 0x36c412cc111049)) (q (w 0x307642982cb052e 0x1c6a561cac30cdd 0xfda60fc66f047e 0xa42610c321064a) (w 0xfea611c17902ea 0x2e541884c2583c2 0x307e5618c1f0e36 0x8bc4314c278476)))) (q (q (q (w 0x19bc38c81e107f6 0x8bc1fd4c2983a2 0x19f63c0867d03c2 0x2784612cc250d01) (w 0x18641df800317e6 0x119c1a58b85101e 0x291c1fa849708d6 0xa7c06a8c210926)) (q (w 0xe188867d061e 0x7d4285837f09e9 0x30921dfc56f092a 0x164a11ac22b046a) (w 0xefc5c482351846 0x107420c85490a5a 0xa7c33e8003082e 0x3084188830f037a))) (q (q (w 0x165430f85f30c5a 0x16c42d987a30cbe 0x153c61480d5184e 0xb1c16685510aa6) (w 0x88443c41bd8596 0x153c2a985510006 0x8e2001c3110452 0x19f43408791076a)) (q (w 0x107443c822103c2 0x6640ba82290006 0x18b41488c210622 0x1e8c2ca861f0be6) (w 0x8ec06a85510b66 0x8bc3f1400384ae 0x6f40018c1e846b 0x10c41e8845889eb))))) (q (q (q (q (w 0x55c3b98549009e 0x2e4132828104c6 0x2b52027c19105d6 0x105c2a684c50a1e) (w 0xa3c24a8493061a 0x1e8c2ca88550c5a 0x8ec285c5b30b6a 0x17e442d467d81aa)) (q (w 0x17ac31b83fb055a 0x1c642df849503c2 0x1c54364866f1586 0x8ea33ec1b70cfa) (w 0x2fce1178ad597b6 0x7741fd86810e32 0x74433e864103ae 0xb642b585690592))) (q (q (w 0x13c27a82cd05ba 0xfac2a885530a9e 0x6f412b885101de 0x1e8c20b8900809f) (w 0x24060b1804e837b 0x307e3b78499079d 0xc2b585690a15 0x1dcc60f825701aa)) (q (w 0xfac2a885530a9e 0x43c4788127023e 0x154c388400382c6 0xe48081270006) (w 0x142e06a880311e1 0xb82401cc070591 0x2e8c3cc42e18bde 0x125c20b854d098a)))) (q (q (q (w 0x16d43d188550c5a 0x58c3438a590476 0x1b6a001c0030e3e 0x49c2a988531356) (w 0x302457a45ef8246 0x3ec07e829b038e 0x240642885490a8e 0x301e4698c090015)) (q (w 0x307e164804d02ad 0x30411088790fc5 0x2bd40e381cb0536 0x307c16682ef057a) (w 0x1534603817f183f 0x240459389c10176 0x21440b1826904ba 0x3c0be4c2390a6))) (q (q (w 0x3ec06d854d038e 0xa5c14a82eb05de 0x17bc61182cb058e 0x17be001885310a2) (w 0x1fda612c1c70a99 0x214c0918c279356 0x301c60f87f69853 0x2c9c4e080bb0a9a)) (q (w 0x2144134825d1202 0x1bba480c16310a6 0xbac17780fb184a 0x24041638297052a) (w 0xe00185ef1852 0x152408485331089 0x240624c87028bdf 0x1c62603c4fb09d5)))))) (q (q (q (q (q (w 0x154460386bf181e 0x17ba60fc41712fe 0x214460f8549124a 0x307c2f749258066) (w 0x214432089250052 0x2bc13884510586 0xa7c4f049258066 0x1ab42ff88670622)) (q (w 0x119c2b586bb0d4e 0xfd4249834b08de 0xc9430f85f30c5a 0x232445185b30f46) (w 0x8c438d432582ba 0x35435689d30697 0x105c4bf8379064a 0x249410f83fb11ea))) (q (q (w 0xb0c12b8851021e 0xc9605782710fa2 0x2c3c27889810f2d 0x13142a8854f0f26) (w 0x24962a48547082e 0x114419282650502 0xc9605782c3025e 0xc94612c12b0919)) (q (w 0x30a6001816f07d6 0x56a5e4c5531791 0x15441d086bf08de 0x4240608023012e) (w 0x14cc01980bf183e 0x43c29585290302 0x153c3c94c1f90a2 0x216460f8c2b8aa2)))) (q (q (q (w 0x4ac228844f0252 0xc24103820317fe 0x105c0844207858a 0x446078037183f) (w 0x1adc388876f03ba 0x2a405185510aa6 0x30b602b8851025e 0x1b02617c4990d7d)) (q (w 0x30c616f85691196 0x127e2b7849f077d 0x15342628c310622 0x124c20b841d0832) (w 0x21542f9862d1842 0x16d43d1865f0c3e 0x35447885b10b66 0xd2c431456f8aa2))) (q (q (w 0xb7c618c1e107f6 0x7442b786ad0e32 0x11bc617456f8aa2 0x14a429685510ade) (w 0xeac3cb456f8a56 0x11bc06a815b185f 0x15bc2a786c30e3a 0x43c1038c2d089e)) (q (w 0x250c05889f4840f 0xfac45d85491792 0x2c44a18bc88adf 0x15be2b78057025e) (w 0x14ba492c8bb1249 0x303c45a83110832 0xfec1d3865f0be6 0x7840ad85b10f46))))) (q (q (q (q (w 0x11bc16f80d511e2 0x1d5437487890f26 0x15442a786c30e3a 0x11442278943124a) (w 0x43c61482070ade 0x1e62297c00302de 0xac2f7456f8d1a 0x147c25e84c30a86)) (q (w 0x23a64748798924b 0x303e2a489f5882e 0x95c1488199124a 0x1e62492c033021e) (w 0x249c1fd8c298462 0xb3418483110406 0x8c41fd4c2d858a 0x1e64377851503ae))) (q (q (w 0x23a4262848f11ea 0x15bc61689f50a9a 0x165406a8943124a 0x17cc2da88550b66) (w 0x43c47887a30c5a 0x9c41408c0e91d3 0x216460c4925821e 0x1e6c22882c50612)) (q (w 0xfec614821293eb 0x7442ab879503c2 0x16d42ea89f51867 0x1e6c087871f11e2) (w 0x303c61988ba986b 0x23a43cd8925186a 0x4ac22781290fee 0x23c42da85d517fe)))) (q (q (q (w 0x43c297871f01aa 0xc22297c00302de 0x30ce16284eb0412 0x15241dc84170c5d) (w 0x222261bc5351286 0x22cc186c5b5061a 0x7440f083fb02c2 0xefa444c2cd0592)) (q (w 0xe8c20c83bf8942 0xc4424a8493074e 0x1e8c32f85f30c5a 0x219c14f823b0b62) (w 0x1acc35d86bf1112 0x1544605825701aa 0x1064250849e8d67 0xc442498381083a))) (q (q (w 0x17cc316813d1842 0x1e8c2d5865f0c3e 0x23c40ad85b10b66 0x127a250c2df01aa) (w 0x107420c85490a5a 0x30841888493082e 0x197c30f85f30c5a 0x127e2d885b30f46)) (q (w 0x1acc296c2df0476 0x145c61b85510d67 0x14b43614c3981aa 0x35461c85510a9e) (w 0x2c360f08b0c8a5b 0x2c341fd82310d81 0x17cc14883110332 0x8ec2d987a30b2a))))))) (q (q (q (q (q (q (w 0x305c12b826d0c0a 0x2c3606a83eb1816 0x2c3461cc49913e5 0x153c2b586bf0d86) (w 0x14bc296846f0aa2 0x582586c00302de 0x148c3ff4c3b893e 0x25fc1b784590a42)) (q (w 0xcc61d80c10bde 0x302c60b826d0d96 0xb7c237885107d6 0x1c742a887190d5a) (w 0x148e2a987110a9e 0x153c38c871d1872 0x5bc2978b0d0aa2 0x95c52545ef8006))) (q (q (w 0x30e64bf8548961b 0x2164274836f0a3e 0x214416483090412 0x13342a64c3d9816) (w 0x22cc186823a987f 0x924546430d81aa 0x75c0ef86ef0fee 0x1e6c136830d0e0e)) (q (w 0xb243ca81d10aae 0x95c06a82cd1112 0x1e8c316856e8e0f 0x2a343fb4c418476) (w 0x1e542ab879b04da 0x310e0f081df0492 0x2226166892b1111 0xa042a481bd0475)))) (q (q (q (w 0x10741d388b6837b 0x27843f1433b8676 0xb24621892b87f6 0x60c0f786ef0612) (w 0x1c1c43382a3053e 0x1bb43c68c0b04ae 0xa8c285470781aa 0x4d4163818304ae)) (q (w 0x25fa621c2cd05b6 0xf4422c8c4586de 0x15242ab84310f2a 0x99414082630f36) (w 0x540884c478f1e 0xee41e681811146 0x155c3cd894313e6 0x1d5c0f081df0f2a))) (q (q (w 0x152420b892b0dda 0x311c16582c7050a 0x181c38382751886 0x11a4236833b0bfe) (w 0x1d5c1f58c4108ca 0x35436286ed0f1a 0x17bc38f816f0e0f 0x1b1a297c0030a5e)) (q (w 0x9a4605829701f6 0x5fc0198b248bdf 0x214c2a48b2707d2 0x24ae07d85489147) (w 0x302c1638297050a 0x30cc0608c36964b 0x15c02c8269052e 0x1194097876f0ee6))))) (q (q (q (q (w 0x1b0c58b8604986f 0x2c27d83369887 0x2c3c219843111a6 0xb0c45187930c02) (w 0x214c428826904ba 0x574237849e89f7 0xb7c27d82970182 0x30dc09584511886)) (q (w 0x1544429810f02de 0x216227dc54f0aa6 0x77445182c9188a 0x173c57a816f182e) (w 0x2c943c9877304ba 0x154c2a784fb0bde 0x214c42883eb0aa2 0x173e20b87ae89f7))) (q (q (w 0xb1406d80570fed 0x309a3d7c853052e 0x17cc6164c278256 0x5742a487a31176) (w 0x1ebc06080fb0582 0x13ec0878853052e 0x156461387748f5f 0x214c3d782690f36)) (q (w 0x77460347af89f6 0x2bd4613c36f180f 0x1fdc45188d312fe 0x1dd43ca8c1702de) (w 0x1e6c12e85590aae 0x13ec3d785ef164a 0xc297885110a6 0x16a424a400387d6)))) (q (q (q (w 0x80452f452f875a 0x24ec4ec88f513e6 0x125c1b184170932 0x1e8c309862d0736) (w 0x1d1c1d6823b0b6a 0x19cc2a8854f0e86 0x16a6385874902c6 0x2d9c3a247af82de)) (q (w 0x1d24358846f185b 0xc38585a901aa 0x2a5c6048a5e8b53 0x152436981c70246) (w 0x3ec07a80db0a9a 0x214c3a08297052a 0x3d41348bfc81eb 0xc2d4874902de))) (q (q (w 0x17bc09586d281eb 0x153c39d8747162e 0x214c07a81630aa6 0xe00187490b52) (w 0x195a07ac5950cad 0x784165822104ae 0x16cc11483fb0b2a 0x222411d87e3046a)) (q (w 0x1da45be816f024e 0x19ec2a885530ef2 0xc389877f0e7a 0x17be5ba87e28b53) (w 0x1f4232bc0d505be 0x30f40958b3716de 0x1df42a9876904ca 0x15443bc81e10a9e)))))) (q (q (q (q (q (w 0x250c61948898efe 0x22241658451089e 0x1df432b83fb03c2 0x154c2a787790ed2) (w 0x16a40b186b90aa2 0xc3bf873d0e26 0x4ac58b86dc8b53 0x283c60e87690efa)) (q (w 0xc3bf85530a9e 0x16ca001c5a910a6 0xd8401f40f581ea 0x2cde1d68c028b53) (w 0x12645354b6f892a 0x2b2c35f86c3073a 0xa440cc8b6f08de 0x1e8c2ca86130c5a))) (q (q (w 0x35411d85b30b6a 0x1eac26586409807 0xe74087833912d6 0x18b43db866302be) (w 0x11bc13284950c6e 0x1ab456187190e3a 0x153c12b88511806 0x8cc3cc4c038aa2)) (q (w 0xcf400b819d1813 0x18b4148839d0376 0x17342ca85a30c26 0x16cc2da87a30b42) (w 0x292c234846d0c0e 0x354297833b0476 0x1b1438f868714b2 0x95c60187570f1a)))) (q (q (q (w 0x18b45b745cd81de 0x28225b7c23b0f46 0xce416387ab0996 0x198c0af839d021e) (w 0x125431b862d0f6e 0x2dbc56187190e3a 0x24260f089088f57 0x153c3d54b6f82be)) (q (w 0x14bc34347ab8aa2 0x1eae3d58c038e3e 0x105c24c88090985 0x18b41ce84970672) (w 0x8ec2da87a30c26 0x1ab456586bf0d86 0x2b2e2a8854f08de 0x9d40fa823d0b25))) (q (q (w 0x1e6437788cb0a2a 0x105c2a688f5098a 0x1e8c42a862d092e 0xcec11d86070b6a) (w 0x2964234846d01aa 0x1bb4362871f0d0e 0x1eac56587570f1a 0x5a40b285cd102a)) (q (w 0x8f611d871e83eb 0x307635581fb1119 0x1e6a54bca97001d 0x30ce5e487750ab2) (w 0x307461bc0c1165d 0x18dc3db862902c2 0xeb423784951887 0x21442a786c30d0a))))) (q (q (q (q (w 0x21446214c4584d2 0x1fdc0d98b449887 0x105c2a4886f1296 0x155c3ca8c43092e) (w 0x30cc6228a590f36 0x5a40b283eb04d2 0x310e00181f510a6 0x31163fb854f0c01)) (q (w 0x152440481c7152e 0x205407d80db0a9a 0x21446218297052a 0x310e00181f510a6) (w 0x209a453c117114d 0x1e7458f4c4794ae 0x19ec24c877b097a 0x15443bc8c470332))) (q (q (w 0x6643bb826504da 0x311e2a7877c963f 0x165442a8291163e 0x1dfc11d85b30b6a) (w 0x2c7e12b871301aa 0x2d62624c5510ef1 0x27cc25e8c4b8996 0x150c4be4c4d8932)) (q (w 0x31343ff8809189f 0x1de42a7877d0932 0x20543bf83eb0aa2 0x310c628cb1f189b) (w 0x1dfa629c00302d2 0x71c54b4c55941e 0x36c36e854d0a92 0xa5c14a881501f6)))) (q (q (q (w 0x1ddc629885318aa 0x1c62001c0031886 0x175c2a885990476 0x7741fd822f0426) (w 0x130254bc1d103ae 0x15a433e4c438996 0x190427a82dd05b2 0x1544428825701de)) (q (w 0x994297871c8cfb 0x117454b854f0cfa 0x314e2a88680952f 0x9943424c5783ba) (w 0x2a5c62b854f0cfa 0x1ebc601867d88ba 0x5340a182c908ba 0x30ea3d7c00302de))) (q (q (w 0x9943594a9785be 0x153c2a8844508ba 0x2a5c36146b381aa 0x153c2a8845d0d66) (w 0x117406a8c2d01aa 0x74461846b3890a 0x1c6416f8265187a 0x1acc38586ad0e3a)) (q (w 0x121422285510a9e 0x1ace00187af02c6 0x1acc3d7cc410e3d 0xb1a359c00308ba) (w 0x303254bc14d0286 0x153c38e4c0388ba 0x105c3d78c031863 0x110422e89430a92)))))))) (q (q (q (q (q (q (q (w 0x302c0c882c7112a 0x1acc54b8485088a 0xf9c59346b38006 0x15445fc87428f5f) (w 0x300624986371802 0x3004601cc190f35 0x2bd40eb81dd07f6 0x105c07d829b038e)) (q (w 0x117442885490a8e 0x58c35987af04d2 0xc0a1814d0592 0x1acc27d8bfc9803) (w 0x2bd460382691806 0x151c07d829b038e 0x15241f0848910a2 0x121422186b30f5e))) (q (q (w 0x2c9227dc0031802 0x13ec54b8485088a 0x2cba27dc6b30006 0x1ebc2a4885101f6) (w 0x5942428445183a 0x1ace27d81f50006 0x3ec4048a350a91 0x1acc14b8295058e)) (q (w 0x7d42428445183a 0x7d600184fb02ca 0x312227dcbf30df9 0x19ec0e884fb03c2) (w 0x5340b181430592 0xc0fa873d0efe 0x222432b86fc89f7 0x1cf43bf816f0d72)))) (q (q (q (w 0x1c4a27dc4fb03ea 0x7d43bf84fb141e 0x22542948c4689f7 0x111460582c70322) (w 0x13ec54b84850882 0x13ee00181f50efe 0x2092359cc55163d 0x2d64626885311a6)) (q (w 0xb2c16382e305ca 0x5a424284450d66 0xc0fa84fb02ca 0x14cc1f285488007) (w 0x55c05280bd04e2 0x219a0fac19103fe 0x10d227dc2a50196 0x15242a383e106ba))) (q (q (w 0x202600181708f5f 0x88a412c4cd066d 0x2702433c1d7048a 0x68c2a685470fa2) (w 0x214432082491572 0x6c411341a390ce 0x65c04689cc9113 0x222416181e102ae)) (q (w 0xa0413187af0312 0x25940d1826504fe 0x68e1ad8aaa811b 0x8c45aa830d0fc5) (w 0xfac349868f0d42 0x147c552802c9113 0x1ebc23c84750a82 0xb24428818b03ea))))) (q (q (q (q (w 0x7d61f5848d024e 0x1c743a387fb0f2d 0x22561fd8b550a9e 0x151c4e0851f12f9) (w 0x132c1f58a978a9a 0x214400181f50c82 0x1c7c3fd879883eb 0x22245aa88950e92)) (q (w 0xb240e881f504ca 0x123409382570006 0x1e420fac3fb07d6 0x132c54b47fb926e) (w 0x7d417582ef0c82 0x55a0fac3eb10a2 0x222613f82810f5e 0x75c44484cb14b5))) (q (q (w 0x23416480850112 0x123409388510006 0x9244f6408587d6 0xbac17782bd0c82) (w 0x5fa042c851010a 0x2364b2808d00e6 0x9240c280710445 0xbbc15e8641043e)) (q (w 0xa044e0826d011a 0x7d4042854d0a8e 0x202400183eb10a2 0x2aba042c00302da) (w 0x107c35282690a9e 0x1a8a046c003010a 0x21413481f58a9e 0xaa44f048098006)))) (q (q (q (w 0x15ac5c287e3061e 0x17cc31684931113 0x1e2419d81610f46 0x3242a787550dd2) (w 0x9a45fe83fb04d2 0x259606487b0912b 0x6845fd80e70535 0x202444a8bf70492)) (q (w 0x99c0b8848d024e 0xfac0018abd010a 0xef44634171811a 0x124c24b837d08e2) (w 0x10dc06489650676 0x1e343ab83eb091a 0x9a43cd80030d4a 0x4c40468171010a))) (q (q (w 0x2366178496810b 0x5b20b8c0c902c1 0x2d0a042c003010a 0x2ebc138437d801e) (w 0xbcc08f81431322 0x55c27b806c877b 0x80400680b703d6 0x1b65d7857f04e2)) (q (w 0x9c442280ab0211 0xdc2a488130a76 0x14c426e48099372 0x26e44048640912b) (w 0x2ebc5188a8693db 0x27b62a289ec94b7 0x4ba54bc0370211 0x1e4a555c011001e)))))) (q (q (q (q (q (w 0x2d6255cc5590aba 0x283258fc2f105da 0x234c0054b258f6e 0x2bc61788af09687) (w 0x1de2453c463114d 0x1b41634bf38aba 0xbcc093899100db 0x5bc5fbc9e708f6)) (q (w 0x17f422282c89803 0x1902603c2f10402 0x14c41328c071366 0x8044ca4c19894e) (w 0x7ac50549958322 0x29cc29e8271001a 0x2cc22c4c2f932a 0x15dc28082710716))) (q (q (w 0x30bc17882ed057e 0x30662c180031832 0x13e427b897f13d9 0x58c2538c19185f) (w 0x160c00183eb091a 0x27b4425897e9833 0x23dc178844108ee 0x25fc4db4c3d950e)) (q (w 0xbc42bf84770bb2 0x65c51549b78326 0x11641b780090b06 0x2264428897f0bb2) (w 0x2cc4db89ed0866 0x2409480a50156 0x30640188c3d04e2 0xfac2468c0102c6)))) (q (q (q (w 0x2bca4dbc5830006 0x14a42278b3b177e 0x306657885311056 0x23ba323c6470589) (w 0xc442fa8c4790aa 0x155c3cb4c4d8462 0xb346268c578f22 0x2bc427883fb0c8e)) (q (w 0x2a3c0e5809698b3 0x2a5c2a688050046 0x14ec05f897f006e 0x1bc4c8857d06fa) (w 0xb1c40d84450252 0x129c1f5848d058a 0x30e262dc4f715e2 0x316427b8c5b0ae6))) (q (q (w 0x30040b184a71832 0x160c00183eb091a 0x11141634c5d936e 0x2eec47b4c5f8afe) (w 0x134438c4bbb8a62 0xeac11d892d0a26 0x17d43d1866310aa 0x318611883110be6)) (q (w 0x315a5b1c78b16c5 0xfb424b4c6198c2 0x1fa41d58161073a 0x17cc2fb87a30cc6) (w 0x13a2631c2310622 0x31962c18af306fa 0x291c0cc851b0521 0x23d42658417039e))))) (q (q (q (q (w 0x165430f8c65006e 0x8ec3f185b30452 0x1e1c38d879701aa 0xbc45dd8c6118c6) (w 0x31740188c5f059a 0xfac2468c01136e 0x26de2c1800307f6 0x2d2460384cb14bd)) (q (w 0x1d0a62ec53104ca 0x31743a38557185e 0x23d452f4c5d8e82 0x13dc62d897f05da) (w 0x30643a385570e86 0x160c0018c5d15e2 0xfac3a08163091a 0x25a6178896898bb))) (q (q (w 0x297c633c8991885 0x155c3a1896913da 0x1d1c00481290332 0x95c61e82710522) (w 0x31a6018870b0b06 0x297c5f3cbe70e89 0xc46348c5f05e2 0x1e8c2ca862d18ba)) (q (w 0x1c2c06a823b0b66 0x12346008163136e 0x26de2c1800307d6 0x9945a48c071895) (w 0x30bc3bc4c4b8a62 0x1ddc625877d0aae 0x27b46338b58985f 0x4a42ab877912d2)))) (q (q (q (w 0x30f4138877d0012 0xa440cc8c2f0062 0x2df41f5858304ae 0x1c4c11d85b30b2a) (w 0x25fc47a8b1e96fb 0x155c3bc84f718b6 0x2df43bb8c190efa 0xc1f5848d02c6)) (q (w 0x2dd41884c198b06 0x306462f8c2f859a 0x8ec3d185f316fa 0x58c4db873d0e26) (w 0xfec1f5848d1802 0x304a4dbc5830006 0x13dc4bf4b7d85e2 0x306640e84949827))) (q (q (w 0x15fc164845d03a2 0x312e21985d8987b 0x16d262ec9911372 0x2ecc3e046df8dbe) (w 0xfba633c2310756 0x11641f7c05b09c2 0x15f45d7857f10de 0x279c23d82f3024e)) (q (w 0x21544658c5689c3 0x1532634c15f0b6a 0x2c4c63484c512fe 0x13e410084fd021e) (w 0x31a6278885116fa 0x180a635c23111dd 0x16d442a8c6b1686 0x1114095815f1322))))))) (q (q (q (q (q (q (w 0x2d0e4298851021e 0x8c46358a3d0c95 0x11dc437845898db 0x79402d850114e6) (w 0x19044698c6d0c06 0xb24163826904ba 0x13c442988511686 0xfec5a1c3eb18d2)) (q (w 0xa6c0e38c0498d3 0x15cc2a4854701f6 0x214463482f105da 0x36c0ed8a1c980b) (w 0xe4266810915ea 0x21444bf83370a9a 0x11dc1f382c9017e 0x15fc2bd8c5f088a))) (q (q (w 0xfac42984e118d3 0xdcc2754c6f8062 0x145454a849698e3 0x17dc42a87e9152b) (w 0x8c41d583110bea 0xafc487860298e7 0x65c47d4c758256 0x31c62c18c7091f7)) (q (w 0x1904469860311f6 0x31d46088269057a 0x31d642988510b06 0x3c63bc17b0529) (w 0x31cc63a4c798016 0xc463782cd05e2 0x1d1a602c3fb180a 0x1d0c5898c7b8aae)))) (q (q (q (w 0x1d0a63ec4f90402 0x1d1c0f28c7f8aae 0x206c09582690592 0x2c564288b149903) (w 0x1b4a641c3ab0e89 0x214c63e8b151902 0x32064c0874498fb 0x15242a38417098a)) (q (w 0x31f62788c7d0ae6 0xaf43a38c7118fd 0x1b4c0958c1104d2 0x31f463782f1162a) (w 0x1b4e1fd8853180a 0x1b742a680250345 0x1114095897f0cba 0x13e410584fd040a))) (q (q (w 0x2df6429885116fa 0x1df40f285570ef1 0x206c09582690592 0x214c58a8c058dba) (w 0x6445be8c6898fb 0x2f7a5bec85318fa 0xb34634c77b0462 0x5bc369873d16fa)) (q (w 0x12344db885309c2 0x160c00183fb07d6 0xcd424187fc8da7 0x155c3c143338666) (w 0x150428e84c2866b 0x7c010841107be 0x160c0848361007e 0x15243ee818b0322))))) (q (q (q (q (w 0x56a010c48d085e 0x1b740098461075a 0x30406e87f70fe2 0x47c09f848d0042) (w 0xac40b781270246 0x121c3464021821e 0xd9c32d448798d6 0xe724dbc7710f22)) (q (w 0x1a345bec62d0cc6 0x2fa4dbc9b70756 0x65a63ec0a307d2 0xce420884c30a3a) (w 0x42401981b5136e 0x31f4087818b0b06 0x6440b1842f0a92 0xeac4da868c836b))) (q (q (w 0x9c428f8a2a8a3b 0x26d62a481910b06 0x80c04b83a102b5 0x18402889b51036) (w 0x36407c8409025e 0x43c0da80c101ba 0x13ba030c42f02c6 0x2c0413880f98a3e)) (q (w 0x6d62c182c51416 0x2c406c84ad0821 0x82402c84e9025e 0x160c0ee81b510b2) (w 0x1da2204c19102c6 0x102403084ad97e6 0x119421787dd0a92 0x1860108163091a)))) (q (q (q (w 0x9e41c083a7077d 0xc3c24a849307b2 0x154409d813d0622 0x197c2f9862d0a9e) (w 0x57c2d887a30b56 0x1d9c35a82df08de 0x1d2c3ae875b0e72 0x840b180610916)) (q (w 0x1dc2010c6d3021e 0x125428a879908c2 0x175c3d687e90c86 0xfec59b879f0426) (w 0x1a1c230867880c3 0x1860e880608703 0x2b743bd43bf898a 0x8bc5a587ed07b3))) (q (q (w 0xefc39e867b0ef2 0xfec0e8848d0fba 0x190c2798c6a877f 0x8bc10987ad0ec6) (w 0x1ce43b386770ec2 0x7741df848b0eb6 0x1b4c17782c903a2 0x860b7802107f6)) (q (w 0x1e621dfc2310a39 0xefc204c7710aa6 0x16e62dc86368cbf 0x1ac43a28bab1419) (w 0xfec4dac65f0e76 0x26de0b187dd098a 0x1dfc5d5c5530ed1 0x58c2468465136e)))))) (q (q (q (q (q (w 0x13141df8762936f 0x2e2c4e94c7d8a9a 0x274e2378c7d082e 0x31f639c87670d6a) (w 0x58c4db848b0eb6 0x861fd86d30042 0x23b60878b3711d9 0xfec59b879f1831)) (q (w 0x23b416481d1136f 0x1b0416f879891db 0x1b0408b87709833 0x1a343f587c098ff) (w 0x321634687448fd7 0x24c2643c7a30c5a 0x131432f493185d6 0xdf4165465f87f6))) (q (q (w 0x167c3134c898c82 0x18b421281b7002e 0xd3432085a30c26 0xb142da87a307ae) (w 0x5040af88c1106e 0x8d20a0c3ad021e 0xb340a581cd15c6 0x50416582c90c82)) (q (w 0x18411780ef1176 0x15242a2865f0702 0xfec3ee84c5085e 0x1d242a9873a80c3) (w 0x84369848d00c2 0x216c5e582148043 0x8bc2fc859b0f6e 0x5061a685c080c3)))) (q (q (q (w 0x125424b837b08ce 0x185c31b839b073a 0x1d9c33b83ad00c2 0x1d7439c814b8e1e) (w 0x3bc010848b0e96 0x2eaa010c3fb0da6 0xe063ad877f0916 0x860b786d30042)) (q (w 0x26d232fc6411815 0x123423287dd098a 0x2b8e2a78764936b 0x26d64da848b18f9) (w 0x1b4c01081630702 0x17fc4f0402187f6 0x1a9e35d86a70703 0x1aee0108c010919))) (q (q (w 0x27561d6806113a9 0x9dc0f881bb05c1 0x1e242ac876a9757 0xd3421286270652) (w 0x125c191837b07ae 0x185c31b839b073a 0xb22194c3ad00c2 0x1f72036c2f300da)) (q (w 0x191c1be84f7104a 0x1b41de8af1058a 0x11742be857f0a76 0x15140b782f311da) (w 0x8435d842f1372 0x192c635871a80db 0x185c21c437b89e2 0x1dec4428ba2877b))))) (q (q (w 0x10bc33d80610c96 0x1d6c389873d07f6 0x17ca036c6d300da 0x166c10a44258b3a) (w 0x12545b386370512 0x13c436f42898756 0x117409a857f02be 0x319c5d983110512)) (q (w 0x269209ac2310756 0xe7428a81990672 0x1eb43318855042a 0xb3418885f30bea) (w 0x1d8c1d58231026a 0x160c39c870f0d6a 0x513 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76171108290306255799656535),(2,1825580289944514897476308764278790),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,7140235206648326674794322409488401),(16,623989184498667171627670970521),(18,12282093703),(22,8781695138456325701800),(24,139104060137653),(39,2654088158182430768470593002260186578027208769),(48,1950094376470700049),(54,552179292860523139173266432144),(55,1067447680156934282),(60,11678122127),(61,117659959230615),(65,390660774542793824806364689483518691262481),(66,5111756546983619623356987679187031),(70,1585400117392580696),(79,846853145309220565352855535686),(116,8929066404873044705419),(117,1094504467595501786),(122,1292624905967648790),(124,74055672641001777280737450),(136,15089733908563463725062),(142,29058850871),(154,626454483561325352230200926237),(160,247614909629780805311911182360),(165,343040186396948322493324533869540758904856),(173,436899746758737942),(184,19193847833),(185,80273610948643),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,16242262243),(206,1324083581899038726),(207,1324087979945549830),(209,8597088058640507715724),(218,40712374289357057665495363632917463196),(222,6678527552348645679159),(223,1053941280395296874),(234,2150183023526277184971203076702218),(241,117660630597718),(243,837765199746654346),(244,1053944579064430763),(245,1053937981860438154),(246,71939720181062681064751242),(250,133051108532248),(251,100617059377302),(259,12656096201180403794994682584371133556603989847598908813533249),(264,1646745),(271,788223404620783751),(282,292766964282212369),(283,123616834470152191827386402),(284,170157800778025700482319309307364327571473),(285,19193847863),(286,1288168044107890775),(301,11289920815357093109778),(303,100617462005907),(311,837769598330101906),(312,1089971177462849682),(313,1089973376486105234),(317,124523639335178673135697940),(324,5132001815666009615709125498028079),(360,12323497027707438710864),(368,2515266397298923014271456770277404),(390,26296534928097583986761770),(397,869298093786661009),(402,178113115283032236830423235161143620098922278552264769),(404,40213568677975779539295142426548830225),(409,139103590629532),(410,15705350259),(413,53332153016342),(415,1468220762355195910),(421,819690869933613103),(425,846779546028318867),(427,1094502817254269129),(429,1712329),(436,247615514018863101733507317766),(438,12175328519691929477130),(445,130572733094779352053628975),(446,1026919682631098536),(448,16617053857906804223007045228454862882),(458,138554371309709),(460,194069171617862),(478,237500753469520),(479,4169432588352093691951),(487,8966135553199758000274),(492,9664462929),(503,15906463915),(509,1425454),(516,16913219696),(518,564567761230167837053526679702),(521,1049460773398061206),(530,1445758847028690991),(532,1026940026482163865),(534,1094495120471548102),(548,133055739748507),(562,138553096110173),(568,2515266406971510306941989988876316),(574,1139536064882999453),(578,138553297944732),(579,4169450602750603173935),(589,8929296118144344219787),(591,5821361073297964059258557519331350),(592,170160127109584772946078489047744486023194),(598,15705260128),(611,197919140020264),(622,9003105606939157643476),(624,9335038907275722072210),(625,1076485117055426698),(630,139104530292918),(634,39548326135853853338416417979763269692),(637,3210026235790281293849),(639,138554371817644),(640,130307833036972),(641,138554371571884),(645,391843957598208026),(654,508963939007823920),(657,103678740080090820432844231806898424981945111581072163665061879862),(662,343036531121401688875406881665971445571639),(663,436899747228737553),(671,1103507266723184821),(672,1135041812513849524),(674,1876184),(689,14352125398379102158906),(695,1585405615621808220),(704,8929061901823508865193),(707,14351864157160289263626),(708,96725208244848651621761071),(709,14499438098204019736582),(710,14315123789751604543522),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(714,3449143),(715,4169432579004432842800),(716,3514655),(717,3547439),(719,3285257),(720,3350793),(721,3481873),(722,3514641),(723,3449113),(724,1049431081818857606),(725,3416349),(726,3547421),(727,133603213631638),(731,16376324249),(732,2891927),(733,14499591230488700059682),(734,14647165183078376472610),(735,14794739135668052885538),(736,247614909629780805311978291224),(737,14905527720590388707386),(738,8228094636420488282251),(739,3186983),(742,343044174304148670510495046085577110462551),(743,119303521927194),(744,100617059246215),(745,170977212579878),(746,3481903),(748,1139536064883155144),(751,15053101673180065120314),(752,3383607),(753,8412584596255769239727),(754,3547447),(756,247605237042488134778759692312),(758,3350841),(759,432381302382387222),(760,80273610948709),(764,3547457),(765,68915893012521213693763723),(766,139104597278893),(767,14942313105852063088706),(768,1089951383434608754),(769,80273610948720),(770,702641815480746012),(771,15052993570294320398402),(773,12212194982943049449538),(775,4169450606599229489222),(777,3481935),(778,3514703),(780,3187027),(782,3383639),(783,3449175),(786,1071985917487882413),(788,2343067),(789,1053922586415644778),(791,3579082729849721864214),(793,1099011914909311159),(794,9335110969269954388122),(797,3874208114831176294440),(799,869290396869722256),(800,1026919683100868776),(802,76472970805842434749710536),(803,8633923006042299809964),(806,436896997980028953),(807,25841342136342),(808,8633918497494601515146),(809,1053958323832209555),(810,133605831188693),(811,37782474029668219343986717),(812,5369315354),(813,4966629402),(814,9335106468968929001672),(815,5111731778813474314768331285168282),(816,15090724729621026455581),(817,3383631),(821,123617277192009961460531234),(830,21742301342203072566877770186610618908336565444673),(837,810742502202212376),(838,193521630584924),(851,25921649828401215333333694650417274908),(852,37783101295536166142435376),(853,106115422879917),(857,623993718007384212983213981783),(867,16309223605),(869,819735405792378934),(871,837749804301860922),(873,67404698835508679593369687),(875,963869287847886934),(877,981864992377716826),(878,80273610948704),(879,1292595222710714416),(881,119861331779735),(883,12618009843415447429145),(885,8597155634079757295766),(887,1135006073687965820),(888,118211795673241),(889,842273747780214938),(895,133606435258439),(897,1071985919098724522),(899,188590529545181055069253176679498289052122887899062327),(974,783705507583754289),(975,864786795630829615),(976,1504264404458881094),(977,3383583),(978,2629919),(979,1445681871819456550),(980,35737886392342),(981,5111645121499382587167467599790167),(982,3383599),(983,134155251400856),(984,2891798),(985,1103503419372044444),(986,584376615431939793531317059724),(987,3547423),(988,3547162),(989,1058448728514674830),(990,103366643630123),(991,9335052420825128337562),(992,1441214007528063023),(993,981870488190722141),(994,94019452592175),(995,1585329197751664657),(996,68916963040788673358667911),(997,15705260218),(998,19193880635),(999,1360145915297792047),(1000,1094477525801844870),(1001,1071953480082833547),(1002,2482202),(1003,19193585689),(1004,139104596893867),(1005,1071984269831102639),(1006,15571017881),(1007,139104530088114),(1008,2629654),(1009,35738154827798),(1010,851266649557827642),(1011,963850593868234838),(1012,3514721),(1013,4169401060404111015983),(1014,360328655341477930),(1015,157786428899408),(1016,707150362641645626),(1017,138553096355898),(1018,851266649558089786),(1019,1134987379708313724),(1020,2028448957264014187371642338213922),(1021,1053900593431248970),(1022,16980418780),(1023,1099011915513610422),(1024,436896997308579865),(1025,66497856896844568011686036),(1026,963870386218524806),(1027,8966189605742343536840),(1028,626462948588082689157169881233),(1029,64684652643872754857623598),(1030,127556637876399),(1031,14315123807345938333762),(1032,16980418748),(1033,16980533464),(1034,106115422896301),(1035,16309330098),(1036,1139516821147631770),(1037,103366643826827),(1038,194067023913002),(1039,194067023912998),(1040,3579082725449057820710),(1041,3579082729848245289008),(1043,8781708627814328426662),(1044,1062978718233223343),(1045,139104530219186),(1046,13577488242573564051480),(1047,133606502391978),(1048,53332488618058),(1049,139104530268376),(1050,2744607),(1051,5369282586),(1052,103916131229862),(1053,48384350666777),(1054,100617059385486),(1055,1134992872366907451),(1056,8929061886975671803965),(1057,783706608773414958),(1058,116560246309013),(1059,66196252509633430609363084),(1060,119857237196827),(1061,16309330130),(1062,26391433494550),(1063,869297544702107818),(1064,229),(1065,102816619372691),(1066,3481969),(1067,130855172120615),(1068,1071985917487980717),(1069,1441187618644942865),(1070,6494024117452704669832),(1071,1094477526070509718),(1072,16616688737389691836617105506075492358),(1073,292766964349526058),(1074,1071985919098314891),(1075,8781492448434943303822),(1076,8191345281055680061587),(1077,139104060407989),(1078,8781492448434943377550),(1079,1103514963975757970),(1080,111230510447942460804562992),(1081,1139544860908855483),(1082,9335156016259129598118),(1083,1657454966879428688),(1084,95667175825457),(1085,515041091202301341315915432076),(1086,1094495120404332698),(1087,999917328870465671),(1088,1026942225639629000),(1089,93698650796001910482845718),(1091,14496964777),(1092,3568289389565677743199059641352936864568516630),(1093,1094477526070542490),(1094,869297544030929050),(1095,12953428128),(1096,1135041812513849533),(1097,134154915750057),(1098,9335147000265929572564),(1099,954875282531164297),(1100,119311374540934),(1101,62127373238289),(1102,1585320401323089945),(1103,134154848641193),(1104,999917328870744214),(1105,623987068693997389240333377674),(1106,157786428899416),(1107,436899197539819542),(1108,549711573879875066303928270870),(1109,999919527894032538),(1110,157236001456153),(1111,1094498968359362743),(1112,8818597630506947985612),(1113,30790016974870),(1114,1441220604597829661),(1115,3579064714900986707990),(1116,106115489833113),(1117,134702725243050),(1118,157786428866640),(1119,53332220182554),(1120,53332219740177),(1121,9335124487216131956941),(1122,436897547735875654),(1123,48384350765078),(1124,436897547735482390),(1125,1657386792527921249),(1126,106114214789265),(1127,1139539913106366621),(1128,133605831123154),(1129,100616656593031),(1130,106115422724249),(1131,123314123386402266510065730),(1132,1139531665762648237),(1133,139101174210713),(1134,133606435102930),(1135,8966176068551625236614),(1136,1071984269831356616),(1137,23689642006),(1138,4612122915974116999197),(1139,999917878962176135),(1140,103678991256102485463644947123514913919810467225414110643260760119),(1141,1900633),(1142,58035376159542712671674460),(1143,1657386792527863856),(1144,157236001693722),(1145,1925342),(1146,1769641),(1147,139104530301148),(1148,8191340772507713495179),(1149,1090001967412338857),(1150,133605830877365),(1151,8781708650907428405452),(1152,1094505567106998442),(1153,9335115476168116633800),(1154,28790358086),(1155,869297544366366874),(1156,1058448728716075035),(1157,22415990864),(1158,11806425149669825175577),(1159,12282380423),(1160,128108339847346),(1161,1139540462862344379),(1162,396364601467551769),(1163,999917328870326407),(1164,7527086821577518686344),(1165,1139544860908806301),(1166,9298230999068712870090),(1167,292764765796040729),(1168,999917878962077719),(1169,13023910282176974159889),(1170,5111766438111964495869988882358294),(1171,8781442908838840983698),(1172,68916963058801972490772634),(1173,134151224369303),(1174,183626025934922),(1175,1657443417712099376),(1176,1103484725190959258),(1177,130857052070089),(1178,27716616266),(1179,62128917250122),(1180,8966176091094164095180),(1181,133606502392010),(1182,1139544311555875029),(1183,1139544312159592629),(1184,12282306710),(1185,133604757168309),(1186,31737992437986521172475938),(1187,995415378108162204),(1188,14352192925980401221638),(1189,8670960626972128403595),(1190,202866405605456),(1191,22416023632),(1192,138554371547308),(1193,601707171482019217629267410998),(1194,130857051955366),(1195,76473192009122789901680778),(1196,1139516821147566234),(1197,29319845722916825340444701),(1198,1585335794821431325),(1199,8412701704141543784598),(1200,1089975025887764626),(1201,8929066404872709161106),(1202,23690141721),(1203,73148203431966121018425546),(1204,1139539910891774106),(1205,1058452027854921882),(1206,999920078253408331),(1207,70730351792736861997449354),(1208,133603213631654),(1209,1026942225773822109),(1210,8191327264457543041159),(1211,193528610037857),(1212,1998937),(1213,125358889951436),(1214,1071984269831381206),(1215,125358889861273),(1216,508966138500882520),(1217,8781695138459077517527),(1218,1769673),(1219,9335124487215729164461),(1220,15772377303),(1221,1504251209648308247),(1222,16980443317),(1223,1139539913106481325),(1224,139102986395829),(1225,9335147001365508333783),(1226,73148756690155549895319725),(1227,8929070911221921120426),(1228,13577902622674797863020),(1229,9335147005764158841032),(1230,106115489833105),(1231,16376332489),(1232,139104597016685),(1233,157233853972505),(1235,133605831139541),(1236,12282151047),(1237,12282175623),(1238,1094478076094898330),(1239,8966117539350199099539),(1240,1094477525197996179),(1241,1999017),(1242,623989184498527544091135885359),(1243,7084333429810977800234),(1244,16980312245),(1245,30790016974873),(1246,1139544858761240749),(1247,12953550897),(1248,1135041812513890484),(1249,138554707345588),(1250,15570804917),(1251,96768768688297),(1252,1657452763560935472),(1253,116009685147786),(1254,1017936123144822919),(1255,128655075008566),(1256,233657696911407),(1257,64682143472297535452078109),(1258,3579082717203190374417),(1259,1058448728716075162),(1260,1094505567106973866),(1261,102266796220470),(1262,128655075287094),(1263,117269494144196338226946082),(1264,122105197422654854925770786),(1265,102816485294234),(1266,819754099772031030),(1267,1139531114798727325),(1268,66499000698575868324937745),(1269,133605831155925),(1270,626462948588082690806437322897),(1271,8781442908838572466311),(1272,1058449279075868826),(1273,133605830910133),(1274,23021349502116613148547212383007373362833095090300),(1275,1139544860908757171),(1276,999920078253801619),(1277,1071984269831037097),(1278,1094478076094881962),(1279,8781708649257623699594),(1280,76472675500278829288685715),(1281,106115020095645),(1282,1139531664621707437),(1283,837768498281513018),(1284,7121294495598012334134),(1285,103366643761299),(1286,19193880605),(1287,100617327452256),(1288,76472970805842434749694106),(1289,130857051930663),(1290,1360187702846554159),(1291,238055474987055),(1292,1103514961828012178),(1293,8966144560948835467414),(1294,98416425255046),(1295,8966135548799832473746),(1296,1094498968963571890),(1297,73450582456316567458594962),(1298,139101174407344),(1299,12282355862),(1300,4827778040735130712100415426609286),(1301,8781668101465398689926),(1302,1071980970557882503),(1303,1026938926769209543),(1304,1067474622353146012),(1305,9335151499467107565724),(1306,134706416558269),(1307,76171108344370893549813914),(1308,1071980970490773647),(1309,4908892835657731691631724427624587),(1310,15975722641572466393135),(1311,71939794112169007653929050),(1312,1139544311555645623),(1313,1657386792259026961),(1314,41875144465333396369748214071780606092),(1315,1540279456911474743),(1316,102265051283483),(1317,47832514355250),(1318,16912220219),(1319,16912957536),(1320,8929021365024385925136),(1321,8929034874177625145458),(1322,1139516821147066461),(1323,68915892971992665942253714),(1324,1134986279256858705),(1325,9335146995867480195228),(1326,8781496958631842013354),(1327,864790096045736000),(1328,824256600088977543),(1329,102816283992218),(1330,8191340768108727459987),(1331,1071980970490773638),(1332,1094505567107219622),(1333,130857051668551),(1334,73146948904729977818529938),(1335,76473487157030168680571050),(1336,76473560948512811589664939),(1337,1139544861848338604),(1338,130307833036971),(1339,9335124487216131694765),(1340,1134992874514653275),(1341,837755298839748666),(1342,183625623232592),(1343,8634076146023963771018),(1344,129208187142310),(1345,67103352950441142543122578),(1346,9335043399330477482155),(1347,139104530301116),(1348,106115422920864),(1349,1139513522210095274),(1350,8781442908838773792903),(1351,15906709713),(1352,130854166069423),(1353,8781654582419776725158),(1354,13578388967447981588528),(1355,7969754632302258978961),(1356,139101174456496),(1357,8191345281055680061597),(1358,1139544311152943261),(1359,130857051742377),(1360,184171419263014),(1361,911230263721065209849025527856),(1362,128108407193804),(1363,134704335896755),(1364,134702456807590),(1365,68916815309192502525001883),(1366,1053925882802675799),(1367,1089954680358510679),(1368,139101174358189),(1369,626464157735231702525732356240),(1370,1089973376687440038),(1371,15772401839),(1372,16242262107),(1373,71939461899624601726845095),(1374,15369683096),(1375,6936818041062713122950),(1376,1818799),(1377,819734303528853558),(1378,100062068351030),(1379,918845935957803149),(1380,819740898048262171),(1381,4827664147832963715486633308168279),(1382,119311374590104),(1383,1071985919300223194),(1384,138552827920470),(1385,68915413320611904489668742),(1386,391843407372607530),(1387,71939794188743396533059756),(1388,1099011915781652647),(1389,8929061901823508881577),(1390,79172421288017),(1391,127555631227030),(1392,12282380463),(1393,133055269281878),(1394,9298230999068712468650),(1395,981870491076845706),(1396,846779546229465235),(1397,70729281732942006387622062),(1398,118209782366361),(1399,15973703895),(1400,1139541010403442861),(1401,124806650757288),(1402,8412557571359201657000),(1403,68915413320611904489603206),(1404,106115422871725),(1405,1135041812513841332),(1406,1089950282312196177),(1407,106115489980585),(1408,8043694750228364476572),(1409,1058449279075877039),(1410,1099011914909573335),(1411,8966117539351138852999),(1412,8191345281055143190685),(1413,68915671624569631903293594),(1414,98412129615927),(1415,129758144315562),(1416,68915893003520062491336849),(1417,1094478076094898346),(1418,842273747176202375),(1419,133603213631623),(1420,8412557571358731862166),(1421,8412557571358731853959),(1422,8006783227888810475654),(1423,1139514622124294240),(1424,66800641758581733673107611),(1425,16980353237),(1426,29058883613),(1427,9298262511619103187123),(1428,8781474434036232470663),(1429,8781501455634198216843),(1430,9298230999068712509610),(1431,1026923531660001430),(1432,8781668110261558780038),(1433,37887521335113398277848252004816797830),(1434,1058452027854938281),(1435,9664471121),(1436,138554706919593),(1437,1139513522210095258),(1438,1004423126850265222),(1439,1094495120404078731),(1440,16617317556464519133319463504135274513),(1441,2821366892354637572797340119201731628941975599),(1442,6752256017036995592327),(1443,157244793782331),(1444,16980533480),(1445,119853948862539),(1446,1139516821147631786),(1447,1139544861982597307),(1448,70730351788211268782022794),(1449,15704998003),(1450,117659959230487),(1451,68916815309192502525001821),(1452,98967590600800),(1453,963872585039691799),(1454,409860004905345066),(1455,564555065922452710034360025104),(1456,139101174407328),(1457,1089970077414260850),(1458,8966167083895043580058),(1459,62128917282838),(1460,8966176069101918019757),(1461,1441214007528095791),(1462,1441187618913443865),(1463,1288158698595041455),(1464,8412557571358731714695),(1465,134702725259445),(1466,52780920610863),(1467,869298085329944598),(1468,1360139868386484266),(1469,292764765258956817),(1470,23690084422),(1471,1099011913835569335),(1472,481935191867523119),(1473,8781708628364822446255),(1474,122408351372412926619615298),(1475,7896017208799139078230),(1476,123315045737123898500644930),(1477,963817603619758127),(1478,19194634279),(1479,73147908243494456064647314),(1480,42041805156286080216497951413611749590),(1481,623979815212880184710983262357),(1482,11843372707403870634032),(1483,85218661466192),(1484,212947450041573385342862573574),(1485,7895909093815544946774),(1486,1099011914439475347),(1487,133606434791593),(1488,91283197404676953634848785),(1490,106115020071065),(1491,106114684526737),(1492,226506979418204),(1493,2515266397298923036788905084207132),(1494,3383318),(1495,139104530170044),(1496,1139544309005426861),(1497,97025631923314147166126128),(1498,1094504467595239597),(1499,15705260157),(1500,2629658),(1501,9335147005763823296690),(1502,176475307458585),(1503,16980533417),(1504,1657386792259428400),(1505,133055269781590),(1506,19193618461),(1507,508960090381041686),(1508,16242131069),(1510,1071984269831356585),(1511,76473524266716389598503065),(1512,117660227911766),(1513,9335151504965135564988),(1514,950361788171845811),(1515,869298093987930257),(1516,133056477839526),(1517,157783140196394),(1518,1585384723088900182),(1519,824194469963628591),(1520,83017490464816),(1521,1139544311689871517),(1522,193521630584920),(1523,1585372633292873792),(1524,963872585308356635),(1525,130857454813398),(1526,1384537),(1527,193525388681308),(1528,138554170064950),(1529,15704260699),(1530,53332220182550),(1531,626463855466928354413874716816),(1532,15975722641572466384913),(1533,8781654582419776725127),(1534,133053792886848),(1535,14967062615),(1537,138554707361916),(1538,66195625441946407537786976),(1539,76473561169208987493032109),(1540,1134975279107006481),(1541,76169411027718040785748122),(1542,436899747296108599),(1543,9298257959634923110422),(1544,842273747578863663),(1545,9335119983616638787737),(1546,130304678666394),(1547,343044175156099015218580063160536908644491),(1548,1134992875521056829),(1549,12282380457),(1550,106115422855322),(1551,689133216292995161),(1552,188022327369750),(1553,343044174851773730111321624956008020516929),(1554,1004420377198420107),(1555,8781708645408460726445),(1556,1134975280180764719),(1557,16242262141),(1558,864744460943622166),(1559,1441255791050367023),(1560,133053121798198),(1561,16913416410),(1562,1544936612834011503926466673395310094918788066707547807809),(1563,1026923531660001303),(1564,134155721080985),(1565,309517049934647585696400244758),(1566,5132033994248828614527219843596335),(1567,14497161385),(1568,9297717512835896631351),(1569,130855172645030),(1570,1135040156803350662),(1571,1914091971287982128),(1572,15704498272),(1573,9335079443522807079065),(1574,4169450602748791193647),(1575,1103512765757858006),(1576,623993718007384214632481423447),(1577,128652525150224),(1578,138550747488352),(1579,16242262128),(1580,5132048864340375471975978953875521),(1581,2821366894348560696113128498458272291655655511),(1582,9335079442421147672729),(1583,76473265958251212253388978),(1584,599233707889623248685146538031),(1585,4169401057655331979311),(1586,71335294353921087464898728),(1588,824211512729501743),(1589,13577312604388260847663),(1590,56524034084281029644263471),(1591,42041622567551879421524498845686440023),(1592,8707921671313585160331),(1593,508960088569380911),(1594,321263611046064115097982905683147215470639),(1595,824256598142697606),(1596,68915524037110641659805842),(1597,133053792739392),(1598,76170222706962082566946863),(1599,119857237327899),(1600,7084036170245338759232),(1601,105559626489920),(1602,1585372628460994624),(1603,1292638652681912384),(1604,8412557569709464420506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570530,get4 s2570530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ea21cc99515e1 0x6d627c81dd036a 0xdf406c80a3152d 0x206c16282c7025e) (w 0x10bc4dc848b13da 0x117421c857e8147 0x1f7440984c5077e 0x15743c840d9885e)) (q (w 0x15743a144398ee2 0x364313c73b0b3b 0xccc05181b50872 0x36621789b90916) (w 0xc442fa8855125d 0x1e5a35dc3ab0462 0xb2a412c7710ab2 0x1d1a442c37d1556))) (q (q (w 0x1aec4d2c73b0ab2 0x3641668813104a 0x58c144848b085e 0x28c0da8bf281b3) (w 0x10bc4dc87690eee 0x1e8c2f98c2f0916 0x1cf4245884902be 0x28e0b180d90eb6)) (q (w 0xdb206cc4250625 0x24b4346838309a2 0x11a430341b598d6 0x135451f442588da) (w 0x1a341b1843b09e2 0x1fa40af892d18d6 0x7443d1866310aa 0x218c2f985f50bee)))) (q (q (q (w 0x10ee2c182310622 0xfec01080a300d9 0x117424a40218da6 0x3044611863700db) (w 0x160c246812717f2 0x19dc0b7875b075a 0x1bc459340a38e72 0x1aee576842f0a92)) (q (w 0xfec01086d30146 0x2096270848c8147 0x5ba410c1991041 0x1baa412c853104a) (w 0xa6c37889ed87a6 0x10bc06f87dd04d2 0x209451fc48b15da 0x28e01088530146))) (q (q (w 0x31f2412c9d30ecd 0x30f24e9c3fb02c6 0xb34278857f088a 0xeac6398c6d0462) (w 0x1ce424689d30ec6 0x8436983fb0eb6 0x844298a3f0146 0x28e50b829a8043)) (q (w 0xce448246d38c6e 0xb5406a8234920b 0x1dfc389867b0e52 0x285e14f808293a7) (w 0x3541d6833b0471 0x1c8c39586710e6a 0x8d211cc7090d9a 0x17543438ba1056a))))) (q (q (q (q (w 0x35411d85b50aaa 0x2aae2aa871e947f 0x78c4e98239147e 0x8bc50b8b7a8473) (w 0x19c406a823b075a 0x1ca436687230e56 0xad410949d38e12 0x1a1211ac22f046a)) (q (w 0x175411a868109da 0x8ec2da855f0ab6 0x313438d423581aa 0x2ebc47b82cd09e2) (w 0x11ec11a855b0e3a 0x285c11a8712942f 0x12340b7823593a6 0x841fd823903c6))) (q (q (w 0x5842a8849e93a7 0x1abc06a846f05be 0x30a250bc7090e6a 0x3543f18a3f8aaa) (w 0x285c555883f16f7 0xb3409a8730942f 0x125420c88d6826b 0xa7c2c984250926)) (q (w 0x1f8c187822b045a 0x1e8c2f9862d026a 0x1abc06a823b0676 0x1c2436687230e56) (w 0xad4159830c826b 0x1e4427687968567 0x156c15987e30462 0xc42555c0d50abe)))) (q (q (q (w 0x57c3d185f30696 0x2aac35682d3022a 0x58c1fd8a17026a 0x2aac1698b7a9743) (w 0x2e8438987290d72 0x78c4e9816307f6 0x13b43a149d38042 0x156c2af87490e8e)) (q (w 0x844e987210aaa 0x31cc2b583be93a7 0xfec2a684c50e62 0x3ec36984969743) (w 0x233c50346d3882e 0x2ad42ab81c70e5e 0x14c423d89b90e66 0x15342a48ba10e6a))) (q (q (w 0x8bc0b7848d0da6 0xfec33889d3075a 0x198446b46d38042 0xfb42cc8615073a) (w 0x107410a884d0bae 0x8c439843ed8832 0x2ad40cc83ed11af 0xfec20b88131372)) (q (w 0xfb639587230d9a 0x125c24983a70849 0x19862cc87e90cc2 0xb5c16d81bb0bd1) (w 0x17dc1888313042a 0x198446b8ba18bae 0x31cc39843ed87da 0x235e357873505be)))))) (q (q (q (q (q (w 0x1b4c0b186af07da 0x3bc36687230e56 0xa1c01081e307f6 0xadc5a046d393a6) (w 0x1e3437686871683 0x2f7c16a82cf0eae 0x20fc5ef4ba390f2 0x2e8c0b1883f947e)) (q (w 0x1e245a04a3f87f6 0x2ebc34286e90eaa 0x2f7c2ad82cd059e 0x12340b7847b10f2) (w 0x274c3698a3f07f6 0x204a167c02103c6 0xb344208baf1896 0x21064288bdf0ab6))) (q (q (w 0x98422e85fd0c81 0xa6c14b8493038e 0x1e8c20b80fb0c5a 0x57c40985311692) (w 0x156c4288a490f2e 0xb3c0b188410462 0x78c1fd848d147e 0xb3e36989d30042)) (q (w 0x156c1668be30ef9 0x19ec0b7822f17be 0xb4c63446d390a2 0x1dfc36981630d72) (w 0x1ca44e983fb0aaa 0x1dd2167c021059e 0x6a455a46d38aaa 0x17fc190809e93a7)))) (q (q (q (w 0x18664ef89e10c32 0x1d0c4efcbcf1025 0x156c2af87490e8e 0x1c843a0848d0aaa) (w 0x1cd2167c021059e 0x275423083291026 0x175a4f0c72701de 0x2a9c10a8411120a)) (q (w 0xa6c14b85490332 0x10bc4f0870901be 0xeb4117848b07d6 0x158436949058ce2) (w 0x275440983288da7 0x184c1bd82d08653 0x16d43db871903a2 0x1c443e68b8116ba))) (q (q (w 0x8bc1d686d30652 0x19e2168c0ef0b06 0x122c1f582d10ac2 0x2a9c37542d1885e) (w 0x2bb43ee85490536 0xb441bdc0df0653 0xfec48283fb085e 0x1da2168c2cf0042)) (q (w 0x1ca424586eb8ac2 0xb46167802105a2 0x1e8c316868d0e61 0x1c9c3578a7b141a) (w 0x10ee21d8770920b 0x158424586b705a6 0x122c010890507f6 0xb461688163059e))))) (q (q (q (q (w 0x8416886eb0e51 0x2852168c2cf0916 0x1702169c5b50baa 0x230424a834d08be) (w 0xeb441b87370e7e 0x19cc1d6839b06ca 0x1cec39e83eb01de 0x118c64243658916)) (q (w 0x18b41b281630d62 0x46c2da87a30c26 0x1cf4390873b0f9a 0x84167848b05a2) (w 0x46e38a85e88043 0xb3e3ac80d50e21 0xdf2168c22f17bd 0x19021b2c2c515e2))) (q (q (w 0x117e4088365132a 0x117c63281dd132d 0x123c49745c189da 0x117c2bf45e9882e) (w 0x192c2f4445f975e 0x241629a86ee8ce7 0x204447a89b90b81 0x15241c9897e925f)) (q (w 0xbac4988153029e 0x10c452d43938172 0x43c29649319026 0x153c237829f0942) (w 0x155c3b9452d8aa2 0xb224cacab90ede 0x285617889e183b6 0x55251fc3a10129)))) (q (q (q (w 0x240974a5b80ce 0x7742744a7b800e 0x21125a0c583182a 0x2d76085810307ca) (w 0x2e060078af51675 0x24a442c6411109 0x2c54585806703f6 0x2c5601988d3004a)) (q (w 0x16645d1cc3702c1 0x55422e88ec9797 0x23b617782c903fe 0x214409383930016) (w 0x13d406a871e979f 0xfec2c1879f0fc6 0x19f402744f5824e 0x95c0e8830d0e3e))) (q (q (w 0x13d416682c70592 0x13e09383fb0b06 0x5061ce8141092d 0x52e3a5875d0295) (w 0xbbc16481ff029d 0x19f617789e089eb 0xfec077804f0295 0x49c476404f891a)) (q (w 0x12345fb804e8297 0x25cc1ad809a809f 0x19c164815503f6 0x49c019800b05de) (w 0x154431548ed90a2 0x2dc0ee89e18fee 0xbbc27a867d0592 0x214409388ed1912))))))) (q (q (q (q (q (q (w 0x2fde428839297e7 0x30060cc84cb039d 0x8a46008883042d 0x16542ea85f30b12) (w 0x8ec2d985b50f46 0xb7408d488381aa 0x74406c886304ee 0x12611c6c90592)) (q (w 0x17cc3d1815f008e 0x308a067c0cf1853 0x33a611c71f0696 0x218c3f1831101a6) (w 0x1c3461182cd0696 0x6dc01b88830d92 0xac40778bf717e6 0x33e0938131086e))) (q (q (w 0x13d433e80b7030d 0x49c1c986d711da 0xe9c19f439390a2 0x1402487ed073e) (w 0x18540af8161013a 0x19ac2eb86090b32 0x74415888630426 0x1600a83fb0592)) (q (w 0x1f8c18880cd1851 0x5400282cd10c6 0x1f9a002c3fb0562 0x161c0818041016e) (w 0x16342cc81610182 0x218c10982dd0bae 0xb2406c81d1053e 0xcfe36a875d0e96)))) (q (q (q (w 0xc4406680d11851 0xcfc16688630fc6 0x6dc01b8b8b000a 0x1b5438787670726) (w 0xac4067874b0eba 0x49c098843707f6 0x138405b8a00800b 0x84027800508f6)) (q (w 0x19f46224005891a 0x21440938bcf15ea 0x4a027c26910a6 0x34c33a86691292) (w 0x57c0b08017013a 0x17ac2d285990b3e 0x9dc15685d70bce 0x218c10986170c6e))) (q (q (w 0x21e41438a3d01b2 0x13c0db88d3019b 0x214c07782c903a2 0x13e1fd81271822) (w 0xb341688c730d05 0x2e12027c3fb009e 0x125424b8183069a 0x18dc16c81b7073a)) (q (w 0xb4416e8af50c2e 0x1d9c0a583ad17f2 0x1d2c3ae86d50cee 0x49c6088851009e) (w 0x13e42984e107f6 0x228c03e80ff0125 0x19c27a867d03f6 0x214458a8b0b15ea))))) (q (q (q (q (w 0x84c5e585d6819f 0x217430140d390a2 0x74406982290462 0xdc0c588530592) (w 0x29145c7845881a7 0x26c02a835b12e6 0x8a40c2805f0126 0x138437982cd17be)) (q (w 0x2c54608826910a6 0xdc0c58851024e 0x13c58a80cf01a6 0x21444298c1109c2) (w 0x84002812707f6 0x27543334005891a 0xb7c2b581bb0236 0x85413b817703e2))) (q (q (w 0x13e06c82130622 0x35423782df093d 0x13a067c66f0cce 0x33c1178311059a) (w 0x17cc2da85d50aa2 0x9dc188404f8f46 0x1e34117885b0106 0x1a1c52c87570dda)) (q (w 0x117a041c7a30be6 0x8bc00940cf9322 0xb3417883110016 0x13c0418991019e) (w 0x4a40af87a30be6 0x214408784450256 0x12543f48ba081a7 0x19bc561846f045e)))) (q (q (q (w 0x8ec38a86c90d5a 0x4e424a404f809e 0x1ab43378ac30102 0x175c18685a50fd2) (w 0x21e406cc21310c6 0xb1c164825703a2 0xbc44f2411b87f6 0x354165871f04fa)) (q (w 0xb3443187e303a2 0x2c0088b5e8273 0x8bc34382ed05e2 0x2144069811b0272) (w 0x84a069c3fb009e 0x9c416281d10f3e 0xc4208dc3fb175e 0x17cc08d82cd10f2))) (q (q (w 0x16d43d180830baa 0x43c222812902be 0x36208dc18d07f6 0xb1c164825703a2) (w 0x2b0c4c5866081b3 0x198c38a870d0d5a 0x17cc2fb817701aa 0xb3418888630fc6)) (q (w 0x34c08d887901b2 0x13e1fd80ef009e 0x18dc23684690281 0xeb403089d50c2e) (w 0x1d7433b870f0d6a 0xfec077804f0e96 0x1282027c005091a 0x1544361871d08de)))))) (q (q (q (q (q (w 0x81c13a89430a9e 0x43c2c18565064a 0x11a41c0821280c3 0x15bc13a81d108da) (w 0x249419d8c35058a 0x1e343fb80d511d2 0x1c7c36287570dda 0x113c2228583019e)) (q (w 0x16d42ea81290256 0x43c0af87a30c5a 0x303c45d89f481a7 0x1c7c3fb80d511d2) (w 0x4ac227810f0b06 0x36616082bf0252 0x2bcc277882b18c1 0xfec2c182ed05e2))) (q (q (w 0xafc16080d9059a 0x34e1fd845101a6 0x35447489251869 0x113c2c1871f0fee) (w 0x316206cc1290256 0x2ebc2bf827118b6 0x634094844501b2 0x113c095806101a6)) (q (w 0x1094022813c81b3 0x60c2c982590b1e 0x6dc00a87850f2e 0x1d4c19d829102ee) (w 0x35414f8c01042e 0x1f7c36081850e36 0xc3c11482310456 0xb3415f83090622)))) (q (q (q (w 0x6340c5803701b2 0x17542f9806101a6 0x16d43d185ab0b2a 0x4a40af85b10b66) (w 0xfec087844f0256 0x1160278005091a 0x2c342a8852d0d7d 0x197c0ee89dd0aca)) (q (w 0xb24163856510a2 0x153c23786c280c3 0x1841328c31037a 0x220c6114061858e) (w 0x159403081b7006e 0xa7c353406181de 0xc3c237846b08ce 0x187c2f9849f1842))) (q (q (w 0x1f8c2d987a30aa2 0x34e06a823b0676 0x197c291844310b1 0x27742b288510b06) (w 0x794019818881b3 0xa0c1658b9d0206 0x36208dc27d050a 0x30408d83090316)) (q (w 0x1544237871d1876 0x34c35689dd0a9e 0x1862b28061059a 0x34e383845d1881) (w 0x30540ee8a8718ad 0x6f416482c70c82 0x8c406980cf08ba 0x160c06a830d0fc6))))) (q (q (q (q (w 0x744163825710a2 0x155c38e40d98592 0x30540ee8a870e32 0x1c7c62e82c913ca) (w 0x2e8206cc85101b2 0x105c330811b8696 0x1c34356871f1012 0xdc44187150d92)) (q (w 0x36606c82c701de 0x4e617682f11911 0x34e2c180d30e3d 0xdc4418c630e35) (w 0x36416680d30272 0x84428804500c2 0x13c002848d07f6 0x11414489b4808b))) (q (q (w 0x1902022c00507f6 0x8bc5d0404f8502 0x181400981730be2 0xa6c00f8b5c80c3) (w 0x182069c0db121e 0x43c095815f0b32 0x4c16f82d080c3 0x6dc06640d98c0a)) (q (w 0x21440ed865f019b 0xb240e88c1104ba 0xfec246828700c2 0x36606c87f6827b) (w 0x506166887917bd 0x3661fd80d9027a 0x25a430085570c55 0x3bc066413d942a)))) (q (q (q (w 0x4f2066c85307f6 0x744066413d90a6 0x9a409e8af50592 0x50442883fb1822) (w 0xfec077806101b2 0x34c4298287091a 0x1860108005008a 0x16645d082310c05)) (q (w 0x57c30281730be2 0xa1c077810f0256 0x72c4e140cd90a6 0x3c01b885d01b3) (w 0x1e6209ec85103b6 0xb241668c731856 0x160c0bf8c17027a 0x304412e826910a6))) (q (q (w 0x4f624680d3019a 0x52e1fd8b4318dd 0x15cc2a48c1311f5 0xbc409c8c7318ea) (w 0x97409e814b059a 0x1840668c1104d2 0x842c1885101a6 0x114002848d07f6)) (q (w 0x13c41668c3c80c3 0xeac636823118e6 0x1f9c09588250ec6 0x33635a885301a6) (w 0x33209cc4170215 0x1234002804500c2 0x1cc2002c3fb0042 0x1522022c7990aaa)))))))) (q (q (q (q (q (q (q (w 0x24644bf80390a7e 0x18423f857c80c3 0x3b2066c53d05fe 0x4f608580950046) (w 0x1334085800b01d9 0x152429d83370072 0x296a0a5c97f0a9a 0xe5c4bf41738602)) (q (w 0x26c01182050216 0x1e620c1c033012a 0x8a418885e90ad6 0x105c08580230126) (w 0x60c1d08495092e 0x60e03381870066 0x1cd20dec2d516f5 0xc4424982b50ad6))) (q (q (w 0x42c11484170426 0x1f401980230136 0x2012103c3fb10f6 0x25fc083810d003a) (w 0x2bca00ec069028a 0x9bc2a0852b11ea 0x2e41428158828b 0xcc420b8549028a)) (q (w 0xe841ad83b7092e 0x48411c8021040e 0x16d42ea844f088a 0x57c3d1862d0be6) (w 0x49400283fb021e 0x18b40c1801d091a 0x16d442a87a30be6 0x1114228810f02be)))) (q (q (q (w 0x8e424681250242 0x7601083fb000a 0x1c5c39681bd0f1d 0xc4411d834a828b) (w 0x125a0acc5f90f6e 0x24c1d080230272 0x1ed209cc0330136 0x26c04c803900aa)) (q (w 0x174043810a8307 0xedc24b8387082e 0x61c0c183a106b6 0x56431b813901da) (w 0x82410181fd0176 0x19c0aa8151059a 0xe41ad813c810f 0x21c23c897312fe))) (q (q (w 0x1532043c067091a 0x25fc10189730346 0x1f4423814f02a2 0x21c004800d016e) (w 0xfec0a28067091a 0x5545c98150810f 0x1bbc3548a068273 0x11426683ab0462)) (q (w 0x54c26280bb066e 0x1844bf83050a9a 0xefa09ec13900d2 0x25fc2a68045098a) (w 0x21c09e845d08f2 0x8411c8145003a 0x140f1848d07f6 0x21e6358c56803b))))) (q (q (q (q (w 0xc04467857f09e2 0x13c427b8086827b 0x13ac1668c60810f 0x52a0a2c5830afe) (w 0x4f40f38145010e 0x16d442a826f0fbe 0x484227845102be 0x3341fd810f024a)) (q (w 0x26a043c47b0ffa 0x2a3c07f8af30396 0x2d24409882b1776 0x11641b78c6081ff) (w 0x55416680ff07a2 0x52c1988069108e 0x5cc3fe80cd04de 0x43207fc48d08f6))) (q (q (w 0x54401b806912fe 0x33407f80b70022 0x123423d81730ffa 0x123400e8235010e) (w 0x140f183fb0042 0x2ec1f38152803b 0xc142a48211066e 0xde428806112fe)) (q (w 0x18623a80bb02a1 0xcda043c0b90205 0x25fc2a4853b0422 0x11fc46c40ff90a2) (w 0x71c55a413d8602 0x2aca0a2c54d1026 0x5ea0a5c0b905fe 0x51455a800f0016)))) (q (q (q (w 0x31e20acc8511026 0x71c5a441738c82 0x3dc14b829b04e6 0x234c0c2806502a2) (w 0x11fc428815902e6 0xa6c0e2810281ef 0x3dc05b80d70022 0x54609e80fe81ef)) (q (w 0x57c0c380db05a5 0x56608781250242 0x61c1b080db0215 0x55405d8063066e) (w 0xad4398406382a6 0x2ee1fd89b7077e 0x11740a980b700c5 0x2f7c16681590176))) (q (q (w 0x25fc2a6879f098a 0x61a031c3fb10a2 0x60e09281211356 0x5520a0c14107f5) (w 0x18c0c1847900d6 0x9404940638282 0x5640c382290066 0x1ae03381250242)) (q (w 0x175439887cf0f21 0x58422e85b5077e 0x15406084eb02aa 0x7ec101802500fa) (w 0x2540858229040a 0xcdc01c835b0136 0x160c4bf854d098a 0x24e03383fb10a2)))))) (q (q (q (q (q (w 0x5541668c730089 0x1ac030809308f2 0x186031806707f6 0xa6c005801f010d) (w 0x57a00fc0db11a6 0x15ac39a8083056e 0x1e7c2628bdf0176 0xfec428897f0a9a)) (q (w 0x19e0bf8c7680c7 0x5ca035c1250242 0x54c05c80b7030a 0x1943cf8bdf059a) (w 0xfec03184790272 0x2144030801f00d6 0x1a423c813880c7 0x7c0358063006e))) (q (q (w 0x3da01bc85100c2 0x3340a5406190a2 0x3fc00f806b00c2 0xdc23d885102a2) (w 0x78c010801d091a 0x285c1fd401d800a 0x166408d401f83c6 0x1b24356811502be)) (q (w 0x7c09a8aab0e2a 0x140f183fb01de 0x235c1fd401f803a 0x1aba01bc3fb107e) (w 0x1b34391872b07da 0x1861fd828701de 0x15f42fe82750605 0xe9c22e84690c32)))) (q (q (q (w 0x18b424b84930746 0x16cc3d184170c3e 0x1b940af85311026 0x292436087970f0a) (w 0x21042ad8231086e 0x7c01b848d00c2 0x140f183fb003a 0x15ac2438770800b)) (q (w 0x10ec2a983fb0ad2 0x265200ec3fb0aa6 0x10bc2458813125e 0x7c166843a803f) (w 0xef200fc48b0eea 0xeac1df843d0f72 0x15644098796806f 0x1f7426280370f32))) (q (q (w 0x122c00e801f085e 0x122c3b8401d87f6 0x7600e8004803f 0x41c13483e913d9) (w 0xa5c42987dd0a92 0x10bc00e80df0536 0x76002848b0042 0x1dd201bc4991459)) (q (w 0x156c2aa877309da 0xdec24587270f96 0xc045434061885e 0x10bc409406389f2) (w 0x1564399873500cb 0xca2034c5610aa6 0x182035c0df085e 0x1600e800500d2))))) (q (q (q (q (w 0xb4c43182bb02bd 0x206c487817c803b 0xc342f74061858a 0x1a60e8825701aa) (w 0x283c13384e10efd 0xb1c16480690e26 0x1234093875b07f6 0x1c4c06a85ee80d3)) (q (w 0x20c5078c108107 0x49c03482cd0fea 0x1424682b10eb6 0x2ebc536406987f6) (w 0x84c222812903a2 0x1ddc62e8b750b12 0x17cc2da85d507f6 0x14389823b0f46))) (q (q (w 0x21c32b877e810f 0x1435c83fb0e26 0x214c0698c04810f 0x21e0028021010e) (w 0x13aa049c2cd0105 0x3fc3bc837109ee 0x9a43bf877d0aae 0x4ac60882bd141e)) (q (w 0x160c42980d30dba 0x1a4043809307f6 0x1d6c1fd8021091a 0x174c1484069800a) (w 0x1c4c1598082810f 0x16d42ea8b788107 0x24e15b82b502be 0x2dd40498be10039)))) (q (q (q (w 0x160c24c8b30803b 0x1ca400e80828127 0x141fd875b00d2 0x154c032877e803b) (w 0x122c3b485590efa 0x28e2002c005003a 0x160c4ff401d8b06 0xc460989b880d3)) (q (w 0x2564c882708107 0x26e3cc85510f21 0x2edc3ba855d0f29 0x2ee32189c8816f) (w 0x3c00580110c09 0x34e23d857e819b 0x3c00580110c05 0x1e143a987f881ef))) (q (q (w 0x13dc61c411b8dca 0x2b5a090c8510ae6 0x4962c184e903fa 0x4d62928bd50a4d) (w 0x26209cc42f11e9 0x82427441418742 0x1d2427687468297 0x17020a8c5530ab2)) (q (w 0x160c53b415385e2 0x60e002859c82b3 0x68e245823b0e71 0xce410b88571195) (w 0x24b41ce84d709a2 0x16d442a85d50c26 0x1cec3a283ab0346 0x1c2c39e85830306))))))) (q (q (q (q (q (q (w 0x60e00286f50e86 0x60a0d1c5510e91 0x2faa0a8c00502a2 0x56452f41bd8b06) (w 0x153c39087490106 0x1c820e2c7410ab6 0x155419b8a5f184e 0x1ffc3a485330a6a)) (q (w 0x13240e2874709da 0x1cec24581bd0996 0x60c3a0858302a2 0x54c52f4151800a) (w 0x22f411d41538e82 0x71647a8417037b 0x1ce43a283ab02a6 0x1c843a4848b0106))) (q (q (w 0x15642ad854f0e76 0x1d040a884990e8e 0x140c1870b0e7a 0x54646f87028107) (w 0x1cea0a9c19914d5 0x151a0c1c7390916 0x110c2bf42078a3e 0x160c2738125045f)) (q (w 0x8e622882ca846b 0x2cbc429813d017d 0x1ac19b89b9020e 0x844378842f01be) (w 0x1d04010848d04b3 0x1aa144c083000a 0x20c144848d0d76 0xab663d87428513)))) (q (q (q (w 0x105c26284f11901 0x1d044098b491336 0xa2415681a30e7a 0xace00287430422) (w 0x1ae03582590d75 0x9662c188c301fd 0x297c27b827d0afd 0x28741b9898701fe)) (q (w 0x130414d82950996 0x8442ec89ab0b06 0x261c52f42d18e82 0x3fc257836f131a) (w 0x176412c82d10352 0x1d0403583490b06 0x1d2212cc9ab0422 0x113c5a042d197fa))) (q (q (w 0x155439042d3915e 0x24c47e8a5f05a6 0x9643a482d10932 0x1d0403582b30512) (w 0x20c4d58021000a 0x860fd837c800b 0x1ae503855f037d 0x2d4c399855f0f25)) (q (w 0x9662ab87608107 0xa0432342898eca 0x10c44e088910322 0xc62159c54d0a8e) (w 0x6ac06742d185d2 0xe7419c8a2b0986 0x14bc2da845d0c26 0x122c1d687610476))))) (q (q (q (q (w 0x160c38c876f0d02 0xb440b48ab90aae 0x20c0cb800505d2 0x155c2a78794819f) (w 0x284c10b40cf819e 0xe6c1ce84d70672 0xb440b48685075a 0x15442ea86130f36)) (q (w 0x122c3b2823b0b6a 0xfec2c18ab90ee6 0x20c0cb87930e3a 0x1df2067c005019e) (w 0x33e06787790aae 0x226a0a9c1531099 0x1afa169c367022e 0x1c9a16ac72f178a))) (q (q (w 0x8ec38442d9968e 0x2bca16ec2d50abe 0x283217fc2fb05ee 0x12f2182c4630fde) (w 0x160c18e81cb0386 0xbec17b806a8613 0xc96184830d8632 0xb72194c4171025)) (q (w 0xc6219fcb37117a 0xc9419f88cd05fe 0xcfa192c32911b6 0x2f44194832502d2) (w 0x143e588db0916 0xbdc5394325819e 0x301c539434b8322 0xba42988a871262)))) (q (q (q (w 0xc94168816506b7 0x317a192c005019e 0x149a1b0c81106ca 0xb621b2c27d050a) (w 0x2334035437b941a 0x1ae18c831d0406 0x2cdc45b80d517e1 0x70c20b84c10672)) (q (w 0x1ac31f88f50996 0xc9418e858317a2 0x1bba035c005174a 0x72c1c0ca070aaa) (w 0xc945d2806b0fba 0x1418c831d0406 0x244045839680d7 0x157c2a887348117))) (q (q (w 0x188c3db82d50123 0x22c08180c107e6 0x25fc246844d0882 0x14a45e884170772) (w 0xa0c31f85b70a92 0xc1c0c6853504fa 0x13fc42880cf00d6 0x1418c831d0406)) (q (w 0x157c38c406b864a 0x159c343408b8e12 0x145428684950466 0x16d43d188550c5a) (w 0x131459b809b05ba 0x2f4419f84170a9a 0xc145a386ae8507 0x125431b87b705b2)))))) (q (q (q (q (q (w 0x2cdc141848b08ca 0x14035816502d2 0x1b5a035c32507f6 0x1d82141c8850916) (w 0xb2a16ac7670aa2 0xdf4320852b089e 0x2b2c11e42dd95e6 0x160c16a85cd0f56)) (q (w 0x235424b86370f6e 0x72c59b854d082e 0x2a2424682dd049e 0xc641728851063a) (w 0x1f740e5888485bb 0xc6417282dd0916 0xc74544885111aa 0xc9403580cf000a))) (q (q (w 0xb5424580b685bb 0xc9403582dd0006 0x157c394406b8b06 0xc9603582dd8ef2) (w 0xb4419fc5510efd 0xc940358779000a 0xc941ad80ce85a3 0x33e00282d102ca)) (q (w 0x1d6c245855d0ed1 0xc9416880cf0006 0x1ae2c1806b0ef2 0x70c067cb491569) (w 0xc745b0830d0396 0x5ce008817285a3 0x2502186c36308b1 0x21440b9814501f6)))) (q (q (q (w 0x1416882fb05ee 0x644129432580d6 0x14c456d435b831a 0xe1e1ad8a7304a6) (w 0x2a1c22e88211569 0xfec1c382050afe 0xc9418b835b0452 0x141688169166e)) (q (w 0x1b42bf42d180d6 0x1cbc2aa8794864b 0xb4616883878122 0x28740958a151665) (w 0xba4030881101b6 0x37c246806190a6 0x30742cc86288727 0x85457a83978bae))) (q (q (w 0xa5c14d81990386 0x2a6440882290726 0x1403583fb05d2 0x15440df439385a2) (w 0x2a2418c82e50dde 0x2d9a1d0c169119a 0x1d9c35a83b788de 0xef606080df0ec6)) (q (w 0x10e21dfc783165d 0x2cba1f4c7630916 0xfa61f482330cfe 0x122c1f6c5510ecd) (w 0x175c3f4849508ca 0x6641df83e9042a 0x1aac00183bd0536 0xe8459b8583063a))))) (q (q (q (q (w 0x25c415943bf91aa 0xb9412981cb0386 0xb441c983bf0742 0xace00283fb00d6) (w 0x70c10a839704a5 0xc1de829b0332 0xefc11482b30632 0xb4446a83930742)) (q (w 0x1403583fb0b06 0x5945e286b88567 0xe4e15982dc85a3 0xcfe0028a99067d) (w 0x23341268a8916b1 0x1acc14a439782d2 0xc6431f82e90386 0xe8600283970b06))) (q (q (w 0x307410284451225 0x18414d81c316b2 0x122c3ad83a10006 0x19ec1ad82d30ed2) (w 0x235435c833f072e 0xacc3bc877b0726 0x186002858300d6 0x1a1a035c4a70249)) (q (w 0x11bc29742b38aaa 0xbfc0908124867f 0x4860028319119a 0x156c18484990d85) (w 0xe7419c8a808613 0x2f141c9c5b50c26 0x236c59b8309072f 0xc2618e81c30396)))) (q (q (q (w 0x2f441d0c3930475 0x1abc18287270916 0x236c59b83090e12 0x18fc18e81c30396) (w 0x48600280610242 0x72c0e18add072d 0x2d643bd86b9119a 0x236c17b81210e52)) (q (w 0xc7418c820300c2 0x12641b24121800a 0xd9636987f28613 0x49457284a706f9) (w 0x1e6a1cbc58315e6 0xc262aa855b0612 0x1cc41dbc0d5076d 0xc2438486af0e6a))) (q (q (w 0x1c7a1decbd1174a 0xe8438443bf8742 0x70c59b83bf0aaa 0xef41cb88cd0396) (w 0xc64101806117a2 0xe860908005063a 0xef618c82850b6d 0xef41cb81cb0fb9)) (q (w 0xc6410180610742 0xe860908005063a 0x293a1dec5550e51 0x1cd2090c1210742) (w 0x1c2433886af067e 0x4409a8a52867f 0xbfc09284a70ae6 0x230209ac2f705f6))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c342811517da 0x156c09a818f13be 0x10942d08016826b 0xcec2d186130c5a) (w 0x14bc0db85b50f46 0x1cc411d80d50466 0x1cac3388a070d5e 0x3bc09a87090e46)) (q (w 0x2f4417b82fb07f6 0x5a40b28061091a 0x5e00283170242 0x18b424a813916ad) (w 0x1417b82fb0f46 0x1aba09ac48b0666 0xe865a3837b86f6 0x5a459b8165026a))) (q (q (w 0x5c24580050242 0x1f0a00bc005062e 0x18b424a845d10e2 0xe842da87a310aa) (w 0x72c1c941358916 0x11742bf84f904a6 0x18b410a84950332 0xfec2da87a30baa)) (q (w 0xc541148169166e 0x57c56487088727 0xe4e0b283930476 0x1841c9813517a1) (w 0x8a40b48b3702ca 0x48400b8005062a 0x4541b1889a802f 0x1e643628859026b)))) (q (q (q (w 0xc241598555060e 0x122c5e8833f0b06 0x18ec28a430986ca 0x213441b88550336) (w 0x454234846d0b6a 0x1b1411e80d50a5e 0x1554159871f0f32 0x122c5e8833f166e)) (q (w 0xc2418b822906ca 0x5a40b28061002e 0x5e00283fb0242 0x13c454084c50a21) (w 0x7440cc833909d6 0x84c10a883706c6 0x1dec3ce8add1136 0x4542da88550baa))) (q (q (w 0x1ca435c867b05a2 0x4840b28169002e 0x141fd80610b06 0x156c2aa879a802f) (w 0x1cd42a787328243 0x4d400941218242 0x3c06684ef0c06 0x129c1be800b0022)) (q (w 0x160c5038af315ae 0x15ec1c487b28027 0x160c5678884819b 0xedc35e413595e6) (w 0x122c1be86d70f0e 0x2d64377813515ca 0xb8c1728a0915e6 0x2c0211ec58305d2))))) (q (q (q (q (w 0x25ac0ee862508a2 0xc6418b816904a6 0x1842c188d5047a 0x233211ec017000a) (w 0x4e424642b382d2 0x201c4e04139847a 0x72c2a685470866 0x73a184c18d0b06)) (q (w 0x153410a81010332 0x147431b84c50b36 0x19dc2378233092a 0xc3b186b50ece) (w 0x2cdc2c18309063a 0x1a32080c2b311aa 0xba4080430988de 0xc54628875a862b))) (q (q (w 0x160c17481390916 0xacc00b83fb00c2 0x123209cc005047a 0x207424b43158fba) (w 0x15344cb841703a2 0xcfe18b82291692 0x111422880f90af9 0x160c4ac8997058a)) (q (w 0xfec59b833e81f3 0xc54245818d0202 0xacc09c83170396 0x1841fd8017047a) (w 0x27442da4101800a 0x1d6c001823b01f2 0xc5424581010e26 0xc6418b82290396)))) (q (q (q (w 0x5c11e818d0272 0x184002858307f6 0x2bcc0358640802f 0x8d4253817280d7) (w 0xfea07cc2f705fe 0xa5c0608229109a 0xe5c41c827d0332 0x18400b848d01f2)) (q (w 0x1aa080c203000a 0x80c0808aed04fa 0x3e2035c01700c2 0x24ac14b40f985f6) (w 0x5ea080c28504fa 0xa5c14a890f01ae 0xa6c5a28a1c8273 0x19c408a8666846b))) (q (q (w 0xe6a11eca490466 0x66432c823d1542 0x31c41b18139046a 0xe5c10481fd10b2) (w 0x5942c18b370202 0xfec035831d02d2 0x18400b848d01f2 0x66454040f9800a)) (q (w 0xce428a8215098a 0x16d441b88550baa 0x1e7456e82d1022a 0x3e4394877b0d72) (w 0x1ac18e816902ca 0x3e61fd800500c2 0x4060b48b371061 0x1dec33d88491135)))))) (q (q (q (q (q (w 0xbec1b184650202 0x2bb413e801310b2 0x5940b480f90916 0x5c2c1806b063a) (w 0x15fa009c00500c2 0x94c1028625019a 0x22e4030858306ca 0x4c18b831902d2)) (q (w 0x2cdc1cd406b800a 0x1ca2066c61502d2 0x175c2cc80cd05a2 0x4e411a8199042a) (w 0x8143128c7106c6 0x8a4035825303f6 0xc6445c831702d2 0x1842c183fb0026))) (q (q (w 0x2382009c005002e 0x4d419784a515de 0xb8c172817315e6 0x2c04312406b8b06) (w 0x2bb412e813503ba 0x210a066c583091a 0x206c0608199109a 0x3e614b8295121e)) (q (w 0x2bd436b88110005 0x1892001c25d0b06 0x3e4001896b08a2 0xc5c11480cd15de) (w 0x214c46a806b0632 0x5c03085830026 0x37c4a04003800a 0x5c001848d0027)))) (q (q (q (w 0x24e0498ab480d7 0x24a066c3730309 0x122c0d488d3031a 0xc030801700d6) (w 0x31c41ca805c80d7 0xba40c2812b03ca 0x4c24680cd0316 0x1532009c8d310a6)) (q (w 0x72c0e1829b01f6 0x1ac0098319062e 0x5c00182b300f2 0xc6a001c00500c2) (w 0xbdc0b9400585ca 0x1ebc2be401385f6 0x158439940178a7a 0x156c3b9405d8ab2))) (q (q (w 0x1a8a02ec05d0e4e 0x23d2030c6990ab2 0x1b6a035c5831306 0x24e008800f0016) (w 0x33e0d484cb019d 0x4e00982e905ee 0x93c126801702e5 0x5e18b831902d6)) (q (w 0xb1c40d8ae7052d 0xc5c18c816b1622 0x3de3c380f681bf 0x4060b883ab1179) (w 0x1a441d58115117d 0x57a09ac6890d42 0x2ba407c413997d2 0xc5c1148b11052e))))) (q (q (q (q (w 0xc55e801281f3 0xc55e8017041e 0x109c5184017841e 0x14f42a4857d0af6) (w 0x5ac126824f02e6 0x122c1998319062e 0x5c24583330026 0x2cda009c20f0006)) (q (w 0x1db4049401782ce 0x1edc5c682148127 0x2cdc19242358b36 0x94a11ec2fd040a) (w 0x59c31b823d041e 0x8f617e83170632 0x2cdc168c8eb092d 0x8d431b823d0396))) (q (q (w 0xc6418b81670452 0x1d0a009c01305fa 0x1f341b3872112d2 0x1ce4087848b0e76) (w 0x198c0b8815f0736 0x8f631b862d0f6e 0xc560cb89330cb9 0x1c8218dc48b0e71)) (q (w 0x14c418a43258f9a 0x107c2be88cf0e72 0x8f424a849708ba 0x160c09e8c830602) (w 0xc00987410d26 0xc9439d413d841e 0x1ce4087848b0de6 0x125a11ec17102be)))) (q (q (q (w 0x105c4dc43019906 0x1e8c3168301062b 0xc0098693047a 0x1f943de4301841e) (w 0x6643e682170e42 0x43c245829b0e76 0x5840af87390182 0xc962cd87b702e2)) (q (w 0x297c192863717cd 0x1a4c2b2813d0602 0x4f610780030026 0x125c39d841f0635) (w 0x5c450681828603 0x320c18283008307 0x1ac40c187a30c5a 0xc0098693027a))) (q (q (w 0xdf45a64013841e 0x2764100893a827b 0xb6424581388307 0x122c5cd87668273) (w 0x1edc09c430188ca 0xc6e18084930c6e 0x18dc192c2290469 0x124c2308a58865f)) (q (w 0x8d4339433f892e 0x2cdc24a84610f32 0xcbc19fc229067e 0x19e424586768727) (w 0x7c3b14395875a 0x192c24b84950bd2 0x7e1148235072a 0x20b21cacb37092d))))))) (q (q (q (q (q (q (w 0x107c47584c5166e 0xc11a864b072a 0xcbc00f8229041e 0xc5c18c81670726) (w 0x1e6423786c08727 0x124c09a8101072f 0x1a442ad86a28743 0xe8420b841f0d8e)) (q (w 0x107c345820f0006 0xede10780030742 0xedc180868d0089 0x1edc3e6432f865e) (w 0x10dc1bd83b78c6e 0xcba1bdc6370f6e 0xc5c1c9816b049a 0xcbe10780030632))) (q (q (w 0x23ac1ca82350c6d 0xc5c114824f0396 0x2ffc00f4235865e 0x5ac1298c1d024e) (w 0x1e1a00fc20f0006 0xcbe24b80f90756 0xcbc20b854501f1 0xc6411a820f003e)) (q (w 0x1a343c3401f862e 0xcfc0b38a7901be 0x83c001801f086e 0x7e18b8319046a) (w 0x37e352841f0ecd 0x7c31b8325062d 0x72c4b889c2803f 0x7c0c683170386)))) (q (q (q (w 0x2b5c1bb401f846a 0x34054850308b2 0x39c3d7833107b6 0x13242008435091a) (w 0x243c2a48547095e 0x9f41428839052e 0xc6a07cc5830322 0x8d610780030742)) (q (w 0xc2634483090d41 0x107c3b183010d19 0x122c180c0df0612 0x8d41b2820f0006) (w 0x1a2408a8690846b 0x1edc09c815f02e2 0x83c00182350c6e 0xd9209cc01f05f2))) (q (q (w 0x3e40b98139086e 0x7c107800310a2 0x4e6428817281f3 0x7c07c82e305ca) (w 0x8d61278ba681f3 0xd8c06680910ff5 0x9ac0a6836508b2 0x151c4e1831d154e)) (q (w 0xa5c0e381a70386 0x58408780c10536 0x1edc173818d02be 0x8d400f83950c6e) (w 0x24607c8bed01f2 0x124c24b83ab072d 0x8d60d48970819b 0x43c60882691671))))) (q (q (q (q (w 0x33431b87b702be 0x62c0c68091060e 0xa6a066c01f01f2 0x23ac0e383010b72) (w 0x83c001848b019a 0x2d9a066c0f90122 0x3342328771186e 0x6340488307031e)) (q (w 0x7e00f80f90316 0x7c0488a7917dd 0x283436240cd81f2 0x33431b87b70aa6) (w 0x30b200fc091003e 0x4043a240918182 0x1a4c2458ad1019b 0x124a07cc20f0006))) (q (q (w 0x3e439d8461076e 0x1f3207cc7210e92 0x122c39d8461190e 0x1a4c07c841f0e72) (w 0x83c00187490e42 0x1d0a07cc013003e 0xc061b183670306 0x1cec35881270de5)) (q (w 0x5c2183c46108de 0x122c39c841f114a 0xc2610780030d26 0x8f611e8a0d0d61) (w 0x1e8c31689790925 0xc1c184873b047a 0x7c349874916e6 0x8f610780030026)))) (q (q (q (w 0xb2404281ff02a9 0xbbc0938739058e 0x11bc39d86b10916 0x1d242c1845d08c2) (w 0x85c0dc819e810b 0x17240e881b98426 0x4642c582ef0592 0x27406286b1021e)) (q (w 0x1edc0b08a0d02be 0xa1c24986370b36 0x21439d87370da2 0x7c10780030d26) (w 0xe8c1cd43078026 0x4642c883690c0e 0x5840af809d018a 0x18dc31687b70cc6))) (q (q (w 0xc1c2108423190a 0x297c04283090e76 0x83c0018693047a 0x7c39f87370da2) (w 0x332042c0f90026 0x7c066c693083e 0x46610780030026 0x124c31b87b71745)) (q (w 0x1d2439d84610e82 0x71c048829a847b 0x118411e84170a9a 0x46439c848b0e76) (w 0x62c009801f0e92 0x280a009c0f9010a 0xe8459b80f702ce 0x5c1d0401f892e)))))) (q (q (q (q (q (w 0x125c1d5801f111e 0xa5c0d980e6802f 0x3bc00b401f852a 0x2144320401792ca) (w 0x2460808798810b 0x267207ccb3717e9 0x1904415411985fa 0x17f417b82ff047b)) (q (w 0x1e5a183c531175e 0xc6e20f83098202 0x7c25b88fd0021 0x21441348971102a) (w 0x107c00b40118b0a 0x10d417f89ea802f 0x204c3d7835d175e 0x1cc200fc5311692))) (q (q (w 0xc6c2ad82ff8202 0x3bc00b801f064b 0x1cc200bc41f07d6 0x5aa197c7910abe) (w 0xc5c126820501a6 0x4c00840d38632 0x5c1f580ef0616 0x2442a7831a867f)) (q (w 0xcfe19f8369883e 0x2a121c9cc2b1805 0x22bc24984e308ba 0x24543d183b90c5a) (w 0xb1c0878057115a 0x107c13485851626 0x4c479439585d2 0x4043c843978616)))) (q (q (q (w 0x107c18d8557072e 0xcfc1858013072a 0x155417f4017802e 0x274a080c41f0122) (w 0x2efc00b42ff831a 0x107c19241018202 0x8d400b41018202 0x3e218dc3690202)) (q (w 0x40418d8a99049e 0x5e20f80c9002e 0x40614a84b70a55 0x10b218dc4ab040d) (w 0x1052192c54d0962 0x12fa19fc29b0972 0x150c14983698806 0x40418d8b05064a))) (q (q (w 0xe5619f8325878e 0x16121d0c01715a1 0xc2c00983c7072a 0x18b45ee43958742) (w 0x1c9423087cd0f46 0x15321d0c7590ece 0xa5c14a86e30966 0xff4259829a876f)) (q (w 0xedc55385490a8e 0x12c420543bf8b0a 0x150c1b443e98a9a 0xa4c18d852507d2) (w 0x16141df833f0202 0x4c00b83950742 0x2a9c2a3431b8616 0xc941db810086d3))))) (q (q (q (q (w 0x16bc2c282690022 0x4c18d82691836 0xc5a008c0ef0616 0x18fc129816b05ea) (w 0xa145bb42f58322 0x161425989c30a8e 0xa540cc830b0026 0x15543fb431b8182)) (q (w 0x4418d43958d9e 0x22ac1b888a88637 0xdec3db82d88743 0xe8423284930c6e) (w 0xbd40b3839512f6 0x21441858013041e 0xff42a484170632 0xa042a48ad101c6))) (q (q (w 0xc6c055827304fa 0x304008801701de 0x9ce17c85fa82cf 0x161216ccadf1385) (w 0x4c14d82d90966 0xbfc00881670616 0xeac5fa41678022 0x2baa17ac76305b3)) (q (w 0x2c44355431b84ba 0x12cc4e1437b95ea 0xe5647985850636 0x30407c837b052a) (w 0x21441858013041e 0xefe1ca829a876f 0xc2c009820f076e 0xa5440a8ad2876f)))) (q (q (q (w 0x441db442786f6 0xdec14a43b782ce 0x63459c437b90a2 0xede00883b70877) (w 0x117e31683ad1269 0x1d8c33b88551485 0x1aac1f485b50452 0x150457a83df02c2)) (q (w 0xe5418d837b052a 0x1524428820f0b0a 0x1314185801311e6 0xefc06084170a9a) (w 0x441858013041e 0x2fb400b83b702ce 0x2c57b4011876e 0xc943714167801e))) (q (q (w 0x12ac00f829b0a4a 0x2d2440984cb0966 0xeac3e1401f8a62 0x1d641b38936864b) (w 0x16121cac7630ec2 0x7e1858013003e 0x163c2cd85cb0371 0x24dc24b836b0c6e)) (q (w 0x30c06281d30756 0x1d8c17a87250ec2 0x7a0dcc6d50e96 0x34a0e9c01101de) (w 0x26f4539436b85f6 0x15242598874876f 0xe8409643bf8a9a 0x10ac1fe897b1422)))))))) (q (q (q (q (q (q (w 0x3840608585077e 0x124c24b832510a2 0x4640b087a30c5a 0x30407c830b0026) (w 0x74c008801705ea 0x12cc1b4412d8182 0x23cc0dc8585067e 0x5c1858013050e)) (q (w 0x4b6096829b052e 0x4b420b83bf0b09 0x74c008830b0026 0x3041b58b2e825b) (w 0xba440882f5072a 0x6e6185801311e6 0x38407c824f084d 0x23cc18d80c101c6))) (q (q (w 0x386107830b0026 0xcfc069826707a5 0x6e40708b2f052e 0x204418b83b70a76) (w 0x4c2c288f305d2 0x50c48940d38616 0x5ac0fd82051616 0x12cc14a837b15ea)) (q (w 0xc5c18c88f50a9a 0x34c20b82e91022 0x34e18580130b0a 0xa5c14d81c315e9) (w 0x38617488111532 0x4b400b80ef01a5 0x1a92008c1d30022 0x226200bc6910aaa)))) (q (q (q (w 0x207a069c02b0806 0x94a07cc7c70466 0xe5c1c3412d840a 0x22e434e8be28373) (w 0x74e00881b905fa 0x105c3d680bb0a99 0x2ad40cc80f9042a 0x19941ad81d3076a)) (q (w 0x83c18b81190452 0x6e417e88b90d42 0x7c0dc40bb8022 0x152420b8134803f) (w 0x5ac126868b0a7a 0x2ec0dc8319062e 0x2ee00f801105fe 0x2ec17d82f70d15))) (q (q (w 0x4400f81b905fe 0x13742ec8306803f 0x13242558431085e 0x2d2440985310996) (w 0x4c2c2801f10a2 0x20a00fc1b90616 0xc2c00980bb91e6 0x3c4e5401f803e)) (q (w 0x161440a831b0202 0x9a414b88f310a2 0xe4a07cc9710352 0xc2c009810191e6) (w 0xc2c009801f01f2 0x72c25e40f9841e 0x153c37741358352 0x74e3ea82128373))))) (q (q (q (q (w 0xc7a17fc54f0ecd 0x2562183c2e702ca 0x4b40fd89130286 0xc640b58a9904a6) (w 0x155c34f432585d2 0x1a8c185801311e6 0xc940e189710022 0x7c07c8a99041e)) (q (w 0x256422e8b96864b 0x4b459b81fb1226 0x3e454c820f04a6 0x3ec47a433f803e) (w 0xba418c8811165e 0x3e4192833f0316 0x23cc18d4325803e 0x934127868b067f))) (q (q (w 0x2a6418c832502d2 0x441858013041e 0x4607c801f05d2 0xc642a680fb01c1) (w 0x107c3b1401f85d2 0x2ab43b040e18d42 0x1be105806e81f3 0x1e7a105c48b160d)) (q (w 0x12945b24325841e 0xdae28289d886d3 0x60a1bdc1230cf9 0x14243ed41838a0a) (w 0xe5e2c18bfa872b 0x2ba2035c4cb00d5 0x142454843a18156 0xf4e2c18a92877f)))) (q (q (q (w 0x2aea1efc49d1289 0x2c8416443e98a12 0x119e24c8524884f 0x33a0a2c18d0289) (w 0xeb41cd40cf831a 0xf74198896e88eb 0xdf223cca7f07a2 0x190409e449d8402)) (q (w 0x127e0fd81ea827b 0x19c2250cc530d0d 0x2d8a259c6850ab6 0x36225cc2e505c6) (w 0x30843a540d9831a 0x138e1048ae489c3 0x13ae0d08507104d 0x13a227ac26702fd))) (q (q (w 0x153c3cc44ff8a0e 0x2482291c7970a23 0x6342c045278672 0x14be1e384528a5b) (w 0x14fe503855b16c5 0x1516394855b0ef9 0xb122aac55b0e61 0x15be57a82950432)) (q (w 0x160616482f11701 0x16062c081db1701 0xb1c0e882cd10c5 0x99c0be45878596) (w 0x1e2a2c4c2c9058e 0x1e9c1884335866a 0xee422e862e8b17 0x14a22c7c45b08ae)))))) (w 0x15843b843c18782 0x5998e62 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(2,869297544030847121),(5,1026919682631073927),(7,1026919682631073931),(8,106115153797167),(9,1004403328727646255),(11,138550948593688),(14,1017936125694886031),(15,76473118249173041234149529),(16,1026919682966642856),(18,12282093703),(22,8781695138456325701800),(24,139104060137653),(27,8966189605741202292871),(34,16912957552),(39,1103507265045233832),(46,16242131130),(48,133055537938456),(49,1139544312159510685),(50,139104530129049),(51,100615112966278),(52,8670987650769452613770),(53,124259780976809),(54,193528878342224),(55,130302598029450),(60,11678122127),(61,117659959230615),(65,16242262202),(66,98968060395688),(67,2029367053930761338902),(69,128655344189494),(70,1585400117392580696),(72,9297717512835628195865),(73,981883686357368922),(74,76473487305651705297133714),(77,16913350768),(79,846853145309220565352855535686),(81,1950159254032089135),(91,16913350874),(93,16242163898),(102,864774697849118784),(103,139100704661673),(105,14564253847),(108,138554706895017),(111,9298122867041077305433),(112,963853890657984601),(116,8929066404873044705419),(117,1094504467595501786),(122,1292624905967648790),(123,98967590600816),(124,1053959970750283865),(127,16980213913),(128,16913416414),(136,15089733908563463725062),(140,139101174210705),(141,33853022344527157685223464),(142,29058850871),(144,16913416378),(146,71335294344913888814252206),(150,1067450430144184464),(154,1071980968410489001),(156,100617394946216),(158,76472970675220451356410024),(160,6493974569610265067601),(162,1139529465464283305),(165,8781708649255677567146),(168,601710798849949524908637053062),(169,8781668031637416697878),(172,9335110971469245931693),(173,436899746758737942),(179,1026919682631073959),(184,19193847833),(185,1026921332435419304),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,133606435012781),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,16242262243),(206,1324083581899038726),(207,1324087979945549830),(209,138551350878272),(218,61151628041330302333717644049476083722),(220,1135006073687965811),(222,436897548205686839),(223,1053941280395296874),(226,761161669178687543),(233,26391433527322),(234,2150183023526277184971203076702218),(241,117660630597718),(243,837765199746654346),(244,1053944579064430763),(245,1053937981860438154),(246,71939720181062681064751242),(250,133051108532248),(251,100617059377302),(259,133606233890995),(261,1094495120471548039),(264,1646745),(271,788223404620783751),(279,9335115473419337556156),(282,133603213631657),(283,123616834470152191827386402),(284,8228234256805835194538),(285,19193847863),(286,76473524235190090077667496),(300,128657222688854),(301,11289920815357093109778),(303,100617462005907),(311,837769598330101906),(312,1089971177462849682),(313,8412584596254762442891),(317,124523639335178673135697940),(321,564568062428469947000065065046),(324,133056612188246),(342,133056612008000),(345,106114214731921),(359,981902378725490711),(360,193529616539728),(361,508965587872096273),(362,138554170327126),(364,62128917250070),(366,15704997984),(368,2515266397298923014271456770277404),(378,963823652477517846),(383,138552827338838),(384,73451025056554050428428352),(386,53332421509149),(387,869297544232149145),(388,8928737595365163458585),(390,990912328638873675),(394,16980025433),(397,8633945524040772264110),(402,105562780344367),(404,16980533337),(407,15704998000),(409,139103590629532),(410,16242262245),(413,53332153016342),(415,8191223666271743025326),(421,1139544861848379573),(425,846779546028318867),(427,1094502817254269129),(429,99517682008208),(432,626465065573366618506594238632),(434,16913219770),(436,1094502817254269082),(437,133606435012778),(438,12175328519691929477130),(445,102815948316811),(446,1026919682631098536),(448,1135009372759752872),(451,16913350842),(457,16913416426),(458,127558516924591),(459,1004403334030155911),(460,194069171617862),(464,103366643605651),(475,1139544861848338609),(478,12483272800),(479,12282364079),(480,1099011914171326642),(487,8966135553199758000274),(489,1004403334030155942),(492,9664462929),(495,3874140543242431954978),(500,8375632554165831827623),(502,138552827273302),(503,15906463915),(509,1425454),(516,16913219696),(518,564567761230167837053526679702),(521,1049460773398061206),(530,123314123386407213708361757),(531,8154375214670621786268),(532,1026940026482163865),(534,1094495120471548102),(540,15705260144),(541,16913416361),(548,133055739748507),(559,194070312468497),(562,138553096110173),(563,134156727967954),(568,2515266406971510306941989988876316),(570,183624952004625),(572,599233709365912283561411625098),(574,1139536064882999453),(578,138553297944732),(579,4169450602750603173935),(589,8929296118144344219787),(590,1067478468093370536),(591,1053939631262097546),(592,138554169753616),(598,15705260128),(601,133053390389264),(604,8929093430319905046642),(611,197919140020264),(622,9003105606939157643476),(624,188030850195478),(625,76171108353383043224281258),(629,8670811988390934077609),(630,139104530292918),(634,842273747645841542),(637,3210026235790281293849),(639,1062978719843737770),(640,130307833036972),(641,138554371571884),(645,391843957598208026),(648,16912375920),(654,508963939007823920),(657,16913416304),(659,999917878961037335),(662,1089973376687399081),(663,8966117539901095993546),(671,1089973376486047912),(672,1135041812513849524),(674,16241868896),(682,12483190896),(689,14352125398379102158906),(695,564557484327561832542917460136),(704,76472970648196653763477643),(707,6899884008967802060847),(708,6936818045460759527558),(709,2398346971951317467174),(710,14315123789751604543522),(711,549711573584510956456020467734),(712,15089733908562725388294),(713,15089887040847405711394),(714,3449143),(715,4169432579004432842800),(716,14631256176),(717,3547439),(721,3481873),(722,3514641),(723,3449113),(724,1049431081818857606),(725,3416349),(726,3547421),(727,133603213631638),(731,16376324249),(733,14499591230488700059682),(734,14647165183078376472610),(735,14794739135668052885538),(737,14905527720590388707386),(738,8228094636420488282251),(739,3186983),(743,119303521927194),(744,100617059246215),(746,3481903),(748,1139536064883155144),(751,15053101673180065120314),(752,3383607),(753,8412584596255769239727),(754,3547447),(758,3350841),(764,3547457),(767,14942313105852063088706),(768,1089951383434608754),(769,80273610948720),(771,15052993570294320398402),(773,12212194982943049449538),(775,4169450606599229489222),(777,3481935),(782,3383639),(783,3449175),(786,1071985917487882413),(787,128657491755072),(788,2343067),(789,1053922586415644778),(793,1099011914909311159),(794,9335110969269954388122),(797,3874208114831176294440),(799,869290396869722256),(800,1026919683100868776),(802,76472970805842434749710536),(803,8633923006042299809964),(806,436896997980028953),(807,25841342136342),(808,8633918497494601515146),(809,1053958323832209555),(810,133605831188693),(812,5369315354),(813,4966629402),(814,9335106468968929001672),(817,3383631),(821,123617277192009961460531234),(837,810742502202212376),(838,193521630584924),(853,106115422879917),(867,16309223605),(869,819735405792378934),(873,16913219643),(875,963869287847886934),(877,981864992377716826),(878,80273610948704),(879,1292595222710714416),(883,12618009843415447429145),(885,14630518843),(887,1135006073687965820),(895,133606435258439),(976,1504264404458881094),(977,3383583),(978,2629919),(980,35737886392342),(982,3383599),(983,134155251400856),(984,2891798),(987,3547423),(989,1058448728514674830),(991,9335052420825128337562),(992,1441214007528063023),(993,981870488190722141),(994,94019452592175),(995,1585329197751664657),(996,68916963040788673358667911),(997,15705260218),(998,19193880635),(1000,1094477525801844870),(1001,1071953480082833547),(1003,19193585689),(1004,139104596893867),(1006,15571017881),(1007,139104530088114),(1008,2629654),(1009,35738154827798),(1011,963850593868234838),(1012,3514721),(1013,4169401060404111015983),(1015,157786428899408),(1016,707150362641645626),(1022,16980418780),(1023,1099011915513610422),(1024,436896997308579865),(1025,66497856896844568011686036),(1029,64684652643872754857623598),(1030,127556637876399),(1031,14315123807345938333762),(1032,16980418748),(1033,16980533464),(1034,106115422896301),(1035,16309330098),(1036,1139516821147631770),(1037,103366643826827),(1041,3579082729848245289008),(1044,1062978718233223343),(1045,139104530219186),(1047,133606502391978),(1048,53332488618058),(1049,139104530268376),(1050,2744607),(1052,103916131229862),(1053,48384350666777),(1054,100617059385486),(1057,783706608773414958),(1058,116560246309013),(1060,119857237196827),(1061,16309330130),(1062,26391433494550),(1063,869297544702107818),(1064,229),(1065,102816619372691),(1066,3481969),(1068,1071985917487980717),(1070,6494024117452704669832),(1071,1094477526070509718),(1072,16616688737389691836617105506075492358),(1073,292766964349526058),(1074,1071985919098314891),(1075,8781492448434943303822),(1076,8191345281055680061587),(1077,139104060407989),(1078,8781492448434943377550),(1079,1103514963975757970),(1081,1139544860908855483),(1083,1657454966879428688),(1086,1094495120404332698),(1087,999917328870465671),(1088,1026942225639629000),(1090,68916815340722098231640220),(1091,14496964777),(1092,3568289389565677743199059641352936864568516630),(1093,1094477526070542490),(1094,869297544030929050),(1095,12953428128),(1097,134154915750057),(1098,9335147000265929572564),(1099,954875282531164297),(1100,119311374540934),(1101,62127373238289),(1102,1585320401323089945),(1103,134154848641193),(1104,999917328870744214),(1107,436899197539819542),(1109,999919527894032538),(1110,157236001456153),(1111,1094498968359362743),(1112,8818597630506947985612),(1113,30790016974870),(1114,1441220604597829661),(1116,106115489833113),(1117,134702725243050),(1118,157786428866640),(1119,53332220182554),(1120,53332219740177),(1122,436897547735875654),(1123,48384350765078),(1124,436897547735482390),(1125,1657386792527921249),(1126,106114214789265),(1128,133605831123154),(1130,106115422724249),(1134,133606435102930),(1137,23689642006),(1138,4612122915974116999197),(1139,999917878962176135),(1141,1900633),(1143,1657386792527863856),(1144,157236001693722),(1145,1925342),(1146,1769641),(1147,139104530301148),(1148,8191340772507713495179),(1150,133605830877365),(1151,8781708650907428405452),(1152,1094505567106998442),(1153,9335115476168116633800),(1154,9298262528660526661756),(1155,869297544366366874),(1156,1058448728716075035),(1157,22415990864),(1158,11806425149669825175577),(1159,12282380423),(1160,128108339847346),(1161,1139540462862344379),(1163,999917328870326407),(1165,1139544860908806301),(1166,9298230999068712870090),(1167,292764765796040729),(1169,13023910282176974159889),(1171,8781442908838840983698),(1172,68916963058801972490772634),(1174,183626025934922),(1177,130857052070089),(1179,62128917250122),(1180,8966176091094164095180),(1182,1139544311555875029),(1183,1139544312159592629),(1184,12282306710),(1185,133604757168309),(1187,995415378108162204),(1189,8670960626972128403595),(1190,202866405605456),(1191,22416023632),(1192,138554371547308),(1193,601707171482019217629267410998),(1194,130857051955366),(1195,76473192009122789901680778),(1196,1139516821147566234),(1197,29319845722916825340444701),(1198,1585335794821431325),(1199,8412701704141543784598),(1200,1089975025887764626),(1201,8929066404872709161106),(1203,73148203431966121018425546),(1204,1139539910891774106),(1205,1058452027854921882),(1206,999920078253408331),(1208,133603213631654),(1210,8191327264457543041159),(1211,193528610037857),(1212,1998937),(1213,125358889951436),(1214,1071984269831381206),(1215,125358889861273),(1216,508966138500882520),(1218,1769673),(1219,9335124487215729164461),(1220,15772377303),(1222,16980443317),(1223,1139539913106481325),(1224,139102986395829),(1225,9335147001365508333783),(1226,16242262234),(1227,8929070911221921120426),(1228,13577902622674797863020),(1231,16376332489),(1232,139104597016685),(1233,157233853972505),(1234,133055538266176),(1235,133605831139541),(1236,12282151047),(1238,1094478076094898330),(1239,8966117539350199099539),(1240,1094477525197996179),(1241,1999017),(1244,16980312245),(1245,30790016974873),(1247,12953550897),(1249,138554707345588),(1250,15570804917),(1251,96768768688297),(1253,116009685147786),(1254,1017936123144822919),(1255,128655075008566),(1259,1058448728716075162),(1261,102266796220470),(1264,1135035758756839558),(1265,102816485294234),(1266,819754099772031030),(1267,1139531114798727325),(1268,66499000698575868324937745),(1269,133605831155925),(1271,8781442908838572466311),(1272,1058449279075868826),(1273,133605830910133),(1275,1139544860908757171),(1276,999920078253801619),(1277,1071984269831037097),(1278,1094478076094881962),(1282,1139531664621707437),(1283,837768498281513018),(1285,103366643761299),(1286,19193880605),(1292,1103514961828012178),(1293,8966144560948835467414),(1294,98416425255046),(1295,8966135548799832473746),(1296,1094498968963571890),(1297,73450582456316567458594962),(1298,139101174407344),(1299,12282355862),(1300,4827778040735130712100415426609286),(1301,8781668101465398689926),(1303,1026938926769209543),(1305,9335151499467107565724),(1306,134706416558269),(1307,76171108344370893549813914),(1308,1071980970490773647),(1309,4908892835657731691631724427624587),(1311,5903611203607747166289),(1312,1139544311555645623),(1315,1540279456911474743),(1317,47832514355250),(1318,16912220219),(1319,16912957536),(1320,8929021365024385925136),(1322,1139516821147066461),(1323,68915892971992665942253714),(1326,8781496958631842013354),(1327,864790096045736000),(1328,824256600088977543),(1329,102816283992218),(1330,8191340768108727459987),(1331,1071980970490773638),(1332,1094505567107219622),(1335,76473487157030168680571050),(1336,76473560948512811589664939),(1337,1139544861848338604),(1338,130307833036971),(1341,119857237680263),(1342,183625623232592),(1343,8634076146023963771018),(1344,129208187142310),(1345,67103352950441142543122578),(1347,139104530301116),(1348,106115422920864),(1349,1139513522210095274),(1350,8781442908838773792903),(1354,13578388967447981588528),(1355,7969754632302258978961),(1356,139101174456496),(1357,8191345281055680061597),(1358,1139544311152943261),(1359,130857051742377),(1361,911230263721065209849025527856),(1362,128108407193804),(1363,134704335896755),(1364,134702456807590),(1367,1089954680358510679),(1368,139101174358189),(1371,15772401839),(1375,6936818041062713122950),(1376,1818799),(1378,100062068351030),(1379,918845935957803149),(1382,119311374590104),(1386,391843407372607530),(1388,1099011915781652647),(1390,79172421288017),(1392,12282380463),(1393,133055269281878),(1394,9298230999068712468650),(1398,118209782366361),(1399,15973703895),(1400,1139541010403442861),(1401,124806650757288),(1402,8412557571359201657000),(1404,106115422871725),(1405,1135041812513841332),(1406,1089950282312196177),(1407,106115489980585),(1409,1058449279075877039),(1412,8191345281055143190685),(1413,68915671624569631903293594),(1415,129758144315562),(1416,68915893003520062491336849),(1417,1094478076094898346),(1419,133603213631623),(1420,8412557571358731862166),(1421,8412557571358731853959),(1422,8006783227888810475654),(1423,1139514622124294240),(1425,16980353237),(1426,29058883613),(1427,9298262511619103187123),(1428,8781474434036232470663),(1429,8781501455634198216843),(1430,9298230999068712509610),(1431,1026923531660001430),(1432,8781668110261558780038),(1434,1058452027854938281),(1435,9664471121),(1437,1139513522210095258),(1438,1004423126850265222),(1439,1094495120404078731),(1440,8670987650767372263578),(1444,16980533480),(1445,119853948862539),(1446,1139516821147631786),(1447,1139544861982597307),(1448,70730351788211268782022794),(1450,117659959230487),(1452,98967590600800),(1453,963872585039691799),(1457,1089970077414260850),(1459,62128917282838),(1460,8966176069101918019757),(1461,1441214007528095791),(1462,1441187618913443865),(1463,1288158698595041455),(1464,8412557571358731714695),(1465,134702725259445),(1470,23690084422),(1471,1099011913835569335),(1473,8781708628364822446255),(1475,7896017208799139078230),(1476,123315045737123898500644930),(1480,42041805156286080216497951413611749590),(1482,11843372707403870634032),(1484,212947450041573385342862573574),(1487,133606434791593),(1492,226506979418204),(1493,2515266397298923036788905084207132),(1494,3383318),(1495,139104530170044),(1496,1139544309005426861),(1497,97025631923314147166126128),(1498,1094504467595239597),(1500,2629658),(1502,176475307458585),(1503,16980533417),(1504,1657386792259428400),(1505,133055269781590),(1507,508960090381041686),(1508,16242131069),(1510,1071984269831356585),(1512,117660227911766),(1513,9335151504965135564988),(1515,869298093987930257),(1516,133056477839526),(1517,157783140196394),(1520,83017490464816),(1521,1139544311689871517),(1522,193521630584920),(1526,1384537),(1528,138554170064950),(1540,1134975279107006481),(1541,76169411027718040785748122),(1542,436899747296108599),(1548,1134992875521056829),(1549,12282380457),(1550,106115422855322),(1551,689133216292995161),(1554,1004420377198420107),(1557,16242262141),(1561,16913416410),(1567,14497161385),(1569,130855172645030),(1571,1914091971287982128),(1572,15704498272),(1574,4169450602748791193647),(1575,1103512765757858006),(1578,138550747488352),(1589,13577312604388260847663),(1599,119857237327899),(1601,105559626489920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570530 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ea082c16f0209 0x1624164805b001a 0x167614089f682df 0x1a8a2cfcae30ecd) (w 0x14aa2d0c69f0aae 0x1202058c0af0162 0x77c16544818caa 0xf0629b83c08b73)) (q (w 0x28ea29bc26712ad 0x259a2e0c00d0256 0x115a2e5c3310716 0x21a22e6c3710256) (w 0x31c34f45d38792 0x17a606089168bcf 0xcda2f5ca2f0859 0x15443b745ef8f0e))) (q (q (w 0x17ee5de8b6c8be3 0x12522fec4a311fd 0x120222fc3ad08be 0x120607584990722) (w 0x1da2302c0c716cd 0xd0c3e446098f9a 0x212c20284ba8c2b 0x18662c184a3094a)) (q (w 0x12641c8893d0905 0xcac4a340eb81d6 0x195e07189748c5f 0xba32fc8cb0ee1) (w 0x204c369402f8332 0x199615887ca8cc3 0x199e11883bf07f5 0x1b4a334c2311045)))) (q (q (q (w 0x1d02338c66501d6 0xb3417e83fb0cd2 0x17f440885ef0a0e 0x19c423f847d0eee) (w 0x105c1f0842b0cca 0xbf622e86d30cc2 0x19021b3c36708bd 0xb24163826503ae)) (q (w 0x17f60d889ee8bdf 0x217a330c7d10ca1 0x1e42332c1b301c6 0x1a343c846698756) (w 0x14240d28c428ce3 0xd1c0d884c28ce7 0x142454f46758a12 0x19fe29085488cfb))) (q (q (w 0x29721bdc37b001d 0x1a461878229059a 0x1a761c883891051 0x1522353c2a50fd5) (w 0x120405b46a987ce 0x1abe2ae87268903 0x1cba358c97b133d 0x13b4357c2fd0d5e)) (q (w 0x1a4418946b38902 0x1a7c2ae86988d23 0x1af64e787108d77 0x1b36127824d1109) (w 0x1de43bd82d30cf5 0x1aa2169c7690d72 0x1a9c345467b87c2 0x297c58f89e501ee))))) (q (q (q (q (w 0x28cc5df82f105da 0x14c4359845d0cf6 0x1a9e56083fb0902 0x1a9a11ecaf30479) (w 0xa0a353c48100ca 0x28cc17682f1177e 0xccc29883eb0cf6 0xa0e24086b30d4e)) (q (w 0x204a199c3f90fbd 0x2d3c408839112f6 0x14c4359828305d2 0x11fc35842838902) (w 0xbcc408847d0a62 0xa0e24086b30506 0x19ee4d680571625 0x1aba353c7a516d5))) (q (q (w 0x281a075c48101d6 0x11f44bd889f0d8e 0x1cb4298847f00c6 0x120417e86af01d6) (w 0xbc411a8af280c7 0x19940c0867b05da 0x14c45bf83cb1482 0x18e240828300c6)) (q (w 0x89a075c1f71631 0x99c149817f0046 0xa0e0118b2883ef 0xbf62c18b2b0b89) (w 0x9f404282e504dd 0x7e41ef426f862e 0xe721e5c5150a26 0x8fc3f144818a4e)))) (q (q (q (w 0x108421186068a4f 0x13143f482d08ccb 0xdb2168c5970bee 0x106c26a83f10776) (w 0xe9426386070a1e 0xcf41ce839f0752 0x18f42e3819f0002 0x7c42c9858d0c1a)) (q (w 0x21542ea86130426 0x16d40dd82770c3e 0x21343f187a90b66 0x611880c902e2) (w 0x65a0cfcaa90a91 0x17f41108a6703b2 0x12fa19ec509048a 0xe9626588f51132))) (q (q (w 0x198c1d4c48102c1 0x20d449643bb8f46 0x106e5d9831287e3 0x39a240cbdb02c1) (w 0x1e5a26ac007001a 0x6ec430458d8002 0x84c04e80470032 0x166c0b0815f042a)) (q (w 0x16422cbc2770f6e 0x84c04e8019008e 0x1eb40b0815f042a 0x7041ef40198f46) (w 0x15b42bf879a808f 0x15b622e82cd09e2 0x17e418985970621 0x171e1b7897a8b2f)))))) (q (q (q (q (q (w 0x8541898bab0621 0x16d43d185d50be6 0x18f6118815f03a6 0x2f2354c0110ef9) (w 0x5541f2827f01fa 0xb24163804d02ae 0x1dca07ec123001a 0x74c087843f08ae)) (q (w 0x13443c98b0f03a2 0x177a1f2c4f106c6 0x57c26b843f0576 0x166c3db80190426) (w 0xf94289864b0c86 0x661cd86e90eaa 0xf961d58b7d092d 0x1e5a268c563101d))) (q (q (w 0x8cc10944d78462 0x158e18a88c88427 0x68414a81f70535 0x22722cdc50703c2) (w 0x1e8c2f9862d1112 0x1a8c0b880c90676 0x1e2438280030026 0x1abe3be86e90eaa)) (q (w 0x1df43518aaf0611 0x15041f3894a8613 0x214c45d886f0c02 0x78420b85490ba2) (w 0x30451345418916 0x150404687b10d63 0x48424587650612 0x2362b28bc91856)))) (q (q (q (w 0xb343a382290fc5 0x4ac1648959077e 0x214c51386010182 0x17fa184c1e10ba2) (w 0xcec44e846d08d2 0xc2435180c90f62 0x279c2e187650d86 0x1d543c484370916)) (q (w 0x133c158808d0f36 0x2bd4545408d83c2 0xdd2184c78b16c6 0x20a434e849b088a) (w 0x13e44c7815912d2 0xb345f041598b06 0x8a412385c50e8e 0xc2427581a10b36))) (q (q (w 0x5640f0878b01d6 0xc241418b3082b3 0x65c2c1878b01d6 0x3ae0ac89950916) (w 0xb2410284450afd 0x160c07582f114ba 0x2bd2075c159132a 0x1e2c10c8295026a)) (q (w 0x3ac0eb81970b06 0x27340be421982b2 0x892184c1df04ce 0x11a62458583003a) (w 0x2d8c30081291675 0xc2423481a1035a 0x26540ef81d70432 0x3ae0ac80eb032e))))) (q (q (q (q (w 0x30cc1c9808d0ef9 0x80c117408d81d6 0x3ae2c184f90c4a 0x4544ad88c114a1) (w 0x8a422e847b0d86 0xeac4a68512822b 0x454435879709e2 0x14b40758b63062a)) (q (w 0x4843be83bf0452 0x234399808300ba 0x31ac2cb864a811b 0x1c1437487550f12) (w 0x4562138b0e81d7 0xb2a0acc07110cd 0x39a10cc2670152 0xb0c23c422f8506))) (q (q (w 0x6bc4b8430984ce 0x65c28484c2884f 0x6b4133817a88d3 0x115a0bdc29b052e) (w 0x4a4246414d829a 0x78c4c886d68937 0xdd61c4837489d7 0x14b6007800b1451)) (q (w 0x7a40f5805b0b81 0xf4e0d083d283d3 0x263c4b4805906e9 0x24021bac5830c4a) (w 0x7640a545418b06 0x15bc18b414b8b06 0x6541718af915fe 0x17cc3d18a0c8adf)))) (q (q (q (w 0x1ce411482cd0622 0x170e158820f1016 0x8842c1850714fd 0x340598077170e) (w 0xb24165827d0012 0x1e8c0af810f03c6 0x9f639c83110be6 0x124a2ffc4f11051)) (q (w 0x28fc0ad46b388c2 0x18da367c0c10046 0xb9c16446d18b2e 0x6340c882508da7) (w 0xb941218a5c84a3 0xb9436b46e383ae 0xc21a46e585c6 0x160c2658bcc8de3))) (q (q (w 0x75c3f086908de7 0x64453983ec8deb 0x27cc24c87610a6a 0xbb41f6470397a2) (w 0x27cc24c87610e06 0xbc41f6470397a2 0x1d9a383c7610dae 0x1c1c26585511692)) (q (w 0x52c57247098ec2 0x1c2424c84ed03c2 0x1c0c5e885091582 0x1b5c1048bb48297) (w 0x1c2624c88f30de6 0xfb2383c18b0e0d 0x31ac3ad43ed85d2 0x1174411875a8e2b))))))) (q (q (q (q (q (q (w 0x215438a84f111ee 0x2dac2a885f50ece 0x105c1f687390462 0x1d8438386d711ea) (w 0xb340a586f90e12 0x29ca0a5c70317a2 0x1d842a887670a62 0x126437988f287db)) (q (w 0xfb60a5818b07da 0xb42a085331549 0x23cc28281dd0ffe 0x25fc3d7402d8932) (w 0x14c43af85419026 0x1d9c5d78a870722 0x2f4401687610aa2 0xfb436b814b0ebe))) (q (q (w 0x2a1c16a402d8e06 0x75c4938205105e 0xb428485ef06a6 0x1c0c0a583ed0dae) (w 0x84a016cbd10ebe 0x21542ea851309a6 0x13020a5c2330b6a 0x14244e381cb1216)) (q (w 0x81458141a5834a 0x1b9418c42d58412 0x1a321f6c31d049e 0xb457145ef88c2) (w 0x29460f87c68de7 0xb1c3f482710eb6 0x43c0608b550bae 0x74c24082130392)))) (q (q (q (w 0xd6c4cb81d10042 0x1bcc3b38a9905d2 0x1be43af86770466 0x12020e4cbd1005a) (w 0x1c0e4ac86f383a2 0x66c21181f307bd 0xb6424085130a2a 0x16d442a83ab109a)) (q (w 0x9d4381810f02ba 0x8a4127824d0dae 0x5a434b86d51532 0x2d542cf875b07da) (w 0xb40e483ed02d2 0x66e37c870f17a2 0x1a5c5aa82a50f51 0x2cc13841c98e1e))) (q (q (w 0xb4479828884eb 0xf7c00181c887bf 0x1be40cd87390462 0x7261da84948337) (w 0x141c34843df8eb6 0xb43b243ed83c2 0x13dc1b788288dab 0x1c0e4c289028df3)) (q (w 0x15244dc8573132d 0x78437c897f0e06 0x1d7c2ac82890eb2 0xa9434b85170336) (w 0x167c5e887390e1e 0xbfc36a46978a2e 0x1a5e34b86d48e0f 0x1a5c2f983ed0511))))) (q (q (q (q (w 0x66c39c86d50a2e 0x95c5b743ed97a2 0x1e8c2f08289051a 0x2f440cd870f07da) (w 0xa3634b86d50a2e 0xed40e48a550a25 0x96612c86d487db 0x2ada2f0cb350dc9)) (q (w 0x18b41ef4697984a 0x1174087815f0f46 0x141c52e824b0cee 0x1c1c2ce81e113e2) (w 0xb42f082c5132e 0x66c146825903c2 0x13c45a7402d97a2 0x21541d785130b3e))) (q (q (w 0x43c132815f0b6a 0x27c416286771176 0x91c405824b0dae 0x141c37182210452) (w 0x66c10782b103c2 0x964016819917a2 0xa0457f837c851b 0x29ca1efc1d714e6)) (q (w 0x9622f0c1910a7a 0x25844844259899e 0x1e8c3ac827d02be 0xc4435a85f30b86) (w 0x2d244cb82cd05e6 0x263c4c884eb0396 0x8a43dd828d0e72 0x6645e881e10442)))) (q (q (q (w 0x9643b08507005a 0xd1444c427d8336 0xcdc2648a810a9a 0xb40cc875f1646) (w 0x1d84383827d0d3a 0xb65e8819b04b2 0x66e17688bb0af5 0x57c0b080d10221)) (q (w 0xb6016876281a3 0x44620c841d0c0d 0x9661e483c704e1 0x3da034c49900d1) (w 0x95213ec2ed05e2 0x77c3e9822700e2 0xa3640a80f680e3 0xa4c113805103ed))) (q (q (w 0x23d4069867283ef 0x170e2e28ac089d7 0xcdc44b8359012d 0x74c15b886286b3) (w 0xaec5dc8310856f 0x14fa15ac2b7056a 0x8c415a42b7899a 0xe741a68424856b)) (q (w 0x4a43298a7e8577 0xd4084434d801a 0x2b405381088b8b 0xf44bf87dd07a2) (w 0xf6266832d0656 0x29e5b185590125 0x1a32167c2cf0901 0x24b2303c2310da2)))))) (q (q (q (q (q (w 0x1edc331815f087e 0x1e5c34686370c5a 0xa9448f443f8ab2 0x144c1b185fe8cef) (w 0x165c30b80188bff 0x663c487550dd2 0x141c11181c30f75 0x271c442422383c2)) (q (w 0x30cc5c182f305e2 0x26540f085070f16 0x7dc59746b580ba 0xbcc16482c5132e) (w 0x1a141da83050d86 0x30cc5b182490f2e 0x141c3be87730f16 0x1b5602e899503c2))) (q (q (w 0x1ad436a82f11409 0x30cc4c8805d1866 0x144c3cb46b580ba 0x118c21f46d589e2) (w 0x1e5a231c77d0ee6 0x135c2bf84f101d6 0xbcc3be86b507f6 0x17461984630d86)) (q (w 0x125421e815e81d7 0x1dcc36a86490fd2 0x3ac4d289130efa 0x1df41d5805d1866) (w 0x311c2da443d8f2e 0x244c278877d087a 0x30cc07589a50f2e 0x269417489bf00ba)))) (q (q (q (w 0x3ae619805d01d6 0x11743be843f0ee5 0x248c0e440eb81d6 0x66c22e84f10ed2) (w 0x92c52b86790b3a 0x2e0c50587710452 0x141c3b682e9169a 0x4c4241419b83c2)) (q (w 0x7042bd82e107ce 0x144c28a84f103f2 0x1a740e4863110aa 0x9dc1da82b108ba) (w 0x70c0fb829a8383 0x263c2be82551432 0x2ecc20d83110382 0x1b643b58bc9076a))) (q (q (w 0x27c4619819b134a 0x8a40f08a0b058a 0x26542838b830ee2 0x1fc075855900ba) (w 0x1fe07585590ed2 0x1fc40a486cf0205 0xac4317803902c6 0x1da422e810f00ba)) (q (w 0x2f1a01cc0eb0ab2 0x1dc408781090182 0xcdc1f0876908ba 0x1db44f8827f0072) (w 0x914053859d0d3a 0x2e0c03f86790492 0x30cc07585590a0e 0x1744ca81e1058a))))) (q (q (q (q (w 0x41c2db80ec8207 0xf84081808f0066 0x9fc34e8039066e 0x29c57a859d1176) (w 0x1fc33c8249048a 0x2e0c4f882c51416 0x15640f085070eda 0x174619899501d6)) (q (w 0x78412489c68073 0x29c0f089c680ff 0x30cc01c82ed05e2 0xe6a081c05d132a) (w 0x198c42a83af0bfe 0x1dc4083c5f30bea 0x19e408182290622 0xbb417880a700fe))) (q (q (w 0x66c4d28039059a 0x30cc4ca80eb0ab2 0xbc4053403980ba 0x40e619805d05da) (w 0x1fc33c823f0ee1 0x2e0c1748103134a 0x3ac2ac8c330452 0x42602e89950a0e)) (q (w 0x265403f8679020e 0x3ac2ac877100ba 0x1442cd899680ff 0x1fc18882cd13e2) (w 0x26540f0818d0446 0x2b0203fc10900ba 0x19dc3888af506ea 0xe4030876d1866)))) (q (q (q (w 0x15642838b830212 0x1fc08182c501d6 0x1fe02e899503c2 0x16740a1824b02d5) (w 0x282c52b8a8912b2 0xba45c18b4d0eda 0x1fc4d281e10a0e 0x2654619805d0072)) (q (w 0x9c201cc0eb0ab2 0x1fe3b4801106b6 0x74a081c2a51375 0x161c162810f03a2) (w 0xb34353815e820f 0x8c42c38107021e 0x13c42898770820f 0x26541cd8363161e))) (q (q (w 0x182084c0eb0ab2 0xb3c24087dd018e 0x74401c83fb0396 0x30cc02e8a990452) (w 0x52607585590e22 0x11743b4860500c1 0x24c129899102d2 0x156438887710292)) (q (w 0x26540ee803901d6 0x17417483191532 0x443b440939866 0xfec07585590126) (w 0x1fc1fd40938072 0x24c50582c50072 0x156402e8c3305d2 0xf844dc407f81d6)))))))) (q (q (q (q (q (q (q (w 0x265c50c859d1466 0x2a6403f81191622 0xba404982c51416 0x15643b68c3300ba) (w 0x192c084407f81d6 0x1dac1d585970c2e 0x3ac2ac86d90e9a 0x1fc4d2803907f6)) (q (w 0x23d44c880a68127 0x30cc02e845d131e 0xf2a053c417132a 0x145414f82a306a2) (w 0x17e442a831316d6 0x29c24a86370c62 0xfec4d282310db2 0x3ac2ac807f0072))) (q (q (w 0x29c3688496814f 0x1b643a6876b0756 0xfec03f89a50462 0x3ac2ac87110072) (w 0x1dc407585590ed2 0x23ca053c0eb0ab2 0x10c421784330de2 0x1452084c039132a)) (q (w 0x8c41d585970c96 0x1d343b587690ee2 0xfec07585590db2 0x131403f89a50072) (w 0x752084c1090a9a 0x1ea40dd81f104ee 0x466240884d0fc6 0xb241708131025d)))) (q (q (q (w 0xb340f882770082 0x1ea408c81d10376 0xac4240884d0fc6 0xb240ee8b708083) (w 0x4c4179863d021e 0xb345b541198562 0x1e8c0e885f30592 0x29ec089815f03a6)) (q (w 0x3043b681190d6e 0x8c408382670082 0x44e267876b0db2 0x164430681b50ed1) (w 0x185c61986db0226 0x1d342cb864b0c6e 0x99c02080c3018a 0x1fc4d28231020e))) (q (q (w 0x1dac36c803907f6 0x1745e48995099e 0x3ac2ac810900c2 0x24c3b44041814e) (w 0x15644ca804103ca 0x2694118805d01d6 0x1dc401c83fb00fe 0x1e201cc0eb0ab2)) (q (w 0x19043558af91622 0x106428825d11ea 0x2c4403a80511119 0x19043558af903f6) (w 0x176428802304ba 0x132c00f8b1d17b1 0x10402e818b0876 0x8c149826704d2))))) (q (q (q (q (w 0x2c9c1988502803f 0x65c069854b161e 0x62c33e86730996 0x10602a81df04d2) (w 0xefc0388203157d 0x10402880230a12 0x1bc200fc01f0526 0x4d401040238802)) (q (w 0x1eec1cb8283032e 0x94149825d04d2 0x106428858309ea 0x4b40b581430afd) (w 0xbc460e8a990c7e 0x9a41ae8bd880a3 0x261427a802b0526 0x146588805080ab))) (q (q (w 0x25a42ec847d025d 0x153c3bf405d931e 0x435240618efa 0x63c687570dda) (w 0x167c000854f0d5d 0x1d92000c2870a46 0x1ba43c486a30b1a 0x184000801280e3)) (q (w 0x65c57983fb00ba 0x1542618bd90996 0x9a42c188510082 0x36c149825d04ce) (w 0x627a802b01c6 0x4e00082690201 0x115c43784d90af1 0x139422d404188aa)))) (q (q (q (w 0x1ebc2ba83d10592 0x2c3a020c0411646 0x1ebc2b880558896 0x15fc5c8857c80bb) (w 0x10415f82c300ba 0x19742e5857e8083 0x132423c85d9057e 0x4c0208197097e)) (q (w 0x99c13488510b0a 0xac07180db0526 0x1a92000c4f50002 0x401c401383ea) (w 0xe34563400184d2 0x25ec4bf80e68083 0x1860918b0a80bb 0x10d203ac0e10ef5))) (q (q (w 0x151c0e783e306be 0xa4c2e140798a9a 0x20f203fc3fb0002 0x7e00081df003e) (w 0x1fc15f84eb0b01 0xfec00f800110a2 0x17423f80fc803f 0x1c091858111ea)) (q (w 0x150c5ec407f90a2 0xcc423b8a330127 0x29c049857c814f 0x24e003805d01a6) (w 0x97427e88f50c81 0x152429d8aa510a2 0x214403f80930a9a 0x9a413382930002)))))) (q (q (q (q (q (w 0x79408a40a78afe 0x10e428e84ac8187 0x23d4320820d0452 0x1314164812b0096) (w 0x15c4061845d0a9a 0xa4c42880930a92 0x99c12e807f014e 0x1602025c2690002)) (q (w 0x24c02582c311ea 0xa4c133826900fe 0x23e2025c8510002 0x9a41c9407f87fa) (w 0xe2025c04b0127 0x12c0f282c90256 0xc42025c00104d2 0x143c053c7451832))) (q (q (w 0x16d43d188550be6 0x1e6411887488187 0x121403f85c0818b 0x8c265858100c2) (w 0x1741f0835d0712 0x1c51a85490a8e 0x122c073402390a2 0x160457d40618006)) (q (w 0x115402e88f50a92 0x214400380610b9a 0xafc15e80230072 0x400f820f0096) (w 0x6134826704ba 0x7e0b08835073d 0x28da011cb3707b1 0x12e2c181e510ca)))) (q (q (q (w 0x2cba02ec0010535 0x1fe000806190a2 0x270c257804b0125 0x414d825d04d2) (w 0x1df42ac87688097 0x6cc00886dc8127 0x4025829b07f6 0x1aaa070caf904ce)) (q (w 0xc0c9818b00a2 0x13fa028c0e115f2 0x14403f40e183c2 0x15bc0d0817280a3) (w 0x7941d0818880ff 0x5cc42782e30636 0x243c0d4885100fe 0x14414a8815052e))) (q (q (w 0x160c577806280a3 0x149422084dc80ff 0x91c1e940eb8caa 0x40612183be81fb) (w 0x42618e85e30631 0x6bc51380fb033d 0x137c2bd812081f7 0x9401581ed0986)) (q (w 0x14407384d5045e 0xa0412f81950bc6 0x289c07d8ae104c2 0x960d78583077e) (w 0x6bc0128401033d 0x960ca8109144e 0x40442880fd02e5 0x1bc42a64025804a))))) (q (q (q (q (w 0x140c0e3832b0662 0xc07380ab052a 0x254421a402b804a 0x15342a389c30a66) (w 0xc015829b038e 0xae4288173004a 0x147c092801105b9 0xa6c0e385471386)) (q (w 0x14401283fb052e 0x39c0558c1a81f7 0x5cc001802b01f6 0xae18b802510a2) (w 0xac0d384cb00f1 0x21440b980250006 0x151c28f81348057 0x70c0e580d9052a))) (q (q (w 0x21440b985830056 0x5cc20088f48057 0x5cc4a0802b10a2 0x1440b980cf10a2) (w 0x184c4a7402b90a2 0x58418b85b50c4a 0x18fc0b58add05f2 0x3243bd818b0b06)) (q (w 0xc34d848b0eb6 0xbec5264079804a 0x1ca403c824d062e 0x157c3bc86eb00a2) (w 0x4401580510e52 0x196a015c02507f6 0x14c41db40798672 0xbec126831681b3)))) (q (q (q (w 0x3ee028833e81cf 0xe8202ec05d0529 0x5f207ec21903fa 0xa72080cb130742) (w 0x104c2a641098366 0x44e2c1833712f6 0x115c08ac38b0afd 0x44a08cc58308ee)) (q (w 0x1c18441138002 0x1efc08c811302de 0xb1c4ca8393066a 0x44e2c182c9135a) (w 0x1c208cc97f0b89 0xfec10882870eaa 0x4415684c9072a 0x65c264839507f6))) (q (q (w 0x1c619a877d066e 0x9c2091ca990e8d 0x16c4ab81258b3a 0x4b622a84570ca6) (w 0x265a098c19114dd 0x4c42be86470502 0x3240a9883a826b 0xc1448aaf0b42)) (q (w 0xfec4ca81970916 0x54e09586008293 0x213411482310245 0x1a8c30a802c8247) (w 0xa1c19580c701aa 0x65c26484be82c7 0x1e5c0918199068a 0xe4c19a808302c6))))))) (q (q (q (q (q (q (w 0x29d409885008247 0x14240d8895482c7 0x48e09183fb032e 0x1c74196832b00e1) (w 0x25ec32b40718246 0xcd4091871d00e2 0x176432e40718656 0xe4c4ca833500e2)) (q (w 0xb0410f8b628247 0x15fa0b7c57f05e2 0x244c156810712c2 0x41a0b9c0830726) (w 0x20c1c982ad012a 0xba409a40958f2e 0x5cc27e81eb012a 0x2400387970246))) (q (q (w 0xfec19a80710bb2 0x2b044ca83930106 0x4d60cb8674812b 0x1a140b7825d0529) (w 0x259c08783631136 0xcc409a84790b96 0x176400480070f2e 0xe4c4ca833500e2)) (q (w 0x48c04a81ad0106 0xfec35480948247 0x38c4d441358246 0x15fc15f810682df) (w 0x1e5c0b784790b96 0x1c42ec8009000e 0x2541c98995066a 0xab409183fb0106)))) (q (q (q (w 0x1c42ec865d026a 0x1c619a8393132a 0x25630081290a6d 0xe94597840317b1) (w 0x62c47a84cb0352 0x65c04a812b0b02 0x20c19a8393132a 0x224a04ac20f00e2)) (q (w 0x9c45b18647146a 0x17640b1897b0062 0x76c0f4812d08ee 0x1802018c00d12c6) (w 0xcd44ca8031069a 0x25410780710106 0x4a40a940318726 0x20c0388031012b))) (q (q (w 0x65c33e4031932a 0xc428483fa80e3 0xf7c16340318b0a 0xd82091c2e912b2) (w 0x4a42b18a1915fe 0x1b8c5398123021e 0x1df41d58583066a 0x3541c982e90f2e)) (q (w 0xa2404180510e3a 0x48e4ca80310916 0xc096caaf05b1 0x14438e80d50246) (w 0x122c14487970106 0x48e4ca80310efa 0x1e5c1fd82310291 0x48c15680310b06))))) (q (q (q (q (w 0x4441c1850c826b 0xa7c2a68237098a 0x19f45b14149882e 0x192c24a81490dea) (w 0x1ba404181970c6e 0xc5406a87890eaa 0x23438e81bd0726 0xeac09182ad026a)) (q (w 0x122c14485830f2e 0x4744ca80310efa 0x1c744ca848b0512 0x48e0188135011a) (w 0x4d4046811d0e39 0x2654018848b0512 0x18dc3258a948063 0x1df41d581230062))) (q (q (w 0x18ec1ce40318f2e 0x125c28a83d708da 0x18dc30b83ab0d1a 0xbcc35f87790c96) (w 0xc42ab80830726 0x1de41d58aa2823b 0x155c1c98791023a 0x6dc32586370062)) (q (w 0x4760188557037e 0x1e42091c45d0ce1 0x48c2bf84f111de 0x20c1c982f10ef2) (w 0x192c31b80310aae 0x47417685e08247 0x47604183930246 0x1c6416481df02f5)))) (q (q (q (w 0x58411d810f0182 0x20c018855702be 0x165c18883fb059a 0x1e0408e85f90f6e) (w 0xc42ab87510dc2 0x161410e83fa823b 0xac008831700ba 0x48c57f81be826b)) (q (w 0x74424087b707f6 0x1c644cb80d50476 0xba42f08779026a 0x155c041811d0e86) (w 0x1de208ec3930062 0x6fc0188557038a 0x1784041899703ae 0xc42ab87190726))) (q (q (w 0x3e45eb86808247 0x8c416c82330e86 0x1c6406a812307f6 0x1de408e82290f22) (w 0x48e018855707d6 0x48c18b86670559 0x155c08e87910452 0x6a402e411d8062)) (q (w 0x155c17881bf0247 0x20c1c982ed0062 0x5262458ac0826b 0xbb41788071037d) (w 0xe4c04180310aae 0xecc068842480e3 0x17dc3d187e9092e 0x8c45b588230be6)))))) (q (q (q (q (q (w 0x1e0403883fb0f22 0xab416687510dc2 0x20c17986bf05d2 0x155c09a87190726) (w 0xc42ab87790062 0x4d647a81be80e3 0xe4c04182ed05e2 0x1c420b80310aae)) (q (w 0x4a4084862a80e3 0x155c03882c70256 0x4264ca80830062 0x18ac084802900b9) (w 0x265416381290256 0x20c03880310aae 0x4260d3805c8053 0x172089c1130b09))) (q (q (w 0x5be04181538366 0x5bc315812b0225 0x20c4ca802904ce 0xa603880310aae) (w 0xe4c038857f02c6 0xcc0b641138106 0x57a019c099012e 0x26611f80978dbe)) (q (w 0x1cc019821b0b09 0x191c1d580990d02 0x13f41c78791058a 0x1bc50c87790226) (w 0xe4c2bf857d09e2 0x43c185802900e2 0x49c094812b0c56 0x265404180310aae)))) (q (q (q (w 0xb41a1840c8067 0x30406380d50d3e 0x19a40ad406f8e32 0x1764224807380de) (w 0x4a4095862b08ee 0x20c08783350052 0x2654019877908ba 0xce01885570726)) (q (w 0xb1c0eb8a1914e5 0xa401980090592 0x2661c9808300e2 0xfec089c6070f21) (w 0x1d4437087810132 0xc42ab877908ba 0x58c50c857a8133 0x2d443154163858e))) (q (q (w 0x44a074c0e9058e 0x11743a886e10f02 0x26407483fb0ef2 0x155c03880290066) (w 0x2664ca80830062 0x115416380b30249 0xe4c4ca80330132 0xce01480710106)) (q (w 0x266163827508a9 0x2640958aff03d5 0x244c4cb8201093a 0x1a041d780968133) (w 0x43c3c882290496 0xa0416386471532 0x21cc27880990322 0xcd41c989951226))))) (q (q (q (q (w 0xcc3a1802900e2 0x25e04180310aae 0x191c54c824b166d 0x56c019874300e2) (w 0x11dc2ec844900de 0xa4094812b0c56 0x1de4041845d066a 0x155c4ca8393012e)) (q (w 0xd2a037c10f0062 0x20c094806f1432 0xe4c01987430052 0x6440188557132a) (w 0xb1c13181628067 0x20c01480710066 0xe4c4ca809708ee 0x341bb8a648067))) (q (q (w 0x25c23b82c704e2 0xcc0148393132a 0x18aa019c08300e2 0x4a4095844900e6) (w 0x17643bc8033021e 0xa404b845d08ee 0x20c19a8393132a 0x472014c0310aae)) (q (w 0xa2403887910756 0x265401487790916 0x191a014c0310aae 0xc60c88029084e) (w 0x7442c582310f21 0x6bc09583fb1116 0x2c5c0cc83cd0302 0x1d0c05b863316fe)))) (q (q (q (w 0xb8c17682851072 0xc60148031059a 0x7f4019c235037d 0x18aa037c0310052) (w 0x222c0958129162e 0xca037c02900de 0xa403780b705e2 0x40414b40318062)) (q (w 0xa4018867b162e 0xce33d81008063 0x6bc10c80fd03d5 0xa44e588af0302) (w 0x77c3e283fa80df 0x2c5c14b897100de 0x6a400740718052 0x2dc3b682ed05e2))) (q (q (w 0x1bc038888b0256 0x2c5c4b882970066 0xc6018855d0052 0x1f7a037c4a70939) (w 0x24444154071878e 0xc41c380291692 0x1ce22e84928063 0x1492041c48b0a5d)) (q (w 0x141453440978a62 0x3a624585d28133 0x17f2075c07f01d5 0x14244fd40fd8a12) (w 0x38616a80e08203 0xd6201ec18f0079 0x36c08c4113831e 0x122c1e389168233))))))))) (q (q (q (q (q (q (q (q (w 0x23c40ae802d0182 0x82a08ec0310052 0x25743bc4125885e 0xfec07e868082c7) (w 0x8a404d8231047e 0x4743d185f30622 0x1e5435f871905be 0x49c08780310e86)) (q (w 0xe1c095812913c2 0x8fc3cc416f816e 0x5ce11480fd0d0e 0x27840b980c507f5) (w 0x2dc1c3812b0252 0x5ce0b785510e92 0x5ee06184d303a5 0xc9c1a78351013d))) (q (q (w 0x4443bf409f898e 0xa4412d80a1148e 0x30c0bd837f033a 0x145c04d809f0a2a) (w 0x43c21b82b10052 0x4ac09489e1002a 0x16cc30f85950eae 0x164c06a85b510aa)) (q (w 0x17242df861b0bba 0xb6c16b85bb0c72 0xe1c09386c50622 0xa8c376878d016e) (w 0x1d243d185f30626 0x49401681730aa2 0x5bc2a8871f023a 0x4ac09489e10062)))) (q (q (q (w 0xa405b810f070e 0xa940b98312802b 0x17cc3a480150d4a 0x154438f811d0f46) (w 0x4a44f0803102de 0x2dc08783870256 0x23d44bb809a802b 0xe1c295894315e6)) (q (w 0x132c377409f8052 0x291c20b86c70a9a 0x187c40a809f0772 0x4743d1862d0b66) (w 0x43c095812913c2 0x5401480b7070e 0x1b1c09a409f8efe 0x16cc30f8a47082e))) (q (q (w 0x286014810f023a 0x26c20b8be50ef1 0x14ac4a18af311ea 0x18b440a80a10772) (w 0x4a44f0811d0f46 0x2dc08783870256 0x54014809f0aa2 0xc411d8bf0802b)) (q (w 0x194407e89e0813f 0x53442e40a1870e 0xb1c05b80a100b6 0x24a2061c3870596) (w 0x16c05b80c30076 0xee1c382cb0142 0x44c0b4832b0869 0xec60588f5063a))))) (q (q (q (q (w 0xb1c0fe878f0dde 0x115c1ee804d00a6 0xb2c050805b08b6 0x1d2201dc0b7070e) (w 0x26c01d82e3020e 0xfac05081df07f6 0x2fc400a82cb058e 0x198201dc3870062)) (q (w 0x14e004800d1582 0x2fc400a80290076 0xa201dc3870062 0x892029c38700a6) (w 0xfa433989e1004e 0xe1c0ef85090cfa 0xfec6048480804f 0x2860e886ef004e))) (q (q (w 0x1d24061c5270135 0x1a1c02980a105c6 0x7f416680d50076 0x2fc400a82cb058e) (w 0x94201dc3870062 0x14e1c382e31582 0x9243a480c30d0d 0x12041fd40a1848e)) (q (w 0x5416581d101aa 0x8a41c3803117e2 0x28437740c38076 0x7f416680d500a6) (w 0xb2c163803b0186 0xe1c0188bf1002a 0x14e3db809e8077 0x105c33989050a91)))) (q (q (q (w 0x3541fb8a470672 0x284013409f83fa 0xa4295894315e6 0x188c04f4027870e) (w 0x194401383b900a6 0x35401480070012 0xb2c16381fd059a 0xe1c0188bf1002a)) (q (w 0x16cc30f86e6804f 0x77c00181610d4a 0xa41dc83cd13c2 0x2dc3bf80d5070e) (w 0x1164316807280a7 0x58402d80df0f46 0x3541f586510006 0x9c02980b70efe))) (q (q (w 0xe1c00a82cb0076 0x1532039c03117e2 0x132c03986731132 0x14c295894315e6) (w 0xb2c0fe803b004e 0x541f58387058e 0x9e014803117e2 0xee3d1862d02c5)) (q (w 0x2e22029c16117da 0xcec346829f046e 0x18b43bc830f0136 0x5843f187a30be6) (w 0x1d443c086e101aa 0x2fc400a82c7059a 0x15443a183870062 0x14c1be4073804e)))))) (q (q (q (q (q (w 0x1cc48382e30d7e 0x1e0c16382cb03fa 0x5406a80270aa2 0x560188bf1070e) (w 0x1942013c149016d 0xa443e82cb00b6 0x9e0138387016e 0x82c08e84170075)) (q (w 0x49c09486bf13c2 0xe1c013810f0256 0x5401680b717e2 0xee3ca80290062) (w 0x3043bf82d90135 0x82c1a38417082a 0x9c095812913c2 0x122c1e3803b0aa2))) (q (q (w 0xe1c0148015005a 0x1dfa00ac031016e 0x2f9419740279892 0xfcc30e862d05ba) (w 0x14a41dc832901aa 0xc4014808b0a62 0xbb4579403b802a 0x204c014405385e2)) (q (w 0x4ac2dc4073802a 0x27e09f80be8117 0x28641584ab1691 0xcdc2be8391150d) (w 0x14c426584c900a6 0x205c1ed8b49017f 0x54014882b00e6 0xfc40b0403b8076)))) (q (q (q (w 0xa401d87de80e7 0x14c2be403b802a 0x1afc2ae86b68187 0x20c08a88b081fb) (w 0x1c400a4113878e 0xa4018803b005a 0xba42fd862680e3 0x28ca08ac7cb059a)) (q (w 0x1aec08a8baf08fe 0x2fc419897b085e 0x1f2c35e882b0a62 0x205c00a83c100e2) (w 0xa4018803b005a 0x540318bae817f 0xa4018803b005a 0x2f9415d868c822b))) (q (q (w 0x1fa42f986630756 0x1af406884390bee 0x1dac3a686d9095a 0xbcc07e8031022e) (w 0x2fc00a87cb022a 0x1aea05fc5f30f46 0xb401482a500ca 0x189c01886bd0076)) (q (w 0x543e5811505d2 0xc405f830e8063 0x4541748627059a 0x5603880150f96) (w 0xc617488110279 0x11a2032c0cf0271 0xa544dc826101a6 0xb8c09c40718536))))) (q (q (q (q (w 0x19205fc6ab062e 0x2a64512831705f6 0x2adc038813880cb 0x33c55881af004a) (w 0x21544d0899880e3 0x13245e986090b6a 0x214429e898d05ee 0xfec00887290ef6)) (q (w 0x364014407180e2 0xac09c88f305f6 0xae03280cf00e2 0xba458980110125) (w 0x3ec01089590256 0x21440288585043a 0xac032805d0386 0x1c041b386fa80e3))) (q (q (w 0x4ac03886fd0cda 0x244c479845d01ce 0x844ac8139040a 0x1442c2821d01f6) (w 0x19402e81c310a2 0x4442140718056 0x282c0d980710dba 0x161410e80fb0042)) (q (w 0x1740e1885100a2 0x8601582e900ca 0x443bf805d0779 0x3152015c02107f6) (w 0x14601083fb0022 0x213411480bf0779 0x6a402882970182 0x443bf802b0332)))) (q (q (q (w 0x2b02008c02107f6 0x2312008c011004a 0x179c38c4021883e 0x1c42012c55d114e) (w 0x1edc01286990fae 0x17c2012c4930c6e 0x3c409d402b8916 0x1a7c3a182df11ca)) (q (w 0xac2ae8117114e 0x16b424580250022 0x18da012c4930c6e 0x131432f402b964a) (w 0x1dd447b84f11692 0x215403f848b0056 0x3f424980250c62 0x160c0a840258916))) (q (q (w 0x14942a184108057 0x1441fc867e80a3 0x9a407285830976 0x8c4313405184da) (w 0xfec21c84650a3a 0xc64366816a80cb 0xbf403282e50d56 0x25c2a684c5096a)) (q (w 0xac02883ff080a 0x19043e8833706f6 0x122c2c1806b1266 0x412028c619134e) (w 0x25c05b403f807e 0x1ac32080e10916 0x19602880030c32 0xdec0ac8845007d))))))) (q (q (q (q (q (q (w 0x19420387d10dc6 0x1ac499842f0c82 0xc30c89a70b06 0x72c4e3403f80a2) (w 0x56416940518202 0x144320837b01c2 0x122c2c1800303be 0x9b401f86dd0c32)) (q (w 0x1cf4152869080a3 0xac3bc40658dc6 0xd041cf83371696 0x17cc0328a2b0672) (w 0x5742da87a30c26 0x19041bd81db1092 0x18644d3848b0b06 0x1a6c063826d0dba))) (q (q (w 0xfc134871300a2 0x1f5c34d402b80d6 0x8a4355873c807f 0x17541458215054a) (w 0xfc2d985b50b2a 0xfe389869b018e 0x176c49684750481 0x1cec39f85bd0602)) (q (w 0xa9415082a704de 0x5dc2ca86130516 0x193c2d985b50452 0x7bc12b8161109a) (w 0x9b4134848b018e 0x1462c184c30332 0x85c0e88069139d 0x19638885b50baa)))) (q (q (q (w 0x1ab408782ef1005 0x1c440328a0d02be 0x9a403f848b00a2 0x1462c184c30332) (w 0xbbc0ff86290591 0x194314815680cb 0x2834344406585de 0x157434f406580ca)) (q (w 0x175410b81d100d2 0x14434c80650b6a 0x269c05e800700fe 0x6ac320803f04da) (w 0xd1c26181990c32 0x19d400183fb0b06 0x122c12b82690056 0xbc4578857e8057))) (q (q (w 0x21940ee8068807f 0x298c01f80b70b06 0x12ec26181c702ce 0x160c015852b080a) (w 0xae30c807f0916 0xac245882b06c9 0x1961fc854880a3 0x25c0158051154e)) (q (w 0xae245802b06ca 0x146004800d00ed 0x2ebc47b82090c81 0x126405b40699056) (w 0xac28f80c30916 0x1264015406b80fe 0x964bc802480e3 0x1fc01f8071016d))))) (q (q (q (q (w 0xac579806b0916 0x2ebc10488f6807f 0x122c01f87ca80d7 0xe6c4968adc807f) (w 0xac24c803e80e3 0x1de33b869a807f 0x24e12485831519 0x21ca03bc0770e25)) (q (w 0x2efc01f40bd8a62 0xac24c848b016e 0x167419989b88057 0x14a201fc02b00fe) (w 0x196015853500ca 0x1dfc03282650779 0x16da032c02b007e 0x119a05fc02b0a6a))) (q (q (w 0x1942a4802507f2 0x11940158535017e 0xda012c48b007e 0x16d42ea82170332) (w 0x7840c483fb02be 0xb14087811f03a2 0xd94175881b058e 0x94015848b0b06)) (q (w 0x122c1b28265002a 0x1fc0158025153a 0xe447b80b6804b 0xac2b985488057) (w 0xe405b8baf016e 0x1aea015c03900c6 0x2ebc21782cd16da 0x5413486bd016e)))) (q (q (q (w 0x17e401c80630f96 0xac20b8be50c6e 0x2f4313402b895a 0x18c3e580b70056) (w 0x13ba015c4390072 0x14fa01bc4e700de 0xfe0ca818f0326 0x21ac4c386730a7d)) (q (w 0xdbc27b84770de2 0x1414090832b0662 0xb62032c0390052 0x105c2a2806f81aa) (w 0x23415a83fa80ff 0x23cc00887470e66 0x2f0c3cb807f0e3a 0x1fe01480391312))) (q (q (w 0xb6205ec8f30051 0xfc4bf873116b6 0x122c03f855b082e 0x1fe01c80bb0a8a) (w 0x24c1e889e90965 0x14fc03283490012 0x11dc378898710d6 0xcac198836f09ee)) (q (w 0x160c245854500fe 0x48401480390176 0x23d429f4065882e 0x15fc587886b03fa) (w 0xe41b784f708ee 0x1fe03281210052 0x14ec27c82b7066d 0xe42a685490e06)))))) (q (q (q (q (q (w 0x19401f81210052 0x48403289b900fe 0x19628d83f2807f 0xb203fc9db0e3d) (w 0x1762049c1e30022 0x158439640bf90a2 0x4427640d18eda 0x34e01f80bf0f96)) (q (w 0xc0a06cc93f09d9 0x364068847d01a6 0x34e01f80bf0f96 0x1f2c06987d9105d) (w 0x15dc01f8531017e 0x28cc1ee846681a7 0x1f2c068847d01a6 0x34601f8531017e))) (q (q (w 0x132441940d38c5e 0x2d241ab87ae81c3 0xfc06980d10a62 0x34c21980e081a7) (w 0x1f2a068c03f01a2 0x346068847b11e6 0xfa069c499070d 0xe1a070c3870dfe)) (q (w 0x344073c5850a0a 0xfc069891c81a3 0xd9422183870b06 0x13245a440f181a2) (w 0x3ac24c87cb017e 0xfc06880f10a62 0x126447a803681a3 0x63c0c9838081e3)))) (q (q (q (w 0x60c01f40fb832a 0xd9407d897f06de 0x2e7c37840fd870e 0x10bc2188433007e) (w 0x40607e8381070e 0xe041c38b9f007d 0x4561d58044820b 0xdbc00381e706d5)) (q (w 0xdaa08bc365070e 0xfc08b818500ae 0xe1c1b7845713f2 0x404082836501a2) (w 0x3ec4bf80fd0702 0xfc24c87fe81fb 0x126447e4101870e 0xfc29a83870202))) (q (q (w 0x23f43ff40fd81fa 0xfac56641018a6a 0xe1c01f893901fa 0x20a07ec3eb01f6) (w 0xfc07e80930b8e 0x3ec1c3836501a2 0x2a40c0852a81fb 0xdcc2078455143a)) (q (w 0x9404183c711ce 0xd404f810a820b 0x860108016806b 0xd8c02287a1149d) (w 0xe1c24c803e813f 0x293c1b180208217 0x46406d80348043 0x293c08a8020806b))))) (q (q (q (q (w 0x34407e81050126 0x861b28387007e 0x84070c4c901c1 0xcdc29a817f006a) (w 0x2344292852b143e 0xfc07e80fb0216 0x11541c3837306de 0x2c2010c36501a2)) (q (w 0x34422a80210932 0x861b28387007e 0x184430f80c907ed 0x3f40828093013e) (w 0xcdc07083b901a2 0xdbc01f80210786 0x5c1b2838701f6 0x841e183370422))) (q (q (w 0xe1c1b7803f01f6 0x3f42a6402186ca 0x13fc0ec8380806b 0x5c06980030202) (w 0xeac307864d09e2 0xd426284cd008a 0x3f4082809301c2 0xe1c1b1803f01a2)) (q (w 0x5e1b28021149e 0x113400b88dd066d 0xe1c07d836f0042 0x3c200bc03f06ca) (w 0x3f42c184990202 0xfc1c3801701ce 0x167406c8014802f 0x84265823c8043)))) (q (q (q (w 0x5c06887fd00d6 0xfc00b8b49007e 0x125c1d38b88802f 0x29ec4b140218926) (w 0x2e5418940358012 0x11643e8062807f 0x27e01482650029 0x1fa40e481330101)) (q (w 0xe2068c3b50b4a 0x27f2069c48b004a 0x14c42a040d985c6 0x39e0e685a881c3) (w 0x161207dc4e309d1 0x2cb458140fd804a 0x3ee0f0850701f6 0x2d9c22e88690071))) (q (q (w 0x11741b1845e8203 0xc143b9845508b6 0x31c35181650d86 0x406008871d0202) (w 0x5ac06386f30da5 0x1df408080030d46 0x1c74382823315fa 0x1a1405980af0022)) (q (w 0x10ec25c41018f2e 0x40418c810585d2 0x93c54c843a8203 0x404014896b16c6) (w 0x258a080c0af04c6 0xc5c11480110de6 0x258438e8705018e 0x175a085c0110202)))))))) (q (q (q (q (q (w 0x8cc10981d301a2 0x258c0e8879701a3 0x5a40b286850d86 0x1a8c3be83190022) (w 0x4044b087050216 0xce4017410b8022 0x20044268089011e 0x1df40b582290d46)) (q (w 0xc3b28b5500f6 0x1c1454480d3062e 0x44080827112c2 0xe404a8127021e) (w 0x12e2017c0bd0216 0x1ee0b483190566 0xb12044c0d50ec9 0x4143cb80d103a2))) (q (q (w 0x1ec36186850efa 0xbe017870511aa 0x34c3b2812d0ef9 0x4438e80c711e6) (w 0x1e5c01780290d46 0x1ee0938906805f 0x177a017c02f002d 0x15a40fc808f8b26)) (q (w 0x2dac15582a9090e 0x1c143c486e90f82 0xa4267802f0e8e 0x5c15885f90f2e) (w 0x18dc3468796812b 0x25621b86a3012a 0x8c422e856b0031 0x2f6382802f0e8e)))) (q (q (q (w 0x31342b381f3011d 0x1740cc80bd0b16 0x1e2437482ab0552 0xac401484cf086e) (w 0xbc3a38231002e 0x1f02047c3ab0e0a 0xbc3a3823105a2 0x213205ec3ab0e0a)) (q (w 0x122c0cc87650192 0x8c405e808f00ba 0x5c01787470e0a 0x108c268408f8f2e) (w 0x2f9401f83830842 0x1e243aa83ab18d6 0x1d1c1188029099e 0x21543f48705005e))) (q (q (w 0x1e5c48685f50bee 0xac4047871d054a 0x1c1421b8095002e 0xe401787470d46) (w 0x11bc00c403f8efa 0x1ba41d5860708ba 0xc3be87890eaa 0xbc3a38231007e)) (q (w 0x25b449640198e0a 0x165c303861708ba 0x6436180bb024e 0x1e243aa86e90072) (w 0x8c401f80030efa 0x66382802f0e8e 0x11541b1845d1061 0x1b4229402f88b6))))) (q (q (q (q (w 0x19643d183630c5a 0xbe017810f02be 0x144a00cc0190f2d 0x22ea01fc6430ada) (w 0x22438e406d83c2 0x22600c808d01a6 0x6400b81e10051 0xd8c4968796811f)) (q (w 0x160c0c8899710b2 0x1b60368548812b 0x2f940d2841716c6 0x2543cb80190756) (w 0x16d43d186130c5a 0xa4046808902ba 0x5c047877d0032 0xae44eb8732812b))) (q (q (w 0x1c742ca829104ae 0x584014808d0b66 0x6411081990112 0x23c04a810f0b06) (w 0xdb420c860a811b 0x125424b8043070a 0x184c31680810736 0x5842da87a30b46)) (q (w 0xfc24a4043875a 0x2eb42f9862d0622 0x10c52887970756 0x133c21b87650676) (w 0xa401c80d30112 0x25400c87890eaa 0xfe04682290efa 0x6601f8ac10031)))) (q (q (q (w 0xfe0e581c31501 0x1242021c41f05b1 0x288400c40818732 0x190c31683ec8113) (w 0x36429c8a70811b 0x2a6412382430062 0x1a5c4f8408f85d2 0x1114479409585d2)) (q (w 0x282c04a817f006a 0x27c40f08143058a 0xba4008887314e6 0x91c0188a89011e) (w 0x2a6412380310a7a 0xd40eb8130806b 0xc5a01ac011011e 0x44174813103f6))) (q (q (w 0x23c5d88a98811f 0x13b4539408f85d2 0x23c17480110a62 0x10d41aa803e812b) (w 0x2a640e583e70a9a 0xfe29e808f0062 0x191c0f5800d04e1 0x4429e8997007e)) (w 0x254047803505d2 0x3f8f5e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102816619585687),(1,14966702233),(2,869297544030847121),(5,1026919682631073927),(7,1026919682631073931),(8,1581239),(9,138554706690072),(10,1917106),(11,186),(12,1982578),(14,1017936125694886031),(15,4966629398),(16,123323420671525002857349186),(17,1179729),(18,16309280983),(19,16913350752),(20,1982698),(21,15705260247),(22,14362787926),(23,999919527893147728),(24,9334921798841533825192),(25,8965964399369407094918),(26,1139528366422450351),(27,8781708649256550039720),(28,1982682),(29,15704932439),(30,1089987121790656665),(31,9335047914475379712152),(32,111611974221965),(33,508960090045489174),(34,1094496219915960474),(35,3874140545991747928098),(37,9298163418683137220747),(39,1103507265045233832),(40,9866182799),(41,1139535512979595432),(42,8707921670214073532571),(46,12550856870),(48,102816619528342),(49,133605495619799),(50,12618090908758831423510),(51,100615112966278),(52,76473524235190092762087592),(53,139104530170029),(54,1058464672238706863),(55,508960090113105975),(56,183628106440778),(57,62128917135382),(58,117657945636953),(59,819738701508124720),(60,13355270170),(61,986394433817034909),(63,138550948839478),(64,3579082729849252036678),(65,1094495670428688586),(66,98968060395688),(67,2029367053930761338902),(68,1017933926738837618),(69,986391134678147211),(70,1020139064050529419523300655121),(71,139101174456493),(72,9297717512835628195865),(73,14362820694),(74,139104529948859),(75,139104530219218),(76,133606435258534),(77,16913350768),(79,15705006261),(80,139104530325682),(81,1950159254032089135),(83,11807051219843796566064),(88,133605830647955),(91,16913350874),(95,139103053766856),(97,9335151504415446753448),(98,1135012667535532079),(102,864774697849118784),(103,139100704661673),(105,1827031),(111,9298122867041077305433),(112,9335147001365642526924),(115,128102769434758),(116,990912328974688403),(117,1099011914909606109),(120,8966189605741269696692),(122,1292624905967648790),(123,98967590600816),(124,1053959970750283865),(125,1135036313881764015),(126,16309403863),(127,16980213913),(129,35737819299865),(131,842270994436988975),(132,102816619503751),(136,123314123386405015691821122),(137,626471110940541638328268284092),(141,33853022344527157685223464),(145,12550856873),(146,1094495120403931271),(152,9335142475223409205418),(156,100617394946216),(160,6493974569610265067601),(162,1139529465464283305),(165,10588940063896416673809),(169,12550856839),(173,436899746758737942),(179,1026919682631073959),(184,19193847833),(190,94018043199622),(191,98416089710726),(192,124804368777350),(194,92918531571846),(195,95117554827398),(203,16242262243),(209,138551350878272),(220,1135006073687965811),(223,1053941280395296874),(245,1053937981860438154),(259,133606233890995),(261,1094495120471548039),(264,1646745),(265,1360149213027319825),(273,1058448728514699406),(284,8228234256805835194538),(285,19193847863),(286,9335147001362890719400),(300,8080642294215360282803),(312,1089971177462849682),(313,8412584596254762442891),(314,1089987120515678387),(317,124523639335178673135697940),(318,1139514622124294256),(326,7121285484550198460528),(364,62128917250070),(378,963823652477517846),(383,138552827338838),(387,869297544232149145),(390,990912328638873675),(402,105562780344367),(407,15704998000),(414,8929187998214558892177),(422,8634076146022420430995),(425,846779546028318867),(429,99517682008208),(432,626465065573366618506594238632),(436,1094502817254269082),(437,133606435012778),(446,1026919682631098536),(451,16913350842),(468,12323713192791696400464),(477,1860108706391973968),(479,12282364079),(487,8966135553199758000274),(498,62128917250118),(503,15906463915),(509,1425454),(516,16913219696),(531,133603213631663),(532,1026940026482163865),(534,1094495120471548102),(540,15705260144),(559,53332488568849),(568,2515266406971510306941989988876316),(576,26391433527318),(579,4169450602750603173935),(589,1004420377198420115),(591,1053939631262097546),(592,138554169753616),(624,188030850195478),(630,139104530292918),(634,842273747645841542),(637,3210026235790281293849),(645,391843957598208026),(648,16912375920),(662,71939498793112199188775054),(682,12483190896),(704,76472970648196653763477643),(707,6899884008967802060847),(708,6936818045460759527558),(711,549711573584510956456020467734),(713,15089887040847405711394),(714,3449143),(716,14631256176),(723,3449113),(725,3416349),(727,133603213631638),(743,119303521927194),(744,100617059246215),(746,3481903),(748,1139536064883155144),(752,139103925928117),(754,3547447),(756,999917328870203415),(757,73450656243293413999018188),(758,3350841),(759,1585335795895246939),(765,292766964819116057),(769,80273610948720),(777,3481935),(782,3383639),(783,3449175),(794,9335110969269954388122),(800,1026919683100868776),(802,76472970805842434749710536),(803,8633923006042299809964),(807,25841342136342),(810,133605831188693),(817,3383631),(818,123314123386405014953541657),(821,123617277192009961460531234),(830,15168037033),(837,810742502202212376),(838,193521630584924),(856,12282355735),(857,1585335794821455960),(867,16309223605),(869,819735405792378934),(873,869297543829495962),(875,963869287847886934),(887,1135006073687965820),(888,8228225255655572308142),(892,9335110967619747274927),(976,1504264404458881094),(977,3383583),(978,2629919),(982,3383599),(983,134155251400856),(987,3547423),(993,981870488190722141),(997,15705260218),(1000,1094477525801844870),(1003,19193585689),(1006,15571017881),(1007,139104530088114),(1009,35738154827798),(1011,963850593868234838),(1012,3514721),(1015,157786428899408),(1022,16980418780),(1030,127556637876399),(1033,16980533464),(1036,1139516821147631770),(1044,1062978718233223343),(1045,139104530219186),(1064,229),(1066,3481969),(1068,1071985917487980717),(1076,8191345281055680061587),(1078,8781492448434943377550),(1081,1139544860908855483),(1083,1657454966879428688),(1087,999917328870465671),(1088,1026942225639629000),(1091,14496964777),(1093,1094477526070542490),(1094,869297544030929050),(1095,12953428128),(1098,9335147000265929572564),(1102,1585320401323089945),(1104,999917328870744214),(1107,436899197539819542),(1109,999919527894032538),(1110,157236001456153),(1111,1094498968359362743),(1113,30790016974870),(1114,1441220604597829661),(1116,106115489833113),(1117,134702725243050),(1118,157786428866640),(1119,53332220182554),(1122,436897547735875654),(1123,48384350765078),(1126,106114214789265),(1130,106115422724249),(1137,23689642006),(1141,1900633),(1144,157236001693722),(1145,1925342),(1146,1769641),(1147,139104530301148),(1148,8191340772507713495179),(1153,9335115476168116633800),(1155,869297544366366874),(1158,11806425149669825175577),(1161,1139540462862344379),(1163,999917328870326407),(1165,1139544860908806301),(1171,8781442908838840983698),(1179,62128917250122),(1185,133604757168309),(1189,8670960626972128403595),(1193,601707171482019217629267410998),(1196,1139516821147566234),(1198,1585335794821431325),(1199,8412701704141543784598),(1201,8929066404872709161106),(1204,1139539910891774106),(1208,133603213631654),(1213,125358889951436),(1214,1071984269831381206),(1215,125358889861273),(1216,508966138500882520),(1223,1139539913106481325),(1224,139102986395829),(1225,9335147001365508333783),(1227,8929070911221921120426),(1233,157233853972505),(1236,12282151047),(1239,8966117539350199099539),(1240,1094477525197996179),(1241,1999017),(1244,16980312245),(1250,15570804917),(1259,1058448728716075162),(1264,1135035758756839558),(1265,102816485294234),(1269,133605831155925),(1272,1058449279075868826),(1273,133605830910133),(1292,1103514961828012178),(1293,8966144560948835467414),(1294,98416425255046),(1297,73450582456316567458594962),(1305,9335151499467107565724),(1306,134706416558269),(1308,1071980970490773647),(1315,1540279456911474743),(1317,47832514355250),(1328,824256600088977543),(1329,102816283992218),(1342,183625623232592),(1343,8634076146023963771018),(1345,67103352950441142543122578),(1347,139104530301116),(1348,106115422920864),(1355,7969754632302258978961),(1356,139101174456496),(1357,8191345281055680061597),(1376,1818799),(1378,100062068351030),(1382,119311374590104),(1386,391843407372607530),(1388,1099011915781652647),(1398,118209782366361),(1399,15973703895),(1401,124806650757288),(1402,8412557571359201657000),(1412,8191345281055143190685),(1415,129758144315562),(1419,133603213631623),(1421,8412557571358731853959),(1423,1139514622124294240),(1425,16980353237),(1437,1139513522210095258),(1438,1004423126850265222),(1439,1094495120404078731),(1440,8670987650767372263578),(1444,16980533480),(1450,117659959230487),(1452,98967590600800),(1459,62128917282838),(1460,8966176069101918019757),(1461,1441214007528095791),(1462,1441187618913443865),(1465,134702725259445),(1484,212947450041573385342862573574),(1492,226506979418204),(1495,139104530170044),(1503,16980533417),(1504,1657386792259428400),(1510,1071984269831356585),(1521,1139544311689871517),(1522,193521630584920),(1528,138554170064950),(1541,76169411027718040785748122),(1542,436899747296108599),(1567,14497161385),(1574,4169450602748791193647),(1575,1103512765757858006),(1599,119857237327899),(1601,105559626489920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570530 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2ee26d84df0979 0x265c48980350c8e 0x72c17480950022 0x26440188a990386) (w 0x7aa05ec08f007e 0x2f450c800d0176 0x265c54c81cb0386 0x21cc48989910062)) (q (w 0xba40088095007e 0x1c6a018c08f006a 0x161201fc6a10196 0x23e01880350006) (w 0xd6c0088095132d 0xd4174831902d2 0x127a04ac0311532 0xd404a80570a0a))) (q (q (w 0x23202bc08f1532 0x19ba046c2130f5a 0x234389408f95aa 0x23c24080d50e36) (w 0x74411483fb0022 0xc640b4805712b2 0xba401a80311532 0x13a018c011005a)) (q (w 0x14ac00c40358952 0x15e0d58184809f 0x62046c0a10031 0x13b400c408f8fbe) (w 0x543e88028812b 0x62050c00d0012 0x27ac40940bb9362 0x2f601280b7112a)))) (q (q (q (w 0x204c03484cb12f9 0x160c29880eb0ffa 0x66400e40d1804a 0x1bc42f2886d0522) (w 0x132c26486230c82 0x105c4be8a47094a 0x36606a82570b06 0x3ae34f85510d49)) (q (w 0x113c1e180d90a91 0x9401685250772 0x27c05e80d117e2 0x36600a801704d2) (w 0x9c001804301d5 0x8ea080cbf101aa 0x7606a801d01ea 0x21b40d8812b13c1))) (q (q (w 0x740eb8583044e 0x23d4320809b0202 0x94016826d04ae 0x27c05e80d117e2) (w 0x12a400a801704d2 0x160c06c8c4f01b2 0x54103801d804a 0x128c2ec80c2817b)) (q (w 0x2fc4037809a81a3 0x132c26480d1004e 0x9a40168417017a 0x7428f8025002e) (w 0x7428f8549002a 0x13f4070406f802a 0x2bcc02980c30af6 0x2dc5df80250946))))) (q (q (q (q (w 0x27c00e851f00de 0xc7200ec015002e 0x5d404340538496 0x582037c17702f2) (w 0x62043c3ad0fde 0x99400c40bd878e 0x36624c801881a3 0x65a070c7d10031)) (q (w 0x145c13840f58a2e 0x41629880188203 0x62085c3c30031 0x148400c4115879a) (w 0x4661348018822f 0x6208ec26b0031 0x23dc00c411f915e 0x4b632a80188243))) (q (q (w 0x62099c42d0031 0x1b1c00c41359326 0x4fe4d78018827b 0x620a1ca230031) (w 0x254c00c414993e6 0x54628b8a34829b 0x620abc82b0031 0x2c5c00c41598416)) (q (w 0x5ae4b8801882c7 0x620b7ca870031 0x250c00c41739692 0x5ee59f801882f3) (w 0x620c1cb690031 0x286c00c418586d2 0x62e5d780188313 0x620c6c8130031)))) (q (q (q (w 0xf3c00c418f97c6 0x6561b580188327 0x620cbc517132d 0x2c400c419b95b2) (w 0x18e03180188163 0x62041c0830031 0x222c00c419d8bd6 0x25e04b8018833f)) (q (w 0x620d0c5170679 0x26400c41a5884e 0xf628b803c8133 0x62089c1130031) (w 0xcc00c41a78b5e 0x6b628b89628067 0xa201cc5170071 0x49400c40298a2e))) (q (q (w 0x4e28b8012824b 0x62098c5170261 0x8f400c406b80d6 0x1160228018835f) (w 0x62078c0f10031 0x9400c406980d2 0x3f607e8018804b 0x620d8c51704e9)) (q (w 0x7400c41b3977e 0x7605e8a7e8033 0x5820dacbe50e35 0x107c45e41bd96aa) (w 0x36407d41c182e2 0x716245840a8387 0x22405880ab0311 0x2f404b40898286)))))) (q (q (q (q (q (w 0x1c7c471895c812f 0x1154356810f012e 0x9420a80c11536 0x4cc3898417017a) (w 0x67204bc7170112 0x2f401288ab12f6 0x173c0ac40b18e2e 0x2c4087812b029a)) (q (w 0x4b422e87170112 0x2b1446240b18e26 0x5340ac84170e26 0x25c1b1812b0672) (w 0x224058808308aa 0x22605e80250e2e 0x25e05e8025122d 0x1e8c389862d0369))) (q (q (w 0x105c04b80c102ba 0x2f422a810f02b2 0x1e420a40b1804a 0x16405886cb0152) (w 0x20c22a8363021e 0x56a03cc0bd004a 0x4fc09581810bd2 0x2204022810f00fe)) (q (w 0x22405e80250bb2 0x1e438983ab08ba 0x11638d842b0e2e 0x2fc203fc0d90111) (w 0x11409983410bb2 0x11603f80790e2e 0x20203cc45d0d19 0x10bc076407f8756)))) (q (q (q (w 0x206008800701ca 0x9ca041c1cd0a9a 0x39c2a6408990a2 0x20c044814f00be) (w 0x4400380e502ca 0x3940b2810d0102 0x17e0408011000e 0x3a041c165111d)) (q (w 0x59418f8083110e 0x39402f80b90102 0x3e4288011000e 0x3c04088f50111) (w 0x4340e6854c801f 0x22e40b28089028e 0x1c0728081001e 0x25ec541400f8022))) (q (q (w 0x214419b405f90a2 0x20e42884288103 0x240a005c8510015 0x21444bd408990a2) (w 0x2e642881348163 0x1912073c85112fd 0x21444af40ed90a2 0x4b64288af4821b)) (q (w 0x62209ac8511635 0x21440c7413f90a2 0x51e428837c8287 0x6720a6c8510b01) (w 0x2144296414f90a2 0x59e42881668313 0x1a20c7c851035d 0x19ac187406990a2))))) (q (q (q (q (w 0x4d609a805c833b 0x35427041af8322 0xc841cf41b58e96 0x1d3a0e4c6630646) (w 0x1f7426285150756 0x1d2c06a801e8397 0xc8448686950396 0x17cc3a982310646)) (q (w 0x1cdc37b81c90c86 0x154428287508393 0x105c03f874e8397 0x11cc23b814f08ba) (w 0x1414014802b0226 0xba43a983230642 0x1fe0e587570062 0xc840018b55003d))) (q (q (w 0x1fc2c241138646 0x44e14381c90226 0x1fc577803901f9 0x1fe00b81c90226) (w 0x188430987a10e9d 0x1d4c1918321036a 0x44e06988f281fb 0x70a07ec02901fa)) (q (w 0xa1c00b8095812a 0x642c2414f80fe 0x1fc28480fd029e 0x3f605c818c80ff) (w 0x185c05182310ea5 0x1cdc1918321073e 0x28e03f870d0022 0x3041918321003d)))) (q (q (q (w 0x1e843a940a38146 0x1d3c19183210c2e 0x6d63588160829f 0x28c37b807f0e1a) (w 0x1cf203fc14f0f6e 0x2e62051c77f0062 0x27400d834f0092 0x24dc16c83e5117e)) (q (w 0x123200dc07f0756 0x2d413d4049804a 0x46c23882a905ae 0x231c28c851b07aa) (w 0x124c06483a3074e 0x1d8c350877b092e 0x153c2ac878500ea 0x1fc10780030c5a))) (q (q (w 0xa40f081ac813b 0x2ac1e4810c816b 0x1f5c3d28b6c8157 0x13dc1b78b0e821b) (w 0x62208dc0290072 0x784111886d13c6 0x13942c2414f8a0e 0x2662658098835b)) (q (w 0xe1a0e4c0a1070d 0x5fc095805901da 0x228420a80af068e 0xac00a80bd027e) (w 0x944794059804a 0x14e0b4805281db 0x71e2a681c700b9 0xfac01f80750b1d))))))) (q (q (q (q (q (q (w 0x11440ca403f8ef6 0x454027419591e6 0x2640d5860301c2 0x77406c8149028e) (w 0x53a027c01703ca 0x14601480b500a2 0x263c0ee84f900a9 0x2e08481af0016)) (q (w 0xa400a8119065d 0x44c21c40558226 0x2d60ee81968133 0x180a025c04b09e9) (w 0x5a084c1290256 0x122c00e41138252 0x23c02781c8803b 0x3407081130176))) (q (q (w 0x13e00b81150012 0x2ee2458a4b0ec5 0x4562aa80310a21 0x28428881e10235) (w 0x1d1415286a10006 0x2ec027848b022a 0x1a84073855504ae 0x152408a8745054a)) (q (w 0x122c12b804f0176 0x1c6c27a8554822b 0x24006804f022a 0x5262aa804e822b) (w 0x2a5a0a7c1130155 0x3dc27d86a101ce 0x1c6c0cb8131059a 0xfbc2bd41318a22)))) (q (q (q (w 0x22ac12b8131057a 0x1a0c288874508b6 0x1444018877b08be 0x11741b1814f0ec6) (w 0x21a4133826308b6 0x287405981150292 0x44c0068009014a 0x6b416540a5809e)) (q (w 0x294089845b0142 0xf414b803e822b 0xfbc2bc403d888e 0x294027803d08ae) (w 0x2041e48763015a 0x3dc0898635078a 0x2941658b3b03ba 0x14440508113022a))) (q (q (w 0x1e8c04e403d809e 0x161c0db81710456 0x1d8c07b86a10e8a 0x298c00188191676) (w 0x275c1fd803d0916 0x13c08980a10a22 0x6b422d403d814a 0x2cc006811314fe)) (q (w 0x8a418b8744807f 0x2d5435084810206 0x342c4871b0006 0xb240e882570012) (w 0xb2401f811307f6 0x19f401a403f8226 0xfc4f8835301ea 0x44c02780a50156))))) (q (q (q (q (w 0x70201ac113058e 0x1a8411483250282 0x1f40b680410b0e 0x3a422c80030ec6) (w 0xfec3bd874508aa 0xbcc17482f102a2 0x284288803d13ae 0xd4027800d0012)) (q (w 0x43438d403d8226 0x23cc00182970d42 0x1444174874513ae 0xb3402781130142) (w 0xf601e80ad006a 0xa942a680e70d41 0x15cc0448745099a 0x144408d82e904fa))) (q (q (w 0x54438d84550176 0x2cc05284f5057a 0x2401a803d04ae 0x15540278113001a) (w 0x12bc0b94035809e 0x47414b403d82ae 0xf414c403f81ae 0x1acc3cc808f015a)) (q (w 0x1d445687a30c5a 0xfc35080550ec6 0x1dec01a8771023a 0x41448d8598807b) (w 0x11743e184610f32 0x634204403f8ee2 0x18b401f8493082e 0x1d8c3bd88f10f46)))) (q (q (q (w 0x26401e871b006a 0x1fc332403d806a 0x10603f8110807f 0x9f2010c07f0041) (w 0x28ca027c1051366 0x13c0c581051646 0x10dc3cc804f0286 0x45c205404f8aa6)) (q (w 0x942a685490962 0x1dc41b888f880ab 0x20c1fe877b114e 0x31fa03ec0c1082e) (w 0x2a401a803d120e 0xa3201ec60301c2 0x161409e88f500aa 0x39400786c100fa))) (q (q (w 0x9401e8011001a 0x3e084813e801b 0x34007804f0ee1 0x1e6201ec097001b) (w 0x18b43bd895d0172 0xf4060815d0f46 0x1b040978159082e 0x43c0068009000e)) (q (w 0x1c0938098800f 0xf606e805e800f 0x26405e813f1156 0x440068009000e) (w 0x38c01e4007804a 0x2f4012813f1156 0x4dc2494009806a 0x1e8c2d3862d01e6)))))) (q (q (q (q (q (w 0x31c2fd89a30b66 0x38c14e400d854a 0x494350403d8232 0x43c09386c1001a) (w 0x1dec00387450012 0xf438d8159082e 0x1e01280bd10fe 0x20c0e28339003d)) (q (w 0x5ec1b1819f01ca 0x180c22d88ab0182 0x940038109001e 0x1e04c8035017a) (w 0x1e62004c1b50005 0x203442a84c51782 0x2459e82290b6a 0x1dfc2e88211077e))) (q (q (w 0xb643cc40098006 0x3543bf800301be 0x62006c7670e3e 0x6840dc400f8052) (w 0x15342a484af1176 0x20a200fc1e111ea 0xd8c24d892710ee 0x184c00f807100a2)) (q (w 0x70c0f085b510aa 0x342c180fb0476 0x1e641d587670e3e 0x1e62006c00f0efe) (w 0x8ec3d1862d17ca 0x105c3bf848b0ece 0x122c38f8017001a 0x1a9406f8090801b)))) (q (q (q (w 0x122c3b3800d0012 0x31418840098efe 0x3040ae87a30be6 0xbbc605810f052e) (w 0x443a481190322 0x122006c2cd07f6 0xa140cd85850012 0x4640b581a90dde)) (q (w 0xcc14b400d801a 0x694006811902c6 0x7e1d5802e801b 0x512012c123019d) (w 0x3b402c402f838e 0xf601880b68067 0x1afc1dd846f1751 0x1e441d5888f02ca))) (q (q (w 0x4f40c681bf0f2a 0xa4069842f11ea 0xf601e87ca809f 0x9dc09d4051809e) (w 0xa440dd82af04f2 0x16c42d580d50a16 0x15647885b30b2a 0x8ea02cc3b10f21)) (q (w 0x91c183405f8f46 0x7fc02681bf03d6 0x49c06882c902aa 0xe1c0b2807b05ce) (w 0xa422e846f0d7e 0x5a026c56500a2 0x1343ca80718062 0x17b4020404d809e))))) (q (q (q (q (w 0x43c0ad805500b2 0x5412b811708aa 0xc1c388d50d7e 0x354077830b0f02) (w 0x13402880110e32 0x1d840148549031a 0x1a0202cc417009e 0x164029c053010e)) (q (w 0x1c64027876101aa 0xa02cc04d0022 0x43c1dc845500a6 0x1edc30e88f107e6) (w 0x16424986370c5a 0x1c64027876101aa 0x16602680510022 0x1c640278c0d0ec1))) (q (q (w 0x15203dc04d0022 0x45c2f688ab021e 0xde400a804104ae 0xe1c46a86bf0912) (w 0x1c6418587810006 0x13402880ef0022 0x1d842a483e7031a 0x1ec20b8029009e)) (q (w 0x354026805300b2 0x4438c804f0ec2 0xf6015803c8083 0x105c07c82591505) (w 0x27c00c80150022 0x13600b80290142 0x22ac0c280b10a99 0x96401480190256)))) (q (q (q (w 0x5c04f8011002a 0x1e8c316895c809f 0x2e43eb879500a3 0x38409381590d7e) (w 0x4438c804f003a 0x5c01480150d3e 0x5c200ec041009a 0x49c027c6bf00a2)) (q (w 0x1522028c0410d3e 0x29fc1bb8117159a 0x16c369804e80a7 0x1e54028858f00a6) (w 0x743b080310196 0xa400c8017009a 0x1a7c0088719002a 0x2c3a00ec03d0082))) (q (q (w 0x110c007801703ba 0x10608285710072 0x136007898f002d 0x34c34d80df0082) (w 0x13e069848c8083 0x13c05f84cd11d5 0x1be461f808080a3 0x404057830c80a7)) (q (w 0xfec08380730362 0x1a4c007807500a6 0x13c5aa80170062 0x104345802f00a2) (w 0x105c082853b0a7a 0x152434d80d301be 0x2dcc2a4402f882e 0xbc2b280128063)))))))) (q (q (q (q (q (q (w 0x6442c8182805f 0x4642c18a6308a2 0x1040e3868a8083 0xbc0278417027a) (w 0x2d9c03a4041802e 0x34c0208b550d36 0xb240ee800e80a3 0x3c2029c12705de)) (q (w 0x144247839b06c6 0x640b085b50c26 0x160c0208b55027a 0xbc069869b082e) (w 0x24c018802c805f 0x4ac0a6404181a6 0x1f9c00089a880a3 0xbc41b0826700a2))) (q (q (w 0x71c02780410dae 0xb404980df082e 0x156069802f083e 0x61a005c00b12d1) (w 0x12c53181290256 0x1542b281530097 0x1040e386d7009e 0x107c0168093082e)) (q (w 0x3a020c0d3005e 0xd84133817f0016 0x2d6458f80510017 0x105c02780170062) (w 0x153c00440318082 0xc6027803100ab 0x3c4dc80b516b1 0x153c20b877f163e)))) (q (q (q (w 0x23d40208031002e 0x58c0254031882e 0x16601880488097 0xa9445a805f0be5) (w 0x1cf40ca888c80b7 0x1ae400c81dd00b6 0x24025871300a6 0x1d6c017818d16b2)) (q (w 0xc400b813d0082 0x23d420b80d300b2 0x194147402f882e 0xbd2018c5950c3e) (w 0x106069875b005e 0x12e04980610059 0x1440c882f10015 0x24c01680250096))) (q (q (w 0x104060804f01a6 0x2cea005c0d305fe 0x4b403080670152 0x10601281350272) (w 0x3c026844512d1 0x9402880408097 0xe400b804b004b 0x10402a80388083)) (q (w 0x11744c880f68083 0x15a026c89d17ca 0x13426584c1006a 0xbc5f2804b0b06) (w 0x252c0b887a30c5a 0x22741dc833908ba 0x187c31683f307ea 0xbc0b885b30f46))))) (q (q (q (q (w 0x16ca01ac00f0192 0x1c4c0b882a50062 0x34c2b280350146 0x3240208039002e) (w 0xe402a802f0016 0xb1c26489c48017 0x2b34227810b0102 0x34c09e817901a2)) (q (w 0x6411c80368063 0x160c5798085028e 0x3645e640318062 0xd606985830996) (w 0xde2a7804b0011 0xc40ee81951681 0x6400b803501b2 0x2e027800b0063))) (q (q (w 0x6f200ec01d0ef1 0x18dc01b80250f6e 0x1a845f280170026 0x34c34d802f009e) (w 0xc4024800b8016 0x59c51c400b8016 0x23d4036818915e6 0xdc00486f901ce)) (q (w 0xe400780170a9e 0x2c00180d30b06 0x5dc0ba82168013 0x47c227819e801f) (w 0x4e004818102fa 0x298400980d7034d 0xc00481190116 0x252009c04f0016)))) (q (q (q (w 0x4c00580030012 0xe00480170032 0x261d1846b0929 0x164c005c03f0041) (w 0x2b02009c0090552 0xc00f40198006 0x8600188f2803f 0x198c31b87b70751)) (q (w 0x1612012c0030c5a 0x641fd402f8006 0xc60018b088033 0xe10780030699) (w 0x13c43f480790241 0xd65b58c4d0bee 0x5bc22e84f1090d 0xd601a82cd0316))) (q (q (w 0x260201bc0bd003d 0x24005401b8036 0x2e17680168013 0x5a01cc12b002d) (w 0xb1400b403f824e 0x12608c80168083 0x5a025c2e9002d 0x5ac00b404d85e2)) (q (w 0x160028016809f 0x5a018c031002d 0xc00b4051833e 0x14e02e80168007) (w 0x5a000c001002d 0x27c00b4055834e 0x166061801680af 0x5a02dca89002d)))))) (q (q (q (q (q (w 0x1c00b400d801a 0xd8c22e8030800f 0xc606088b2802f 0x21542f98515014d) (w 0xa202ec5b50f46 0x942f740298042 0x2e00585e0804b 0x120416681d10081)) (q (w 0x606080010fc6 0x8ac11680130339 0x262f9862d0012 0xa40b080c100a9) (w 0x106066873c8027 0xce420b81330e75 0x320c1ce849714fa 0x843a1805f8052))) (q (q (w 0x1e8c31685b50c26 0x186349870b0fae 0x1cf403080410059 0x8c401a807680c3) (w 0xd600c8029000e 0xcc12b80310089 0x1a2015c0150056 0x6cc3d7803180b2)) (q (w 0xd402b8029020a 0x3f2019c0610042 0xa9401540358052 0x840148bf101d6) (w 0x40a015c03300c2 0x2fc401d80eb04ae 0x84019802b005a 0x184c02f402b80c2)))) (q (q (q (w 0x4c3d1862d0b6a 0xcc02087388067 0xac010873d0e86 0x8540cc804e8067) (w 0xee01480190462 0xac024808d005d 0x402a40418052 0x1a843bd87850012)) (q (w 0xec0078041001a 0x16d42ea87a30066 0x6401580290026 0x62c01a80628003) (w 0x26038804b0052 0xdc013400d8002 0xa40068007007a 0x9a007c0010042))) (q (q (w 0x3c016809b0086 0x4010800d0022 0x8400680eb018e 0x105c0128710801f) (w 0x704016801b008a 0x1c4c36480290756 0x1c7c38c871b09e6 0x34008800f0d1e)) (q (w 0x11a000c0010042 0x11dc018400d83e2 0x63408280e71366 0x3e00080290016) (w 0x4e01087430346 0x30406a813f0059 0x2f400f80068037 0xa7c00640078052))))) (q (q (q (q (w 0x292c3f1848100ba 0x10741d5816100de 0x5412b80d505b2 0x3c00c809b0462) (w 0x3c0138007005a 0x2d9c00b8072800f 0x3c013800f0136 0x1c014803f0036)) (q (w 0x2fc2003c0210026 0x1e0108007001e 0x1340b7839101fd 0x4144d9818f00d6) (w 0x2dc01480010016 0x142003c0070042 0x193c03381d10072 0x14c06080db0332))) (q (q (w 0x640248001052e 0xe00c80030052 0x35c0c984b7005d 0x414b805315da) (w 0x1c01480030092 0x1e00480038042 0x233400280850029 0x4001816900b6)) (q (w 0x52c0af40018042 0x1c00c809b0942 0x160018023003a 0x128400d814b02c1) (w 0xa400c809b17e2 0x1408780030022 0x8c010801d000e 0x2da000c0030002)))) (w 0x380010042 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h61 h64 h79 h92 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s2570530 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1109 82),Z2203,Z3635⟩,⟨(R (R Z377 u7 7) u16 16),(R u82 Z1323 82),(R Z2376 u112 112),Z3913⟩,⟨Z609,Z1546,(R Z2802 u120 120),Z4029⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),(R Z3229 u128 128),Z4143⟩⟩,⟨⟨(R u65 Z118 65),(R Z1177 u95 95),Z2236,Z3721⟩,⟨(R u1 Z426 1),Z1397,(R u34 (R u18 Z2561 18) 34),(R Z3936 u120 120)⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),Z2948,Z4050⟩,⟨Z948,Z2011,Z3359,Z948⟩⟩,⟨⟨Z194,Z1208,Z2303,Z3823⟩,⟨Z512,Z1481,(R (R u115 Z2645 115) u123 123),(R Z3957 u120 120)⟩,⟨Z700,(R u115 Z1780 115),Z3016,Z4072⟩,⟨(R u18 Z985 18),Z2093,Z3493,(R u18 Z985 18)⟩⟩,⟨⟨Z276,Z1265,Z2332,Z3875⟩,⟨Z554,Z1525,Z2736,Z4007⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1841 98),(R u63 (R u61 Z3140 61) 63),Z4119⟩,⟨Z1064,(R u98 Z2154 98),Z3572,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1120 82),Z2214,Z3651⟩,⟨Z387,Z1349,(R Z2381 u112 112),Z3918⟩,⟨(R Z615 u92 92),Z1552,(R u127 (R u115 Z2850 115) 127),Z4034⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z3318,Z4147⟩⟩,⟨⟨(R u65 Z128 65),Z1182,Z2253,Z3745⟩,⟨(R u65 Z443 65),Z1406,(R u98 (R u82 Z2587 82) 98),Z3942⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),(R (R Z2961 u123 123) u125 125),(R Z4056 u112 112)⟩,⟨(R u115 Z952 115),(R u39 Z2017 39),Z3445,(R u115 Z952 115)⟩⟩,⟨⟨(R u1 Z212 1),Z1214,Z2309,Z3831⟩,⟨(R u15 Z519 15),(R (R Z1497 u95 95) u125 125),(R u124 (R u115 Z2681 115) 124),Z3983⟩,⟨Z706,(R (R Z1794 u97 97) u103 103),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z4078⟩,⟨(R u82 Z1008 82),Z2103,Z3500,(R u82 Z1008 82)⟩⟩,⟨⟨Z288,Z1274,Z2342,Z3898⟩,⟨(R Z561 u79 79),Z1530,(R Z2748 u125 125),Z4011⟩,⟨Z820,(R u39 Z1867 39),(R u61 Z3186 61),(R Z4124 u112 112)⟩,⟨Z1071,(R u98 Z2163 98),Z3582,Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1151 u31 31) u55 55),(R Z2220 u123 123),Z3683⟩,⟨Z398,(R (R Z1367 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3924⟩,⟨(R u15 Z619 15),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2882 u55 55),Z4040⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3327,(R Z4158 u120 120)⟩⟩,⟨⟨(R Z165 u2 2),Z1191,(R u124 Z2265 124),Z3761⟩,⟨(R u65 Z450 65),Z1447,(R u115 Z2626 115),Z3946⟩,⟨Z671,(R u98 Z1739 98),(R u124 Z2992 124),(R Z4061 u120 120)⟩,⟨(R u115 Z962 115),Z2025,Z3462,(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1230 u120 120),Z2317,Z3854⟩,⟨(R u15 Z529 15),Z1502,(R u61 Z2708 61),Z3987⟩,⟨Z719,(R u34 Z1813 34),(R u63 (R u61 Z3126 61) 63),Z4093⟩,⟨Z1023,(R Z2114 u97 97),Z3536,Z1023⟩⟩,⟨⟨Z329,Z1285,Z2354,Z3902⟩,⟨Z568,Z1535,Z2753,Z4017⟩,⟨(R (R Z828 u79 79) u112 112),Z1887,Z3220,(R Z4129 u120 120)⟩,⟨(R u18 Z1081 18),(R Z2192 u47 47),Z3613,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1156,Z2224,Z3697⟩,⟨Z403,(R (R Z1391 u92 92) u123 123),(R u115 Z2525 115),Z3930⟩,⟨(R u15 Z633 15),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u61 Z2918 61),Z4045⟩,⟨Z917,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3337,(R Z4164 u120 120)⟩⟩,⟨⟨Z185,Z1199,(R u61 Z2284 61),Z3794⟩,⟨Z497,(R u61 Z1466 61),(R u115 Z2639 115),(R Z3952 u112 112)⟩,⟨Z691,Z1746,Z2998,Z4068⟩,⟨(R u18 Z971 18),Z2064,Z3467,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1251,(R Z2327 u125 125),Z3868⟩,⟨Z542,Z1513,Z2729,Z3997⟩,⟨Z723,(R u98 Z1836 98),(R u63 (R u61 Z3136 61) 63),Z4114⟩,⟨Z1053,(R u34 Z2132 34),Z3543,Z1053⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u18 Z1302 18),Z2364,Z3908⟩,⟨Z596,Z1540,Z2788,Z4023⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R (R Z3224 u125 125) u128 128),(R Z4136 u112 112)⟩,⟨(R u18 Z1094 18),Z2197,Z3619,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u82 Z1113 82),Z2205,Z3637⟩,⟨(R (R Z378 u7 7) u16 16),(R u82 Z1331 82),(R Z2377 u112 112),(R Z3914 u120 120)⟩,⟨(R Z612 u92 92),Z1547,(R Z2805 u120 120),(R Z4030 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R u127 Z3260 127),Z4144⟩⟩,⟨⟨(R u65 Z125 65),(R Z1179 u95 95),Z2241,Z3724⟩,⟨(R u65 Z437 65),Z1399,(R u98 (R u82 Z2577 82) 98),Z3937⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),Z2958,Z4051⟩,⟨Z949,(R u39 Z2013 39),Z3395,Z949⟩⟩,⟨⟨(R u1 Z199 1),Z1210,Z2304,Z3826⟩,⟨(R u15 Z513 15),Z1490,(R (R u115 Z2646 115) u123 123),Z3958⟩,⟨Z701,Z1781,(R u124 Z3111 124),Z4074⟩,⟨(R u82 Z997 82),Z2096,Z3495,(R u82 Z997 82)⟩⟩,⟨⟨Z281,Z1267,Z2333,Z3881⟩,⟨Z558,Z1527,Z2739,Z4008⟩,⟨Z814,Z1852,(R u61 Z3149 61),(R Z4120 u120 120)⟩,⟨Z1065,(R u98 Z2157 98),Z3575,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1121 82),(R Z2217 u123 123),Z3661⟩,⟨Z391,(R Z1362 u31 31),(R u127 Z2420 127),Z3921⟩,⟨(R Z616 u92 92),Z1606,Z2875,Z4035⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3319,Z4148⟩⟩,⟨⟨(R u65 Z129 65),Z1184,(R u124 Z2257 124),Z3756⟩,⟨(R u65 Z446 65),Z1411,(R u115 Z2621 115),Z3943⟩,⟨Z664,(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),Z4057⟩,⟨(R u115 Z953 115),(R u39 Z2019 39),Z3452,(R u115 Z953 115)⟩⟩,⟨⟨(R u65 Z225 65),Z1216,Z2311,Z3832⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),(R u124 (R u115 Z2682 115) 124),Z3984⟩,⟨Z709,(R u34 Z1800 34),(R u124 (R (R Z3121 u92 92) u123 123) 124),Z4081⟩,⟨(R u82 Z1009 82),Z2106,Z3505,(R u82 Z1009 82)⟩⟩,⟨⟨Z293,Z1277,Z2343,Z3899⟩,⟨(R Z563 u79 79),Z1532,(R Z2750 u125 125),Z4012⟩,⟨(R (R Z825 u79 79) u112 112),(R u39 Z1868 39),(R u61 Z3187 61),Z4125⟩,⟨Z1072,Z2170,Z3585,Z1072⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R Z1153 u7 7) u31 31) u55 55),(R Z2221 u123 123),Z3684⟩,⟨Z400,Z1381,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3925⟩,⟨(R u15 Z620 15),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2883 u55 55) u64 64),(R Z4041 u112 112)⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),Z3328,Z4159⟩⟩,⟨⟨Z172,Z1192,(R u124 Z2269 124),Z3762⟩,⟨(R u65 Z452 65),(R u61 Z1454 61),(R u115 Z2627 115),Z3947⟩,⟨Z680,(R u98 Z1740 98),(R u124 Z2994 124),Z4062⟩,⟨(R u115 Z963 115),Z2028,Z3463,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1231 u120 120),(R Z2323 u125 125),Z3861⟩,⟨(R u15 Z530 15),Z1503,(R u61 Z2709 61),Z3988⟩,⟨Z720,(R u34 Z1814 34),(R u63 (R u61 Z3127 61) 63),(R Z4095 u120 120)⟩,⟨Z1038,(R Z2115 u97 97),Z3539,Z1038⟩⟩,⟨⟨Z332,Z1286,Z2361,Z3903⟩,⟨(R Z588 u16 16),Z1536,Z2755,Z4018⟩,⟨Z830,Z1898,Z3221,Z4130⟩,⟨(R u18 Z1083 18),(R (R Z2193 u47 47) u59 59),Z3614,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1159,Z2227,Z3703⟩,⟨Z405,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2539 u97 97),(R Z3931 u112 112)⟩,⟨(R u15 Z634 15),(R (R Z1656 u95 95) u128 128),(R u61 Z2931 61),(R Z4046 u120 120)⟩,⟨Z922,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3339,Z4166⟩⟩,⟨⟨Z186,Z1200,Z2285,Z3799⟩,⟨Z498,(R u61 Z1467 61),(R (R u115 Z2641 115) u123 123),Z3953⟩,⟨(R Z694 u16 16),(R u39 Z1751 39),(R u124 Z3003 124),Z4069⟩,⟨(R u18 Z972 18),Z2065,Z3488,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1260,(R Z2328 u125 125),Z3871⟩,⟨Z546,Z1514,Z2730,Z3998⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u98 Z1837 98),(R u63 (R u61 Z3137 61) 63),(R Z4115 u112 112)⟩,⟨Z1057,(R u98 Z2145 98),Z3547,Z1057⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1311,Z2365,(R Z3909 u112 112)⟩,⟨Z598,Z1541,Z2789,Z4024⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),(R (R Z3225 u125 125) u128 128),(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z1103 82),Z2198,Z3620,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1115 82),Z2207,Z3639⟩,⟨Z381,(R u82 Z1332 82),(R Z2378 u112 112),Z3915⟩,⟨Z613,Z1548,(R u127 (R u115 Z2843 115) 127),Z4031⟩,⟨(R u82 Z901 82),(R u34 Z1923 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4145 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1180 u95 95),(R Z2247 u60 60),Z3726⟩,⟨(R u65 Z440 65),Z1400,(R u98 (R u82 Z2583 82) 98),Z3939⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z4054⟩,⟨(R u115 Z950 115),(R u39 Z2014 39),Z3397,(R u115 Z950 115)⟩⟩,⟨⟨(R u1 Z200 1),Z1211,Z2306,Z3829⟩,⟨(R u15 Z517 15),(R (R Z1495 u95 95) u125 125),Z2647,Z3960⟩,⟨Z702,(R u115 Z1782 115),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R Z4075 u120 120)⟩,⟨(R u82 Z999 82),Z2097,Z3496,(R u82 Z999 82)⟩⟩,⟨⟨Z282,Z1268,Z2339,Z3895⟩,⟨(R Z559 u79 79),Z1528,Z2742,(R Z4009 u120 120)⟩,⟨Z815,(R u39 Z1854 39),Z3177,Z4121⟩,⟨Z1069,(R u98 Z2158 98),Z3579,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1126,Z2218,Z3670⟩,⟨Z393,(R (R Z1363 u31 31) u59 59),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3922⟩,⟨(R Z617 u92 92),Z1617,(R (R Z2880 u55 55) u64 64),Z4036⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z3321,Z4151⟩⟩,⟨⟨(R u65 Z130 65),Z1187,Z2258,Z3758⟩,⟨(R u65 Z447 65),(R Z1418 u60 60),(R u115 Z2623 115),Z3944⟩,⟨(R Z665 u79 79),(R u98 Z1736 98),Z2965,Z4058⟩,⟨Z960,(R u39 Z2020 39),Z3458,Z960⟩⟩,⟨⟨(R u65 Z226 65),Z1222,Z2313,Z3848⟩,⟨(R u15 Z524 15),Z1500,(R u124 Z2693 124),Z3985⟩,⟨Z713,(R u34 Z1801 34),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4083⟩,⟨(R u82 Z1012 82),Z2109,Z3506,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1280,Z2344,Z3900⟩,⟨(R Z564 u79 79),Z1533,(R Z2751 u125 125),Z4015⟩,⟨(R (R Z826 u79 79) u112 112),Z1877,Z3197,Z4126⟩,⟨Z1074,Z2179,Z3587,Z1074⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1154 u7 7) u31 31) u55 55),(R Z2222 u123 123),Z3686⟩,⟨Z401,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3926⟩,⟨(R u15 Z621 15),Z1646,(R (R Z2884 u55 55) u64 64),Z4042⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),Z3333,Z4161⟩⟩,⟨⟨Z176,Z1196,(R Z2271 u112 112),Z3763⟩,⟨Z471,(R u61 Z1456 61),(R u115 Z2630 115),Z3950⟩,⟨Z681,(R u98 Z1742 98),(R u124 Z2995 124),Z4064⟩,⟨Z964,Z2031,Z3464,Z964⟩⟩,⟨⟨(R u65 Z233 65),(R Z1234 u120 120),(R Z2325 u125 125),Z3865⟩,⟨(R u15 Z531 15),Z1504,Z2710,Z3995⟩,⟨Z721,(R u98 Z1827 98),(R u63 (R u61 Z3128 61) 63),Z4097⟩,⟨Z1048,(R u34 Z2122 34),Z3540,Z1048⟩⟩,⟨⟨(R Z347 u79 79),Z1288,Z2362,Z3904⟩,⟨Z592,Z1538,Z2776,Z4019⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u97 97) u103 103),Z3222,Z4132⟩,⟨(R u18 Z1089 18),(R (R Z2195 u47 47) u59 59),Z3617,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1162,Z2228,Z3716⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨Z643,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2946,Z4047⟩,⟨(R Z940 u51 51),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3341,(R Z940 u51 51)⟩⟩,⟨⟨Z187,Z1201,(R u61 Z2286 61),Z3800⟩,⟨(R Z509 u66 66),Z1478,(R (R u115 Z2642 115) u123 123),Z3954⟩,⟨(R Z695 u16 16),(R u39 Z1764 39),(R u124 Z3004 124),(R Z4070 u112 112)⟩,⟨(R u18 Z981 18),Z2067,Z3489,(R u18 Z981 18)⟩⟩,⟨⟨Z244,Z1262,Z2329,Z3872⟩,⟨Z547,Z1515,Z2732,(R Z4000 u112 112)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1839 98),(R u63 (R u61 Z3138 61) 63),Z4116⟩,⟨Z1058,(R u98 Z2148 98),Z3559,Z1058⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u82 Z1319 82),Z2374,Z3910⟩,⟨Z604,Z1542,Z2799,(R Z4025 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),(R (R Z3226 u125 125) u128 128),(R Z4138 u112 112)⟩,⟨(R u82 Z1107 82),Z2200,Z3632,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1119 82),Z2209,Z3641⟩,⟨Z386,Z1341,(R Z2379 u112 112),Z3917⟩,⟨(R Z614 u92 92),Z1551,(R u127 Z2847 127),Z4033⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z3317,(R Z4146 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1181 u95 95),(R u124 Z2252 124),Z3729⟩,⟨(R u65 Z441 65),Z1402,(R u98 (R u82 Z2586 82) 98),Z3941⟩,⟨Z654,(R u34 Z1720 34),(R (R Z2960 u123 123) u125 125),Z4055⟩,⟨Z951,(R u39 Z2016 39),Z3434,Z951⟩⟩,⟨⟨(R u1 Z211 1),Z1213,Z2307,Z3830⟩,⟨(R u15 Z518 15),(R (R Z1496 u95 95) u125 125),(R (R Z2671 u51 51) u60 60),Z3982⟩,⟨Z703,(R u115 Z1792 115),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4076⟩,⟨(R u82 Z1000 82),Z2102,Z3498,(R u82 Z1000 82)⟩⟩,⟨⟨Z287,Z1273,Z2341,Z3896⟩,⟨(R Z560 u79 79),Z1529,(R Z2747 u125 125),(R Z4010 u120 120)⟩,⟨Z817,(R u39 Z1866 39),(R u61 Z3185 61),Z4123⟩,⟨Z1070,(R u98 Z2160 98),Z3581,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1129,(R Z2219 u123 123),Z3680⟩,⟨Z396,(R (R Z1364 u31 31) u59 59),Z2446,Z3923⟩,⟨Z618,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z4039⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z3325,Z4152⟩⟩,⟨⟨Z139,Z1190,(R u124 Z2259 124),Z3760⟩,⟨(R u65 Z449 65),(R Z1420 u60 60),(R u115 Z2624 115),Z3945⟩,⟨(R Z666 u79 79),(R u98 Z1737 98),(R Z2989 u60 60),Z4060⟩,⟨(R u115 Z961 115),(R u39 Z2021 39),Z3460,(R u115 Z961 115)⟩⟩,⟨⟨(R u65 Z227 65),Z1225,Z2315,Z3849⟩,⟨(R u15 Z525 15),Z1501,Z2700,Z3986⟩,⟨Z718,(R u34 Z1802 34),(R u63 (R u61 Z3125 61) 63),(R Z4085 u112 112)⟩,⟨(R Z1021 u92 92),(R Z2112 u97 97),Z3517,(R Z1021 u92 92)⟩⟩,⟨⟨(R Z298 u66 66),Z1282,Z2345,Z3901⟩,⟨Z565,Z1534,(R Z2752 u125 125),Z4016⟩,⟨(R (R Z827 u79 79) u112 112),Z1886,(R Z3203 u64 64),Z4128⟩,⟨Z1076,(R (R Z2191 u47 47) u59 59),Z3602,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z1155 u7 7) u31 31) u55 55),Z2223,Z3688⟩,⟨Z402,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3929⟩,⟨(R u15 Z622 15),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2912,Z4043⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,Z3335,(R Z4162 u120 120)⟩⟩,⟨⟨Z184,Z1197,Z2276,Z3764⟩,⟨Z486,(R u61 Z1457 61),(R u115 Z2633 115),Z3951⟩,⟨Z690,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2997,Z4065⟩,⟨Z970,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3465,Z970⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R Z2326 u125 125),Z3866⟩,⟨Z541,Z1512,(R u61 Z2720 61),Z3996⟩,⟨Z722,(R u98 Z1828 98),(R u63 (R u61 Z3135 61) 63),Z4101⟩,⟨Z1051,(R u34 Z2128 34),Z3542,Z1051⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u18 Z1299 18),Z2363,Z3907⟩,⟨Z595,Z1539,Z2787,Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1901 u97 97) u103 103),Z3223,(R Z4134 u112 112)⟩,⟨(R u18 Z1093 18),(R (R Z2196 u47 47) u59 59),Z3618,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1176 u95 95),Z2230,Z3719⟩,⟨(R u1 Z421 1),Z1395,(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨Z650,(R (R Z1658 u92 92) u128 128),Z2947,Z4049⟩,⟨(R Z941 u51 51),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3355,(R Z941 u51 51)⟩⟩,⟨⟨(R Z190 u66 66),Z1202,(R u61 Z2296 61),Z3816⟩,⟨(R Z510 u66 66),Z1479,(R (R u115 Z2644 115) u123 123),Z3956⟩,⟨Z698,(R Z1770 u51 51),(R u124 Z3007 124),Z4071⟩,⟨(R u18 Z984 18),Z2089,Z3491,(R u18 Z984 18)⟩⟩,⟨⟨Z275,Z1264,Z2330,Z3874⟩,⟨Z548,Z1516,Z2733,Z4003⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1840 98),(R u63 (R u61 Z3139 61) 63),Z4117⟩,⟨Z1063,(R u98 Z2151 98),Z3563,Z1063⟩⟩,⟨⟨Z353,(R u82 Z1322 82),Z2375,Z3911⟩,⟨Z606,Z1545,(R Z2801 u120 120),Z4027⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),(R (R Z3227 u125 125) u128 128),(R Z4140 u112 112)⟩,⟨(R u82 Z1108 82),Z2201,Z3633,(R u82 Z1108 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
