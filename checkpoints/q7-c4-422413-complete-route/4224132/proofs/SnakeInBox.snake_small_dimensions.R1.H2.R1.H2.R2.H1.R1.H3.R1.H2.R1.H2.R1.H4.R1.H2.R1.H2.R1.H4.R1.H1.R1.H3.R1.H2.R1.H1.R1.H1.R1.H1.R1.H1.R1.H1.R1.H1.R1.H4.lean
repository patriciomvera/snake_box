import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132504104607917) (lf 122610245066955) (lf 10939924496)) (node (lf 7674638247921714299016) (lf 136901614297241) (lf 15906660555) (lf 126456051843126)) (node (lf 981870491076804746) (lf 1876169) (lf 139104664330421) (lf 981870491076804746)) (node (lf 12416589993) (lf 63228026216531) (lf 3522863) (lf 12416589993))) (node (node (lf 13356032135) (lf 63225878437907) (lf 995415378645057692) (lf 138548666662936)) (node (lf 86321931657363) (lf 103916399648939) (lf 16980484269) (lf 12885688384)) (node (lf 157232243326990) (lf 7047028807) (lf 139104664527037) (lf 157232243326990)) (node (lf 11745452171) (lf 14832836821) (lf 3547567) (lf 11745452171))) (node (node (lf 13624254603) (lf 12685090997) (lf 1908965) (lf 14630469662)) (node (lf 47832447049751) (lf 106115557187757) (lf 132507057856721) (lf 14630518874)) (node (lf 434217) (lf 14698504331) (lf 925793) (lf 434217)) (node (lf 8707709976289488486540) (lf 122609976631447) (lf 3440987) (lf 8707709976289488486540))) (node (node (lf 1140973575) (lf 101167352135830) (lf 1908841) (lf 16107044899)) (node (lf 7969822186296669536392) (lf 1581121) (lf 134706483585203) (lf 16912449637)) (node (lf 127005338443943) (lf 183623408467982) (lf 3375389) (lf 127005338443943)) (node (lf 1071952929991475342) (lf 119311441666201) (lf 3482023) (lf 1071952929991475342)))) (node (node (node (lf 1204363) (lf 132503030800529) (lf 999920078253867162) (lf 131951059927056)) (node (lf 5570453523) (lf 106115288604825) (lf 16040681643) (lf 105565599039546)) (node (lf 10478164998020038606868) (lf 125358554317000) (lf 2039929) (lf 10478164998020038606868)) (node (lf 15637749897) (lf 133605361361107) (lf 3506487) (lf 15637749897))) (node (node (lf 9740205152083657170950) (lf 133603213615283) (lf 14967062742) (lf 105563585773596)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 132507057627309) (lf 131954281152576)) (node (lf 106113677893777) (lf 15638012103) (lf 139104597409980) (lf 106113677893777)) (node (lf 3288703019) (lf 14832803989) (lf 3342661) (lf 3288703019))) (node (node (lf 11476885643) (lf 9002857885867424759956) (lf 56631493189671) (lf 16107044894)) (node (lf 118209782161559) (lf 103916399599773) (lf 1085498367919587536) (lf 138553095848026)) (node (lf 1417385) (lf 14027432139) (lf 3227907) (lf 1417385)) (node (lf 1360113478899417126) (lf 972895731106496662) (lf 3375457) (lf 1360113478899417126))) (node (node (lf 3154370575) (lf 31339772813337) (lf 132506789404841) (lf 16912769148)) (node (lf 32437673631771) (lf 106115557105825) (lf 134156727763122) (lf 138553901154406)) (node (lf 127005875364007) (lf 5436416017) (lf 3473695) (lf 127005875364007)) (node (lf 35737416622097) (lf 977398781112287384) (lf 3506547) (lf 35737416622097)))) (node (node (node (lf 2617319431) (lf 8855301943827497320592) (lf 1810525) (lf 100065759117336)) (node (lf 10403111059) (lf 7084382990303170461848) (lf 130857723052202) (lf 15369453626)) (node (lf 121508719763613) (lf 5839052807) (lf 136904835801273) (lf 121508719763613)) (node (lf 32438747488267) (lf 981902380739747986) (lf 3440955) (lf 32438747488267))) (node (node (lf 110512261177481) (lf 6863008549520194945170) (lf 13060754226330580041762) (lf 126454307012636)) (node (lf 30238247673875) (lf 102816283967642) (lf 16175194343) (lf 786499)) (node (lf 105563922071696) (lf 15638012041) (lf 1949918) (lf 105563922071696)) (node (lf 12684992683) (lf 1540279456911474710) (lf 3539279) (lf 12684992683))) (node (node (lf 15944059559947) (lf 1396146674501828630) (lf 128108608643271) (lf 12215148598)) (node (lf 963853893275631750) (lf 139101174472885) (lf 1085497268139327664) (lf 16107044960)) (node (lf 1876141) (lf 14832771277) (lf 3514795) (lf 1876141)) (node (lf 97318524510375) (lf 66526963769431) (lf 3162467) (lf 97318524510375))) (node (node (lf 1187857) (lf 106115288719541) (lf 136905372803241) (lf 131953073193006)) (node (lf 50031738740763) (lf 106115489988768) (lf 139104933028083) (lf 136355683172466)) (node (lf 8486322021408760414342) (lf 132505178579089) (lf 3195173) (lf 8486322021408760414342)) (node (lf 97318524526737) (lf 1558296054712647706) (lf 3449251) (lf 97318524526737)))) (node (node (node (lf 10134610055) (lf 63225610018867) (lf 139103053766813) (lf 10201333784)) (node (lf 14161240211) (lf 1414163272303001642) (lf 16980517101) (lf 138550948364346)) (node (lf 8117414155484147122316) (lf 117661167575174) (lf 136904768684216) (lf 8117414155484147122316)) (node (lf 102815948431499) (lf 7852433491) (lf 3326269) (lf 102815948431499))) (node (node (lf 1138699) (lf 12416622771) (lf 827491) (lf 1335326)) (node (lf 30238247673863) (lf 33539064504349) (lf 16040911023) (lf 15369683030)) (node (lf 1368227) (lf 6107521035) (lf 1024065) (lf 1368227)) (node (lf 15906250925) (lf 119311441748119) (lf 3539287) (lf 15906250925))) (node (node (lf 918820095555379338) (lf 101717107957911) (lf 1071984270166999238) (lf 14362632278)) (node (lf 119307817394327) (lf 139100905971869) (lf 1666395641519685682) (lf 16107044965)) (node (lf 30239724216359) (lf 15906480269) (lf 3244301) (lf 30239724216359)) (node (lf 792729753094504590) (lf 103972048137830297449857048) (lf 3506535) (lf 792729753094504590))) (node (node (lf 114909770817679) (lf 106115288719513) (lf 9150666052578913616040) (lf 117659958689846)) (node (lf 120407060603019) (lf 811075) (lf 139104664576181) (lf 120407060603019)) (node (lf 11879653543) (lf 131955422757008) (lf 3408175) (lf 11879653543)) (node (lf 132503030849705) (lf 122610379350171) (lf 3383707) (lf 132503030849705))))) (node (node (node (node (lf 1138823) (lf 132503030833297) (lf 122610245001371) (lf 102264245534736)) (node (lf 7674638256168252850316) (lf 106115288703129) (lf 15906660523) (lf 131953610063926)) (node (lf 981886983818403986) (lf 1745101) (lf 9298276040563618513076) (lf 981886983818403986)) (node (lf 15637815465) (lf 63228026183699) (lf 3408183) (lf 15637815465))) (node (node (lf 7305658333200028598407) (lf 102816619602099) (lf 1135028616763703452) (lf 10469228572)) (node (lf 99516339658901) (lf 103916399648923) (lf 15906480301) (lf 12885729344)) (node (lf 1288046537603203086) (lf 4899528713) (lf 139104664395965) (lf 1288046537603203086)) (node (lf 12550758539) (lf 16443449557) (lf 3178821) (lf 12550758539))) (node (node (lf 10403045515) (lf 16443187381) (lf 1941733) (lf 786462)) (node (lf 100615582834835) (lf 106115557187741) (lf 132507057856689) (lf 126458467762266)) (node (lf 10773348927599370633250) (lf 119860459298954) (lf 925761) (lf 10773348927599370633250)) (node (lf 1433647) (lf 122609976533143) (lf 3490139) (lf 1433647))) (node (node (lf 25840603766799) (lf 101167352037526) (lf 108807751488355205353373736) (lf 16107462768)) (node (lf 7969822190145161576584) (lf 1441187618913452080) (lf 133605898215603) (lf 16913309820)) (node (lf 100616656707719) (lf 1712209) (lf 3359007) (lf 100616656707719)) (node (lf 1450033) (lf 136903762043033) (lf 3391859) (lf 1450033)))) (node (node (node (lf 1335435) (lf 132504104607889) (lf 999920078253801626) (lf 136349106503696)) (node (lf 10403094675) (lf 136902151184553) (lf 15235375275) (lf 117660227125306)) (node (lf 121506840682651) (lf 1630279) (lf 136905641238745) (lf 121506840682651)) (node (lf 8560118009301034123400) (lf 133605361377491) (lf 3522871) (lf 8560118009301034123400))) (node (node (lf 84122371432583) (lf 102816619585683) (lf 6510288977) (lf 117658213859356)) (node (lf 954862087519248530) (lf 103366643826858) (lf 139104127393965) (lf 133053792796736)) (node (lf 106113677861009) (lf 14564335817) (lf 139104597278908) (lf 106113677861009)) (node (lf 4094009387) (lf 16443416725) (lf 3440975) (lf 4094009387))) (node (node (lf 13624369291) (lf 1499191) (lf 1612345848116297766) (lf 16643981342)) (node (lf 118209782145171) (lf 139100906021037) (lf 1085498367919587504) (lf 827488)) (node (lf 1482921) (lf 14832738507) (lf 3350935) (lf 1482921)) (node (lf 1360113478899417102) (lf 999917878962077846) (lf 3490145) (lf 1360113478899417102))) (node (node (lf 96216999387275) (lf 35737953558553) (lf 136904835915977) (lf 105564793733166)) (node (lf 50029859676187) (lf 106115288670369) (lf 133605831098546) (lf 133057014022256)) (node (lf 127005875298439) (lf 7584096337) (lf 3490079) (lf 127005875298439)) (node (lf 62126769446959) (lf 1117012018828214424) (lf 3539315) (lf 62126769446959)))) (node (node (node (lf 9597689991) (lf 8855301943827497287824) (lf 53332555816989) (lf 105563317338136)) (node (lf 12013723795) (lf 9150418326558640242840) (lf 129757540335786) (lf 126456320278586)) (node (lf 6936696433977169445004) (lf 6912794631) (lf 136905574121688) (lf 6936696433977169445004)) (node (lf 10994466657705893576714) (lf 1089988771796639890) (lf 3473723) (lf 10994466657705893576714))) (node (node (lf 110512261243017) (lf 8929043885775664726162) (lf 13060808269526108487714) (lf 131951865233436)) (node (lf 17044108140551) (lf 1548349) (lf 16175194287) (lf 16107044931)) (node (lf 105563922038928) (lf 8560262142083443769480) (lf 1024121) (lf 105563922038928)) (node (lf 15906218155) (lf 1540279456911376406) (lf 3162451) (lf 15906218155))) (node (node (lf 24740957921293) (lf 1396146674501730326) (lf 128108608643239) (lf 12483584058)) (node (lf 1253401) (lf 106115557073053) (lf 1990771) (lf 16241279072)) (node (lf 1876149) (lf 15906513101) (lf 3547567) (lf 1876149)) (node (lf 97318524510351) (lf 53332287348761) (lf 3342691) (lf 97318524510351))) (node (node (lf 10035389090457605750796) (lf 101717107974297) (lf 136904835670185) (lf 136351119769646)) (node (lf 102814874558611) (lf 106115221553312) (lf 136905641320661) (lf 138554706460786)) (node (lf 1384489) (lf 132505178546321) (lf 3309861) (lf 1384489)) (node (lf 132503030849709) (lf 1558296054712582170) (lf 3187075) (lf 132503030849709)))) (node (node (node (lf 11208351879) (lf 63225878454323) (lf 139103053717661) (lf 126454038577176)) (node (lf 14161436819) (lf 1414163272303001626) (lf 16175177933) (lf 12885450816)) (node (lf 8117414157133615890572) (lf 126457260597382) (lf 1121530463204868280) (lf 8117414157133615890572)) (node (lf 12550774955) (lf 14564368595) (lf 3350935) (lf 12550774955))) (node (node (lf 5033271307) (lf 12685058227) (lf 860261) (lf 12214255646)) (node (lf 47832447000599) (lf 68723570860061) (lf 1974385) (lf 131955757547606)) (node (lf 1400995) (lf 14698520779) (lf 991345) (lf 1400995)) (node (lf 12684992653) (lf 122610110881991) (lf 3211609) (lf 12684992653))) (node (node (lf 918828891648401546) (lf 101717107859607) (lf 1071984270166999206) (lf 786467)) (node (lf 119307817394325) (lf 139100905906333) (lf 1666395090623021106) (lf 16108003440)) (node (lf 30239724199943) (lf 183623811153990) (lf 3326221) (lf 30239724199943)) (node (lf 1071953480082866342) (lf 136903762043093) (lf 3539303) (lf 1071953480082866342))) (node (node (lf 97317584773261) (lf 136902151184567) (lf 16040960227) (lf 119858981978166)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 139104933028053) (lf 120409073885339)) (node (lf 12416524455) (lf 131955422724240) (lf 3440943) (lf 12416524455)) (node (lf 106114751783057) (lf 121510733439179) (lf 83572547584016) (lf 106114751783057))))) (node (node (node (node (lf 1204359) (lf 106114751733905) (lf 120410684874907) (lf 105562780467216)) (node (lf 7674638256168252833928) (lf 136902151184565) (lf 15906463915) (lf 136351656640566)) (node (lf 981886983818403978) (lf 1876173) (lf 9150688575524852891828) (lf 981886983818403978)) (node (lf 12416524425) (lf 102158438002440724053245970) (lf 3424567) (lf 12416524425))) (node (node (lf 13745036271623) (lf 100617462112403) (lf 1135028616763637916) (lf 10940022812)) (node (lf 117108525703317) (lf 103916399583387) (lf 139104396091597) (lf 15369502784)) (node (lf 88521223381137) (lf 14027399367) (lf 139104127525053) (lf 88521223381137)) (node (lf 6862972516324592599178) (lf 14564368533) (lf 3195205) (lf 6862972516324592599178))) (node (node (lf 11476787339) (lf 16443220149) (lf 2007269) (lf 1875998)) (node (lf 118207768879251) (lf 139101174472891) (lf 132507057660081) (lf 131956025983066)) (node (lf 1384611) (lf 1679437) (lf 794689) (lf 1384611)) (node (lf 26941189349415) (lf 999917878962176198) (lf 3539291) (lf 26941189349415))) (node (node (lf 2080514063) (lf 100617260679318) (lf 136905372803303) (lf 16644333688)) (node (lf 7969822190145161560200) (lf 106115557171377) (lf 134156727894226) (lf 131956831289446)) (node (lf 127005875314855) (lf 5436448785) (lf 3408159) (lf 127005875314855)) (node (lf 26941189365777) (lf 136903762026649) (lf 3424627) (lf 26941189365777)))) (node (node (node (lf 1335443) (lf 7084346957107568115856) (lf 990912328639266970) (lf 138548129792016)) (node (lf 12013707411) (lf 136902151184537) (lf 130857723248842) (lf 119859250413626)) (node (lf 121506840682645) (lf 6912811079) (lf 136905641238713) (lf 121506840682645)) (node (lf 1400875) (lf 133605092909203) (lf 3359035) (lf 1400875))) (node (node (lf 110512261111943) (lf 133603213631667) (lf 1585320401323098192) (lf 119857237147676)) (node (lf 1237015) (lf 103366643826842) (lf 9298240007367613317292) (lf 136352327729216)) (node (lf 88521156264080) (lf 15638077641) (lf 139104060407996) (lf 88521156264080)) (node (lf 3020251149) (lf 1761367) (lf 3457359) (lf 3020251149))) (node (node (lf 13624500363) (lf 31339772796951) (lf 1612345848116068390) (lf 16912449566)) (node (lf 118209782145159) (lf 139100906021021) (lf 1085498367919390896) (lf 1876064)) (node (lf 1876137) (lf 15906480331) (lf 3449251) (lf 1876137)) (node (lf 1360113478899384334) (lf 999917328870719638) (lf 3514795) (lf 1360113478899384334))) (node (node (lf 95667176464522) (lf 66524816023607) (lf 136904835915945) (lf 11677728814)) (node (lf 50029725442067) (lf 106115490054320) (lf 2007157) (lf 136355548954736)) (node (lf 6715398561535624495238) (lf 6510223377) (lf 3522847) (lf 6715398561535624495238)) (node (lf 62125695688721) (lf 1794139) (lf 3342709) (lf 62125695688721)))) (node (node (node (lf 10134560903) (lf 1466419) (lf 139103053766869) (lf 117657945423896)) (node (lf 14161207443) (lf 9150449853405299277976) (lf 130857051963562) (lf 131953878499386)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 136905574121656) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 1089990970819895442) (lf 3506491) (lf 102816082665643))) (node (node (lf 900812294115631238) (lf 8929061900174174208146) (lf 16309346531) (lf 136349911810076)) (node (lf 30238650343447) (lf 35738222026805) (lf 1958119) (lf 16912449603)) (node (lf 352291) (lf 1663051) (lf 1024113) (lf 352291)) (node (lf 12685025453) (lf 1540278906820018198) (lf 3424599) (lf 12685025453))) (node (node (lf 9887797121271134789642) (lf 1396146124410372118) (lf 128108608413863) (lf 12885426211)) (node (lf 119307280507029) (lf 139101174472877) (lf 1666395641519816786) (lf 16643981408)) (node (lf 1026919682631073954) (lf 15906611405) (lf 3211529) (lf 1026919682631073954)) (node (lf 97318524477583) (lf 66526426882073) (lf 3424615) (lf 97318524477583))) (node (node (lf 10035389090457605750792) (lf 136901614297269) (lf 8855486620552901755048) (lf 138550143057966)) (node (lf 120407060603027) (lf 614467) (lf 136905641320629) (lf 138555109113976)) (node (lf 2751782921) (lf 131955422757064) (lf 3326245) (lf 2751782921)) (node (lf 106114751783081) (lf 122610379350227) (lf 3219847) (lf 106114751783081)))) (node (node (node (lf 11208417415) (lf 32439284424723) (lf 139103053652125) (lf 131951596797976)) (node (lf 15944596496403) (lf 1414163272302936090) (lf 16175177901) (lf 117660629778496)) (node (lf 157232243359766) (lf 126458200121478) (lf 2072701) (lf 157232243359766)) (node (lf 102816082649227) (lf 14832804051) (lf 3375425) (lf 102816082649227))) (node (node (lf 9597722763) (lf 12148170901) (lf 958565) (lf 12885426206)) (node (lf 30238650327059) (lf 95509714830349899516968988) (lf 7584161841) (lf 136353804124246)) (node (lf 1466531) (lf 120410282221707) (lf 991329) (lf 1466531)) (node (lf 15906349229) (lf 122610110881943) (lf 3359067) (lf 15906349229))) (node (node (lf 918828892453707914) (lf 100617327796375) (lf 1071984270166769830) (lf 1335392)) (node (lf 6789122479188201341064) (lf 7084401006900703232156) (lf 134706483716307) (lf 16242221170)) (node (lf 56628540203047) (lf 183623811153934) (lf 3457297) (lf 56628540203047)) (node (lf 1071953480082866318) (lf 119311441764505) (lf 3309929) (lf 1071953480082866318))) (node (node (lf 114910844690577) (lf 101717107875993) (lf 16040960203) (lf 12214599734)) (node (lf 120409073868939) (lf 1679561) (lf 139104933028021) (lf 120409073868939)) (node (lf 11342766217) (lf 1728595) (lf 3457327) (lf 11342766217)) (node (lf 132504104607919) (lf 121510733439131) (lf 85771570872336) (lf 132504104607919))))) (node (node (node (node (lf 1335431) (lf 132504104607913) (lf 999920078253867210) (lf 9664462864)) (node (lf 3422773267) (lf 136901614280857) (lf 16040878251) (lf 138550679928886)) (node (lf 1286173) (lf 1876181) (lf 9298262528114529304756) (lf 1286173)) (node (lf 15637881001) (lf 133605092925651) (lf 3473719) (lf 15637881001))) (node (node (lf 40133852274697) (lf 133602945179827) (lf 14967070935) (lf 102265050841116)) (node (lf 954848893111279762) (lf 102816351084699) (lf 139104396091565) (lf 126456722931776)) (node (lf 106113677893785) (lf 14564270279) (lf 139104597410012) (lf 106113677893785)) (node (lf 1417261) (lf 16443482325) (lf 3293509) (lf 1417261))) (node (node (lf 13624270987) (lf 16443154581) (lf 1892455) (lf 15435874334)) (node (lf 100615582834823) (lf 139100906021045) (lf 132506789224625) (lf 136354072559706)) (node (lf 1482915) (lf 5167996941) (lf 3162371) (lf 1482915)) (node (lf 11142049619144025096206) (lf 999917878962176150) (lf 3318163) (lf 11142049619144025096206))) (node (node (lf 3154255887) (lf 1515577) (lf 132506789404873) (lf 16912449571)) (node (lf 1269787) (lf 106115557171361) (lf 134156727894194) (lf 136354877866086)) (node (lf 100617059360903) (lf 6510223433) (lf 3440927) (lf 100617059360903)) (node (lf 26941189333009) (lf 136903761928345) (lf 3473779) (lf 26941189333009)))) (node (node (node (lf 89070240874630) (lf 8855234388183685070992) (lf 999919527894007962) (lf 10200793112)) (node (lf 14161191059) (lf 136901614182553) (lf 130857723248810) (lf 12483035194)) (node (lf 121506840682637) (lf 6912925767) (lf 136905641107641) (lf 121506840682637)) (node (lf 32438747504683) (lf 1089990970954121427) (lf 3391803) (lf 32438747504683))) (node (node (lf 110511187435657) (lf 133603213598867) (lf 1859683) (lf 10469769244)) (node (lf 17044108140563) (lf 103366643761306) (lf 1974511) (lf 138551351017536)) (node (lf 105563922071704) (lf 15638143177) (lf 1958111) (lf 105563922071704)) (node (lf 11879686315) (lf 1540279456911474758) (lf 3490127) (lf 11879686315))) (node (node (lf 7453250302387237781643) (lf 1396146674501828646) (lf 1612345298024710182) (lf 11678277678)) (node (lf 819738705199775878) (lf 106115557138589) (lf 1085498367650955440) (lf 15435874400)) (node (lf 1482925) (lf 13758980237) (lf 3482023) (lf 1482925)) (node (lf 1360112928808026126) (lf 1777753) (lf 3539297) (lf 1360112928808026126))) (node (node (lf 95667176464518) (lf 66524279136281) (lf 136905372803273) (lf 15369355310)) (node (lf 50031738724379) (lf 106115490054304) (lf 112434676557187076642734132) (lf 138554572243056)) (node (lf 8486285992611741450374) (lf 7583965201) (lf 3178789) (lf 8486285992611741450374)) (node (lf 106114751783085) (lf 1558296054712647754) (lf 3252619) (lf 106114751783085)))) (node (node (node (lf 11208302727) (lf 32439284441139) (lf 139103053766861) (lf 119856968712216)) (node (lf 12013756563) (lf 1531963) (lf 1941613) (lf 136351925076026)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 136905573990584) (lf 8117414157133615939732)) (node (lf 11745468587) (lf 5973385299) (lf 3522875) (lf 11745468587))) (node (node (lf 900812294652502150) (lf 1482805) (lf 1089997568963535010) (lf 138548935098396)) (node (lf 47830836387863) (lf 35738222026781) (lf 1958063) (lf 14362083414)) (node (lf 811043) (lf 6107537483) (lf 1024097) (lf 811043)) (node (lf 11879686285) (lf 122610110882003) (lf 3473751) (lf 11879686285))) (node (node (lf 112710479093899) (lf 101717107957927) (lf 131407143297191) (lf 12886237248)) (node (lf 88520954929289) (lf 139101174472861) (lf 1666395641519816754) (lf 16912449632)) (node (lf 1368103) (lf 14832738445) (lf 3293449) (lf 1368103)) (node (lf 131403519221927) (lf 66526963769369) (lf 3457383) (lf 131403519221927))) (node (node (lf 88520417992845) (lf 106115288719529) (lf 9150634525732254580904) (lf 105565330604086)) (node (lf 102814874558603) (lf 680003) (lf 139104664576213) (lf 102814874558603)) (node (lf 3825606697) (lf 114912656949392) (lf 3326251) (lf 3825606697)) (node (lf 97318524493969) (lf 122610379350219) (lf 3416479) (lf 97318524493969)))) (node (node (node (lf 13355901063) (lf 63225878470707) (lf 1135028616763703500) (lf 136349643374616)) (node (lf 46731190542357) (lf 1414162721943142426) (lf 16980484301) (lf 119859653066816)) (node (lf 157232243359758) (lf 1646665) (lf 139104664527069) (lf 157232243359758)) (node (lf 12550791339) (lf 16443416787) (lf 3522881) (lf 12550791339))) (node (node (lf 10403029131) (lf 16443154611) (lf 1876195) (lf 14362001438)) (node (lf 30238650327047) (lf 106115557187765) (lf 13577312604388730732592) (lf 138552827412566)) (node (lf 1859747) (lf 13758980235) (lf 991297) (lf 1859747)) (node (lf 15906218125) (lf 119311441649815) (lf 3391835) (lf 15906218125))) (node (node (lf 1171471) (lf 101167352135846) (lf 1071983720075411622) (lf 15436374118)) (node (lf 7969822190145161576596) (lf 9298010295745849426076) (lf 134706483716275) (lf 16644874360)) (node (lf 100617059377319) (lf 183623811121166) (lf 3490065) (lf 100617059377319)) (node (lf 1071953480082833550) (lf 136903762043081) (lf 3457393) (lf 1071953480082833550))) (node (node (lf 7674566190327676371080) (lf 136901614297257) (lf 16040960171) (lf 15369420854)) (node (lf 837755303000948874) (lf 1745097) (lf 136905641074869) (lf 837755303000948874)) (node (lf 15637749927) (lf 63228026200147) (lf 3506479) (lf 15637749927)) (node (lf 106114751766673) (lf 121510733373595) (lf 9663922192) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bde30381ed0cd9 0x72a37cc32b0611 0x17e42b146fb80c6 0x15ee2f8857a8ac7) (w 0x167a37ec0f10239 0xf84184459f8aa6 0x1bfe2b185c887c3 0x175a2c6c5f90b19)) (q (w 0xd2437c45d78a9e 0x15b62a9856c8e03 0x7822afc5cd0abd 0x5740e44703833e) (w 0x31c0b382628e0b 0x15f42f085688e0f 0x1c2e078811e8e13 0x1c3609e822f001d))) (q (q (w 0xc56010831502dd 0x1c3e0ee80470921 0x115e29884570795 0x8c2388c709023d) (w 0x6cc29447138472 0x126426447158362 0x1c661f185188e2f 0x123238dc4f109d1)) (q (w 0xa0c0aa471d8932 0x172e2e685ca8e3f 0xbca390c5e10b59 0x17342d74723840e) (w 0x1612392c57f0b5f 0x17e42de454d8a9a 0x17e62a885948b7b 0x15942c7c5f70b1d)))) (q (q (q (w 0x17e62fc85c28e4f 0x1ca634782cd0dad 0x1cae34485450d1d 0x1a7a396c5390dad) (w 0x3a397c6c10a8a 0x197400746578cae 0x194e329800e8cbb 0xf8238fc2890e3d)) (q (w 0x153c2be43dd87ba 0x414004810287c3 0x16ec2fa85a48207 0x15442c4410585f6) (w 0x149a2bec56b04a6 0x16d22d2c443088a 0x16ee2b385b58be2 0x15342b347318766))) (q (q (w 0x1946328800e8e67 0x16aa2c0c5530b01 0x1cd61af83b30b6a 0xb5439bc1ef05e1) (w 0x1cee20b83088e73 0x145a2a8c5510ad5 0x9b436a456b87c6 0x552136c67d0d42)) (q (w 0x19640aa473d83de 0x168c17d46598d72 0x4ec09e82aa8d73 0x110c22285288e7f) (w 0x1c7e39f871f0e83 0x19a6371866902a9 0x152e0a1854b0ae9 0x145a2bac04303c1))))) (q (q (q (q (w 0x7d439e473f89e2 0xbb40d782aa8e7b 0xb1415647438582 0x1d1e02482aa8e8b) (w 0x67c0ed4749855a 0x1d360cf84908e97 0x160a3a7c1fd05d9 0x95414d85838b1e)) (q (w 0x1d4e27884e68ea3 0x16fa3aac435091d 0x119437747578bee 0x7f437747598dd2) (w 0x13c4289475b8cea 0x14ec2a186ac8ebb 0x1d8639085688ebf 0x14cc36a476386be))) (q (q (w 0x14f432547658a6e 0x150436a47678c86 0x129426647698a76 0x1a8429e86ac8ed7) (w 0x151429f86d48d5b 0x14f434246ad8d5a 0x15ec2c2476d8cfa 0x161610082f08af7)) (q (w 0x1dbe09c813d04bd 0x4823b8c23b04bd 0x40c02747738e62 0x1cd639a863e8207) (w 0x1dbc0b487710e79 0x5a425c845c8e7b 0x1cd43b181208edf 0x6742ba82ae8e6b)))) (q (q (q (w 0x193c00745758a5e 0x1dc611e80aa8c9f 0x1dd631780eb0d81 0x1dde367853d0dcd) (w 0x1de621f844509c9 0x1dee0e687090241 0x11da0b7c13902dd 0x1df626684cb065a)) (q (w 0x1a4c32380e90c61 0x1b4429e86ec8c63 0x88c15546938ed2 0x111428a477f857e) (w 0x8ac13047818882 0xcbc26747838186 0x153c2ef47858656 0x177e02584908a9f))) (q (q (w 0x1e1e0d881bd0921 0x1e260a4814f0525 0x8322f2c5f10bc9 0x15ec0e7420d8302) (w 0x151e2f985468af7 0x1e2e0a180010ade 0x9522f1c5f70bc5 0x1e3610f82990b06)) (q (w 0x52c10382df05d9 0x154c2cb478f8292 0x4fc21f84368aa7 0x1140238494886f) (w 0x1e4624c848e8b2f 0x14aa3c9c3a70841 0x93a3cac4ed0566 0x126429345838b06)))))) (q (q (q (q (q (w 0x1cee20a873a8f2f 0x149a3ccc3fd055d 0x7723cdc52d048a 0xa6a3cec1b1036a) (w 0xe7c1c9479f843e 0x1e8e13b82ec8f43 0x14b2233c4670991 0x17cc2d947a5874e)) (q (w 0xb1429545b38b46 0x17562f885d48f4f 0x11da2f8c3a10611 0x11de26484cd0306) (w 0xc223d4c3270611 0x90c28347ab873a 0x8423d6c5130a32 0x11d2108c2130292))) (q (q (w 0x84e2898517030e 0x1ebe130817b02dd 0x90417847b184ca 0x151c2d147b385e6) (w 0x1e2a2a3c2fb0002 0x3a10ec217043a 0x6041494145828a 0x9922d1c2f105de)) (q (w 0xb0415747b5845a 0xbcc0da82ee8f6f 0x1eee1d185268f73 0xc60a680310611) (w 0x1abe29b85450d5d 0x10923dec3270631 0x102a211c4230606 0x1392212c4170676)))) (q (q (q (w 0xf7c28947bf874e 0x61c28b47c188e6 0x12d43aa47c38a26 0x25c15180fe8eab) (w 0x1f1605b811c81ff 0x1592275c22d09d5 0x1c9c08f45f78bee 0x151436847c78536)) (q (w 0xcdc19c85468f93 0xcb4192845c8a8f 0x1f36393829c8f97 0x4823e7c0e90f8a) (w 0x14123e8c2510e66 0x132a3e9c23f09c2 0x119426747d5840e 0x1f6609382ee8faf))) (q (q (w 0x1bf42dfc5f70b7d 0x133a2fbc0f107e6 0x91415547db88c2 0x3a408e47dd847e) (w 0x2dc1e987308fbf 0x4c01b47e18f8a 0x17a2009c0850106 0xde2e184d50b9a)) (q (w 0x139a041c49f0919 0x1ccc12847e3845a 0x1f962dd81208e67 0x1cc408e47e78762) (w 0x116a3f4c0c10e63 0xf223f5c16508d2 0x9f413147ed8636 0xb0c3ec47ef82c6))))) (q (q (q (q (w 0x16a62d482fa8fe3 0x12523f9c2d70fb1 0xc6c1e247f5885e 0x162e2d0858a8fef) (w 0x16861e2801f078d 0x1fda3fcc26705e5 0x740b745a18b42 0x4723fbc25f04c2)) (q (w 0x59422d47fb8182 0x89c27347fd88da 0x12d429847ff89ea 0x116c01083189003) (w 0x9ec131480388b2 0x201e2788526900b 0x20260c683350921 0x11d2405c28104c5))) (q (q (w 0x3c41f9480d82fe 0x169e2d382fa901f 0x47a408c4af0a61 0x16b62d685e10ad2) (w 0xbea409c06506be 0x17342e142fb8b66 0x11de25784768b67 0x123c246804d0685)) (q (w 0x173615982ec8b87 0x47a40ac4650991 0x7412f481780ca 0x12c1a1481984c2) (w 0x207613d85169037 0x8d2046c08d0ee1 0x4e40b64235827a 0x1416222850482db)))) (q (q (q (w 0x8ca283c4450a0d 0x4ec0d24233827a 0x5c609c8170834b 0x8c2281c4450a05) (w 0x110423a4231827a 0x11e6220847888eb 0x1c4a256c4430959 0x11143e94713827a)) (q (w 0x1f262a187c88ee3 0xc5209ac1350325 0x10ec23141938272 0x10ee21e84ee862b) (w 0x10c21c2c2f70709 0x4dc2194431826e 0x10f606387ee8867 0x151a231c2e50e79))) (q (q (w 0x152400042f585ea 0x13be2b781428003 0x50a2a3c5710285 0x17842ae41438ae6) (w 0x15762f985d08a93 0x22a3c5f50a8d 0x171c2ab40018bde 0x15be2e385a68aaf)) (q (w 0x15da2adc59b0ab5 0x166c2cc45718b36 0x4e609c800e8ae7 0x3a0a3c147001d) (w 0x4ec007413f827e 0x4f609e800e8277 0x3a2bbc639001d 0x198c00745998cbe))))))) (q (q (q (q (q (q (w 0x169e312800e8b37 0x3a2e3c665001d 0x1c0aa400f8c02 0x2e0058154800f) (w 0x10c2006c00d02a9 0xbe4219415585f2 0x55621c81548863 0x1dc2218c4390861)) (q (w 0xb1438f4433873e 0x177e02485de8ba3 0x1c4a2f0c58f0535 0x1c09e45ef84b2) (w 0xd5426645f38016 0x1404a87b08beb 0xab402481008c03 0x18e62f085648c4b))) (q (q (w 0x14c232fc39d0f7d 0xb4c17846638962 0x1c7e04a83908ccb 0x193a39ec09b0721) (w 0x1dc6005800d000e 0x1efe10a837d09d1 0x1941b785ad06b9 0x1f4e07587c48b5b)) (q (w 0x17323f7c2c50a59 0xe0c17a45cd84ce 0xa1414587708707 0x78c3fc481f8cde) (w 0x208600d81388ff3 0x83a411c4990b85 0x209617982ef036a 0x209e10082c105e1)))) (q (q (q (w 0x1802414c49d0995 0x91429646018136 0x20b612285049057 0x14b201bc03707dd) (w 0x1dc21f7c527105a 0xbec1c247718cde 0x106c20e830885f7 0x1eee1d087ba870b)) (q (w 0xf2c1e280950729 0xca419284c8905b 0x133419684ca905f 0x20ce21a848c9063) (w 0x20d627b838709c9 0x20de11384f909cd 0x123241cc16504c5 0xbca41dc49b0676))) (q (q (w 0x20fe094883d8416 0x204238bc4af0e2d 0x2340704841884e 0x117c194845a9087) (w 0x211e1fb8530908b 0x14b2424c2c5055d 0x170a425c2c50932 0x20ce21a88330696)) (q (w 0xac4157823b0465 0x213e41783c4909b 0x2146195832f0e2d 0x213e2578499109e) (w 0x214e27c822909cd 0xaba42ac4dd0a51 0x170a42bc1a301ee 0x2641c9485590aa))))) (q (q (q (q (w 0x66c15748598816 0x97a42ec2c110b7 0x63414c485f845a 0x218e13d82ec90c3) (w 0x116c22c802102d9 0x98c11c823488b3 0x11bc184486584ca 0xf7c1ed830890cf)) (q (w 0x21ae02481a490d3 0xf961f383e50611 0x1be2436c28d05e5 0x1eb237cc3a106a2) (w 0x101a3d6c2ff08de 0x1e1c296485990b2 0x127c184486f8942 0x21ce146851890e3))) (q (q (w 0x21d627e82750a29 0x14b2041c33b0105 0x14aa43bc4a10596 0x124a43cc4fd058e) (w 0x109424f852d054a 0x109c29842a58676 0xabc04b823290f7 0xa9243fc2ab10fb)) (q (w 0x10da152c0830a5e 0x8ac1324881896a 0xe7c22a83c89107 0x32428c851704c6) (w 0x9d428b48858502 0x128416d852c910f 0x222e13f85189113 0x60428c488d88da)))) (q (q (q (w 0x126425784710996 0x224627e8770911f 0x221a1bfc37f0705 0x66c155438389ea) (w 0x201a449c22d110f 0x2d408e48958e76 0xd541a68406912f 0x226620b8806880f)) (q (w 0xe2c213840710d1 0x226e11682ac880f 0x227627a822909d1 0x101e43484071131) (w 0x201c29482cd0841 0x129c294489989e2 0x139439e84e6913f 0x228616082ec8e7b))) (q (q (w 0xc22451c18308e9 0x13fc28b48a58936 0xbfc27d8212914f 0x11c4232816e9153) (w 0x22b627d83089157 0x1332457c4a10a51 0x22ce24e88b18406 0x1dc245ac12d05e5)) (q (w 0x108245bc2d505a2 0x30409048b985fe 0x22f609482ee9177 0x17c245fc27b05dd) (w 0x1eec18448c18696 0x1bf23ddc49910a2 0x11a43ea48c38182 0x1eae1a587aa918b)))))) (q (q (q (q (q (w 0xfba463c4ed09b1 0x14621f7c303094a 0xec2464c46d051e 0xe043f348cb8702) (w 0x17e414e47e7816e 0x233605d82528bf3 0x145a467c21504bd 0x22dc29448d189fa)) (q (w 0x1c5c24c84710a16 0x14f433985450cd6 0x14dc33a85410ce2 0x14ac25288ac91a7) (w 0x11bc23888b70a5a 0x13f428d48d58cde 0x129c103881f0ee2 0x224246bc4c9099e))) (q (q (w 0x22dc26685290402 0x130c40f82ec9123 0x11c445b8891094e 0x151433588d311ae) (w 0x1504338853d0ce6 0x22da448c5370cea 0x235424c852d0faa 0x1514335866f0df2)) (q (w 0x1504338853d0ce6 0x234e44885370cea 0xd4429483a70611 0x130423888d5116e) (w 0x14a2260c66f065a 0x80445b877109fa 0xbb2337c4cb0faa 0x129c40f851b0a42)))) (q (q (q (w 0x234c260866f098a 0x19cc2a2866b1122 0x19d42a086710a7a 0x144a260c66d0a6e) (w 0x1302262c5270df2 0x19b42a08671095e 0x146e05a87d08983 0x1462337c4f90a51)) (q (w 0xe8c28346718516 0x4b233ac5150ce7 0x3bc1f8407180e2 0x7404a8138903f) (w 0x22460d08490812b 0x72a45bc19d055d 0xdc43b548d3831a 0x3400586508ed7))) (q (q (w 0x3ec15746518cfe 0x1946003865091ab 0x235e1d1839b09c9 0x77246cc19f055d) (w 0x8ec29548db83e6 0x1dce05b877291bb 0xaaa38fc39b0e3d 0xd341a148df8452)) (q (w 0x1942470c495091e 0xa2417946518cfe 0xa0c177467f840a 0x19960ff866491c7) (w 0x4a472c2cf05dd 0x4e04281890662 0xc22042c17f02e1 0x13d427348e7865e))))) (q (q (q (q (w 0x25c15548e98452 0x6d426648eb855e 0xa0c144865091db 0x23be075811e8ca3) (w 0x9ac13683e30c31 0x9b6159829c84d7 0x72a478c5d50895 0xd241bb48f38b02)) (q (w 0x23de049813c91eb 0xf341e383270635 0x23ee0b4826291f3 0x23f609d813903c1) (w 0xa6a135c26b0cf9 0x8d413045838b06 0x21940b7814b02f6 0x14a41aa842090cb))) (q (q (w 0x7b430148ff8a56 0x240e10f84d89203 0x93a482c7810dbd 0x10e43c5424f843e) (w 0x80445042f985f2 0xcbc19483ca8873 0x63c0c8878a920f 0x233e0ab88ce8f17)) (q (w 0x1b4a484c15d0d9d 0xd8c3ed490b89d2 0x22963c288a48fb7 0x422486c45502dd) (w 0x1f8a04ec0ed013a 0x11bc26440ed89e2 0x54c47385148fc7 0x8c2473c2310e26)))) (q (q (q (w 0xd2c11d84930542 0x243e24f85270a52 0x14a41fd82a10925 0x14943cc49118a4e) (w 0x1254297840a8f33 0x11f420085309227 0x14ac1518912922b 0xfd429547998f32)) (q (w 0x1e6423f82a10a62 0x14543898911122a 0xc24434832f0e7a 0x139c272809b121e) (w 0x22623ccc8d709e2 0x54c22182311222 0x26c48788d70f32 0x1e6627884e709ca))) (q (q (w 0x17cc25082cb0a51 0x144c38982390882 0x26c3cc85170f86 0x1e6627884e709ca) (w 0xd36247834d0929 0x243e03380690bfd 0x24463e486af0d41 0xd7a489c5350dad)) (q (w 0x14e43774917861e 0x1bbc29b86d09233 0x24762a089129237 0x242433e491b9236) (w 0x24863cc891a923f 0x19f2489c9130da1 0x1bba491c6830a82 0x17ca492c5410a6e)))))))) (q (q (q (q (q (q (q (w 0x249e11c885d0516 0x24a636785410dc9 0x1a5432480e90c65 0x1e140c085149257) (w 0x110c2f9830908e6 0x123424a88e90336 0x1cf441d840111ce 0x248440884af076e)) (q (w 0x139c272809b11ae 0x12bc24e848e91cf 0x206e40d82ae91d3 0xe2424781bd092a) (w 0x17cc0cd834d0612 0x145c38987c30472 0x144c22084e70136 0x190a490c4e511ce))) (q (q (w 0x1f42496c6490a82 0x245439e492f8182 0x14dc321491589ca 0xe2c40d49318c9a) (w 0x6f449082ff122a 0x66c1a68495091e 0x145c11c85f30e26 0x239c28984410f86)) (q (w 0x245627384e50136 0x33e067828d1221 0x1a0a490c7d10d0d 0x243c49087d10a6a) (w 0x130406780190102 0x1932067c0ad04ce 0x85406786490a6a 0xcb419884b70f32)))) (q (q (q (w 0x23a425a8213120e 0x8e42f987130336 0x139404d87c30a2e 0x239c289844109ce) (w 0x124a067c9150a5e 0x66c0dc81b51036 0x124c02083429037 0xe2c40d80cf037e)) (q (w 0x245425a821305fa 0x17cc389819b11d2 0x26c3e185170472 0x144c22084e709ca) (w 0x1014157404191ce 0x66c0df81bb0926 0x6ee1b5835c819f 0x110420289271221))) (q (q (w 0x19221c5c09b0e26 0x190a202c683125e 0x206e33e86b7125e 0x206c2a084050d75) (w 0x204487440584ce 0x6e4260840500be 0x1cf4067838b0926 0xbfc198832d0082)) (q (w 0x245425b84b50426 0x11042f9819b11d2 0x1f0c28987130472 0x8543cc88e70a2e) (w 0x10627384e50136 0x782067c0690c79 0x17ca1c5c4b70342 0x194a202c1f503de))))) (q (q (q (q (w 0x194e348800b000e 0x1c09d813903b5 0x1914005473d8016 0x239e32280069037) (w 0x206e473881b0aed 0x7740ed80431041 0x194e00686529043 0x1cf2410c8eb1041)) (q (w 0x2084157473d801a 0xe52473c1951043 0x206a488c3fd073a 0x141240dc645001a) (w 0x14b448ac529074e 0x2c00686569243 0x76a32bc6a5000e 0x211418c49278966))) (q (q (w 0x1a9c187869c9267 0x24de21a845a926b 0x76a49cc2410555 0x21da49dc18102f6) (w 0x245616584a1122a 0x141249ec2cb10fd 0x128424745058f4a 0x6543ce82ae8f4b)) (q (w 0x24e611c8938927f 0x185a281c5050a05 0x132a282c6c707ae 0x12d422e49418932) (w 0x25161b6860a9287 0x24e24a3c4f10a51 0x12dc3814949833e 0x252e0cf84948e07)))) (q (q (q (w 0xbba4a6c28b05e5 0x77a4a4c2bf1292 0x14bc4a7c019003a 0x2546131825f11ee) (w 0xe141a8873b0841 0x14b438a8953874e 0x20324aac1b10366 0x255e28a8517065e)) (q (w 0xe8c17f880d0a31 0x50a406c9570a0e 0xbf41bd41438aae 0xc0c1bb437986f2) (w 0x1f7402482ac86f7 0x23522abc23f048a 0xb1417648d5859a 0x1264415879692b3))) (q (q (w 0x119e25884669057 0x14b24adc3510841 0x132a4a9c52912a6 0x13324aec4650962) (w 0x151431e495f895e 0x258e257883092c3 0x18f44b2c5450c85 0x13f4163852892cf)) (q (w 0x191437c871692d3 0x25b6145895892d7 0x259a4b7c4990a51 0x206c27e8517050a) (w 0x142c3cb4971911e 0x14a4168896092e7 0x25cc1d08309094a 0x11bc285881b0c86)))))) (q (q (q (q (q (w 0x19164b8864508e2 0x2586322896b12e1 0x12bc4a0820712cd 0x1e5a322c6451036) (w 0x19164b0864509fa 0x25ba1b9c3730611 0x1418d4961858e 0x732416c395105a)) (q (w 0x146432549678e4a 0x22824b5c3cf07a2 0x14f437a497184f6 0x1a824b9c7650dae) (w 0x10b2357c6af0e5a 0xf4c20987d30dfe 0x1f4e13d85188dff 0xf461e883d50c31))) (q (q (w 0xf4430f83d30da9 0x1adc1eb861487a3 0x26e04d823487ab 0x1af21ebc23f09c2) (w 0x97a1e8c3d107aa 0xca42d043d5847e 0x12dc29844e1878a 0x7bc16a82ec92eb)) (q (w 0x11602281da92ef 0x98c12f80930469 0xdf42d9881e92f3 0x1c3e0d0870e92f7) (w 0x16a022c04503bd 0x46c296803f06b2 0xe8c452497d822e 0x77a452c5190a2a)))) (q (q (q (w 0x14624bfc18302fe 0xf42194c3c50652 0x23da1e2c3cf0a32 0x260615682af033a) (w 0x14b24c1c19f0fb9 0x13fc1844985893e 0xa1c05180e489ff 0xee438f40e587ca)) (q (w 0x1c7e04c89108773 0x1d3241dc4af1075 0x12c440a474d896e 0x194613c8650902b) (w 0x17ca462c4b11189 0x12bc4a045f3801a 0x1eb618087ac9223 0xbe2135c2e104d5))) (q (q (w 0x53c48a4137826e 0x1c3e25b870e85f3 0xbea194c3df0651 0xc1c45442f785ee) (w 0x22a63c0895685f7 0x2212072c15301c9 0xc037488587b6 0x105c152406d80da)) (q (w 0xa9625a883280df 0xc3c1b6806706bd 0x194e34886529067 0x1832288c5110995) (w 0x9c4176491586da 0x255e187844c9283 0x261e02f815703bd 0x170a4c4c3490685))))) (q (q (q (q (w 0x2636182898b8886 0x140b7498f887e 0x110c2654991846a 0xc3c37449938882) (w 0x5a40af877c932b 0x64131477d8966 0x26661bf84d4932f 0x98c4cdc1691151)) (q (w 0x267e0cb81da933b 0x123c246804d0349 0x1860308074809b 0x181a4d0c2e50a51) (w 0x8fc13049a386de 0x5a41c549a58a2a 0x123c1a684ac8717 0x23f600688fc934f))) (q (q (w 0x1c005800d0b8d 0x24cc22f49a98dbe 0x1b0446586b69267 0x90c4b049ab8da6) (w 0x26b6048810092c3 0x1724d7c3db1039 0xafc39e49b186b2 0x8044b849b38582)) (q (w 0x26d61de83e892e3 0x1e8a4dbc0910559 0x32413047a3840e 0x133427b895a9373) (w 0x26ee253852c92b7 0x4fa4dec1b30555 0x10fc003800b001a 0x270611185f2937f)))) (q (q (q (w 0x2c4e1c00d0271 0x271e0f788a0938b 0xa2c4e4c1f505d9 0xabc02581009397) (w 0x12dc41049cd91d6 0x59421b49cf833e 0xb26164885693a3 0x220624888810925)) (q (w 0x8144e049d3866a 0x8b415549d583fe 0x276604882b093af 0x7413049db84c2) (w 0x9824eec22d10be 0x277e00e81631382 0x145a4f0c3ff1399 0x265a4f1c4fb0742))) (q (q (w 0xcac28c49978036 0x88c28349e5865a 0x59c0f04507845a 0x276e11589da93cf) (w 0x12524f4c22b0555 0x12dc2cb49eb896e 0x7b42ff45978e06 0x27b606582608bff)) (q (w 0x27024f7c16904bd 0x27c6130826302ca 0x1f4a4f9c36306bd 0x27de23889f58cea) (w 0x14624fcc2c51261 0x9424fdc5150ce6 0x8044144251843e 0x9d413f89be93fb))))))) (q (q (q (q (q (q (w 0x34003813a93ff 0x81c23889109403 0x28164a984cc9407 0x4b2503c22504bd) (w 0x18b2504c263018e 0x47c3858a0b81d2 0x283e2328458941b 0x2c003813b0f21)) (q (w 0x111427e89bf001a 0xbb41008a0312de 0x12bc3c84a11895e 0x28564df813b1427) (w 0x2414006800b000e 0x284416882d50a12 0x13c428a4a039406 0x282e0788a0a9423))) (q (q (w 0x285250bc2c50555 0x285650182850516 0x26fc14b81a51425 0x70c50182850516) (w 0x286e16285289433 0x1c2228a190d22 0x280c1458285142a 0x268448846918932)) (q (w 0x1a4400584450882 0x280c142828b0932 0x110417289108d23 0xa141458691001a) (w 0x3422285291406 0xa2c14284990d22 0x264c39e46919406 0x1dc40fe84b31343)))) (q (q (q (w 0x280c14582850d22 0x1dc628689108d23 0x185606080b50c29 0x80450187710a51) (w 0x1a4624c869105aa 0x2c00680070cb9 0x3bc07886228ee3 0x184405b86788c47)) (q (w 0x1c2438546158c2a 0x1dc2501c1cb0cf3 0xb4417747718d9a 0x28660ae877a942b) (w 0x28760e5872506b9 0x1b9a50fc0631405 0xd82510c68502ba 0x94a1b0c30f00d2))) (q (q (w 0x3a444b4a238182 0x1e960cd87a4912f 0x1e92512c2cb1125 0xd642564a27886e) (w 0x28a613d825e86b3 0x1ab2515c46d0ce1 0x4e2516c6af09fa 0x741228557136e)) (q (w 0x8fc121825f04c2 0x28c6034877a945f 0x1a4c29a84fd0dad 0x28c43214a338da2) (w 0x28b417681e3146b 0x97c0ab866d048a 0x90c11f8261015a 0x28e60348120946f))))) (q (q (q (q (w 0x72c217818d0f21 0x1a4c2f183e109ae 0x78c09085650ad2 0x1b4c10f8a2d05da) (w 0x13b429784f909fa 0x19f43368243048a 0x10bc5074a3b946e 0x87c0ae84d70d9e)) (q (w 0x1b440f186d31462 0x25cc29a82ed09ea 0x13b40a5852f0d5e 0x28dc33e8243048a) (w 0x1b5c51c85650bc6 0x28ee33680691476 0x1f7451ec3e111a5 0x28ec090868f0ad2))) (q (q (w 0xbb40f1866d00d2 0x1a3a51dc2450486 0x5640c682ab0f16 0x15a41f081cd0396) (w 0x109c31786c111de 0x2fc30c86b70fb2 0x28ec05a80bd0182 0x196c36586b100c6)) (q (w 0x19f4336823f046e 0x82c30381e3146e 0x91412182ed1466 0x2fe51680bd8c86) (w 0x109c32180c10d6d 0x240e1c089028f17 0x28ce22284410a25 0x28de2a1853f0dd9)))) (q (q (q (w 0x95e155825703b5 0x124c03784b710d5 0x8b4274406f891a 0x3c4031811e90d7) (w 0x28fe1a084949477 0x29060b580c704c5 0x112a1c4c3890611 0x119428a4a4382ba)) (q (w 0x18ae074862a948b 0x1ada523c17902e1 0x12cc2984a498a6e 0xb3c14187d89497) (w 0xa743938122949b 0x13d41428516949f 0x8ec11c874e94a3 0x2956234891094a7))) (q (q (w 0x129c29688310709 0x1a742a286b694af 0x296e0db811294b3 0x1cea52ec49f07c9) (w 0x6c0424a5f9062 0xfd61fa84e8810b 0x10ea530c413103d 0xf9428c43998732)) (q (w 0x10ee14784a508e2 0x144a531c4f10a55 0x11bc3c288310a3e 0x299e074881694cb) (w 0x2812534c1871221 0x14f435b4a059062 0x150435b4a6b8d7a 0x1afc53586910d76)))))) (q (q (q (q (q (w 0x1e7a535ca591492 0xc8418a4a6d8b1e 0xc2218ac44b089e 0xc86266878506aa) (w 0x73a524ca490d7d 0x56410e4a6f87c2 0x56e0c7819102b6 0x2252538c28505dd)) (q (w 0x29ce1f383e5093e 0x136a53ac4350f31 0x17b40aa84d70732 0x556277854b0aba) (w 0x18fa1ccc49912bd 0xe8419044db8c2a 0x13be38481ca8643 0x17b60d781b90921))) (q (q (w 0x133426784a910cd 0xdce1b883728953 0x253c47b48678952 0x5a447d825f008a) (w 0x22a411f880c929f 0x29de1208528901b 0x29da534c1f914d1 0x1144a84a778486)) (q (w 0x29e6418895292a3 0x228a53dc70f0685 0x228e39f8a11065e 0x2844531832f0709) (w 0xcbc28b4a7d8e7e 0x29fe43a84fd08ea 0xa0423583e70a31 0x8ec120825e9503)))) (q (q (q (w 0x2a16034870a9507 0x216627d847d10b1 0x1562452c8a50995 0x5c07040018002) (w 0x2a1e1d684288ab3 0x1172544c16712a1 0x4e41324a8b8616 0x270400680070016)) (q (w 0x2a3607e842884cb 0x484547c709039d 0x2a4e0d982ae9523 0x2a56487819f0981) (w 0x1fea54bc3930819 0x1242399c0c10e66 0x137c24a44a38946 0x2a6e23888a49533))) (q (q (w 0x146249fc93f0981 0x257254ec30908e6 0x145a54fc1bd036a 0x66c25148c7918e) (w 0xabc17481dc9543 0x291426f845a9547 0x2a9e29b864c954b 0x2292554c2071535)) (q (w 0x11740ab877b03c6 0xd7c37487590616 0x15a439089151066 0x142448280631176) (w 0x2aae06086ef0c1a 0x1d6c3a78a9b1365 0x1a1c3778aab0982 0x241409585370a82))))) (q (q (q (q (w 0x25cc553828d0a12 0xdb41b586089367 0x39c55184c09537 0x1fec02f890f152a) (w 0x11c44e04a959176 0x6bc3db4aa392e2 0x155c0054aab9142 0x1bbc55189f4955b)) (q (w 0x8b411185370a82 0x4e2551c2790f02 0x21cc40e817f155a 0x97c3a180d9018e) (w 0x1e043c18aa304c2 0x25cc35789b304f2 0x2a8e2328aa49367 0x7f43a782a1124d))) (q (q (w 0x21cc05e8672954b 0x1b3c5518465148a 0x1b44552866d02ba 0x153412a81570a6a) (w 0x1b5c03288bb0ace 0x190c33e80c10c0e 0x24fa551c973042a 0x1dc4073805f121e)) (q (w 0xa241418733125e 0x190c10a8aa304ce 0x6343fa493f8cfa 0xd840e7844f066a) (w 0xf621b0c15d061e 0xecc1da8397020a 0x245c187836906ca 0x145c06d8248820b)))) (q (q (q (w 0xafc3a780bd01b7 0x1d943688aa90ee2 0x1b5c36687430a6a 0x1abc09589b3127e) (w 0xaac0cd877086cb 0xd9414482e70506 0x1abc4d9812b127e 0x25c455489c086cb)) (q (w 0x1b5c36685350da2 0x2ab21b4c27912e6 0x25cc439881d02fe 0x1d0c06c80c70cba) (w 0x1e0c1b4826104be 0x26cc366836504f2 0x11b422e43658d5e 0x44408582ac86d3))) (q (q (w 0xed60cd86568223 0x1b421ecc4ef1175 0xcbc1f447f58a6a 0x24fe28b85150742) (w 0x183a4d9c4730611 0x2a8e1d686150176 0x77a552c19b11d1 0x28020fbc1f702be)) (q (w 0xa1c28b4a018016 0x127c02d4aaf89fa 0x6cc00480a10232 0x16e531852d0466) (w 0x402119c7c3137d 0x232a558c00d0016 0x129429645bb8b76 0x13ec23783850612))))))))) (q (q (q (q (q (q (q (q (w 0x1dc2559c5170a32 0x99255ac2cb058e 0x26f2132c27d04e6 0x28bc29449bd8596) (w 0x9941304a2f858e 0x2ade24c86d084cb 0xab2469c8d30555 0x3ec43c805b80b6)) (q (w 0x4c446a8419059a 0x53c0d9887c9573 0x216e165885a90fb 0x2aee29683f90559) (w 0xfd627883f5100d 0x14bc23882090995 0x26fc500848e8413 0xb2c5494abd8a5e))) (q (q (w 0xd2c1f287c29527 0x1e64248843f137e 0x2afe40384f10a5e 0x6bc27d8a790951) (w 0xb2c54982af113e 0xb2c4dd4a938a5e 0x82621d82089377 0x2b0654983f91375)) (q (w 0x21e455783e70e75 0x824560865707cf 0x15142a086a50d52 0x2b041f387709587) (w 0x1a842a186d10412 0x2a1c55c8ac30d9a 0x1032543c52f06ca 0x14b42198485890a)))) (q (q (q (w 0xb3407d852b055a 0x1ab2219c8d50832 0x1e842424a87950e 0x3ec2958a630a5a) (w 0x121646a8419059a 0x2ae629783410921 0x2c562c13904bd 0x13f406d4ac7800e)) (q (w 0x2b0455a87711382 0x1a842a186d10412 0x10a424281311586 0x1e042978365075a) (w 0x36e54382810f06 0xc1418384210b49 0x36e06d86ac950f 0x1fb21d5c3ab0119))) (q (q (w 0x40400280c50132 0xb3402d82ae818b 0x251c1da888080b7 0xed619a8499111e) (w 0xe14147803301c1 0x2a4c02d8657021a 0x47c09080e7015a 0xed41ae85b10ada)) (q (w 0x2abc098863d059a 0x1aa41f1836d00ce 0x1504352869d0c0a 0x130406d86ad0a8a) (w 0x129c3b840338d5e 0x146202dc6cd0876 0x11bc5498831041a 0x16c296810b070a))))) (q (q (q (q (w 0xf8c55785430da2 0xb3435086cd0a5e 0x36c01986b70262 0x2572019c6ad0d5e) (w 0xdc4210410d8406 0x80c27d820d899a 0x14bc4dd889f094e 0x280455882b086e3)) (q (w 0x195c1658370876b 0x1aa41f18209155e 0x150456186a50d3a 0xdc2558c1250a8a) (w 0x1b441048771156a 0x109c1f18aaf0a86 0x2ac435b86cd0d42 0x297c2964371824a))) (q (q (w 0xe9c1064ab18a5e 0x14bc44f84a71376 0xdc4356420d8406 0xce06d86af0066) (w 0x2214052855902dd 0x324131817f07c6 0x11d2052c2810e32 0xf240c984551566)) (q (w 0x5fc05282cd072a 0x1c64098822d04c6 0x109c4dc83e30192 0x1e0c06d86af14b2) (w 0x64e01982810f02 0xf2206dc0db14b1 0x5bc4428455072a 0x5fc1d580e10056)))) (q (q (q (w 0x1c64116851704c6 0x109c4dc83e30192 0x1e0c0c9812501b6 0x2442015c0330502) (w 0xac356403382fe 0x1c5c18589f28057 0x1c84367846508ba 0x1dec2b4815702ba)) (q (w 0x1e2c36888bb03d2 0x15142a1867d0c0e 0x29ac2978429121e 0x259c48b40db8d5e) (w 0x36c4b2419382ba 0x8541fa40db8982 0x1e7c14d84990da6 0x3a43ef85650b1e))) (q (q (w 0x18bc3c586d1056e 0x15142a1867d0c86 0x49421486af0e56 0x36e356802b01b6) (w 0x79c1b8c1910439 0x28c412a81cf03ca 0xc44232845d02ae 0x20cc1af86a70616)) (q (w 0x15a42a683e10e42 0x14bc06088bb0ace 0xdb434d86550d46 0x2abc32b41e580ce) (w 0x227c1aa843b07ca 0xfd6352852b0a52 0x150435481e50c79 0x29ac26086050d5a)))))) (q (q (q (q (q (w 0x36c34486770d42 0x129c08641e58056 0x2abc1af8657126a 0x1aa410483cf0856) (w 0xdc2086c6a50a82 0x9540e781a902ee 0x11740ab8a311446 0xc2c188893508ca)) (q (w 0x1aa4067810d0fd2 0x1c8435786ad0a82 0x159c2b4854d07c2 0x18f407480c10ff6) (w 0x1a240f281250c52 0x195434d86a10cee 0x130429780db0d46 0x25e206dc02b14d6))) (q (q (w 0x22c43b8410d82ca 0x16a0bbc52f00b6 0x1abc295852d145a 0x5e426541e58d5a) (w 0x1dc4403847112f2 0x79416d82d900b6 0xa04357852f0832 0x22ac28c43118d5a)) (q (w 0x98412f881901b2 0x3a43e343718502 0x1a4188862f056e 0xac39584c10852) (w 0x150c3688371042a 0x190c06d86ad0a8a 0x126440343118a8a 0x1566539873e88ab)))) (q (q (q (w 0x195c0268227086d 0x12641cc88150406 0x27444bc46558a5e 0x201c0268abd0d37) (w 0x14bc24c88891056 0x1abc35281310832 0x1a842a086a90502 0xac18880db0d5a)) (q (w 0x1f455846a38852 0xa6c15984990caa 0x3a408f85650b1e 0x1a8c09282090c52) (w 0x1a9426080cf0852 0x854357802b0d12 0x1a842a086a906e2 0x1f606d86ad0622))) (q (q (w 0x12441cc883111e9 0x18f206dc52f0932 0x1b4a03ec31100fa 0xa6c53a82b502aa) (w 0x5740ac815b0d9e 0x1ac432d86cb0cfa 0x55628486d7031e 0x55c0aa80c91015)) (q (w 0xf840e685390d5a 0x15a4501858f0bc6 0x3c454281e90aca 0x151434786c10c0e) (w 0x109c01584c1121e 0x8544dc415580fa 0xcd41b1835c82b3 0x16c447849102ee))))) (q (q (q (q (w 0xad629783e3155e 0x1abc2a186d10d5a 0x163c390829d031a 0x2a1415b85650ad2) (w 0x1b04317877500d2 0x55409285450d1e 0x1f4213802b0982 0x17b452b415592ca)) (q (w 0x1aa4447865705b6 0x1ab42a083e3155e 0xdb41ae83350d5e 0x1a9429786050262) (w 0x1e1c50241318d42 0xf8c55786570406 0x1abc35682090932 0x203c2a083350d52))) (q (q (w 0x4c409286290826 0x15942b487570e42 0x18f4067869f0e16 0x55435286a10d12) (w 0xac260807d084e 0x119428c402b8a5e 0x4960c681ce80fb 0x2802098c55111dd)) (q (w 0x17ca0aac2ab137a 0x5563a0815510fa 0x55455e819b10fd 0x27043fb415594ea) (w 0xc00281008623 0x3741d2808c8827 0x17cc1da408d81c6 0xed611f85f2874b)))) (q (q (q (w 0x206413180170119 0x23d4266408d818e 0x297428b45399062 0x283c2cc46058a42) (w 0x1c00689bf0016 0x13fc28b45998a5e 0xbe07283e5005e 0x39629782031051)) (q (w 0xb64017841d0a55 0x1462017c28709fa 0x13fe1f2830908de 0x2a0423985f30fed) (w 0x37232ac2810f02 0x97407146a38146 0xc2454083310fee 0xf9428c851709f6))) (q (q (w 0x14b2198c2810f02 0x12ae16d841d0956 0x146428b86551159 0xa043c083e5155e) (w 0x1cfc0bf89788cab 0x25f23e3c5190f17 0x4e2051c0a305b2 0x1f1c4bc800b000e)) (q (w 0x2b1a3f4c7810e7e 0x5fc508480b8be6 0x3541308263046a 0x10f40a28057022a) (w 0xa043c087e91016 0x5f406e4057883a 0x284061800d04c6 0x29f44bc405780ae))))))) (q (q (q (q (q (q (w 0x52416d84ab0662 0x2861408781029e 0x98c00380170d45 0x2b1206ac0c7087a) (w 0x3e407a80dd827a 0xa043c0805681eb 0x15c01780a280af 0x28432a80d501ea)) (q (w 0xbe20c82810f02 0x257444a816f12f1 0x53c0a484a71062 0xb7202bc7810a5e) (w 0x12942968527048a 0xa0402b8655082e 0xf24001831a80af 0x295c10640a18686))) (q (q (w 0x126450240a38a5e 0x8b413240d59326 0x5c48683c881eb 0x98c07183d702fe) (w 0xa0438c89b90a2e 0x1daa07cc0c907c6 0xf8446941158a5e 0x22ec3e88569042a)) (q (w 0x2a2c367416f8182 0xf3c0bc81050766 0x82428c84cb0c0e 0x1dc4082c28f08e2) (w 0x16d4390805b1582 0x159c2b483e70da2 0x1a445d86af0a86 0x14bc33e80c10852)))) (q (q (q (w 0x1ac436584c101a6 0x151436a86b70d9a 0xcf444a8a96841b 0x3f417e8303082e) (w 0x2b0402d865d0caa 0xf9c24286d1011a 0x1e0c21486af0a86 0x1b34015820d0502)) (q (w 0x20e2106c5450daa 0x14fc106423584fa 0x99629788b2841b 0x140a19ec57b04a9) (w 0x78c17143d7817e 0x13fc53282b704ce 0x105c20a873b0c5e 0xf9e366852f0832))) (q (q (w 0xb643b8805b0209 0x1b2c069852f05b6 0x1b4a082c6cd0d62 0x18bc074879f08aa) (w 0xf9c0f282b3020a 0x163c2da87210b3a 0x159c2b485630da2 0x1ab429f85430aca)) (q (w 0x30403488bb0d5e 0x233c0e641058cfa 0x163c1f081e30536 0x1b442b2856900ae) (w 0xadc0748543023e 0xbc140862f011a 0x41403486af0d5a 0x1adc106868f0852))))) (q (q (q (q (w 0xbe01584c10a8a 0x106c20e828f09fd 0x1ca4549852d0ee2 0x23bc08f862f01ce) (w 0x16c28e868f0d9a 0x2363e5895280af 0x1b3c4648815156a 0xf840e6815702ba)) (q (w 0x2abc02d80570ad2 0x1ab42a183e30da2 0x109c36086cd0a5e 0x15e33e868f00d2) (w 0x2abc55a80a30ee1 0xf7435686cd0412 0x7a43688607022a 0x1abc02b81e303d6))) (q (q (w 0x130401784270d9a 0x26e202bc5450d1e 0xa0405285170a0e 0x5c45540a387c6) (w 0x1b4400bc0e304c6 0x150c1f182810e32 0x15c052c0c90d5a 0x15e0158545005e)) (q (w 0x66c25083430921 0x38e213852f0956 0x14bc0c3817b08b5 0x5ee2a2872c820b) (w 0x20520f2c6790399 0x55c0ae86cf011a 0x2abc368805b03ca 0x14bc356854307c6)))) (q (q (q (w 0x1a421386c10d9a 0x1d8415a408d8cfa 0x6c431780db11de 0x223c3b882db036a) (w 0x150c1f18aaf0da2 0x1b04034808d0d5a 0xa94296408d884e 0xac052808c83cb)) (q (w 0x151401780570982 0x1544542408d82f6 0x16c53c8176814b 0x1b342978aaf0412) (w 0x1b4408a83dd0d5a 0x7a430381e303d6 0x1c8415a405b8d9a 0x1c2c3b885690362))) (q (q (w 0x16c3568aaf0412 0x1b44303811507ba 0x2340f181eb03d2 0x1b04034805702f6) (w 0x1514366802f084e 0x64c374402f8982 0x16e29788e080af 0x2364b48a5d155d)) (q (w 0x127c1f28aaf0465 0x13c44a387990942 0x3d644980f4822b 0x5de1f9837f07e1) (w 0x145c06f83ab1371 0x3241f182810146 0x5ee27a85168147 0x254a0f4c15d12ad)))))) (q (q (q (q (q (w 0x24441cc8499065a 0x1c00685a683d7 0x342cd42098016 0x1812106c00b000e) (w 0x6c402642b58f02 0x14b215bc52f091e 0x21821d5c48d0696 0x1c044a988810566)) (q (w 0x131427d851913ca 0xf5e1eb852887cf 0xeae29782b70755 0x25920f2c1e507ad) (w 0x2a7c32b402f805e 0x13c4143828f07ea 0xeac2e142879422 0x131438b43ab8a5e))) (q (q (w 0x23d21ebc4650932 0x55c07285ed0f96 0x99c147824f0b32 0x111c297821f07ce) (w 0x20544ae846514ea 0xb2c0aa40e58932 0xd820aac4470b32 0xa3e31e852f019e)) (q (w 0x1d721b0c52f0f49 0xbec54e43e787c6 0x1c842eb828e87eb 0xa3e2dc85b70b02) (w 0x4543e182cb0cad 0x1a941f1808d09e2 0x11561b083aa882b 0x3c438d82150b05)))) (q (q (q (w 0x99c15987870f56 0x454403868908de 0x10dc20a83e70e7e 0x2abc447865708aa) (w 0x14bc1f6842907c6 0x1a9c0ae863d0d4a 0x45624c866b0cee 0xf9e48b87611175)) (q (w 0x30414783b30856 0x1a7c213869d126a 0x1a9c31e80cf022a 0x1aa435686af0cee) (w 0xbc33586a10a82 0xa3e10a8254822b 0xaaa20ac4f50a29 0xd8432b428f851e))) (q (q (w 0x1174185873486c3 0x23240bc8363079e 0x11940aa89110e2e 0xa1a046c08d0a5e) (w 0x5e44ae428788ca 0x14bc507845b0876 0x154c072442b88ca 0x87c26b85eb0b16)) (q (w 0xf5c276842b085e 0x1a74060808c81cb 0x1a240aa88c907c6 0xf5c51680cf01ca) (w 0x150435482870d56 0x18f408a86af0d5a 0x19ac35086a50cee 0xfdc296408d805e))))) (q (q (q (q (w 0x14bc24682b701cb 0x20c0cd8654822b 0x156421b8791022a 0x55624c82810a5e) (w 0xf8c06480170e31 0x55421440178502 0x1aa400b86af0d4a 0x1ab401786a10a82)) (q (w 0x2aa00bc02b011a 0x37c4f887830956 0x32407c8309155e 0x2a04140888507c6) (w 0x24ca051c0f90146 0x14bc04187fd0662 0x14b2055c2811482 0x195432b849f0476))) (q (q (w 0x11b447b834110de 0x14bc22e826304be 0x2a0439d82811482 0x21bc32b40df8d4a) (w 0xcc4229833b10ea 0x1cec05580df02ca 0x1a9405183190a5e 0x10a41408a411502)) (q (w 0x23400b80a30d5e 0x1ab4015802f0d4a 0xae08a83aa802f 0x60c017c1af1401) (w 0x28e48b8646811b 0xab415882c11401 0x19040348a0c8157 0xb444df40df8d1a)))) (q (q (q (w 0xbcc10380f985aa 0x16144df415585de 0x554144828301f2 0xb5416889a882ab) (w 0xc66051863e850f 0x47c198c5ff0c91 0xeae2c0856d039a 0xf5e11d824509cd)) (q (w 0x10ae34c870b0c99 0x10ee1d284270cb1 0x202a22ac2bf11c5 0x210c4dc4485801a) (w 0x53c10744a58192 0x4ac41e44ab8296 0x1476480869489ff 0x49c3178a670c85))) (q (q (w 0x15ee22182b68ab3 0x25cc3438a4500ad 0x55401540578a6e 0x14dc33441558932) (w 0x81c0da8a4d0b33 0x15ac02b8a6a8b3b 0x78c29b8973122a 0x243c2ce82df048a)) (q (w 0xbcc0da84c109fe 0x15e00b82ef02aa 0xa7414d815b0399 0x15942b4858f07c2) (w 0x293431780e9102e 0x1a3c3b886070c86 0x1b2c32d86b10cfa 0x13fc103890f00ae)))))))) (q (q (q (q (q (q (q (w 0xbbc0da82b30982 0x15e00b82f303c6 0xadc15ac2b50d25 0x5c177867f01f2) (w 0x1bac53685648b3b 0x19244958a11023e 0x150434986950d06 0x1674412890f0306)) (q (w 0x15c17782b305e6 0x167600b87f30982 0xf844a189090399 0x47c40985690616) (w 0x181c033864301d2 0x19fc0c181791346 0x1a3c3b886d10c5e 0x1fcc168859d0cfa))) (q (q (w 0xbcc0f182ef036a 0x167600b84c100ae 0xadc4d384431401 0x24922d3c52f137e) (w 0x1674489859d00ae 0x1374206405780ae 0x6943cb83ef0092 0x122c0d8873b06ee)) (q (w 0x36c1cc82ed1062 0xac21f86910a5e 0x5b43e5448b8932 0x10dc0d284670006) (w 0xfdc39d84f90922 0x8042968529137e 0x14bc24582e9040e 0x5b624c802b087e)))) (q (q (q (w 0x1b0c2b4815d14dd 0x28ea26ec67b01be 0x1a5c3058a21151e 0x11a426e853d0ece) (w 0x2444176818d01f2 0x11a6348890f01b6 0x1d9c34b8a3b0c15 0x15fc2a880df0a7a)) (q (w 0xd2c248818d0396 0x14a44df85010842 0xba410382010a5a 0xac0b6846903c6) (w 0x243c29786910932 0x14e43c344698982 0x29aa26ec52f093a 0x119412289950ad6))) (q (q (w 0xbb426e88a505be 0x8dc0a145398a5e 0x440ba83230052 0x72c0e68669035a) (w 0x81c100807300ea 0x15241f0853903c6 0x3a408f88130ad2 0x183448a86370c9a)) (q (w 0x241434c86670dc2 0x11a429e853712e6 0x4ac487812701a6 0x50e00b84c100ae) (w 0x63439f8a5d157d 0x163c3cf829d0dd6 0x1924495811f0aca 0x1a4c34a86db0d06))))) (q (q (q (q (w 0xacc16a82d10a82 0x4ac487812705da 0x50c00b84c100ae 0xa6c15c8546846f) (w 0xc8c014815b0aaa 0x72c0d6801102ea 0xf840398075039a 0x15942b4858f0a92)) (q (w 0x19244958813023e 0x1b6435986330c12 0x150434a86830cc2 0x49c069823703c6) (w 0x50c54d84c1121e 0xa600b80570256 0x5d607483350b59 0xa60a180291249))) (q (q (w 0x36c176818d04d9 0x7340f289088287 0x5b40a181e305d2 0x1a3c33e86910932) (w 0x1b3c189844e8287 0x174c1eb8431086a 0x137410e854b05be 0x7340f181e705da)) (q (w 0x63c10b815b0da6 0xa7414d879f0322 0x1b2c0a186d70576 0x1a3c33e86b10cb6) (w 0x12fa0a1c6070c5e 0x125c4a1815b88c2 0x57418584910d9e 0x204c19a818d02ae)))) (q (q (q (w 0x268c2d681cb039a 0xf840a186d10dee 0x15a42c785d50a9e 0x156407485650ace) (w 0x1a3c31786070c86 0x4ac48780290cfa 0x13042978057024e 0x20c44aa4029802e)) (q (w 0x10fc4df80db0732 0x554015812b05d6 0xa0c144852f0932 0x5c014828d12e6) (w 0x166c0ba800e80af 0x340058209092a 0x1342218a01000e 0x14bc329881b137e))) (q (q (w 0x14a41a58792801f 0xa3402b86928287 0x2aa014c0170052 0x17cc1d284950806) (w 0x264c4df82c31402 0x19fc22a882705e2 0x15e297812b0416 0x2ae161812705e1)) (q (w 0x25642e8819b01b5 0x14bc554415580ae 0xafc21d897302db 0xbcc45082ed06ca) (w 0x554055852f1326 0x2ac14689728157 0x31415640ab82aa 0x8fc2ab846508de)))))) (q (q (q (q (q (w 0x15ac38c83e3057e 0x1e043f88429074a 0x5562cc8770818b 0x8043488175857e) (w 0xd9452441ad840e 0x31421381ad05de 0x81c100852f0d22 0x14f44a240c58156)) (q (w 0xf3c47985cf085a 0xbf44db803501c2 0x2aec20984210202 0x91c11f818d055a) (w 0x2f43ee85570a02 0x14a43a08abd0822 0x78c16284990a5a 0x2ac1038201121e))) (q (q (w 0xa406287f100ae 0xe9201ac0170982 0x2f64df852f131a 0xa4062803512e5) (w 0x26345004035802e 0x16e4df852f00b6 0x316213816f0cb1 0x2f2070c85700b6)) (q (w 0x194440d80e1018a 0xd4133828305ca 0x78c1038201121e 0x5c26080570156) (w 0x150436d40358052 0x26fc3b889a71402 0x14bc16282bf0582 0x17b420189cc80af)))) (q (q (q (w 0x4ac107885d0336 0x1fc402b82ef05da 0xd401480170a5e 0x15c146869280af) (w 0x19fa02bc017006a 0xb1449240ab8256 0x5c16280351226 0x1c6434940c58052)) (q (w 0x2a6429540e18852 0x21fc15583f90806 0x1aea0b7c52f1092 0x15043418649152a) (w 0x6340e5857f0aa2 0x1304487852f02de 0x109c17681e305de 0x60c070814b124a))) (q (q (w 0xa2405580c505da 0x5c014803500ae 0x5bc51e8568835b 0x190c35b8365152a) (w 0x38421381ad0cfa 0xbbc17681e30306 0xa24055890f018a 0xa401a80570296)) (q (w 0xa600b852f0982 0xd624c80f90055 0x14bc4c984dd0909 0x26fc2bd85f280af) (w 0x8ec02b81b5018b 0xbcc1b8897280af 0x9e427f8057006a 0x2a9a070c0170052))))) (q (q (q (q (w 0x13fc487816f8ef6 0x3840f18a3504f2 0x98412f80ad02ae 0x9e427f803500ae) (w 0xd600b80290982 0x3e408a84430909 0x1c24091405785a2 0x18bc03480e9039a)) (q (w 0x2b4492868f0c86 0x2a0c11d815704c2 0x10a402b85a7149a 0xd400b802904f2) (w 0x3860da81e30982 0x3844dc823b0189 0x5c0148279036a 0x15e16a8056818b))) (q (q (w 0x4e2070c5410c91 0x98412f88190186 0x98c50488f6822b 0x180c07485fc8247) (w 0x24920d6c92b03da 0x9e42148057006a 0x15c48980170052 0xa413c80350852)) (q (w 0x1dd42d64057802e 0x249432186d10c0e 0x3c3c382d5066a 0x15c21389b90476) (w 0x31417981270256 0xa413c852f006a 0xed4294400f802e 0x10aa01ac499150e)))) (q (q (q (w 0x15fc2a880df0a6e 0x15e48781cd121e 0x18bc15d86391419 0x1a3c32187750dae) (w 0xd202bc90f00ae 0x50c29640358402 0xd410781b90bda 0x98c10a815700ae)) (q (w 0x14bc21480c91372 0xbbc09587d90982 0x9e400782ed03c6 0x1d9a01ac0170052) (w 0x71c2bf85510242 0x97c0c680ad02ae 0xfdc11f849104c2 0xac2968529137e))) (q (q (w 0x130429786910932 0xae176820103c6 0x2b40ab816f1469 0xbb40f1826104be) (w 0x4ac48780350056 0x9e400784c105de 0x18e202bc0170052 0x31615d812101d2)) (q (w 0x20741f284371075 0x1a2a06fc279148a 0x89c06f41438c56 0x9e43c085f3047e) (w 0x804015805712e6 0xbbc095890f05da 0x5c0148279001e 0xd72015c0350982))))))) (q (q (q (q (q (q (w 0x16bc095890f1536 0x1a3c2ac860680af 0x7342bf855100ae 0xcd408a812302ae) (w 0x6bc0dc85ed1572 0x243c01a802b041e 0x1f64176812b03c6 0x14bc260800f05de)) (q (w 0x3e00b802904f2 0x200c24782a10fed 0xc04220844310f6 0xb0424289bf017a) (w 0x17b2015c52f057e 0x88c05e819b139a 0xd629784291372 0x55c3278a310aed))) (q (q (w 0x97c40c8749015a 0x1d041b2405784c2 0x88c29789c10cb2 0x217420185ec817b) (w 0xd443d8057017a 0xac17782ed03c6 0x14bc00787830fe2 0x3e00b802904f2)) (q (w 0x49c16f89110d25 0x5e40bf82f30e32 0x9e421480c904c6 0xa400781490296) (w 0x81c48d402b802e 0x9e409382d705e6 0x127c1c484e8806b 0x125424884370a42)))) (q (q (q (w 0xd040a240578a5e 0x16bc0908318817b 0x6340e7857f0aa2 0xc7419980bd00ae) (w 0x35c0ab817f02ca 0x97c05680c301b2 0x109c21e814d04c2 0x3643e3869280af)) (q (w 0x28a061c14b04c6 0xcc431f81cd0e4a 0xad424840a3921e 0x73c0c6835d066a) (w 0xeac2b485b107c2 0x243c29781ad023e 0x18c206bca9b0146 0x16bc08f8143122e))) (q (q (w 0x35c0e6857f0aa2 0x30c0ab81650146 0xb7c213890f1536 0x1782051c14b0292) (w 0x3a402b8565042a 0x181c31789a30ab2 0x28c34786430da2 0x9e4179848b06f2)) (q (w 0xb7c15980ab121e 0xa4260802b006a 0x3c0a58149002e 0x25e450886928057) (w 0xac103818302f2 0x52c13c803505be 0x5c014800f0292 0x36443986928057))))) (q (q (q (q (w 0x81c0c1817904c6 0xac01ac2ef05da 0x5c014800f04f2 0x23d417f84a48057) (w 0x12541a684cf07ba 0x256417682a1134e 0x5e40bf817d086e 0x26e41318235045a)) (q (w 0x5340a4852f0192 0x15e13c87f10156 0x1afc0b685330d79 0x14bc10382f306ca) (w 0xb1402b8279029a 0x2ae41ac804e8147 0x28c0a280fd0346 0x10a405e8149058a))) (q (q (w 0x10f413c878300ae 0x2ac036802b006a 0x5c0148279001e 0x5e10082ec801f) (w 0x25e2014c93f0a55 0xae0b2846d1422 0x83201ac4991189 0x129c558404f8db6)) (q (w 0x1a5454286c480af 0x2f6085852c8147 0x14b2061c27511a1 0x280450b40d792b6) (w 0xf44213850481bf 0x89c21a87f68247 0xf4c35f41438ffe 0x217c4fa41458c42)))) (q (q (q (w 0x9dc0a581790306 0x5be13b872282db 0x22f20bec9050be5 0x11cc1f441ad85ae) (w 0x71e508873f11ae 0x1f9a0e7c30f0ee5 0x126402641e580c6 0xb0444941e7895e)) (q (w 0x83603481ce8413 0x23e210bc14b0d35 0x8613183cd0042 0x1b2210ec2050259) (w 0xbac52d42358856 0x3c4364423785a6 0x4a433242478d32 0x32c066813e84db))) (q (q (w 0x9e61678940827f 0xc42086c14b0219 0xa0e13d878112e2 0xad613b814b13ed) (w 0x1ec200bc2d5002d 0x270a15cc5f3000e 0x139216fc00b000e 0xb96278873f0772)) (q (w 0x22a2180c2d5115d 0x5e4176431189e2 0xc0218cc25f0fee 0xc7616a84a10a06) (w 0x180413b89dd0275 0x121c41b84eb1402 0xab402487410412 0xc8e16289d7045a)))))) (q (q (q (q (q (w 0x98413181791381 0xcc6162874112b2 0xa6a15cc2770571 0x4e451443418c46) (w 0xefc3de4139801a 0x6e41074359803e 0x189c075868c86cb 0xdc623287d281d7)) (q (w 0xe263fb899112f1 0xeae3ef86fd0c59 0x1aea1dfc7110395 0x16121e6c61d07a6) (w 0x6fc4d843d385a6 0xf5e25887ea837f 0x2ab21eec24b1545 0x14bc5444403888a))) (q (q (w 0xc760a7831c8857 0x26da21ec2751349 0x12e44a7444f8126 0x11a6297895088ab) (w 0xad2071c2c901c5 0x9fc3e342b58d22 0xae13f802a8593 0x219a243c1510951)) (q (w 0x2784157448b82a2 0x12963c0880c892b 0x2292254c15114ad 0x52c16444bf9326) (w 0xae0a5802a8593 0x122a190c9930641 0x127c03742038406 0x122e16d84a880df)))) (q (q (q (w 0xdea254c14d1551 0x17cc06f437b85fe 0x137627d83e881bf 0x13ae16884ab1281) (w 0xcc2280c2711429 0xae616287410572 0x86130809b0041 0x204a04dc0690ee5)) (q (w 0x2dc3ef450381d2 0x14e61a188808a0b 0x151e12f81790fed 0x5f4003800b0271) (w 0x1e0428482bf02da 0x245a09cc1b504f6 0x12dc3a5416d86de 0x8ac09e417d82be))) (q (q (w 0x152e4ba84c086df 0x1a6407489950fc1 0x1afc31b864d0c42 0x12cc3d989a08aab) (w 0x155e0b784c103fa 0x207a2acc2d30e6d 0x16342de829b0f7e 0xb4c0f782ec8aef)) (q (w 0x43613b810c8af7 0xaee15d80e90535 0x139a2c2c27111c9 0x14a44df84430be6) (w 0xb444a0458d8602 0x16760fa82f28b33 0x26022d3c5511475 0xaaa048c0d10122))))) (q (w 0x16b64e0825f03a2 0x1122e9c1d1134d 0x1ebc3da404582be 0x12c4f545e1845a) (w 0xab4115813a8bfb 0x68451f45ff855e 0x343 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9924645567924050935814),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,14966702233),(9,70427603630808318149271692),(11,1139543209829400749),(16,4908912643605091443856000754811030),(20,76473745668169972097417368),(21,9335174024610325127337),(23,1026919682966642856),(24,954875282531164297),(25,1139543208688427175),(26,1139543212379611305),(27,35063091961364546388115530),(32,1121530463943147702),(34,8781474434586324050059),(38,8781713152855103619244),(39,1080962878159519856),(43,626470506071753921244333211821),(45,8228229740560817389706),(48,10035389090457605701639),(54,11678122127),(55,76472897005347643910881435),(56,88521156263953),(62,1121528813870317752),(65,1139541562776838349),(66,1049465169229701263),(70,1049464069583937707),(72,64684468167423723425685638),(74,116009685147786),(77,3247018808626523660313),(78,85837127803408787347546131),(80,4665494015986939928317479913848982),(81,86447051521488347440996383),(82,1932094271880814623),(85,106114214731921),(94,9335115454173991379099),(95,1103504516400398432),(97,1139547609419407541),(98,37781108803954885181751310),(103,105557411618831),(106,1139543212849332400),(107,42041805158762564794876508823872733340),(109,9335137991414588457104),(110,828762946549137542),(111,76472970675220451356410024),(112,16106922014),(113,9335056922223987499165),(114,9335115473419337556156),(117,8043618171433854951451),(118,9335174031210079281335),(122,73450656103665880483963030),(124,1139535513248047272),(127,851278746333962378),(129,539802914745270831757384581259),(130,1040455773703315625),(134,8929264569304701395113),(136,995398333932773533),(138,828762948696744074),(145,9150589446846235230297),(146,1360181098864492558),(152,1932094270001618958),(154,1342097980676988938),(155,29922832695026112912244742),(156,76171513983568989845381297),(157,94018043199622),(158,98416089710726),(159,1022435325195247754),(161,75264598217393437865787560),(162,9298122867041077305433),(163,99515601338502),(170,138550546104488),(172,968375087236587571),(173,13577853039093062697008),(182,12322934004626560786446),(183,1085473625350676640),(184,1035927981128999046),(186,9298028311794096111784),(187,7017998479299053705291418459914246),(189,1121529912375050421),(190,842273747444818089),(201,31133049948863736691679246),(208,1071980970826391691),(210,837765199746654346),(214,1139516820946133137),(221,1504264404458881038),(223,130302598029450),(227,626472924476808980763803721880),(231,3800425643782212624398),(242,284753715345052492021589286929),(243,9335137993064527020204),(244,13208337187767973240879),(245,1139543212178243760),(251,8781474434036165386382),(257,9187564047073665196177),(260,1094480824873967789),(262,3800425643783286415385),(264,1080969475564880016),(265,75264635363109006095352008),(267,8929246551057766998185),(270,7121240442505469853848),(280,837769598330101906),(281,9187577551825501847724),(282,10552672637127211581454),(283,58337496888945382551404692),(291,9298140900131283918875),(295,11437499272096421175334),(296,11437499272096421175318),(299,589316285113278448538756702378),(306,1085490119702847633),(309,8006855301971831169081),(310,106114483200145),(316,869295345544593565),(321,616566985831122729758635704488),(323,9335169500120178032760),(327,93698687838172068329078806),(338,1094504467327066330),(346,9187568552321285021865),(347,8707881138914925691054),(348,5132019140479514595132232758034582),(349,11585118260681968443421),(356,9335174016363987919017),(367,1026919682631073959),(370,76473745663672971553079447),(378,247615514018863101733507317766),(379,282280555275775397087943393298),(380,1139547061408456877),(381,9335174029561080512725),(384,139104597057709),(392,76473745663680668939780263),(394,891425031574052344718489354278),(396,69520355917831526730317998),(398,1139547061408506029),(400,8892402621749917253808),(401,626471110940523609084204081326),(404,9187478466036227449016),(408,76471679376112044857458838),(414,16624574905800796888285198),(416,11585257889863274291250),(422,130857051988138),(428,14564253847),(432,626465972415323296466661081152),(434,8855504605810728960144),(436,9187550532425552830630),(439,842273747645841542),(440,9187564043225643098295),(441,1085492868750647441),(444,16107839632),(445,14295900304),(447,284756435538809090376894529542),(449,1121529912375042229),(450,1139536064882999453),(452,599232499111769452597506064552),(453,1040432130981740683),(460,139104395854000),(466,68916815340722098231640220),(469,10552519480646496935958),(474,1103507265045233832),(476,119861331779735),(479,1771099123350428139534),(482,1044952773643403353),(486,8855401009271242760281),(488,136353804386393),(489,1085473624679514269),(490,1103483076057931942),(491,1085494518957400233),(492,26296165934664916056399886),(494,83568722632727),(496,3481903),(498,1121521666105114777),(499,3800421136335905218574),(503,9335169527061703000269),(506,5132066196407472442726687203328169),(513,1103484724587069579),(514,68915892971992665942253714),(515,76473745663674071132086487),(521,119857237680263),(522,1121529913448792245),(529,138553297944732),(530,1139532766213939354),(533,8228076619823022727303),(536,23757471843),(537,1139547059864952989),(539,16242229475),(540,1085473625619234989),(541,564568062428469947000065065046),(542,1121523862846480534),(551,103366643605651),(554,1040432681274704047),(555,8523395679932774670486),(556,71939646596776408078729384),(561,69823878667341090608521391),(563,1085497268072218825),(564,8228076619823022727334),(570,1080992019110232232),(571,74962293209726508034818248),(572,1117024664621220008),(578,8412544060560386654376),(579,75264524673627467636146349),(581,9335137999660925690013),(586,8154375214670621786268),(593,1071969424813433002),(594,623997044361407791257462661287),(596,9187564047072390217897),(597,1080963428250927248),(598,1135039063399170220),(607,9187564047075007463600),(608,1425454),(610,76473745668182069678473425),(621,963870386016665623),(622,76473745672675222737191064),(624,8597218688323234226386),(629,76473413397076021429518480),(631,1292559484488859662),(639,1085473625417654417),(640,1139516820879220896),(641,2951794336205117825041),(642,10551929455767118389273),(643,9298262511619103187123),(648,75264524673640662379733168),(653,2066283061724846432270),(654,8855274904080005603375),(668,8929287101047941447818),(675,8486331036855090684078),(676,3481873),(677,1818670),(678,3449143),(679,3481969),(680,3514655),(681,3547451),(682,623991300930503718577191747681),(683,8892199938872944361518),(684,869290946961080477),(685,3350797),(686,3187043),(687,3514641),(689,3383583),(693,1121530462063755417),(694,3547423),(695,14942313105852063088706),(696,3350827),(697,3350845),(698,8228094636420488282251),(699,8377239354492949303023205873852442),(701,869295894897729693),(702,1292563883072208918),(704,3547439),(705,18136064262251954405949466),(706,869295345544462493),(709,3547447),(710,76473561196214090502406312),(711,3416379),(715,1017916331868340363),(716,1139516820879220912),(717,1080944184179867760),(718,869295894897696928),(719,3547457),(720,8486502191785355919560),(721,74960522106096258303393944),(722,16980418780),(723,15827716275247633391633),(724,15052993570294320398402),(726,4624854911611423452702424729747624),(727,3514703),(729,3514715),(730,3449175),(733,10588949062300115591190),(734,3383643),(735,2842911),(737,1071986468854644940),(739,1116972981198831736),(741,3514721),(742,106114683740217),(744,9334921798841869369497),(745,623994324130676626219697799335),(746,3449191),(747,3481959),(751,130857722667147),(752,73450729886136376067539078),(753,3416435),(754,3449203),(758,130855441146029),(759,837771247530205330),(760,1026942225639637192),(761,1026919683100868776),(762,8892402621749313249456),(763,3394610777814538117142),(764,1562782060006162458),(766,1017909734462939275),(767,6936818045460759527558),(768,1035943925054292115),(778,963870386016215063),(785,85768014356507),(786,65893393987040003142942866),(802,1139547611097038878),(811,864790096045736000),(814,80273610948704),(815,133605831188693),(817,16175128798),(823,1139544312226742453),(824,1121523865061171369),(825,1135041812513890484),(826,76171514204269013099806900),(840,139104932995265),(841,2031856),(854,2031808),(855,2064576),(860,14315123807345938333762),(891,783705507583754289),(892,125359158403281),(893,11142049619144025038865),(894,1288079525166702614),(895,29319808824933322751975449),(897,102816082608270),(898,11142297321521979711530),(899,828762948495417479),(902,1094477525801844870),(903,129754184671371),(905,837771247731761298),(906,139104596893867),(907,139104396050640),(908,1121523864993988761),(909,1139547611231568050),(910,1139543212849643722),(911,133055739748507),(912,3481935),(915,2580767),(917,12886425658),(919,14631305306),(920,3247018808625449877526),(921,3209985700644520189978),(924,1139516820342284448),(925,1139536064883155144),(926,71939498793112749145948328),(927,1139547611231617208),(928,16980418748),(929,869297544769192109),(930,1139516821147631770),(931,846779546229497995),(932,103366643826827),(934,129755929600175),(935,1085473625686343855),(936,18136064257745605194104854),(937,1139547611231699122),(938,133606502359210),(939,3416411),(940,9298280537558256320614),(941,9298028305192797995054),(943,16644571249),(945,157785287868430),(946,2031741),(947,2031646),(948,2031729),(950,16644489270),(951,1044962120432017583),(952,98967590600800),(953,3247018808625449869326),(955,16644882534),(956,16309330130),(957,1771099121151404851214),(958,614091105974070521880817033383),(959,869297544702107818),(960,16711983288),(962,1085498366644265136),(963,130855441244333),(964,1116994424628682904),(965,5132066194291335560398244335222953),(966,34758831188952051322503190),(967,76171218835662161023672476),(970,139102985822269),(971,139104597450972),(972,1139547611231699126),(973,139104060407989),(974,1071960626908471438),(975,11585073225236054728730),(976,1103514963975757970),(977,1085473625686335657),(978,1139541562776576173),(979,1139544860908855483),(980,1026940026280837319),(981,1026942225236975816),(982,9298280542513911234761),(986,1094477526070509718),(987,869297544030929050),(988,106115221528736),(989,1139543212178481356),(991,134156726722611),(992,1121530462063894697),(993,136905573990569),(994,1288077324264357913),(996,1966145),(997,1071983718934585510),(998,1292566082363932698),(999,26296350451642499535708185),(1000,2066283061724846407694),(1001,1121523865061171383),(1002,8892402629997260972201),(1003,9187564047074940551344),(1005,1085498363892015185),(1007,1288061931101593622),(1009,9187564047075276095689),(1010,188568324718606),(1011,34759975017706601956188174),(1014,69521204589670402100478086),(1015,1139540462862344379),(1018,16107151456),(1019,8486331036855090659496),(1020,106113609965617),(1021,1288077325875011610),(1024,1892574),(1026,1121502422369616022),(1027,1139547611231781084),(1028,130857722011691),(1031,12765561280205473407007),(1032,1974494),(1033,360326455177199633),(1034,1121528814205984976),(1035,157232243359761),(1036,101167352135815),(1038,1121530462130938039),(1039,12765561280206010277917),(1040,8781496958631842013354),(1041,9335137999664281501900),(1042,72542670448848202592682128),(1046,4908912643605202259445476209877192),(1047,1085498367919333575),(1048,1085498367919333552),(1050,1139544311555875029),(1053,132506319544525),(1055,1085473625417687185),(1056,16175030487),(1058,1071983720075436198),(1059,130856716558539),(1060,1139516821147566234),(1061,1139543211641413819),(1062,8929066404872709161106),(1063,9335137990867450216649),(1064,139104395927753),(1065,1139544311555645621),(1066,626471110903657156280055333052),(1067,103366643654795),(1068,42041886293353041827052623317985616086),(1069,139100771688602),(1070,106115422855322),(1071,1094477526137757862),(1073,1121502422705299632),(1074,599232499111764944048062873734),(1076,1121521666105204940),(1077,1099011913835569335),(1078,1121502421899804825),(1080,1139541013155184840),(1081,1121523865061171353),(1083,139102986395821),(1084,1139547609687875765),(1085,15973703895),(1087,8929070911221921120426),(1088,133056746307754),(1089,842273746773524627),(1091,103366643826861),(1093,1121523865061089449),(1094,1121523315305275561),(1096,1071986467243679883),(1098,76473745663678469782593736),(1099,10551803352778528759833),(1100,626472924476854018960980017339),(1101,1094478076094898330),(1102,1121529911972421813),(1103,1139544862318100653),(1104,869297544769175725),(1105,76473745663680668939780273),(1107,1121515068766748853),(1108,9187577558973266985127),(1114,7121271971550816567440),(1115,846779546028163211),(1116,995415378108162204),(1117,1288077325875011598),(1119,1121502422705299616),(1120,1026942225639629000),(1121,10551947485560669921311),(1123,111834825765780588316999730),(1125,12618090910408166268950),(1126,11437373169657520111641),(1128,1139547609419415733),(1130,1139531114798727325),(1132,103366643802266),(1133,8892402596458196713614),(1134,1139544860908757171),(1135,1094478076094881962),(1139,8781496958631842013357),(1140,132506319167658),(1141,103366643761299),(1142,8892402629995650326701),(1144,1896072624640639014),(1145,1950085030084952078),(1146,114912589840528),(1149,1040432681274695830),(1150,4827778040735130712100415426609286),(1151,9335151499467107565724),(1153,111829918476942290041921591),(1154,15369437304),(1155,1049460773398061206),(1157,1098993769745629280),(1159,9664061455),(1160,139104396050608),(1162,1134986279256858705),(1163,1504258906229702670),(1164,138554572144705),(1165,2064624),(1166,2064497),(1167,1035927976296177703),(1168,9335169527061367193780),(1169,16107618358),(1170,16913399905),(1171,1085464278964977830),(1172,16108011622),(1173,1080966175620202523),(1174,1966110),(1175,3209985700644520189966),(1176,2064414),(1179,1094505566905884838),(1180,102816753819818),(1181,1071958427885191337),(1182,76473487157030168680571050),(1183,9187577548526832779416),(1184,869298094457921712),(1185,127558852591782),(1187,1139547611231781052),(1188,869297544567840928),(1189,1071980969685639343),(1190,1121502421899878560),(1193,9335115476167445512380),(1196,1139516821147680944),(1198,1121528814205984944),(1199,132506990543024),(1200,1139543209426755765),(1201,132506990485680),(1205,8560117965864955469854),(1206,9335174003719671251113),(1207,139104597450940),(1208,9187564022332975931565),(1209,2064632),(1210,1818799),(1211,1139516820946280621),(1212,8929061902373466046630),(1213,15828256725347812728861),(1215,1071984816164249742),(1217,134702725243055),(1218,139102986543292),(1219,1071953480081793039),(1220,119860794843274),(1221,1071982620563947724),(1223,15973785818),(1225,132507124932784),(1226,1135033558256771143),(1227,101167351849095),(1228,61479147849322818512669790624962330630),(1229,75264635363083714307678375),(1230,75264635363083714307678358),(1231,1071953480082890918),(1233,79172421288017),(1236,1116991675178483832),(1237,103372086783084842814472214),(1238,981870491076845706),(1239,9187577545228230860983),(1241,9187528012779088347305),(1242,8228225254555254980759),(1244,968375087236792473),(1247,124806650757288),(1248,8412557571359201657000),(1250,8412526040113757872262),(1251,869297544769167533),(1252,869298094524981417),(1253,1121502422705234089),(1254,8043694750228364476572),(1255,103366643810479),(1257,133056746045515),(1258,68915893003520062491336849),(1259,1094478076094898346),(1260,842270998262898835),(1261,842274297670353043),(1262,1094477526137757831),(1263,68915671629080378624761991),(1265,1139547609755197624),(1266,136903225057464),(1267,8781474434036232470663),(1268,846779546565165203),(1269,124258371362986),(1270,968375087236792467),(1271,1040432681274720431),(1272,69823878640316744065187990),(1276,106115557187614),(1277,9298280542513306992820),(1278,1085498367650832557),(1279,1121521114201645228),(1280,1026919682631098536),(1281,27505239328232134907518990),(1283,828762948898177171),(1285,981870484633411611),(1286,10552519480646496935950),(1288,1139547611231748280),(1289,139104396001450),(1291,1139516821147631786),(1292,31131869213123432016953358),(1293,1139544861982597307),(1294,2951812344557387202574),(1295,27505239328232134907518993),(1296,9150620988537844391975),(1297,11437373169657520111647),(1298,1139544308938367149),(1299,9335142503264177053869),(1300,1121502422369714342),(1301,1121523315305357481),(1302,16443244725),(1303,1139540460647669941),(1304,216198623187427350),(1305,16711983320),(1307,16644964417),(1308,157233317142550),(1313,13208337187768711438383),(1314,1121530463808970936),(1315,1035927981732978822),(1317,16175055023),(1318,106115020071065),(1319,18136064199188363872485390),(1320,1121529912375124149),(1321,1085473625216540847),(1322,1139543212379472041),(1327,626470506440747354463697330352),(1328,12765583798204147130397),(1329,1139547611231649980),(1332,1139543209292456105),(1333,1753174),(1336,1121502422705283232),(1338,1139547611231740086),(1339,139104060121269),(1341,8707845099673485705391),(1342,76473745663674069051441309),(1343,626472924366146514227314466984),(1345,103916131229862),(1346,1288079525166833695),(1347,139103590629532),(1350,1004420377198420107),(1352,1734183115005848895502),(1355,599229478014840648822615654546),(1357,131951059804241),(1359,1121528813870096557),(1360,1071969424813547693),(1362,132506319282349),(1363,16912228382),(1365,869297544769151130),(1367,1139547609419391129),(1368,626470506366924346622926618800),(1370,1139514622124294240),(1371,139104126632032),(1374,8707890146113576337576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220a301c38709d1 0x7e402246058196 0x189e1a58342808b 0x18ae50981b103cd) (w 0x297a2ffc8b70bfd 0x1804432462d8a4a 0x18c611f88dc8c03 0x107a31cc3a10b41)) (q (w 0x3ec08c463f8cbe 0x180e27b86028c83 0x280226dc3dd09b5 0x6dc02e46478402) (w 0x10fc221848c8c9f 0x14ec29986ee8ca3 0x1a9c50c86768ca7 0x1bb2067c63d019e))) (q (q (w 0xfc2299c5330a6a 0x1bf42df865581e2 0x19661678a708b7f 0x107a332c43f1315) (w 0x2532334c2fd05fe 0xd5431f466b840e 0x14c231fc2a5086a 0xd442fa4679801e)) (q (w 0x3c42fc86548beb 0xd441aa84768bf3 0xd2c2f685f48cf7 0x11c420f87710cff) (w 0x20741c187d3074e 0x5ec4df4383895e 0x1234103820105d6 0x5ee25783550bea)))) (q (q (q (w 0x13a413382150a35 0x5ec20f83a70a2e 0x17dc2df833506fa 0x181c30c8065016a) (w 0x108c2088129024e 0x1dc2175c3830cfa 0xbac33583d30cb2 0x14dc3b286430846)) (q (w 0x24c3f642eb8d5e 0x21b40094383800a 0xd44105812909a2 0x1b02009c35706aa) (w 0x222a175c2eb0a6e 0xe0c38944d188e2 0x1cc0e283148a37 0xaf402a81350282))) (q (q (w 0x10c414f829b0356 0x15cc2ae85dd0112 0x15bc17a855b0ae2 0xcdc1cb85a90d72) (w 0x203c32a842d0672 0x1d5c2ea85490b92 0x159c2b485630b1e 0x205c189830d0aca)) (q (w 0x2454306881300ca 0x3c437086b50cce 0x207428d85168113 0x4d61ce83a709d2) (w 0x4d420f80130111 0x25cc284863f0dd2 0x1b2432686af05c2 0x41c33482eb0dae))))) (q (q (q (q (w 0x134c20884bb0846 0xe341184089852e 0x50604985ee826b 0x84a0d5c2811371) (w 0xa1409a41c59466 0x207428b84e509ce 0x84e29b87f4826b 0x194c37a429f8112)) (q (w 0xa7c49286d6857b 0x12bc19040898112 0x13040c68a1e853f 0x292c303849103c6) (w 0x1b4400984af053e 0xd2c36086430a6a 0x107c1a8835512e6 0x1abc04483a10846))) (q (q (w 0xa242ce42e18a6e 0x49c5268559137e 0x18fc33d853285d7 0x107c33483b70ef2) (w 0xbd604483a105c2 0xc363608a850c85 0x72c2bf85510a6e 0x78c0fe84c1121e)) (q (w 0x1abc1098013053e 0xd5417a8491031a 0x19a420f86f91182 0x14bc1db87790846) (w 0x84e04483a105c2 0x18fc2a084770ddd 0x1b5c33486e30df2 0xe8420f83550426)))) (q (q (q (w 0x280c32642e18112 0x78c3ad8067031a 0x12bc14f860d0922 0x1be449285410026) (w 0xd5437188c10dae 0x19a420f86af05c2 0xe8410986c90846 0x28dc35440138112)) (q (w 0x16cc53040898ebe 0x1162109c37d0b2a 0xa7e21f814d0882 0x1082170c49912c5) (w 0xa9421a8355106a 0xc5617e88b885eb 0x26fa19bc36b0c91 0xe74210433989f2))) (q (q (w 0xb721b5c5a10cf6 0x1eac12084af0f0e 0xa5c18a88ff038a 0x1cfc4008a3309e2) (w 0x150c36842dd873a 0x151435443978d42 0x16fc32144318a82 0x241c05684310d82)) (q (w 0xdf416e838508de 0x28cc208880109c2 0x4c35684f10a26 0xf040a0871a85bb) (w 0xd2c3d580a088b3 0x251c53b8abd0f0e 0xc5417a81c50932 0x13c43e18a330e7e)))))) (q (q (q (q (q (w 0x10c41cb40a18a5e 0x2841c2846f072f 0x28cc28982dd08b2 0xa5c35684f10e7e) (w 0x14f44d440a18026 0x81c10082dd8ee2 0x1b1c29e86c088b3 0xc544c7836a8977)) (q (w 0x1a4c24c84af054a 0x213c18442a58026 0x1264257866510aa 0x107420d82d70d26) (w 0xa9600980a1054a 0x8c21b5c8110d25 0xe7430182d10706 0x19ec23b842112a6))) (q (q (w 0x28414b82f50932 0x1a4c18a8013150e 0x81c10083388463 0x126417085c30a52) (w 0x19941c286930673 0x4c297841d05ae 0x139e2a086c48707 0xe0c11845138d82)) (q (w 0x1d9a118c2a50142 0x12ea1c1c5510756 0x2b41c185950682 0x244413b817f04c6) (w 0x82c15980f9042a 0x170c1bd89530c06 0x19ec24c84770842 0x4c543852f05ea)))) (q (q (q (w 0xa940508693062a 0xce41c242318462 0xce616b841d0cca 0xa9429780a10026) (w 0x26fa118c6930462 0x1f0c09a82850602 0x28411884f10e7e 0x19ea09ac013052e)) (q (w 0x1eea118c31505ea 0x18ca152c4af0cca 0x8c4349437b8a82 0xe840098421060a) (w 0xa943494231826a 0x4d40098231083a 0xd043df83f08463 0x16f42e785530c46))) (q (q (w 0x3bc2bb42a58b92 0x13a44bd85948707 0x1dc40c6823b053a 0x12bc23884910f0e) (w 0x3bc15984f10e2e 0xeae31786a10f92 0x13a41be85f90c89 0x1e1c4df818d0476)) (q (w 0x12bc238848d0922 0x10c415984f10e2e 0x1efc32a43ab8756 0x15942c787570682) (w 0x146e2608643061a 0x63402f80b5149d 0x12444bf86430cfa 0x146c4ba84b708d2))))) (q (q (q (q (w 0xa2c50888a30622 0x1864317877101de 0x146e27883010d22 0x19521c1c38306f5) (w 0x159404f875705ee 0x28c1b38109013a 0xcdc36c86330c3a 0x1724311842d0a82)) (q (w 0xa5c26983830ac2 0x16540988632813b 0xa742a0833700be 0x634216831103be) (w 0x188c152828b03ea 0x25d425b8abd0922 0xb4428d809d0982 0xeb41d586910602))) (q (q (w 0xacc1f184f1079e 0xd541a5872f013b 0x1084182834506a2 0xbd427883a111fe) (w 0x4d411884110026 0x27c34884e6813f 0xd541a5809d0d82 0x23fc182834506a2)) (q (w 0xe8420882f50842 0x4d4118801309e2 0xb5c2a286a4813b 0x2741c286cd0e82) (w 0x4c09a823107be 0x27629982bc8027 0x27e0b580cd0f69 0x226c02480f30275)))) (q (q (q (w 0x5841b4404993ae 0x27c02440a38972 0xd541a5874c813f 0x4261ce863881e7) (w 0x4c61828307083d 0x4d61ce83a710d5 0x4ee372815d0d05 0x58634c85370d1d)) (q (w 0x204448d416b8026 0x81c53889be83bf 0x17d42468aa102f6 0xf4a0bdc3550696) (w 0x8ca118c85d0216 0xe741d3865f113a 0x2af20bdc17b083e 0xc841aa889d040e))) (q (q (w 0x5ec43486f9076e 0xb0c29781310462 0x77c357816b1236 0x19fa098c9730846) (w 0x14f434b416b895e 0x8c6009817b8d1e 0x1a3c34885410d29 0xa5e142858c8467)) (q (w 0x4c11882330e55 0x15f451c42a58262 0xbde17a8130857b 0xaf60ae80b50579) (w 0xc861628625142d 0xcde0f781f50875 0x11da1a2c2070c8d 0xd9e3a0849912a6))))))) (q (q (q (q (q (q (w 0x285c4108229066d 0x14bc1628741033e 0xe3422787ec866f 0xab419083eb0826) (w 0xe92190c2c50c06 0x2021b4c20503fe 0x1244021835506ea 0x21244e68101007e)) (q (w 0x286a1bac315058a 0x12321c1c4df0906 0x20d4210834b06aa 0x25640c28374871b) (w 0xe0c096858d06d2 0x8a411785a309be 0xc5416287410642 0xcdc007852f071a))) (q (q (w 0xeb418a82f706ce 0x4c415286ad058a 0x7d42f9418586d6 0x67c50b88210452) (w 0x29da190c2c50e82 0x168c19bc8530906 0xb1450b811105de 0xccc0bf802286cf)) (q (w 0x147c27283b70782 0xde403683830b86 0xb408581291092 0x1c342f985a3062e) (w 0xe1420e83670452 0xb1442b83390e82 0x14bc0c280e30642 0x4c415286ad06d6)))) (q (q (q (w 0x6140718321001e 0xa94098836b0a5e 0x60445140238d5a 0x12bc23884c8805b) (w 0xd444df839700db 0x108429282c70596 0xa9418a810911fe 0x8c3cc82f709e2)) (q (w 0xedc38d40e38262 0x10ec15087c3030b 0xb1c165834b0922 0xeb447f84210a4a) (w 0x227a18bc52f09e2 0x1f0c0e283a50596 0xc5c1ce83a1113a 0x1e6421f80e3062a))) (q (q (w 0x8c27882a505ee 0x1f0c14b40e38262 0x1d041aa88690e7e 0xa9407182c51436) (w 0x38e098802309e2 0x12842418939137d 0x13c453e87c10f32 0x22641668741070a)) (q (w 0x8c071841d0836 0x1a22011c131054a 0x38e00986970a7e 0x1782044c8110111) (w 0x10ec09f87b502c6 0x3cc2488a2f0346 0xbd421083550696 0x4d41d68a87071a))))) (q (q (q (q (w 0x14bc0988023144a 0x58c19b829481e7 0x3344ee87b501ea 0xb34332804913ae) (w 0x22429780f3083a 0x226011813101c6 0x67c29888010645 0xae2071c22d142e)) (q (w 0x27c0248501019a 0x67c07180f30222 0x8b41628a170412 0x8c09880890462) (w 0x226009872a8093 0x27fc39f83b904c1 0x3b4116886b144a 0x1504347409f89e2))) (q (q (w 0x8cc04440e38d2a 0x4c40118049013e 0x42441640138026 0x782011c0130b42) (w 0x8ac12e813d0032 0x22600c89e68093 0x14dc37586910de5 0x2dc398409f8a82)) (q (w 0x3ce238867081db 0x3ca07ac285114d 0x52c238828b0cea 0x136c31d41098d22) (w 0x80424341118c2a 0x4d627987c28263 0xa0c3fb823b0711 0x6e00d8170827f)))) (q (q (q (w 0x20743fb823f0711 0xfc20b8c27b06e2 0x1cf2104c5650eae 0x772118c28b050a) (w 0x113a119c927010a 0x277c068800d057e 0x1e044e082611452 0x3613d8971056a)) (q (w 0x2564162828510fd 0xa5603281208507 0xa5e0cf89cd13d5 0x78c0f684550981) (w 0x9d41ea8516854b 0x5f60c0817c856b 0xd7a112c22513d9 0x241c23a42b980d2))) (q (q (w 0xbde074811e85eb 0x48218bc4b311b5 0xc8e031832189de 0xcce001800901a1) (w 0x23b219bc4b10fad 0xd4c4404339894e 0xda60f686fa86cf 0xdc629e809f0de1)) (q (w 0x12842f681b501c9 0x125444040e58a5e 0xde611589d886eb 0x17f21c1c08901a1) (w 0x101c39f438d886e 0x7cc1c442e585ca 0x1324238850d0cae 0x13f429784cd102a)))))) (q (q (q (q (q (w 0xa440f9800e8743 0x20c44f281810cae 0x13f4352852f12a6 0x5ac32b43a58a52) (w 0x13243f184710612 0x1a94297816b874a 0x13f429686a10862 0x1ab4357852909f6)) (q (w 0xe041e4869c874b 0x117401b825b06fa 0x10bc21b869f066a 0x6bc50980e50bda) (w 0xcb44f284d10cae 0x254c19286f91062 0x1a9429783a50742 0x13b435084310d56))) (q (q (w 0x1044356852909fa 0x1abc4a386af0a5a 0x177c1a140378d5a 0x195c42d80e50bda) (w 0xd4437c883109a2 0x14b4352852f12a6 0xd82192c52909fa 0xc9440a806d086e)) (q (w 0xdc29484fd128e 0x1ab435786a10862 0x1b61e48428806f 0x13f427d803702d5) (w 0x1ab429785290a5a 0x1a8421886a50d5e 0x13a4109829c806f 0x12342488437031a)))) (q (q (q (w 0x1cec460869f01de 0x8ec3cd85170c52 0x195c122824105b2 0x13243f1833908e2) (w 0x1abc356852f102a 0xacc35084310d4a 0x1be428b416b806e 0x84e12282410f36)) (q (w 0x18f422e80b5019d 0x279430983e90776 0x13ec260800f0a32 0x78c0bc81f90302) (w 0x14bc23884cb098a 0x10c435286af0d5a 0x36a067c6770d42 0x1ab416cc4fb06e6))) (q (q (w 0x1a8421886a50d5e 0xc5c04281da864b 0x1be428b8291001e 0x84c12583250a4e) (w 0x132c0d881490d4a 0x10c454f852f036a 0x1abc01b86ad0d42 0x96c18d806c810b)) (q (w 0x1b629781db02ce 0x1a7405084370c55 0x184c036863d0dfe 0xc2428b839d0502) (w 0x1cec1a886f90d3e 0x6c41b186a50a4e 0x1a2429781b51062 0x1a842188a9f0596))))) (q (q (q (q (w 0xdc16d86290d5a 0xb6404286770d5e 0x1a8421881b1036a 0x1ab435786a5006e) (w 0x98c00789b480db 0x5e40fc84fb13ca 0x132c262827f09a2 0x1b432b8471019e)) (q (w 0x1abc356852f0426 0xdc35084310d4a 0x2161de842880db 0x195c163816b0d11) (w 0x1b4264833908e2 0x14bc3508431006e 0x40a01bc6af0d5a 0x2a0c08a81d503a2))) (q (q (w 0x242a036c23b0482 0xec2067c37d0702 0x16d4171829b049a 0x17142e0859f0aa6) (w 0x1b433e80cf103e 0x78c35b893f001e 0x3bc11d84110566 0xf3c2a2862f0d82)) (q (w 0x1232036c2410a2e 0xd5c0368013086e 0x145c4f188c10612 0xe1439587710482) (w 0x149c55a83390e76 0x1abc26686cd0a52 0x132423887e3102a 0x15142a186d10a5e)))) (q (q (q (w 0xd32036c6ad006e 0x1dc41848437035e 0x1b427e84fb09e2 0x205426487e308e2) (w 0x1abc356852f099a 0x15142a186d10d9a 0x10dc509406d806e 0x14644f283e8819f)) (q (w 0x132c0fc8181001e 0x1caa081c52f08e2 0xb2c187862f0a06 0x131c4a986cf0916) (w 0x1ab4297846f08ca 0x150c36886cd0d5e 0x190c35b806d06c6 0x5ae01b85450c0e))) (q (q (w 0x14bc0b580e50995 0x10a42a186d10d5e 0x14a20b5c0370a8a 0x1abc3568a2d0426) (w 0x1b401b85450d9a 0x9ac15e86ce83a3 0x190c131845d0cfa 0x40c30c83bd0776)) (q (w 0x13ec260800f0a32 0x13140bc81f90302 0x1b3429784710996 0x40e2a285430da2) (w 0x1b3c00884491331 0x1f2c03a82b906ba 0x55c2f185490e42 0x28e43bd85650ad2)))))))) (q (q (q (q (q (q (q (w 0xd8c32d86cb0a5e 0x44a008c31f00ca 0xf2438f8395011e 0xc540998011015a) (w 0x130400786f9105e 0x6dc0f9852d12a6 0x13b429781e3036a 0x1b0430384f10da6)) (q (w 0x1dc40b58643084e 0x13ec1b981d10206 0x1b4403686ad0d5e 0xdc2a286cd0a86) (w 0x23e47a87868023 0xdcc008883112a6 0x1b44366852f09f6 0x1b408187710a86))) (q (q (w 0x15140e886ad0d5e 0x2840674011806e 0x1be4316872b0852 0x1c540da82cb153e) (w 0x1dc400885290a4e 0x1b4403681d10206 0xdc2a285430d9a 0x4635786ad0a5e)) (q (w 0xde10f80e90e65 0x1abc3508543156d 0x1264218406d8022 0x46357801100da) (w 0x13f428b82410a55 0x286322864a80db 0x33e05b85bb0f89 0x23f2081c1cd0981)))) (q (q (q (w 0xa52089c00b000e 0x1b120b5c0650ec6 0x21fa0e8c6bb0702 0x79430c41d59272) (w 0x12bc008853083f3 0x3040b54011872e 0x84e416838e82d7 0x254a125c73b0a55)) (q (w 0xd242e1424d8932 0x7cc473426b891a 0xfdc4ba41f38966 0x91411d84e88503) (w 0xaf613b89c88573 0x271c15e85ad05d9 0x208216cc153057e 0xb6e0ca82c103de))) (q (q (w 0xfa2171c2850829 0xc440ed4317801e 0x77400d81da8637 0x6e44a381d48037) (w 0x2a344ba431f835e 0x2914339807c864b 0xff404c8390865b 0x6c44744099873a)) (q (w 0xd4619a835c8673 0xbc41778181005d 0xd5e3dc8010805f 0x166a1b0c4ab05d9) (w 0x5a447589d7071a 0xe360cf81670bfe 0xe3416382cb009d 0x904130438d82be))))) (q (q (q (q (w 0x57c36d89c1009e 0x1aa41c68918871f 0x17fa1c6c38f0582 0xa5a1c7c38d02ce) (w 0x25c2cd80fd01ee 0x5a421b8167071e 0xaac0ca838d13ae 0x27a207bc38d032a)) (q (w 0x27043a3859b033e 0xe340af86db01ee 0x165a07bc167071e 0x6d402740fd886e) (w 0x12dc12081db1276 0x3dc4028692852f 0x9f402740f78022 0x5f4027427384e6))) (q (q (w 0x64302809082fb 0x10c154409181ee 0x640488147033a 0x90407b825904b6) (w 0x3dc12d817d0e06 0xa5c155401984e6 0x96c12c8019032a 0x24612f801981ee)) (q (w 0x1e7408982c70139 0x166c02184b70db6 0xac4048815f02ce 0x42048c0f706f2) (w 0x97425b81db080a 0xde436d80910446 0x10c024409181ee 0xabc25b825d03c2)))) (q (q (q (w 0x67c07b80910556 0x32c066859a8093 0xde4044859a8123 0x22607b84b7033e) (w 0x3f444683590145 0x12442f808901ee 0x271c008409d8032 0x97c36d809d1382)) (q (w 0x100c4cd409d8032 0x2740af8011138e 0x6600c80490112 0x126008831d12e5) (w 0x9ec45f813905e5 0x27613882d88113 0x7bc0ca82c104ad 0x202051c52f138e))) (q (q (w 0xc618480310656 0x3de1cc81830e2d 0x287207ec0690a95 0x18c3bd4113831a) (w 0x59e25b894a8273 0x1c0a0bec5e509ad 0x9641b7899704ba 0x106407d811683b7)) (q (w 0x1fe03f864f059a 0x1ec16684190c81 0x1ee102807f025e 0x190c35b81cf0c31) (w 0x2144108407f8d9e 0x15040e884d881f7 0x16d446a89ab013e 0x15942b3818d0bc6)))))) (q (q (q (q (q (w 0x1a4448781210642 0x4b434884c1125a 0xf3c07d82c5117e 0x10a204fc1e309da) (w 0x265c0c5809f00f6 0xcbc28a89e505fa 0xd9405e812c80f7 0x1a445558959104a)) (q (w 0x1e94003409f8596 0x250c4fd843700f6 0x2b41168215065e 0x7c00a80cd04ba) (w 0x9640ed87810a5e 0xdbc06382ff0152 0x1a00ac2230456 0x141c239846b144e))) (q (q (w 0x8b400a85170a32 0xbfc12c87810a5e 0x192200ac22306de 0x190c0088541001a) (w 0xf140c185f280f7 0x246c1d987a512b2 0x442b3800d0b6a 0x88c187807b1472)) (q (w 0x9640638781015a 0x1ee11680cd086e 0x1504008800d0dc9 0x3435d40bd8d9e) (w 0x1ec35b85410022 0x8b406680c7017a 0xdbc0ed84c10a5e 0x18844ca809a80f7)))) (q (q (q (w 0x1b5c32681450d7e 0x1cec1c281008137 0x119448d887710b6 0x117c4a1846d137e) (w 0x14bc3c0801500f6 0x97412c82230456 0x77c00ac36f003e 0x1e8423e852680f7)) (q (w 0x103a05ec4090816 0x148c1c982af0912 0x2f605e89e3127e 0x24fc28f83ff1101) (w 0x14b442c852a81f7 0x2f415182a701f6 0x8ac116853100f6 0x5406680c704b2))) (q (q (w 0xa84176401586de 0x246a03dc40503b2 0x178c46340bd92b2 0x4843f38565079e) (w 0x1b04303838100c6 0x190c36986b70c32 0xf340f2860881f7 0x192430e86c50d76)) (q (w 0x275407d83710a82 0x2b410a84c1017a 0x334116800d002a 0x443c0807b018e) (w 0x96412e836f132e 0xd9a006c22b0446 0x66447440158692 0xcb423884370be6))))) (q (q (q (q (w 0x1eec03e407b93f6 0x12644408437067e 0x3411681a31426 0x34205ec2590f02) (w 0x1ea063c86907ca 0x1e04111822d017a 0xe5203dc00d04b2 0x68c44040bd873e)) (q (w 0x31c4c2834b06aa 0x26cc2f940038006 0x14642968877093e 0x88c001851709f6) (w 0x8b4115800d0f02 0x68c1ba40c784b2 0xc28b80c70a3e 0x34115822d10ae))) (q (q (w 0x1ec48d82590f02 0x3619f88808007 0x4203dc07b1235 0xe001807b058a) (w 0x1ee54d89a30da1 0x31e13f847113f5 0x27ea07dc9f10949 0x3ec131411788a6)) (q (w 0x8b42f9827f018e 0xbe2063c0030446 0x248207dc22d04f6 0x22840dc89d5013e) (w 0x524111822d01f6 0x28c00782c102a2 0x28e21c891a813f 0x27c051827b12e5)))) (q (q (q (w 0xcc40018692813f 0x1d042f982770f46 0x28e04f8223058a 0x241406340fb92e6) (w 0x28c07d850904f6 0x57c242409f813e 0x113c0a3409d813a 0x12143bf82bf0346)) (q (w 0x28e13d8509120a 0x634018805f1521 0x4b417e89db00ba 0x27e41f480d10666) (w 0xc641de84f30586 0x5e44fd888b0a2a 0x28c0a5817f02ca 0x55c40c80890982))) (q (q (w 0x2740078261015a 0x28a428489050e86 0x1972018c27b013e 0x1d24227859b0a82) (w 0x206401882c50d22 0xc604f827b04c2 0x113c32e853d0b8d 0x206413080310e92)) (q (w 0xb144b9405d813e 0xb7202ec03100ba 0x221a04ec27704e2 0x17404f809d0582) (w 0x21ec00940318062 0x9dc234405d8a5e 0x108204fc1f502be 0x1a4c24585f51562))))))) (q (q (q (q (q (q (w 0x1284294852d074e 0x1b7c29781ef05aa 0x1d3c34940a38a7a 0x31e15e89a904e2) (w 0x28c063809f050d 0x31e4b980a38a7a 0x1e404740fb8982 0x1e7448d8831099a)) (q (w 0x218c4bb82f3037a 0x7bc29780c704f6 0x245c0d586b6811f 0x17c1b18079025a) (w 0x4bc26687f4825f 0x163c39082bb042a 0x17c17b85650ad2 0x1b5c31786430d9e))) (q (q (w 0xbcc22a81bd0f3a 0x9ec43189770af6 0x23c34781ef0a5e 0x4be349808f8062) (w 0x25cc02bc2d500ad 0x129c06b889e828b 0x25cc02482d50916 0x1df44cf40498a5e)) (q (w 0x4bc0f781510a5e 0x23e097849d011e 0xae420088910129 0x1f3c30c40958a5e) (w 0x123c0d0818d022a 0x190c35b8095086e 0xacc347852f084e 0x27bc54182cf0c5e)))) (q (q (q (w 0x1dc4138823b04c2 0x2560478031013e 0x2544b980851039 0xb4411d824504c2) (w 0x23c04f877104e2 0x14a427e8768810b 0x246a04ac6d11236 0x1d3c04a40d78a52)) (q (w 0x27c3b88271010a 0x9e43b84085811e 0x23c29781fd008a 0xb240618484808b) (w 0x11448d869304f6 0x324066812d0cba 0x23c21480cb077a 0x25ca022c0310d9a))) (q (q (w 0x91409680d9103a 0x7f43a78599059e 0x56c3b7409584e2 0xd7c367830b054a) (w 0x25436889a302da 0x11421386b700ca 0xa542b4854f0e42 0x9c404284970c0e)) (q (w 0x2b4047809f0ee2 0xf3c40e40458c86 0x1adc187897301da 0x7740358147044a) (w 0x15942c7829d031a 0x91436780e90fbe 0x115431786190566 0x4ac2cc842b05da))))) (q (q (q (q (w 0x190c02281fb0252 0x9c4018868f0a5e 0x2b4047809f0ee2 0x22a429d86d4808b) (w 0x1b44541824508c6 0x70c2ab82f305de 0x27c3b882710d9a 0x26743b4406b811e)) (q (w 0x984529823f0da2 0x1dc4138806b008a 0x174a022c08f013e 0x26744a084370146) (w 0x294c11f823b044e 0x14bc131826111f6 0x1ae1388045011e 0x246a042c0c70089))) (q (q (w 0x364014409583fa 0x25406184fd077a 0x1ac13882e9010a 0x30e29b86e88053) (w 0x207406c85370aa9 0x1ac0228031010a 0xbb412282cf0b32 0x31a065c2710052)) (q (w 0x91406583bd103a 0x9c4022802905da 0xd5454b402980d6 0x10a424884ad0606) (w 0x10c05181d3008e 0x3640a382b50716 0x11404787070192 0x11540fe8a0700d6)))) (q (q (q (w 0x27bc11381690a5e 0x35a063c2710052 0xe0c00f845f0906 0x281c0a9846301a2) (w 0x31c4f7823f03fa 0x5a4297845500d6 0x46200fc2710052 0xe2c0218669007a)) (q (w 0xad40a380a308f2 0xf0c1de80cd0ede 0x31c096801f084e 0x281c0fe81fb047a) (w 0x5a422a89ef08c6 0x52c022806b0052 0x21200fc27102a6 0x2a0c12284631152))) (q (q (w 0x7c2ab82f305de 0x23c0e1815304e2 0x9ec4828484803f 0x27c24240298a12) (w 0x3ec284827b120a 0x7c022808f0386 0x14bc254891a803f 0x9ec2848905090a)) (q (w 0x5e40168978807b 0xd02022c02b0087 0x190c36085050e4e 0x1a3c30c86b70c5e) (w 0x18cc37f861c80d7 0x150432486bb0d8a 0x204206836300d6 0x138c40381bf0902)))))) (q (q (q (q (q (w 0x24fc0c480ff132e 0xccc068812d038e 0x24c1de84f11422 0x28a41318979042a) (w 0xbcc164801f001e 0x11417682d70566 0x142448284850d22 0x1ae01e827b0062)) (q (w 0xc442908217056d 0x114176806b1152 0x121401e86910056 0x14244828031003e) (w 0x1c841a8402b84f6 0xa5443185690bda 0x4b430389a305a6 0x52413d852f104a))) (q (q (w 0x2dc26080690da2 0x186432184270d6e 0x1b5a01ec01f001e 0xbb431782d5018a) (w 0x2dc01e81ff04da 0x109c32186b700d2 0x3c30c827b0982 0x116018868f003e)) (q (w 0x3c414d80a50b29 0x1a3c02286c10c86 0x116018801f0982 0x203c208852d1235) (w 0x17b42b283350eae 0x190c0dc852f150a 0xc400f84c10d1e 0x1ae01582b310c6)))) (q (q (q (w 0x7fc035803d0d81 0xf601582b310c6 0x1ae30386f70271 0x6f415b8755022d) (w 0x7fc17682d50362 0x1b4401884c100d6 0x55c00f81490fee 0x85413080ad04be)) (q (w 0x9ec015803d008a 0x154417b403d8c86 0x190c15d859500d2 0x2a7c31787f7042a) (w 0x5c17686d705a6 0x1304347803d0402 0x52413d801f0062 0x26bc04d403d8056))) (q (q (w 0x4b41c4820309e6 0x5c17682d3153e 0x524007852f0402 0x130401e83570a6e) (w 0xac13d8031003e 0x1b142d3857e808b 0x18c20c8157039a 0x14b4304812d12f2)) (q (w 0x78c0dc81ff128e 0x246c34a82d510c6 0xd5c2a0800f008a 0xc400f84c1007a) (w 0x382015c02b04f6 0xae01e802b008a 0xf616a84a10a59 0xf5a022c02b0d25))))) (q (q (q (q (w 0x25ca040c10d086a 0x1140408771002e 0x512042c0310056 0x1fc042809d0402) (w 0x3c1e886cd008a 0xac3b38069084e 0x122042c01f0982 0xcc12f408f8416)) (q (w 0x1e3c159829b042a 0x2743b8883f05da 0x3c4022820b011e 0x1b0454285650b1e) (w 0x1a3c0158767010a 0xce018801f0982 0x1e8c09682d712e5 0x3c022877102de))) (q (q (w 0xce00f802b0066 0x21401982010091 0x122019c0450056 0x1264b9820100ae) (w 0x3b418780810dcd 0xfb421381230d7a 0x18d4074800f0c3e 0x27424287a305ae)) (q (w 0x25cc02286df0092 0xcc29e86970ece 0x15e0158031003e 0x13dc214805d0f2d) (w 0xe640f38373042e 0x1e8c16b812d040e 0x12140b7800f12e6 0x14f436f8049013a)))) (q (q (q (w 0xac00f80310066 0x1dea015c057008a 0x55c0568767121e 0x82c11f825f04c2) (w 0x1664348896f03c6 0xac13884c105a2 0x10dc0264033803e 0x21a421e849b08ca)) (q (w 0x52c2978171077a 0x50a022c153029e 0x33c35f40498296 0x5c43798045079e) (w 0x1b2432682470092 0x3c29b89730c42 0xcc01582710296 0x2502022c031003e))) (q (q (w 0x10dc09f804d0986 0x14bc0248a450a2a 0x25cc138814f0296 0x7c0158045017e) (w 0x1932022c0330062 0x55c05681e31462 0x97c13089410a6e 0x130405f823f048a)) (q (w 0x1260158271003e 0x26c1e7853700fd 0x1244b98a45103a 0x11421382710982) (w 0xcc00f800f0056 0xce00f84c100d2 0x1d9c3218691154d 0x109c21040338066))))))))) (q (q (q (q (q (q (q (q (w 0x6b424f893f13c6 0x13f427585290a56 0x3c349891b05a2 0xcc0158271003e) (w 0x22fc1628088803f 0x18c408584948057 0x1161628a171092 0x1b4437b877b0c85)) (q (w 0xb540ff88628093 0x1c4e2897880af 0x181c29e860a800f 0x161409483608103) (w 0x151a042c271059e 0x88c13880311002 0xc13140318b32 0x22613d8a290007))) (q (q (w 0x92a047c14f1279 0x97a049c2ff09f6 0xdc400840038006 0x7e00f80108137) (w 0x24da04ec4f109c9 0xc1c049409f896a 0x1be19d806e8127 0x8ca051c28b0951)) (q (w 0x6d418f40a58966 0x2fe2578822816f 0x12fa062c27514fd 0x26427440c788ca) (w 0x26616282ad0f4e 0x14ac16582c7137d 0xce01988108197 0x2a42066c01f06d5)))) (q (q (q (w 0x4c29340cf831a 0x34622284430dba 0x35e162874101bd 0x14bc02d898f0015) (w 0xe240ab80028017 0x13040f188a3039a 0x9ec16a897705da 0x16e0a4814f019a)) (q (w 0x15fc2d789a3122d 0x33448e805700b6 0x10a06fc4470a82 0x10e0a580cd04f6) (w 0x2b439f83cf0765 0x33413d826312f2 0x5e40eb820e81db 0x9ec00189590a62))) (q (q (w 0x3143b840fb819a 0x130437b81cc81ff 0x3ec076815702be 0x16c42d585810b6a) (w 0x7c18789a3122e 0x150422380ff0296 0x1e2c1e240ed819a 0x4ac4ac807f079e)) (q (w 0x3fc0a580ed040a 0xeb42a080cd04f6 0x10c003407f888e 0xac17985011146) (w 0x9ec284890500fe 0x37c48e8447019a 0x7340af84c0800f 0x43203fc15705be))))) (q (q (q (q (w 0x33413d846d1422 0xa601480cc81bf 0x10a076c01f1001 0x140401480fb81be) (w 0x1b3a08ac2f3021b 0x1e003854101da 0x8140fd80310ee1 0x246c303895900ae)) (q (w 0x1504066827b00e2 0x5e422b82f480e3 0x2564064871907c6 0xc00f891b0d6e) (w 0x150403880cd04f6 0x112c189813680e3 0x86c1108039089a 0x1b4c06e84bd0352))) (q (q (w 0xc4400e815700fe 0x27b4130825f0d9e 0x1dc410a817301be 0xacc16a829b053a) (w 0x142448288630b32 0x1a3c48d80cd04f6 0x10c07f401d8a82 0x16a01cc801019a)) (q (w 0xf8400e80391002 0x159c2b4858f0baa 0x190c17b80e90aca 0x7c48d868f0d6e) (w 0x41c00380710a82 0xd5c08686d6800f 0x9ec003802b05e6 0x1e29a8541019a)))) (q (q (q (w 0x25dc02b890f0981 0x7da00ec0cd04f6 0x1943368607096e 0xe602f864300d2) (w 0xe401480ed0189 0x150436b80cd003a 0x9ec08a401d8a6a 0x740034039819a)) (q (w 0x7c07e8648800f 0x10e17281c6803b 0x201c44a8013127d 0x14c4197804308f6) (w 0x25e4278873f1422 0x9ec284890504c6 0x33c0064043819a 0x241443480910c92))) (q (q (w 0x2b4066827b0a12 0xc3c3b98648801b 0x361e7800d0d76 0x102417e81a50a71) (w 0x18041f48009012e 0x34130802110ca 0x13ec29085231116 0x22a4188816302fe)) (q (w 0x9ec30e804302ae 0x7c4ba84c1003a 0x3ec43180df0dca 0xa6a006c0cd0052) (w 0xc3c2c786bb02b2 0x2a6c17b88130aca 0x4ac324892b0c12 0x1b9443182b3001a)))))) (q (q (q (q (q (w 0x9ec01480df01f6 0x1a5400e8107019a 0xe22006c0070da2 0xbb41b289471002) (w 0x340a482d500ae 0x7c066827b12ea 0x52c40080c4801b 0x36066801f001a)) (q (w 0x2aac073811f0c91 0x15fc2a8803101ae 0x13040f18179039a 0xc00c895902ae) (w 0x33413d801d001a 0x7bc0814003800e 0xc48d400783c6 0xd5c01c891a8007))) (q (q (w 0x9ec001800d8056 0x9ec0064003819a 0x266c275400d819a 0x66066827b09fa) (w 0xd1c01d800100a9 0x157c2d7807306ba 0x15fc000c0b3015e 0x15ec00384c10092)) (q (w 0x78c0bc8029034e 0x186432182ed00ca 0x49c16b86071346 0x196c31781ad0032) (w 0x9ec2a0891b0d62 0x340ab8003019a 0x15fc0008a30803b 0x69c2bd80070982)))) (q (q (q (w 0xbb40f181790052 0xdb4032801905ae 0x192430486d11236 0x198409381290c3a) (w 0x3400e86330d66 0xc066827b02ae 0xbb41b289468003 0xb544bb805712f2)) (q (w 0x22413d814f0292 0x3640214007819a 0x98c4bc80290e7e 0x224003803904f6) (w 0xdec3174007819a 0xc0038085001b 0x25d4000891b003e 0x31a000c033003e))) (q (q (w 0x50427440038962 0x133404684c8800f 0x661a6849b04d6 0x14bc2ba8a471041) (w 0x2d451c401d833a 0x282c3e68a0c8043 0x2c0cb801a8053 0x28c008402b8a5e)) (q (w 0x642e1849d0016 0x109c48d852f131e 0x28c4b9403192e6 0xce29780111236) (w 0x298c40381bd0be5 0x6405f40398ea6 0xe41db87c28033 0x34402e84f1013a))))) (q (q (q (q (w 0x1a4c21384d30062 0x134c068852f0032 0x7200cc031084e 0x46a00ec1010826) (w 0x25ca018c0a90266 0x6402e84df0196 0x7141f180308073 0x12c1a182fd0606)) (q (w 0x6dc21a85ed003a 0x239c16d81f303e2 0x8bc4df84270a5e 0x17400c84df045a) (w 0xc200ec039055e 0x11d41a789cd04ca 0xf6c1ef84a30692 0xa4428b851510d2))) (q (q (w 0x2622018c4270a5e 0x7042668491007e 0xc448d8201093a 0x10fc213852f086a) (w 0x32c116822f137e 0x740078039055e 0x66c02e801909be 0x4200ec019137e)) (q (w 0x26fc00e80318582 0xc4155401d8032 0x644df801d0336 0x7bc21a802a803b) (w 0x109c0008019137e 0x1b0429b86c88057 0xe647885668063 0x1ba4343823502ba)))) (q (q (q (w 0x247c01c830c8077 0xec29b86cf0d1e 0x127410084cb08c2 0x429780691236) (w 0x130421a84271262 0x644df842f0056 0x26fc02e803d003a 0x6ec4d1401d8032)) (q (w 0x74008402b86ba 0xe61ed8134803b 0x201c01c87c110e1 0x6421f805d09e2) (w 0xb5c1264039803a 0xee10380f705c2 0x22d201ec0330039 0xec27b818706e6))) (q (q (w 0xf407b87971222 0x81c00c843f00ba 0x5ea01dc011003a 0x17c01fc7670052) (w 0x244406d897f031a 0x28c02e84271096 0x3c17580ab0a5e 0xa2417682b30032)) (q (w 0x4400e82070076 0xe4349801d0066 0xb440084019807a 0x1744b984f90a56) (w 0x614036401d8032 0xce00c805d0c62 0x13a41db8a510021 0xe600e801909ea))))))) (q (q (q (q (q (q (w 0x294c232891f0981 0x159c2a6891b04aa 0x186405a80110dfa 0x1a3c33e856b0a2a) (w 0x85411482270472 0x7427a80330072 0x6421386430d82 0x10bc521875a803b)) (q (w 0x1d6415c84e505da 0xb8c34383b708c2 0x14dc00c803314a2 0x14aa01cc01d0a82) (w 0xe201dc6f5050e 0x1bf42b682850bb6 0x1a1c3108699016a 0x52c02e803b0066))) (q (q (w 0x7429e85370032 0x13d427c86f48073 0x24c401c86c8807b 0x29441db83e3113a) (w 0x14f401e803b0066 0x52c02e84270a6e 0x7c008801d0032 0x7618783ae8033)) (q (w 0x1b9200fc3e510e5 0x6344e940338326 0x19c0f681928073 0xf602386268077) (w 0x472021ca0b01d5 0x17343cf40478412 0x15342b2858f04a2 0x1e5448140498ace)))) (q (q (q (w 0x1562f1858f0f3e 0x1600284131099 0xab41578229005d 0x25741a9833680af) (w 0x19f4399864280b7 0x19615f88de80bb 0x1942f9802d12d9 0x1c5a016c4f10132)) (q (w 0x18c324406d849a 0x7e432140718c12 0x181c36086d30d6e 0x21600c853080ff) (w 0x13cc1e380070a2d 0x1bf2003c019070e 0x940304089816a 0x18605a8322804b))) (q (q (w 0x19e2046c09b0da5 0x29c40174091895e 0x21fc0228948812f 0x116000819f02ce) (w 0x250a04dc2c5139d 0xc2204ec18302f2 0x1872003c869000e 0x14f42a0861f0d22)) (q (w 0x192051c5370c42 0x7d40f780d7033e 0xb1402240658136 0xb1419288d8808b) (w 0x141fc88008137 0x11421b809b027a 0x67c08582ab11d6 0xb1400087a711b2))))) (q (q (q (q (w 0x7d406b894900ca 0x160fa80d71306 0x14176819f03a9 0x1603282c50002) (w 0x1940028195011d 0x1ac32140058002 0x1162608541123e 0x1c4341813b0679)) (q (w 0x1862022c4c1008a 0x66c04740658146 0x1e24176406b8002 0x1c540d784f1011f) (w 0x168a04dc2c50002 0x417782f1016e 0x23a051c14f058a 0x43f78a6306ca))) (q (q (w 0x192a047c149058a 0x17429e86850e66 0x39c155821500bb 0x15c0178267051a) (w 0xb143a08a6b05de 0x15e000806b029e 0x29ac02e8215110d 0x41468267058a)) (q (w 0x190c031892e80bb 0x85429e867d0c0e 0x29ac02e80e70e8a 0x15c09580050982) (w 0x1bb202ec00104ce 0x63451083690cc6 0x15341f082ab1446 0x1f442b38569042a)))) (q (q (q (w 0x182c06080630242 0xa3402e86850c96 0x3c1628a6b04ce 0x4ac00280010982) (w 0x137c249405d80ae 0x6e43f78529092a 0x1743a18959035e 0x1ac1628057024e)) (q (w 0x23c085812c80af 0x144ac801703fe 0x15c04d87b70146 0x13c4180401780d6) (w 0x1ac02b80170526 0x5e000814f0292 0x29d43cc84830059 0xb143a08001128e))) (q (q (w 0x112016c691002e 0x42c04e8745042a 0x14641f4812d064e 0xe9c00281110d22) (w 0x8140c681830302 0xbc00b80d712da 0x1d04016800110fe 0x1452017c4fd058a)) (q (w 0x35c4b681810306 0x24fa022c017005e 0x11601780450472 0x15e1d4808b014d) (w 0x25b202ec2850491 0x15c02e80d7043a 0xab415580970216 0xb143a0802f008a)))))) (q (q (q (q (q (w 0xc8c321402f802e 0xc8c07040458c0e 0x15c2a0860880af 0x21e443f818d008a) (w 0x1a4400084c1058a 0xb400080050222 0x35c4b6820503c6 0xbe00b802f10f2)) (q (w 0x19f4303803b0da1 0xee03d866d0d9e 0x21fc0ea84ab12b1 0xa3a022c2c50002) (w 0x2a442b3818d0a9a 0x1a4a02bc15d0242 0x8a404c405d805e 0x4088406b89f2))) (q (q (w 0x94c13780a08117 0x16e42b6858b0042 0x1ddc0ae830f0766 0xf4402e84c1002e) (w 0x22c0028a6b005e 0x15e03480568043 0xb14010861b0c1e 0x8604580050982)) (q (w 0xf44260820d0c75 0x1844017800514d6 0x8600080210d02 0x22e1028a550d25) (w 0x174105896105d9 0x5c162808b01ae 0x1b1a02ec021005e 0x1f92045c60b03ca)))) (q (q (q (w 0x185c2fd88cb00c6 0x23c29e808a811f 0x1044023407f80fe 0x22e0178766808f) (w 0x25640bc8183013d 0x35c4008435020a 0x232035c01700d6 0x84535806b00fe)) (q (w 0x430a802f07a2 0x17404580050982 0xbc02e812d0866 0x168c4b086928043) (w 0x84177802f0002 0x1433c4021858a 0xb4349402f8042 0x14255800110fe))) (q (q (w 0x1744177812b12b2 0xb601082c5002e 0xefc2e7896b0859 0x243c01d88f30822) (w 0x12d423f87ef00f6 0x83c0c1802d031a 0x1400084c114d6 0xbbc095895903c6)) (q (w 0x8416280170ba2 0xbc257802f01ce 0x1a0c03883d8805b 0x63426080010a82) (w 0x304191402f9092 0x24b4017867d0c0e 0x6340f184c10002 0x8fc4b7402f9092))))) (q (q (q (q (w 0x21243a2802f068a 0x2564177812b005a 0x1400b80210ba2 0x1653582c50e82) (w 0x1a0c30480670065 0x8606186ce802f 0xb630685370c0d 0xbe00882c102e9)) (q (w 0x1a1a019c0650021 0x44000867d0a6e 0x174060893080bb 0x1ae22283b480cb) (w 0x93a03fc0691261 0xf842a687050ff2 0x87c14c85930b22 0x18ba045c15d0022))) (q (q (w 0x1dea047c6370a6e 0x225a04bc033016a 0x58404780e90f9a 0x17400882bf059e) (w 0xb4416e40998566 0x1204dc01105aa 0x1d9a04fc011010a 0x15043b840a180d2)) (q (w 0x1504038404f809e 0x18e49680630c0e 0x440ff8205009d 0xbc416a804e80e3) (w 0x28e48d8011129a 0x222053c0e91259 0x22605a80f10092 0x44213892d0a26)))) (q (q (q (w 0x22604480108157 0x245c0f481e30fb5 0x160439085d7039a 0x2be0ae85b90b6e) (w 0x123424783350225 0xc3c05783b28167 0x2fe239804e816f 0x294407a87ad0611)) (q (w 0xa1402740c38d22 0xcbc24f85f0818b 0x13f428a85290a56 0x31e008828505a2) (w 0x7a2064c3271285 0x250a065c5870bae 0x574010807d0f52 0x44348805d02ae))) (q (q (w 0x33e09c8930819b 0x1682068c0110d22 0xbb421c8437056e 0xc2428684f3073e) (w 0x1274418895d0996 0x3cc06181550402 0x1a4425781c310d2 0x204206bc4450022)) (q (w 0x10e421b82ed056e 0x5542798201093a 0x143423880c30612 0x1a440e1846f08ca) (w 0x42061c011088a 0xf9a06cc4af13fa 0x24c402e836300d2 0x554515802114d6)))))))) (q (q (q (q (q (w 0x1a60088691048a 0x44145828502a9 0x82c067802c81b7 0x29ac176806503c6) (w 0x1f4010815d01ae 0x17406180d901b6 0x133a06ec0110d22 0x9140aa820700d2)) (q (w 0x12bc06180d901ba 0x1a606b80110d22 0x2ec01680cd01a1 0x12fc01981e30416) (w 0x143c1d1850b07ca 0x12bc06b8a6b00d2 0x1114008869100ba 0x70c18b881080d3))) (q (q (w 0x2ee034830305fa 0x1f4010815d019d 0x78c105802d00ba 0x36c535806505da) (w 0x91405d80110d22 0x634030893080cb 0x1c64019805d002a 0x243c04b40158992)) (q (w 0x70c007893100fb 0x840ae881100ba 0x44348805d08ca 0x82c0168065002a) (w 0x13d412282ed03c6 0x1a4425780db02aa 0x56034849b0022 0x14341a4878705d9)))) (q (q (q (w 0x12bc10080d90262 0x1f52032c3030022 0x126c032801508e2 0x5600884af00d2) (w 0x196257807f016d 0x1a4400a80db0a29 0x19402e40698022 0x5406d8a450042)) (q (w 0x1961e780110d22 0x134498802f00ad 0x10dc02e84af0386 0x11c4522802109a6) (w 0x4434880db00d2 0x2042017c49b002a 0x21a4017808d0032 0x1a4220806514d6))) (q (q (w 0x204400c8316805f 0xb403380ae80af 0xfa41c084ff003a 0x8402e84af14d6) (w 0x20ec018808d079e 0x11bc1818057086e 0x36c52281c300d2 0x760088691002a)) (q (w 0x15ac01980b51261 0x5406d805d003a 0x7601780110d22 0x21a41f283dd14d5) (w 0x1a4402e802f003a 0x145c03484410022 0x54008869101b6 0x80419c82ec803b))))) (q (q (q (q (w 0xd6a016c011003a 0x176453585af061e 0x10bc21b844b000e 0x124419a8349005a) (w 0x54421c82ed0362 0x36423084af1062 0x840ae895f06c6 0x7424e820112ba)) (q (w 0x1e008869100ba 0x642c588cd14d5 0x10dc22588110bb6 0x32c127402d885e) (w 0x540008041011a 0xcc0168aa502c2 0x1184010815d051a 0x1274100895d01b2))) (q (q (w 0x44348801d00ba 0x9aa00ac00704ce 0xb400a8a6b1082 0x1c133828d0066) (w 0x257c230802102ba 0x80424e80d912ba 0x12bc348805d003a 0x22428e40078022)) (q (w 0x243c496885d012e 0x8c18a826d0216 0x28c176852d0a1e 0x144c0a782d50602) (w 0x246c400892902ba 0x4400080071246 0xa2c062401581a6 0x224496401d8022)))) (q (q (w 0x5400e895901c6 0x1c491891b0a26 0x201a00ac0110002 0x2fc10940138026) (w 0xbb427082fb05aa 0xa3438c83e3155e 0x4c04680150066 0x1c48d88010022)) (w 0x2b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,1121528813870055600),(2,139102583791803),(3,16712081455),(5,1004422575752052904),(6,16107405340),(7,14966702233),(8,192),(9,9335174031210750623959),(10,75264340134132435507347503),(11,4868347812305910135883642096189487),(12,16309280983),(13,71939572589096243238879400),(14,136905305301164),(15,9187523509178924015769),(18,10035389090458142646279),(20,65892212823396703455666190),(21,1504281447962853390),(25,1245208),(26,1139543212379611305),(27,34759827313132582266462237),(28,133056745267243),(29,72544035498902456233623639),(30,121510666264719),(31,74961444434278442821042190),(33,981886983817388059),(34,626470808745795557088709394576),(35,8153870753227769856022),(36,710635919714376543991970873366),(38,8781713152855103619244),(39,131953476337832),(42,8458391268877788209022059355234330),(45,1121528813870227632),(46,2064438),(48,16624501118824501580341265),(49,131951059394575),(53,134702188298408),(54,9335137996365880688828),(55,9335070435223100817563),(56,131953476378769),(61,16107307089),(62,45944494055373507928571935),(64,16644177936),(65,1139541562776838349),(66,16309403863),(69,396175572988935136157586808874),(70,1982578),(71,16912711708),(72,16174661785),(73,1139547609620979900),(74,138551418560687),(76,9298010292987808178201),(77,139104865460392),(78,127006882013353),(79,139104530317499),(80,16643383311),(82,72846377850447738093035690),(83,131945354993691),(85,594278624404318695983472369689),(89,71939794148130726275833870),(94,1103514964244193426),(99,1139547610224992437),(100,1044962121707233446),(106,1139543212849332400),(109,138555176722604),(113,16107651130),(114,1139533315969523885),(121,1121528812863496361),(123,139104395853993),(124,1139535513248047272),(132,1121529364297031849),(146,1360181098864492558),(155,29922832695026112912244742),(170,138550546104488),(176,16912957498),(181,3210093795282249834513),(187,7017998479299053705291418459914246),(189,16644522042),(190,1896079222515712050),(214,1139516820946133137),(239,2064606),(245,1139543212178243760),(280,616566079062971041391935086764),(283,58337496888945382551404692),(295,11437499272096421175334),(320,121510733373615),(321,626472924439766858985140256938),(335,1071983720276607150),(348,133604757184693),(366,136351522848936),(368,139104395796656),(384,139104597057709),(395,8228225255655572308142),(397,42041886288400677170076260665316991146),(400,1771099123350428106766),(401,1771099123350428106769),(404,9187478466036227449016),(441,1085492868750647441),(447,284756435538809090376894529542),(460,139104395854000),(503,9335169527061703000269),(506,5132066196407472442726687203328169),(513,1103484724587069579),(530,1139532766213939354),(539,16242229475),(556,1117025211692515505),(563,1085497268072218825),(605,16644784218),(607,9187564047075007463600),(608,1425454),(622,76473745672675222737191064),(624,8597218688323234226386),(648,75264524673640662379733168),(649,16107913306),(678,3449143),(680,3514655),(681,3547451),(687,3514641),(694,3547423),(704,3547439),(705,18136064262251954405949466),(722,16980418780),(727,3514703),(729,3514715),(741,3514721),(753,3416435),(762,1085498366912733360),(787,121510666264714),(789,9335137993064728445102),(790,626470506440711321818253205680),(808,15973785802),(810,12765561280206010277919),(823,1139544312226742453),(840,139104932995265),(841,2031856),(898,11142297321521979711530),(903,129754184671371),(910,1139543212849643722),(912,3481935),(924,1139516820342284448),(925,1139536064883155144),(926,71939498793112749145948328),(928,16980418748),(930,1139516821147631770),(935,1085473625686343855),(936,18136064257745605194104854),(939,3416411),(947,2031646),(950,16644489270),(955,16644882534),(960,16711983288),(962,1085498366644265136),(966,34758831188952051322503190),(971,139104597450972),(972,1139547611231699126),(975,11585073225236054728730),(998,1292566082363932698),(1002,8892402629997260972201),(1007,1288061931101593622),(1021,1288077325875011610),(1024,1892574),(1028,130857722011691),(1031,12765561280205473407007),(1047,1085498367919333575),(1058,1071983720075436198),(1059,130856716558539),(1064,139104395927753),(1076,1121521666105204940),(1081,1121523865061171353),(1088,133056746307754),(1098,76473745663678469782593736),(1099,10551803352778528759833),(1105,76473745663680668939780273),(1117,1288077325875011598),(1120,1026942225639629000),(1121,10551947485560669921311),(1128,1139547609419415733),(1146,114912589840528),(1153,111829918476942290041921591),(1159,9664061455),(1160,139104396050608),(1165,2064624),(1169,16107618358),(1171,1085464278964977830),(1172,16108011622),(1174,1966110),(1176,2064414),(1187,1139547611231781052),(1207,139104597450940),(1209,2064632),(1215,1071984816164249742),(1219,1071953480081793039),(1225,132507124932784),(1238,981870491076845706),(1241,9187528012779088347305),(1247,124806650757288),(1253,1121502422705234089),(1265,1139547609755197624),(1288,1139547611231748280),(1289,139104396001450),(1301,1121523315305357481),(1308,157233317142550),(1332,1139543209292456105),(1333,1753174),(1338,1139547611231740086),(1341,8707845099673485705391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1640691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x21a417685210a2d 0x110c250849f003a 0x1c48d8011002a 0x14640c1804e802b) (w 0x74434802191a2 0x246c22184a1093e 0x8448d4023800e 0x4dc0be4021803a)) (q (w 0x2e405882690b22 0x160c14d818f0322 0x3bc10f808b0ea2 0xba4162800d01c6) (w 0x57448d82b305ae 0x4400080071246 0x21c10c8136805b 0xdfc0bb84d909aa))) (q (q (w 0xac013805100a6 0x94033807500e6 0x1b2c32d86d10c0e 0x157c2d785cb085a) (w 0x15e42bf87570bc6 0x124c006818d0392 0x14b420888c1083a 0x1ec28a84ed005a)) (q (w 0x1c401981730306 0x31c1f183df009e 0x1e0401083cf10d2 0x248c0ae891b003a) (w 0x78c0088001000e 0x2a411b40258046 0x2f42708329003e 0x12c43484210612)))) (q (q (q (w 0x2204313834b0012 0xc040d7852d09f6 0x940a7815105aa 0x8c009808d086e) (w 0x444008929002a 0x2600385131236 0x1d5c19a880f01c5 0x6342b28881008a)) (q (w 0x1c448783210242 0x14a429684fd0822 0x24b405a891b0386 0x4400080071246) (w 0x272009c1e30066 0x8400584370776 0xb5416882c5009a 0x246c00880230026))) (q (q (w 0x3c29780070a26 0x2e00480190386 0x10c51c804901c5 0x2d448d82d7058a) (w 0x40038923125a 0xa0a009c0330022 0x2ac07180158336 0x2c00982ed003a)) (q (w 0x3c00c8033011a 0x449181c30012 0x26003891b0022 0xc0427880010029) (w 0x154444b892c8017 0x2c071824f0b12 0x14b40468419001a 0xcc18084a109e2))))) (q (q (q (q (w 0xbb4133828d003a 0x2004494815d1236 0x1c4918009084e 0x1092005c0110002) (w 0x21a41fa401380de 0x225421b40158f02 0x5417e849f0026 0xb4400e804f0f02)) (q (w 0x1c48d801105aa 0x4e00484271002 0x138400f807d1259 0x840d7888107f6) (w 0x1cec20b807107be 0x14a4296894709fa 0x1d0400581e30046 0x2004494815d0026))) (q (q (w 0x44918009084e 0x26003891b0022 0x1ec01d8541002d 0x1c0e181e303fe) (w 0x44000800914d6 0x99c01b892c8017 0x248c005801385da 0x14071800114d6)) (q (w 0xc04278808d0012 0x12842968419001a 0x1c48d801105aa 0x200407280128017) (w 0x248c20c800d0016 0x14071800114d6 0xb54250852d0012 0x4418084f1011a)))) (q (q (q (w 0x24b2005c0071236 0x240c2f485b30caa 0x104400585130702 0x13b4278852d011a) (w 0x248c16a83010942 0x14071800114d6 0x1c008891b0012 0xe0402380548017)) (q (w 0x230c2b280f10182 0x5653a88a28027 0x29ac49180131259 0x2400280e30002) (w 0x1c28980111236 0x15b4461892c8027 0x11840ae844b0bb6 0x1e645088929085e))) (q (q (w 0x144c009808d14ea 0x38c0008a6b1246 0x4448d8009000a 0x4e003800b003a) (w 0x15b405387fb1259 0x112c16b85db001a 0x10bc23082ed02ba 0x1e6450880151252)) (q (w 0x4535892314ea 0x246c004800501c6 0x1c005801d0022 0x18c0d6800c802b) (w 0x1407188bb0fbe 0x304005801d1236 0x29ac0038923125a 0x154400880010012)))))) (q (q (q (q (q (w 0x24b406082550b12 0x54046821f14d6 0x246c004800501c6 0x4400080071246) (w 0x248c494815d002b 0x5e00880070002 0x11b404982d1009d 0x211422d80830612)) (q (w 0x70c25a829f0016 0x540ab80110002 0x4c003891b002e 0x9623580c88047) (w 0xbb40498021062e 0x7400481c30022 0x200400a81570016 0x4c003891b002e))) (q (q (w 0x9426e85148027 0x4c07c8a2b08da 0x3c00a81570046 0x2c00e80171002) (w 0x44003891b0012 0x2441f540078386 0x25bc1d381c310a2 0xd404d84990a5a)) (q (w 0x1c4b980110d26 0x3c1e58a6a8013 0xc8c01980ad0182 0x1db40e1876700c2) (w 0x82c04081e30002 0x1c74228800903d6 0xd2c248818d00da 0x1d044b783a70612)))) (q (q (q (w 0x4401a809b0a5a 0x25cc3498499095e 0xe41ae400b800e 0x179c2c087210396) (w 0x119c1b181e30bd6 0xb74337800b0142 0x12643a081eb0402 0x25cc00880350136)) (q (w 0x26b2007c0070d26 0xbbc1e484270216 0x1440087450806 0x135410f837d02f6) (w 0x14b4000876d09ae 0x25bc121806b09da 0x80416e866f011a 0xd404d874103d6))) (q (q (w 0x2c41780090022 0x1a4c25789730932 0x2ca002c00f000e 0xd8c0508005085e) (w 0x7ac0f1800b08ce 0x4401a809b0e82 0x1a4c4b98499095e 0xfcc25d4005800e)) (q (w 0x1d143ab80e707fe 0x1c14035804d0af2 0x10440f18201040e 0x1d0429681eb12de) (w 0x44000876d0386 0x63400287770932 0x12bc38e83351426 0x2600389730d26))))) (q (q (q (q (w 0x4400482c50c55 0x1c4b986930386 0x18bc29e86348013 0x20241f9400b800e) (w 0x18b425d80ef053a 0x27c0bd843f0822 0x154c10382b3086e 0x112c2ec85b30bb6)) (q (w 0x12bc07c87d508c2 0x1db40ae86930932 0x1ddc004842f0002 0x25cc16b800b000a) (w 0x1242005c011000e 0x20447a8067024a 0x2c3cb84f706e6 0x118422585db0b02))) (q (q (w 0x81c07b87d505c2 0x25cc24c84af01f2 0x1db43bb815d0d26 0x10bc0088001000e) (w 0x140048437087e 0x7ac33784588017 0x2421f84370016 0x1a4c4b98499000a)) (q (w 0x352002c011000e 0x130434981fd0966 0x72003c011000a 0x4400380098d22) (w 0x1c06388d08017 0x272c027800b0e82 0x130400880070d22 0xd2c02c4007800a)))) (q (q (q (w 0x1244296810f00ee 0x12840ee81c10e1e 0x1c39c81ef032e 0x4400284c1096e) (w 0x17c014892c800f 0x12440c6851512fe 0xd2c39e80e30d26 0xacc18285f5082e)) (q (w 0xb1416882d705aa 0x148c00284c1096e 0x1c00882e70a4a 0x14544f189b28017) (w 0xb5c159803e801f 0x17c0088007058a 0xb4416a873d001e 0x44173800b0ca2))) (q (q (w 0x148c00284c1096e 0x18b43494013800e 0x1cf40078013002b 0x148c16882d50ca2) (w 0xb9c00284c1096e 0x4e00580070022 0xf200ac015000d 0x4c00284c10502)) (q (w 0x149453d4013831a 0x2c00284c1000e 0x1944007873c802f 0x12dc29182d105aa) (w 0x4417380050982 0x5a00ec00b000e 0x130425b801d108e 0x53416e4017800a))))))) (q (q (q (q (q (w 0x1c16882d5002a 0x25fc48840158022 0xb4416a82dd0d26 0x130425b8011000e) (w 0x4c00b801d800a 0x3c00a803c8027 0x1244247843f137e 0x148c16882d503ba)) (q (w 0x1426084b70a4a 0x2c003801105ce 0xb54004400b8026 0x4400582f3000e) (w 0xb7453486928013 0x130400582f30012 0x1c16882d5000a 0x5ac3b340098022))) (q (q (w 0x44000876d061e 0x2e03c808106c6 0xb841cc83ef06ed 0x2140058a6a801f) (w 0xbcc3bb8079001e 0x1a4c1cc8a69006a 0x242d2873d003a 0x1426082d5096e)) (q (w 0x2e008800705a2 0x17c1f1897f10e5 0x1fec08f803314d6 0x4400284c1112e) (w 0x44918551125a 0x38c16b800d014e 0x443488007058a 0x63453a831a801f)))) (q (q (q (w 0x16543cf829d011a 0x38c00680a7001e 0x2c34882311246 0x400485a50e7a) (w 0xb4416b82d50566 0x12dc0088007058a 0x13a004c0050982 0x130400481fd03ea)) (q (w 0x1c16882d5000a 0x264b980078022 0x1302005c0071261 0x1c0088005012a) (w 0x3e003891a801b 0x29400d828b097d 0x7f425980090002 0x600880050982))) (q (q (w 0x153412982670005 0xcc05a81210ace 0x4232805b003e 0x55c4c9800b0012) (w 0x12cc0ee805f124e 0x4400284c103fa 0x1c48d800700ba 0xbc40d882308003)) (q (w 0x264c000800905e6 0x1304259801103fa 0x65c0004003800a 0x552005c0050982) (w 0xbb428b80f3048a 0x7f4004800701b6 0x4400284c1001e 0x22ec4c3878c8027))))) (q (q (q (q (w 0x87c14c85950aa2 0x440fe8001031a 0x30400284c10966 0x4a00ac00700ba) (w 0x67c000400b8016 0x1d3a009c0050982 0x440d881b30a22 0x400480050982)) (q (w 0xae40aa40178016 0x36c25f82ed08e2 0x1e141f4839b002e 0x2400580070022) (w 0x3a43e687de8037 0x23c159801302c2 0x36c09380c105da 0x5c00d805d1262))) (q (q (w 0x24003800f0006 0x445358001031a 0xc259891a8007 0x1c00284c1001a) (w 0xc00c81de8007 0x2644984003800e 0xf8c084803302aa 0x40c680030016)) (q (w 0x12cc00b80db05da 0x1c00880050982 0x5449840018012 0x4c0b0800114d6) (w 0x5c06d82ed0566 0x4400284c10966 0xc0468009000e 0x1c04a80071236)))) (w 0x880050982 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h55 h59 h64 h79 h95 h97 h103 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1223,Z2313,Z3899⟩,⟨Z402,Z1430,(R u117 Z2732 117),Z4044⟩,⟨(R Z666 u79 79),(R u98 Z1737 98),Z3010,(R Z666 u79 79)⟩,⟨(R u82 Z1007 82),Z2076,Z3543,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1254,(R Z2377 u112 112),Z3939⟩,⟨Z486,Z1478,(R u117 Z2788 117),(R Z4070 u112 112)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1802 34),Z3221,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u117 Z1065 117),(R u98 Z2154 98),Z3620,(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),(R Z3971 u79 79)⟩,⟨Z531,Z1528,Z2897,(R Z4124 u112 112)⟩,⟨(R u18 Z891 18),(R u117 Z1898 117),(R u64 (R u63 Z3272 63) 64),(R u18 Z891 18)⟩,⟨Z1126,Z2209,Z3737,Z1126⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1390 u95 95) u123 123),Z2647,Z4009⟩,⟨Z615,Z1606,Z2948,Z4151⟩,⟨Z950,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3451,Z950⟩,⟨(R Z1181 u95 95),Z2258,Z3830,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1227,(R Z2325 u125 125),Z3914⟩,⟨(R u1 Z426 1),Z1437,(R u117 Z2742 117),Z4050⟩,⟨(R Z694 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3071,(R Z694 u16 16)⟩,⟨(R u82 Z1012 82),Z2096,Z3578,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1268,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3946⟩,⟨(R Z509 u66 66),(R Z1494 u95 95),Z2795,Z4075⟩,⟨Z817,(R u98 Z1828 98),(R (R Z3225 u125 125) u128 128),Z817⟩,⟨(R u18 Z1077 18),(R u98 Z2161 98),Z3641,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1337,Z2610,(R Z3977 u79 79)⟩,⟨Z548,Z1534,(R Z2906 u128 128),Z4132⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),Z3321,(R u82 Z906 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2220 u123 123),Z3758,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z320 39),Z1397,Z2680,Z4016⟩,⟨Z621,Z1646,(R (R Z2961 u123 123) u125 125),Z4157⟩,⟨Z961,(R u39 Z2018 39),Z3464,Z961⟩,⟨Z1190,(R Z2271 u112 112),Z3840,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1232,Z2329,Z3923⟩,⟨(R u65 Z443 65),Z1441,(R (R u117 Z2750 117) u125 125),Z4058⟩,⟨Z713,(R u39 Z1764 39),Z3117,Z713⟩,⟨Z1037,(R Z2112 u97 97),Z3593,Z1037⟩⟩,⟨⟨Z186,Z1282,(R Z2511 u53 53),Z3955⟩,⟨Z515,(R (R Z1499 u95 95) u125 125),(R u127 Z2837 127),(R Z4085 u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1841 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1107 82),(R (R Z2193 u47 47) u59 59),Z3688,(R u82 Z1107 82)⟩⟩,⟨⟨Z249,(R (R Z1364 u31 31) u59 59),Z2623,Z3984⟩,⟨(R Z560 u79 79),Z1539,(R Z2911 u128 128),(R Z4137 u112 112)⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),Z3337,(R u82 Z912 82)⟩,⟨Z1156,Z2229,Z3765,Z1156⟩⟩,⟨⟨Z353,Z1421,Z2691,Z4030⟩,⟨Z634,(R (R Z1656 u95 95) u128 128),Z2992,Z4165⟩,⟨Z967,Z2053,Z3489,Z967⟩,⟨Z1211,(R (R Z2299 u47 47) u61 61),Z3861,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1239,Z2365,(R Z3931 u112 112)⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),(R u117 Z2781 117),Z4064⟩,⟨Z722,(R (R Z1794 u97 97) u103 103),(R (R Z3122 u123 123) u128 128),Z722⟩,⟨Z1057,(R u34 Z2125 34),Z3604,Z1057⟩⟩,⟨⟨Z194,(R u82 Z1316 82),(R u34 (R u18 Z2551 18) 34),(R Z3962 u79 79)⟩,⟨Z520,Z1506,(R u127 Z2850 127),Z4117⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1867 39),(R u64 (R u63 Z3268 63) 64),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),Z2200,Z3724,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1370,(R Z2641 u123 123),Z3996⟩,⟨Z598,Z1545,(R (R Z2935 u59 59) u61 61),Z4145⟩,⟨Z922,(R u98 Z1950 98),Z3375,Z922⟩,⟨(R Z1176 u95 95),Z2249,Z3791,(R Z1176 u95 95)⟩⟩,⟨⟨Z388,Z1426,Z2699,Z4039⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),Z2998,Z653⟩,⟨(R u82 Z997 82),(R (R Z2061 u103 103) u112 112),Z3538,(R u82 Z997 82)⟩,⟨Z1215,Z2306,Z3881,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1224,Z2317,Z3902⟩,⟨Z403,Z1432,(R u117 Z2733 117),Z4046⟩,⟨(R Z667 u79 79),(R u98 Z1739 98),Z3013,(R Z667 u79 79)⟩,⟨(R u82 Z1009 82),Z2083,Z3574,(R u82 Z1009 82)⟩⟩,⟨⟨Z139,Z1262,(R Z2378 u112 112),(R Z3940 u79 79)⟩,⟨Z497,Z1479,(R u117 Z2789 117),Z4071⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1803 34),Z3222,(R (R Z750 u31 31) u47 47)⟩,⟨(R u117 Z1069 117),(R u98 Z2157 98),Z3632,(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),(R u98 (R u82 Z2586 82) 98),(R (R Z3972 u79 79) u112 112)⟩,⟨Z541,Z1529,Z2898,Z4127⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u97 97) u103 103),(R u64 (R u63 Z3273 63) 64),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,Z2214,Z3739,Z1129⟩⟩,⟨⟨Z308,(R (R Z1392 u95 95) u123 123),Z2673,Z4010⟩,⟨Z616,(R (R Z1627 u16 16) u31 31),Z2958,Z4152⟩,⟨Z951,Z2011,Z3460,Z951⟩,⟨Z1182,Z2259,Z3835,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1228,(R Z2326 u125 125),Z3916⟩,⟨(R u65 Z437 65),Z1438,(R u117 Z2745 117),Z4054⟩,⟨Z701,Z1746,Z3111,Z701⟩,⟨Z1021,Z2102,Z3579,Z1021⟩⟩,⟨⟨Z172,Z1273,(R u64 Z2452 64),Z3950⟩,⟨(R Z510 u66 66),(R (R Z1495 u95 95) u125 125),Z2799,Z4076⟩,⟨Z820,(R u98 Z1836 98),(R (R Z3226 u125 125) u128 128),Z820⟩,⟨(R u18 Z1081 18),(R u98 Z2163 98),Z3683,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,(R (R Z2616 u55 55) u59 59),(R Z3979 u79 79)⟩,⟨Z554,Z1535,(R Z2907 u128 128),(R Z4133 u112 112)⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z3328,(R u82 Z907 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2221 u123 123),Z3762,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z329,Z1400,Z2681,Z4019⟩,⟨Z622,Z1649,(R (R Z2964 u123 123) u125 125),Z4162⟩,⟨Z963,(R u39 Z2019 39),Z3465,Z963⟩,⟨Z1191,(R Z2275 u112 112),Z3841,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1233,Z2333,Z3925⟩,⟨(R u65 Z446 65),Z1444,(R (R u117 Z2751 117) u125 125),Z4059⟩,⟨Z718,(R u39 Z1765 39),(R (R Z3118 u123 123) u128 128),Z718⟩,⟨(R Z1046 u53 53),(R Z2114 u97 97),Z3594,(R Z1046 u53 53)⟩⟩,⟨⟨Z187,Z1285,(R Z2513 u53 53),Z3957⟩,⟨Z517,Z1500,(R u127 Z2841 127),Z4095⟩,⟨(R (R Z828 u79 79) u112 112),Z1850,(R u64 (R u63 Z3265 63) 64),(R (R Z828 u79 79) u112 112)⟩,⟨(R u82 Z1109 82),(R (R Z2195 u47 47) u59 59),Z3697,(R u82 Z1109 82)⟩⟩,⟨⟨Z261,(R (R Z1366 u31 31) u59 59),Z2624,Z3986⟩,⟨Z565,Z1540,Z2912,(R Z4138 u112 112)⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),Z3339,(R u82 Z914 82)⟩,⟨Z1158,Z2230,Z3774,Z1158⟩⟩,⟨⟨(R Z377 u16 16),Z1423,Z2693,Z4032⟩,⟨Z650,(R (R Z1657 u95 95) u128 128),Z2994,Z4166⟩,⟨Z970,Z2056,Z3495,Z970⟩,⟨Z1212,(R (R Z2300 u47 47) u61 61),Z3866,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1242,Z2374,Z3934⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),(R u117 Z2782 117),Z4065⟩,⟨Z723,(R (R Z1795 u97 97) u103 103),(R Z3123 u128 128),Z723⟩,⟨(R u117 Z1058 117),(R u98 Z2145 98),Z3613,(R u117 Z1058 117)⟩⟩,⟨⟨(R u1 Z201 1),(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),(R Z3964 u79 79)⟩,⟨Z522,Z1510,Z2859,Z4120⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 Z1886 117),(R u64 (R u63 Z3269 63) 64),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1119 82),Z2201,Z3726,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1375,(R Z2642 u123 123),(R Z3999 u112 112)⟩,⟨Z604,Z1546,(R (R Z2938 u59 59) u61 61),Z4146⟩,⟨Z934,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3380,Z934⟩,⟨(R Z1177 u95 95),Z2252,Z3792,(R Z1177 u95 95)⟩⟩,⟨⟨Z393,Z1427,(R u117 Z2727 117),Z4040⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),Z3003,Z654⟩,⟨(R u82 Z998 82),(R (R Z2062 u103 103) u112 112),Z3539,(R u82 Z998 82)⟩,⟨Z1216,Z2307,Z3895,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1225,Z2320,Z3903⟩,⟨Z405,Z1433,(R u117 Z2736 117),Z4048⟩,⟨(R Z668 u79 79),(R u98 Z1740 98),Z3015,(R Z668 u79 79)⟩,⟨(R u82 Z1010 82),Z2088,Z3575,(R u82 Z1010 82)⟩⟩,⟨⟨Z146,Z1264,(R Z2379 u112 112),Z3942⟩,⟨Z498,Z1481,Z2793,Z4072⟩,⟨Z814,(R u98 Z1826 98),Z3223,Z814⟩,⟨Z1070,(R u98 Z2158 98),Z3633,Z1070⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R u98 (R u82 Z2587 82) 98),(R Z3974 u79 79)⟩,⟨Z542,Z1530,Z2901,Z4129⟩,⟨(R u82 Z901 82),Z1905,(R u64 (R u63 Z3274 63) 64),(R u82 Z901 82)⟩,⟨Z1130,(R Z2217 u123 123),Z3741,Z1130⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1393 u95 95) u123 123),Z2678,Z4014⟩,⟨Z617,Z1643,(R (R Z2959 u123 123) u125 125),Z4154⟩,⟨Z952,(R u39 Z2015 39),Z3462,Z952⟩,⟨Z1185,Z2265,Z3837,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1229,(R Z2327 u125 125),Z3917⟩,⟨(R u65 Z440 65),Z1439,(R (R u117 Z2747 117) u125 125),Z4055⟩,⟨Z710,(R u39 Z1752 39),Z3112,Z710⟩,⟨Z1023,Z2106,Z3589,Z1023⟩⟩,⟨⟨Z177,Z1274,(R (R Z2457 u16 16) u47 47),Z3951⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),Z2805,Z4077⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1837 98),(R (R Z3227 u125 125) u128 128),(R (R Z825 u79 79) u112 112)⟩,⟨(R u18 Z1082 18),Z2170,Z3684,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1344,(R (R Z2619 u55 55) u59 59),(R Z3980 u79 79)⟩,⟨Z558,Z1536,(R Z2909 u128 128),(R Z4134 u112 112)⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),Z3333,(R u82 Z909 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2222 u123 123),Z3763,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1401,Z2682,(R Z4025 u112 112)⟩,⟨Z625,(R (R Z1654 u95 95) u128 128),Z2965,Z4163⟩,⟨Z964,(R u39 Z2020 39),Z3467,Z964⟩,⟨Z1192,Z2276,Z3849,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1235,Z2361,Z3929⟩,⟨(R u65 Z447 65),Z1446,(R (R u117 Z2752 117) u125 125),Z4061⟩,⟨Z719,Z1780,(R (R Z3119 u123 123) u128 128),Z719⟩,⟨Z1051,(R Z2115 u97 97),Z3595,Z1051⟩⟩,⟨⟨(R Z190 u66 66),Z1286,(R u117 Z2525 117),Z3959⟩,⟨Z518,Z1501,(R u127 (R u117 Z2843 117) 127),Z4101⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R u64 (R u63 Z3266 63) 64),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),(R (R Z2196 u47 47) u59 59),Z3719,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1367 u31 31) u59 59),Z2630,Z3987⟩,⟨Z595,Z1541,(R (R Z2933 u59 59) u61 61),(R Z4139 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),Z3352,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1161,Z2233,Z3787,Z1161⟩⟩,⟨⟨(R Z378 u16 16),Z1424,Z2696,Z4033⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),Z2995,Z4167⟩,⟨(R u18 Z973 18),(R (R Z2058 u103 103) u112 112),Z3496,(R u18 Z973 18)⟩,⟨Z1213,Z2303,Z3868,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1247,Z2375,Z3936⟩,⟨Z460,(R (R Z1471 u31 31) u61 61),(R u117 Z2783 117),Z4068⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1798 u97 97) u103 103),Z3177,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1063,(R u98 Z2148 98),Z3614,Z1063⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1322 82),(R u34 (R u18 Z2561 18) 34),(R Z3966 u79 79)⟩,⟨Z524,Z1526,(R u64 Z2877 64),Z4122⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,(R u64 (R u63 Z3270 63) 64),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1120 82),Z2203,Z3733,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1381,(R Z2645 u123 123),(R Z4000 u112 112)⟩,⟨Z612,Z1547,Z2946,Z4148⟩,⟨Z935,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3395,Z935⟩,⟨(R Z1179 u95 95),Z2253,Z3799,(R Z1179 u95 95)⟩⟩,⟨⟨Z399,Z1428,(R u117 Z2729 117),(R Z4041 u112 112)⟩,⟨Z664,(R u98 Z1735 98),Z3004,Z664⟩,⟨(R u82 Z999 82),Z2064,Z3540,(R u82 Z999 82)⟩,⟨Z1217,Z2309,Z3896,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1226,(R Z2323 u125 125),(R Z3909 u112 112)⟩,⟨(R u1 Z423 1),Z1436,(R u117 Z2739 117),Z4049⟩,⟨Z671,(R u98 Z1742 98),Z3016,Z671⟩,⟨(R u82 Z1011 82),Z2093,Z3577,(R u82 Z1011 82)⟩⟩,⟨⟨Z159,Z1265,(R u127 Z2420 127),Z3945⟩,⟨(R Z507 u66 66),Z1490,Z2794,Z4073⟩,⟨Z815,(R u98 Z1827 98),(R (R Z3224 u125 125) u128 128),Z815⟩,⟨Z1076,(R u98 Z2160 98),Z3639,Z1076⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1334 82),Z2594,(R Z3975 u79 79)⟩,⟨Z546,Z1533,Z2904,Z4131⟩,⟨(R u82 Z903 82),(R u34 Z1912 34),Z3317,(R u82 Z903 82)⟩,⟨(R Z1150 u31 31),(R Z2219 u123 123),Z3756,(R Z1150 u31 31)⟩⟩,⟨⟨(R u39 Z310 39),Z1394,Z2679,Z4015⟩,⟨Z618,Z1644,(R (R Z2960 u123 123) u125 125),Z4156⟩,⟨Z960,(R u39 Z2016 39),Z3463,Z960⟩,⟨Z1188,Z2269,Z3839,Z1188⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1231,(R Z2328 u125 125),(R Z3919 u79 79)⟩,⟨(R u65 Z441 65),Z1440,(R (R u117 Z2748 117) u125 125),(R Z4056 u112 112)⟩,⟨Z712,(R u39 Z1763 39),Z3113,Z712⟩,⟨Z1025,(R Z2111 u97 97),Z3591,Z1025⟩⟩,⟨⟨Z185,Z1280,Z2488,(R Z3952 u112 112)⟩,⟨Z513,(R (R Z1497 u95 95) u125 125),(R u127 (R u117 Z2834 117) 127),Z4078⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1839 98),(R u127 Z3260 127),(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1103 82),(R (R Z2191 u47 47) u59 59),Z3686,(R u82 Z1103 82)⟩⟩,⟨⟨Z244,(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3982⟩,⟨(R Z559 u79 79),Z1538,(R Z2910 u128 128),(R Z4135 u112 112)⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z3335,(R u82 Z910 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2223,Z3764,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1404,Z2690,Z4027⟩,⟨Z628,(R (R Z1655 u95 95) u128 128),Z2991,Z4164⟩,⟨Z966,(R u39 Z2021 39),Z3488,Z966⟩,⟨Z1210,(R (R Z2297 u47 47) u61 61),Z3854,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1236,Z2363,Z3930⟩,⟨(R u65 Z449 65),Z1447,Z2753,Z4063⟩,⟨Z720,Z1781,(R (R Z3120 u123 123) u128 128),Z720⟩,⟨(R u117 Z1053 117),(R u34 Z2119 34),Z3596,(R u117 Z1053 117)⟩⟩,⟨⟨(R Z191 u66 66),Z1288,(R Z2538 u97 97),Z3960⟩,⟨Z519,Z1503,(R u127 (R u117 Z2847 117) 127),(R Z4115 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1854 39),(R u64 (R u63 Z3267 63) 64),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1114 82),Z2197,Z3721,(R u82 Z1114 82)⟩⟩,⟨⟨Z282,Z1369,Z2639,Z3988⟩,⟨Z596,Z1542,(R (R Z2934 u59 59) u61 61),(R Z4140 u112 112)⟩,⟨Z917,(R u98 Z1949 98),Z3357,Z917⟩,⟨Z1162,Z2242,Z3789,Z1162⟩⟩,⟨⟨Z381,Z1425,Z2697,Z4035⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),Z2997,Z652⟩,⟨(R u18 Z981 18),(R (R Z2059 u103 103) u112 112),Z3525,(R u18 Z981 18)⟩,⟨Z1214,Z2304,Z3875,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1248,(R Z2376 u112 112),Z3938⟩,⟨Z472,(R (R Z1473 u31 31) u61 61),(R u117 Z2787 117),Z4069⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1799,Z3220,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u117 Z1064 117),(R u98 Z2151 98),Z3619,(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),(R Z3970 u79 79)⟩,⟨Z529,Z1527,(R Z2882 u55 55),Z4123⟩,⟨(R u82 (R u65 Z866 65) 82),(R u117 Z1888 117),(R u64 (R u63 Z3271 63) 64),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1121 82),Z2205,Z3735,(R u82 Z1121 82)⟩⟩,⟨⟨Z300,(R (R Z1389 u95 95) u123 123),(R Z2646 u123 123),Z4006⟩,⟨Z614,Z1551,Z2947,Z4150⟩,⟨Z948,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3397,Z948⟩,⟨(R Z1180 u95 95),Z2257,Z3829,(R Z1180 u95 95)⟩⟩,⟨⟨Z401,Z1429,(R u117 Z2730 117),Z4043⟩,⟨(R Z665 u79 79),(R u98 Z1736 98),Z3007,(R Z665 u79 79)⟩,⟨(R u82 Z1000 82),Z2070,Z3542,(R u82 Z1000 82)⟩,⟨Z1222,Z2311,(R Z3897 u79 79),Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
