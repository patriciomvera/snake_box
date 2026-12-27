import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115557073053) (lf 3391803) (lf 141838208024582)) (node (lf 237595) (lf 188022394601494) (lf 1277980) (lf 237595)) (node (lf 11611234443) (lf 1941613) (lf 11611234443) (lf 11611234443)) (node (lf 30239992635415) (lf 8389615675) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 5033517067) (lf 106115490054304) (lf 3424599) (lf 5033517067)) (node (lf 8117414157133615939732) (lf 1810525) (lf 131953878499386) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 7584211047) (lf 12685025453) (lf 12685025453)) (node (lf 66524279136281) (lf 139104597409980) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 10403111059) (lf 14564270217) (lf 3482023) (lf 10403111059)) (node (lf 105563922038928) (lf 57731273252903) (lf 2064508) (lf 105563922038928)) (node (lf 11879686289) (lf 134156727894226) (lf 11879686289) (lf 11879686289)) (node (lf 1116998273120780456) (lf 3227907) (lf 1116998273120780456) (lf 1116998273120780456))) (node (node (lf 188423) (lf 696403) (lf 3416479) (lf 188423)) (node (lf 1035927981128999046) (lf 136905372803241) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 11289668611578937106450) (lf 138555110105300) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 102816283967642) (lf 3522847) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 9799024774) (lf 864795044787617948) (lf 3522875) (lf 9799024774)) (node (lf 221195) (lf 5973385241) (lf 136349911810076) (lf 221195)) (node (lf 12550758539) (lf 132507057873101) (lf 12550758539) (lf 12550758539)) (node (lf 1396146124410372118) (lf 1007723) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 918828891648401546) (lf 1679561) (lf 3490139) (lf 918828891648401546)) (node (lf 157232310468622) (lf 12839492372788570325020) (lf 1572928) (lf 157232310468622)) (node (lf 15906218125) (lf 16175177961) (lf 15906218125) (lf 15906218125)) (node (lf 66524816023577) (lf 1056879) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 14161240211) (lf 6241755211) (lf 3506547) (lf 14161240211)) (node (lf 1368103) (lf 13208364209366475784230) (lf 136354877866086) (lf 1368103)) (node (lf 16174686377) (lf 2007157) (lf 16174686377) (lf 16174686377)) (node (lf 67624059232307) (lf 3449251) (lf 67624059232307) (lf 67624059232307))) (node (node (lf 83573018345606) (lf 7852433491) (lf 3441023) (lf 83573018345606)) (node (lf 11879653543) (lf 1925227) (lf 11879653543) (lf 11879653543)) (node (lf 133603213631667) (lf 13872528070710125199416) (lf 133603213631667) (lf 133603213631667)) (node (lf 35738222026781) (lf 3326251) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 2617368583) (lf 35738222010401) (lf 3522881) (lf 2617368583)) (node (lf 102814874558611) (lf 136903761928345) (lf 126456051843126) (lf 102814874558611)) (node (lf 1053944578930204810) (lf 130307900154029) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 828762948696850582) (lf 68727329366109) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 11879587985) (lf 6912811079) (lf 3424615) (lf 11879587985)) (node (lf 2214830097) (lf 1859683) (lf 133053792796736) (lf 2214830097)) (node (lf 1441958) (lf 1990771) (lf 1441958) (lf 1441958)) (node (lf 101717107875993) (lf 8658067569) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 116558434312338) (lf 1679501) (lf 3375481) (lf 116558434312338)) (node (lf 11342766215) (lf 15571148966) (lf 136355146301546) (lf 11342766215)) (node (lf 106114751733905) (lf 13724936101522781667380) (lf 106114751733905) (lf 106114751733905)) (node (lf 11585104749883086422042) (lf 3383707) (lf 11585104749883086422042) (lf 11585104749883086422042))) (node (node (lf 84628054252200188107210772) (lf 14564368595) (lf 105562780467216) (lf 84628054252200188107210772)) (node (lf 12416589993) (lf 109412288176133265261609002) (lf 12416589993) (lf 12416589993)) (node (lf 133053390700723) (lf 136905641107641) (lf 133053390700723) (lf 133053390700723)) (node (lf 68723839311917) (lf 3326259) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 91269532549255) (lf 11806492703664302850080) (lf 3342661) (lf 91269532549255)) (node (lf 102265051635850) (lf 1558312547454173258) (lf 105565599039546) (lf 102265051635850)) (node (lf 4094042157) (lf 1080994218401956012) (lf 4094042157) (lf 4094042157)) (node (lf 100617260679318) (lf 114852675792889672121417788) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 3422740499) (lf 7047028807) (lf 3539307) (lf 3422740499)) (node (lf 4362346513) (lf 16242229475) (lf 1917034) (lf 4362346513)) (node (lf 35737416572945) (lf 13651140117479000129586) (lf 35737416572945) (lf 35737416572945)) (node (lf 136902151184553) (lf 8657969217) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 204823) (lf 1974473) (lf 3187075) (lf 204823)) (node (lf 12282290311) (lf 136905372803303) (lf 12282290311) (lf 12282290311)) (node (lf 32439284441139) (lf 139104664576213) (lf 32439284441139) (lf 32439284441139)) (node (lf 846779546229620890) (lf 3359007) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 7969822190145161576596) (lf 16443449557) (lf 105563317338136) (lf 7969822190145161576596)) (node (lf 58827831877675) (lf 15839617250) (lf 58827831877675) (lf 58827831877675)) (node (lf 7852204085) (lf 136905573990584) (lf 7852204085) (lf 7852204085)) (node (lf 139101174472891) (lf 3473719) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 1138823) (lf 139101174472877) (lf 3440955) (lf 1138823)) (node (lf 3959660571) (lf 188022394503190) (lf 126454307012636) (lf 3959660571)) (node (lf 15772000427) (lf 68727060930667) (lf 15772000427) (lf 15772000427)) (node (lf 1396146674501828646) (lf 8255332459) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 11476885643) (lf 106115489988768) (lf 3490135) (lf 11476885643)) (node (lf 8117414157133615939724) (lf 8389369941) (lf 133053390143546) (lf 8117414157133615939724)) (node (lf 15906250925) (lf 7449960551) (lf 15906250925) (lf 15906250925)) (node (lf 35737953542169) (lf 139104597278908) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 12013723795) (lf 7181279307) (lf 3391859) (lf 12013723795)) (node (lf 160532187676712) (lf 61029808365639) (lf 128658296356966) (lf 160532187676712)) (node (lf 16174686381) (lf 134156727894194) (lf 16174686381) (lf 16174686381)) (node (lf 1116994424628641944) (lf 3260675) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 450583) (lf 942163) (lf 3359103) (lf 450583)) (node (lf 1384489) (lf 136904835670185) (lf 1384489) (lf 1384489)) (node (lf 11289920813158069854226) (lf 2039929) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1548349) (lf 3178789) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1105927) (lf 1135012671898730668) (lf 3350935) (lf 1105927)) (node (lf 483355) (lf 5973286937) (lf 138548935098396) (lf 483355)) (node (lf 15772115115) (lf 132507057873069) (lf 15772115115) (lf 15772115115)) (node (lf 101717107957927) (lf 8255266875) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 1140973579) (lf 1745097) (lf 3244381) (lf 1140973579)) (node (lf 157232310435854) (lf 139103053717661) (lf 126456722931776) (lf 157232310435854)) (node (lf 11812552870) (lf 16175177905) (lf 11812552870) (lf 11812552870)) (node (lf 106115288719529) (lf 1007727) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 14161436819) (lf 7315628109) (lf 3539315) (lf 14161436819)) (node (lf 56628540153895) (lf 128108608643239) (lf 138553901154406) (lf 56628540153895)) (node (lf 12953460881) (lf 68727597867123) (lf 12953460881) (lf 12953460881)) (node (lf 11585104750433446281258) (lf 3482023) (lf 11585104750433446281258) (lf 11585104750433446281258))) (node (node (lf 100065692762246) (lf 7852466261) (lf 3473791) (lf 100065692762246)) (node (lf 12416524455) (lf 61030211084363) (lf 12416524455) (lf 12416524455)) (node (lf 133602945163411) (lf 13872528070710125068344) (lf 133602945163411) (lf 133602945163411)) (node (lf 68723839311931) (lf 3162419) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 4764852231) (lf 11806492703664571351088) (lf 3547567) (lf 4764852231)) (node (lf 102814874558603) (lf 119311240331416) (lf 128655075131446) (lf 102814874558603)) (node (lf 1417261) (lf 139104396091597) (lf 1417261) (lf 1417261)) (node (lf 101167352135846) (lf 114852675792889672658419804) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 792721505079361672) (lf 6912794631) (lf 3457383) (lf 792721505079361672)) (node (lf 4362346525) (lf 63229100089443) (lf 136352327729216) (lf 4362346525)) (node (lf 1392806) (lf 64329148555315) (lf 1392806) (lf 1392806)) (node (lf 136901614297257) (lf 8658067521) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1237015) (lf 15906611405) (lf 3424633) (lf 1237015)) (node (lf 15503532199) (lf 15503999142) (lf 138554169589866) (lf 15503532199)) (node (lf 132504104607913) (lf 13724936103172250435636) (lf 132504104607913) (lf 132504104607913)) (node (lf 103916399648939) (lf 3244303) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 84628054252200188107210760) (lf 14832804051) (lf 1179664) (lf 84628054252200188107210760)) (node (lf 15637815465) (lf 109412288176133265261412394) (lf 15637815465) (lf 15637815465)) (node (lf 133053122240658) (lf 136904835801273) (lf 133053122240658) (lf 133053122240658)) (node (lf 68723839311901) (lf 3359031) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 84122371432583) (lf 106115557171361) (lf 3211591) (lf 84122371432583)) (node (lf 102264984453258) (lf 1558312547454173210) (lf 1523770) (lf 102264984453258)) (node (lf 11879686315) (lf 1135037413930401964) (lf 11879686315) (lf 11879686315)) (node (lf 1515577) (lf 139104664527037) (lf 1515577) (lf 1515577))) (node (node (lf 5570224147) (lf 1777865) (lf 3285391) (lf 5570224147)) (node (lf 35736342732825) (lf 16242262243) (lf 1966192) (lf 35736342732825)) (node (lf 62126769446953) (lf 13651140117478999998514) (lf 62126769446953) (lf 62126769446953)) (node (lf 136902151184537) (lf 3162371) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 1677910023) (lf 1646737) (lf 3219847) (lf 1677910023)) (node (lf 15503646887) (lf 132506789404841) (lf 15503646887) (lf 15503646887)) (node (lf 32439284424723) (lf 139104933028053) (lf 32439284424723) (lf 32439284424723)) (node (lf 103366643826858) (lf 3408159) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 7969822186296669536392) (lf 14564368533) (lf 1245208) (lf 7969822186296669536392)) (node (lf 58827831861259) (lf 129758144512170) (lf 58827831861259) (lf 58827831861259)) (node (lf 4094074901) (lf 136904768684216) (lf 4094074901) (lf 4094074901)) (node (lf 103916399599773) (lf 3506487) (lf 103916399599773) (lf 103916399599773))))) (node (node (node (node (lf 1204359) (lf 139101174472861) (lf 3473723) (lf 1204359)) (node (lf 221203) (lf 188021991850006) (lf 128653330300956) (lf 221203)) (node (lf 102815948431499) (lf 68727060930637) (lf 102815948431499) (lf 102815948431499)) (node (lf 1396146674501828630) (lf 1007731) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 93468824273035) (lf 106115221553312) (lf 3539287) (lf 93468824273035)) (node (lf 8117414157133615890572) (lf 8389369933) (lf 136351925076026) (lf 8117414157133615890572)) (node (lf 12684992653) (lf 13577380161132323242088) (lf 12684992653) (lf 12684992653)) (node (lf 35737953443865) (lf 139104060407996) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 14161207443) (lf 7181262859) (lf 3424627) (lf 14161207443)) (node (lf 1417385) (lf 56631493189671) (lf 131956831289446) (lf 1417385)) (node (lf 12953460905) (lf 134156727763122) (lf 12953460905) (lf 12953460905)) (node (lf 1116998273120665752) (lf 3293443) (lf 1116998273120665752) (lf 1116998273120665752))) (node (node (lf 100615582834835) (lf 679955) (lf 3383707) (lf 100615582834835)) (node (lf 3288670217) (lf 1080992019110232232) (lf 3288670217) (lf 3288670217)) (node (lf 11289920815357093109778) (lf 70926621122617) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 35738222026805) (lf 3309861) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 1006706695) (lf 1135011022429847708) (lf 3375425) (lf 1006706695)) (node (lf 3959644179) (lf 8120901657) (lf 102266795671606) (lf 3959644179)) (node (lf 15771984011) (lf 139104127639757) (lf 15771984011) (lf 15771984011)) (node (lf 101717107957911) (lf 1007675) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 1215980696489771014) (lf 1745101) (lf 3318163) (lf 1215980696489771014)) (node (lf 1318945) (lf 139103053652125) (lf 128655746220096) (lf 1318945)) (node (lf 11812552870) (lf 16175145137) (lf 11812552870) (lf 11812552870)) (node (lf 106115288719513) (lf 210015311839342) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 86321931657363) (lf 1810637) (lf 3342709) (lf 86321931657363)) (node (lf 56628540137479) (lf 15571149026) (lf 131957099724906) (lf 56628540137479)) (node (lf 16174817457) (lf 68727597867061) (lf 16174817457) (lf 16174817457)) (node (lf 11585104750433446281242) (lf 3514795) (lf 11585104750433446281242) (lf 11585104750433446281242))) (node (node (lf 48930482233367) (lf 7852499029) (lf 3506559) (lf 48930482233367)) (node (lf 11342766217) (lf 59930564976683) (lf 11342766217) (lf 11342766217)) (node (lf 133603213598867) (lf 13872528070709319761976) (lf 133603213598867) (lf 133603213598867)) (node (lf 68723570860061) (lf 3277107) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 4764917767) (lf 11806492703664571351072) (lf 3178821) (lf 4764917767)) (node (lf 85772310036618) (lf 5570650139) (lf 131953610063926) (lf 85772310036618)) (node (lf 3288703019) (lf 139104396091565) (lf 3288703019) (lf 3288703019)) (node (lf 101167352135830) (lf 114852675792889672658419772) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1812111379) (lf 1468229558448218118) (lf 3391851) (lf 1812111379)) (node (lf 2214797329) (lf 133606435250403) (lf 138551351017536) (lf 2214797329)) (node (lf 1450033) (lf 64329148424243) (lf 1450033) (lf 1450033)) (node (lf 136901614297241) (lf 8658034801) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 1677910035) (lf 1974477) (lf 3449251) (lf 1677910035)) (node (lf 100616656707719) (lf 1908841) (lf 136355548954736) (lf 100616656707719)) (node (lf 8855301943827363070096) (lf 139104933028083) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 103916399583387) (lf 3375385) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 6789122479188201341064) (lf 16443416787) (lf 136349106503696) (lf 6789122479188201341064)) (node (lf 15637881001) (lf 109412288176132714901618730) (lf 15637881001) (lf 15637881001)) (node (lf 133053390676114) (lf 136905574121688) (lf 133053390676114) (lf 133053390676114)) (node (lf 106115557187757) (lf 3408183) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1812062219) (lf 106115288670369) (lf 3342667) (lf 1812062219)) (node (lf 6936696433977169445004) (lf 1558312547454107674) (lf 126456320278586) (lf 6936696433977169445004)) (node (lf 12684992683) (lf 1135039063399170220) (lf 12684992683) (lf 12684992683)) (node (lf 35737953558553) (lf 139104127525053) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 3422773267) (lf 1908937) (lf 3375473) (lf 3422773267)) (node (lf 106113677893785) (lf 1892455) (lf 1982578) (lf 106113677893785)) (node (lf 62126769446929) (lf 13651140116928103333938) (lf 62126769446929) (lf 62126769446929)) (node (lf 136901614182553) (lf 3187075) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 3691192343) (lf 1974417) (lf 3375485) (lf 3691192343)) (node (lf 15503515783) (lf 136904835915977) (lf 15503515783) (lf 15503515783)) (node (lf 63225878470707) (lf 136355885498580) (lf 63225878470707) (lf 63225878470707)) (node (lf 103366643826842) (lf 3440927) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1269787) (lf 16443482325) (lf 128653061865496) (lf 1269787)) (node (lf 1342130966025822218) (lf 15839617194) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 7852236853) (lf 8389615723) (lf 7852236853) (lf 7852236853)) (node (lf 139100906021037) (lf 3522871) (lf 139100906021037) (lf 139100906021037))))) (node (node (node (node (lf 1204363) (lf 139100905906333) (lf 3506491) (lf 1204363)) (node (lf 3959644171) (lf 1777753) (lf 131951865233436) (lf 3959644171)) (node (lf 129205167038635) (lf 139104396091627) (lf 129205167038635) (lf 129205167038635)) (node (lf 1396146674501730326) (lf 8255332411) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 95118293082253) (lf 178126521466952) (lf 3391835) (lf 95118293082253)) (node (lf 157232310468630) (lf 8389369885) (lf 138550948364346) (lf 157232310468630)) (node (lf 15906349229) (lf 13577380161132323242032) (lf 15906349229) (lf 15906349229)) (node (lf 66524816023593) (lf 1056891) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 12013756563) (lf 1486246156249423882) (lf 3473779) (lf 12013756563)) (node (lf 1409192) (lf 13208364209916567371814) (lf 133056342933606) (lf 1409192)) (node (lf 11879653521) (lf 133605831098546) (lf 11879653521) (lf 11879653521)) (node (lf 1531963) (lf 3350935) (lf 1531963) (lf 1531963))) (node (node (lf 100615582834823) (lf 14228807826) (lf 3408255) (lf 100615582834823)) (node (lf 7046832169) (lf 1117020816129196200) (lf 7046832169) (lf 7046832169)) (node (lf 102816619585683) (lf 70926621024313) (lf 102816619585683) (lf 102816619585683)) (node (lf 35738222026797) (lf 3326245) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 1543626759) (lf 1581121) (lf 3440961) (lf 1543626759)) (node (lf 3959644171) (lf 136903762026649) (lf 1490998) (lf 3959644171)) (node (lf 129205167022219) (lf 139104127639725) (lf 129205167022219) (lf 129205167022219)) (node (lf 100617327796375) (lf 2072701) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 11879456909) (lf 14228750536) (lf 3514795) (lf 11879456909)) (node (lf 2214830105) (lf 121510263619740) (lf 131954281152576) (lf 2214830105)) (node (lf 1441962) (lf 132506990739632) (lf 1441962) (lf 1441962)) (node (lf 136902151184567) (lf 8658067577) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 117108525703317) (lf 1941709) (lf 3252619) (lf 117108525703317)) (node (lf 12282306727) (lf 127558852821158) (lf 133056611369066) (lf 12282306727)) (node (lf 132504104607917) (lf 13724918087124272185396) (lf 132504104607917) (lf 132504104607917)) (node (lf 11585104750433446215706) (lf 3547567) (lf 11585104750433446215706) (lf 11585104750433446215706))) (node (node (lf 48932092911641) (lf 7852433429) (lf 3539327) (lf 48932092911641)) (node (lf 15637749927) (lf 109412288176133265261609034) (lf 15637749927) (lf 15637749927)) (node (lf 102266796662930) (lf 136905641238713) (lf 102266796662930) (lf 102266796662930)) (node (lf 68723839311925) (lf 3309875) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 11208417415) (lf 11806492703664571285536) (lf 3227973) (lf 11208417415)) (node (lf 102265051635858) (lf 8255070235) (lf 136351656640566) (lf 102265051635858)) (node (lf 4094009387) (lf 139104127393965) (lf 4094009387) (lf 4094009387)) (node (lf 101167352037526) (lf 114852675792889672658288700) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 3422724115) (lf 5973286983) (lf 3457387) (lf 3422724115)) (node (lf 4362346521) (lf 15705358563) (lf 1884262) (lf 4362346521)) (node (lf 62126769446957) (lf 13651140117479000129618) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115288604825) (lf 8658034753) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 3691192343) (lf 1679505) (lf 3539321) (lf 3691192343)) (node (lf 127005875314855) (lf 66528037642343) (lf 138554706460786) (lf 127005875314855)) (node (lf 1466419) (lf 136905641320661) (lf 1466419) (lf 1466419)) (node (lf 102816351084699) (lf 3522841) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7969714099905612644488) (lf 14832836821) (lf 100065759117336) (lf 7969714099905612644488)) (node (lf 1400875) (lf 130307900334251) (lf 1400875) (lf 1400875)) (node (lf 7852171315) (lf 136905574121656) (lf 7852171315) (lf 7852171315)) (node (lf 106115557187741) (lf 3424567) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 5033385995) (lf 106115490054320) (lf 3359063) (lf 5033385995)) (node (lf 8117288054694580748428) (lf 1558312546783019034) (lf 128655343566906) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 7584211051) (lf 15906218155) (lf 15906218155)) (node (lf 66524816023607) (lf 139104597410012) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 10403094675) (lf 15638143177) (lf 3457393) (lf 10403094675)) (node (lf 106113677893777) (lf 61029942616135) (lf 2031736) (lf 106113677893777)) (node (lf 12953460909) (lf 134706483716275) (lf 12953460909) (lf 12953460909)) (node (lf 864792845495894168) (lf 3195139) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 188435) (lf 1728595) (lf 3391869) (lf 188435)) (node (lf 127005875298439) (lf 136904835915945) (lf 127005875298439) (lf 127005875298439)) (node (lf 63225610002451) (lf 138554908754132) (lf 63225610002451) (lf 63225610002451)) (node (lf 103366643761306) (lf 3490079) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 3959660571) (lf 14832803989) (lf 102265050841116) (lf 3959660571)) (node (lf 12550774955) (lf 15772434602) (lf 12550774955) (lf 12550774955)) (node (lf 1499191) (lf 1024123) (lf 1499191) (lf 1499191)) (node (lf 139100906021021) (lf 3359035) (lf 139100906021021) (lf 139100906021021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6226cc23b045d 0x136e20683d988ca 0xb5c25f44dd814e 0x119420644df896e) (w 0x138e04580a689c3 0x772208c3cf0821 0x115422944e580fa 0x126a207c40f08a7)) (q (w 0xad416644e78116 0xf4423183ac89d3 0x13ae232845087a3 0xffa276c46508c5) (w 0xf2c21943ff88ca 0x652277c2c90867 0x1142278c19901d6 0x13ac1f944ed89da))) (q (q (w 0x95c12d822e89d7 0x96e1e783e084af 0xbe2279c10b0265 0x11b41d644f5856a) (w 0xeb41e7846e89ef 0x18c27143e187c2 0x13ee029819489f3 0x131618f83230989)) (q (w 0x11ca054c08b0151 0x5b400444fd8172 0xf8c22c83ea89ff 0x60a0b1c0c302c6) (w 0x50c09743eb833e 0x1392281c1030a03 0x47c1d044e583c6 0xffc2064505823a)))) (q (q (q (w 0x141e16c832e87ff 0xfda284c3550689 0xdfc25343c98792 0x1006230840087ef) (w 0xecc260450b87b6 0x11a623483ac8a1b 0x25e04c8007012d 0xdaa04cc46507e5)) (q (w 0xf341fd43f3881e 0x10821fdc3df030e 0x10861ee840f88aa 0x119420f450f8506) (w 0xf72232c451083f 0x10403545118792 0x144e09f822280d7 0x117a28ac0db0331))) (q (q (w 0xf341ef451788c2 0xf7e07780c6879b 0x123c254819f097d 0x105620a82268a33) (w 0xf1e06183c707cd 0x4ca1f3c1090265 0x146e07f81db0316 0x76a28ec35506f1)) (q (w 0x147e0fa821f0236 0x76a1efc3df06f5 0x4b2011c1dd0046 0x53410f45218216) (w 0xfd620083f48a47 0xd0a292c189039a 0xad417d452786aa 0x14ae23084268a53))))) (q (q (q (q (w 0x12fa296c35506e9 0xed425f452f875e 0x12a41db84be8a63 0x34c16d82d08a67) (w 0xe241c6849e8a6b 0x14e606d82d08a6f 0x122a29dc0db0265 0x118a245c1eb03d2)) (q (w 0x118e1d6821709c2 0x1202270c2b30971 0x8f4173453d8102 0xc84266453f865e) (w 0x51409844cd8646 0x10bc2364541819e 0x14c629884ba88db 0x150e03281670329))) (q (q (w 0x13021e5c3cb087d 0xbf221fc481054e 0xc722a2c11d024e 0x3140e1431d849e) (w 0x111622a84448387 0x151e197824f0635 0x11441b6454981ea 0x153607f812e8a97)) (q (w 0xffe10a83ff0399 0x41f184590775 0x118422143e38186 0xef41dd80008887) (w 0x61c275836c8777 0x116608d8110877b 0x54c275c20d043d 0x964117454f818a)))) (q (q (q (w 0xf3e1e784088aa3 0x4ca204c1a106d5 0x12ea2a9c0c901ee 0x42c0974555827a) (w 0xd240f183a28aaf 0xfd61fa81828ab3 0x4ba21bc441086d 0x4ba220c11d0242)) (q (w 0x5740e6455b81d2 0x10d623084348abb 0x4c2195c32b0631 0xc0c1cc455f826a) (w 0x10c622a84308ac3 0xdaa22ac277045d 0x3cc1bd4563851a 0x159e08681328acb))) (q (q (w 0x5660ac815b07c5 0x7820adc2b10685 0x7d40ef456982d2 0x15b613c839e8ad7) (w 0xde22b7c27d0681 0x29a2b8c37501ea 0x5a41a3457380b2 0x15de23083da8aeb)) (q (w 0xdaa2bcc0db05a5 0x119a276c3ad09da 0x142c0e7457b8a56 0xedc1f982148afb) (w 0x15fe05e822087e7 0x31a213c577084d 0x37406980090202 0x160603f80a68aef)))))) (q (q (q (q (q (w 0xbfa2adc55b0265 0x14440c24583856a 0x143e28780a68b0b 0xa0c1d6846d0845) (w 0x161e23383ac88db 0x119a2bfc1f70afd 0xeb422fc45f08c2 0x106411343938726)) (q (w 0x118619483748833 0x11b2211c42f0845 0xf3c237446780c6 0x16261d681d108db) (w 0x11bc1fec41307f9 0xe522c5c3ad030a 0x29a1cac3ad08be 0x3c40cb445f80c6))) (q (q (w 0xb3c075837a8b1b 0x105c113458f85be 0x105e1aa839e844f 0x10a22c8c0ef05c9) (w 0x11b41d64429885e 0x11b60318184885f 0x87a217c42f0399 0x15ec14d459383c6)) (q (w 0x7dc0ee457b875a 0x65400b81928b2b 0xf161e280008b2f 0x21dfc3bf0001) (w 0xf0c00043c18782 0x30e1f280c28003 0xeb21e1c46f0759 0x104c1eb43ad88d6)))) (q (q (q (w 0xefe22d83be87af 0x89a1e0c44f0781 0x10ec0004227889e 0xf1621683c48003) (w 0xfc21f2c40b07d1 0x93c19543e98816 0xcae0f48214849f 0xfba1f8c3d10819)) (q (w 0x119414043ef878a 0x20422f436b86d6 0x9ce139856e8817 0x9d61a18275068d) (w 0x99a0f8c1f1078d 0xfc410c44138096 0x10ee12f8344885b 0x58a0adc15702b5))) (q (q (w 0x66c2c94163834a 0x13dc1e680a6889f 0xdae02e836a88b7 0xa6a1f8c3f10429) (w 0x55c27d446b884e 0xdae0d0836a88df 0xde227dc0b50ae5 0xab4117456f8692)) (q (w 0x9dc2b645938556 0x8f611e832e8adb 0xbba2ccc30905f1 0x612125c24b0492) (w 0x24c0ef459b82ae 0x167e0f584628b3b 0x8522d0c1690325 0x29a2acc4ed0ab2))))) (q (q (q (q (w 0x6bc10f446b88d6 0x168e189839e835f 0xb322d2c1750331 0xa1c1bc45a785b2) (w 0xa3c11745a98336 0x93426c45ab8522 0x7ac10a44d984ee 0x77c02381728b5b)) (q (w 0x111419b417383b6 0x59c0cc45af88d2 0x16ce0d9837a8b63 0x7722dac44508d1) (w 0x9c01945b782d2 0x16e618a83a08067 0x104e1a084130685 0xb922ddc1f5043d))) (q (q (w 0xc2411745bd81e6 0x16fe18783a08613 0xf1a2e0c22b055d 0x61209bc1370276) (w 0x18c055413b866a 0x95612a8550866b 0xc1c11d856d045d 0x5861f681608aa3)) (q (w 0xdea1f6c4230891 0xa022e1c2df037a 0x13fc0ee45c584c6 0xe7c26c83748b8f) (w 0x172e1e781ce8b93 0xe822e6c1b906f5 0x9e41af45cf8246 0x5c02280088ba3)))) (q (q (q (w 0x43608682fc8ba7 0xe622eac10b03c1 0xdf42b045d783da 0x7940d182148ac3) (w 0x9e413883408347 0x31a2edc2b50bb3 0xbfc07785dd823e 0x177e16682d305f2)) (q (w 0xcb6165832d0261 0x17862ad80e10265 0x116609884590265 0x7722cfc3810b3d) (w 0xfc05245e382da 0x3bc07045e58146 0x77c02381da8bcf 0x28409280288bd3))) (q (q (w 0x324099409f813e 0x49621882c68143 0xb4c16a80c90779 0x47c09742cd859a) (w 0x3140a1853e877b 0x17b602180088bd7 0x65a2f7c0d908b1 0x47c19745f181b6)) (q (w 0xfd61fa81cc8be7 0xcea2fac23f05a1 0x110c19d45f782ba 0x17e60ae81828677) (w 0x922fdc14f0b75 0xd02012c11f0252 0xc5c1d2412986aa 0xc2611d8308862f))))))) (q (q (q (q (q (q (w 0x17642fec3550825 0xc3c0fe83a08bff 0x17fc2b8816f018e 0xd541a183410096) (w 0x180606e82d28bff 0x1202301c0630501 0x1764209460583e6 0xc2e18582fa8c0f)) (q (w 0x5bc083c10705fd 0x12c3038571018e 0x31a303c3430682 0x31a304c145027e) (w 0x364099460b8882 0xe8413e835c8c1b 0x9d41b0435d874a 0x4740ee460f8686))) (q (q (w 0x62c0e0461183c2 0xad4167461381d6 0x185e09182fc8c2b 0x186607880eb0259) (w 0x116230dc1fd02e5 0x17aa30ec1330206 0xc3c17d45eb862a 0x11040ef42fb8206)) (q (w 0x364098461f81fe 0x188e183832e8c43 0xe82312c0eb0261 0x94c18c462786aa) (w 0x34606881308c53 0x10ea315c10b05fd 0x42c30c443b8692 0x18be0dc82248c5b)))) (q (q (q (w 0x178e2f180490689 0x18a61d086290745 0xaba318c0dd0261 0x9f613e8593049a) (w 0x1642185c1030615 0x16461bb8379047e 0x87a319c0f10c49 0x9f41d2463583f2)) (q (w 0x6e431a427d8742 0x18e61ad82548c6f 0x13a231dc0db0261 0xb7c167463d847e) (w 0xdae146836a859f 0x12a2297c52f0981 0x13bc1d6450d8a1a 0x11ea277c3830566))) (q (q (w 0x190625f863f851a 0x87a321c60b0a45 0x10c0ba46458882 0xc22323c1970326) (w 0xdec2a3837704f2 0x17141f6833c8613 0x3bc09843ed84c6 0x151a325c0f30c93)) (q (w 0xdec320464d85c2 0x34c063464f850e 0x4242f64651856e 0x1072329c1dd03be) (w 0x8b414943e587ca 0x48c127441d8452 0x13f627e84a8849f 0x19322b0c3b10ac1))))) (q (q (q (q (w 0xc8c277464d818a 0x5b60b685e289df 0xc622cfc3b30b3d 0xf4c0164319823e) (w 0x3642d2402d8782 0xf4e1b9832e8783 0xc6a2d2c2b3058d 0x40c097431b8452)) (q (w 0x36c067853e8bc7 0xb9e18d82e68cab 0x104a18dc4410445 0x514063465784e6) (w 0x196e2e284bc8cb3 0x140232ec0f30a71 0x10404a465f81fe 0x198e0fa80c68cc3))) (q (q (w 0x76a332c04103b9 0x62c0ed4667823e 0x4fc2dd46698256 0x19ae0a2821e8b77) (w 0xb5c1b4466d8372 0x19c629d82b88cdf 0x652339c16903b5 0x5e0b485a1002e)) (q (w 0xd7a33ac28d0b89 0x11040ed435f82d2 0x19e602081e08cef 0x59c0ec80410329) (w 0x37e06f82d283b3 0x151a33dc0cf0261 0x36c0c942e785ce 0x19fe20f85c48cfb)))) (q (q (q (w 0xe5e14d843b072d 0x13dc1e8842908ba 0x17441bd443b86fe 0x6e416f85d186ee) (w 0x1a0e0dc83768d03 0x31a342c15d0309 0x1a0c06346878c32 0x1a260d980c68d07)) (q (w 0x6c4345c0cf032d 0x17a607f85e88d1b 0x148c347c203018d 0x1a4e1aa83768d23) (w 0x148c197839b06ed 0x1a4634882e102a6 0x6e434ac315018d 0x6e406346978d22))) (q (q (w 0x4c234dc6910d33 0x3dc096469d81c2 0xdbc2dc469f8192 0x80c0a78691065e) (w 0x11fa2dcc6970d36 0x16423b46918102 0x2d4239447780c6 0x1a5e0318186816b)) (q (w 0xfac163834902b5 0x114c1e4843106d2 0x67405b821482b7 0xda6211865a858f) (w 0x11321f5c2630bed 0x52c11143e987d2 0x1a6e0b483448bef 0x11320f7c1ef03e1)))))) (q (q (q (q (q (w 0x4de0bc834f026e 0x191a0f8c067032d 0x324169434f8662 0x19de08486768d43) (w 0xb3a351c2d906ed 0x1a9615a82cf81a6 0x1a9e283811f0a8d 0x99a2e5c5cb0785)) (q (w 0x4ba133c34704ea 0xbb414e46a9826a 0x14ac1cb42ed8732 0x34c09843978a2e) (w 0x1a7e34f81ca8d57 0xc541d2823d0b25 0x1abe32881308d5b 0xe8a1c3c3870ab9))) (q (q (w 0xed4337455d86aa 0xc4e189822e876b 0x5ba337c2b50bfd 0xd641d146b18096) (w 0x185e08d86168d67 0x16f235ac2b30679 0x16f628e8693047e 0xacc2c3843505e9)) (q (w 0x1ade067864685eb 0x130a184c309065d 0x592261c4c5099a 0x3fc2a343ef87de) (w 0x133607f80c6898b 0xe5a2cec1090b39 0x324098439786fe 0xf41f746b9826a)))) (q (q (q (w 0x4e609c821887df 0x1616031858508bd 0xc22188c31105f9 0x48428346bb85c2) (w 0x54c35d46bd824e 0xdfc1c284d68d77 0x1afe16f82d089af 0xa4a360c3b10975)) (q (w 0xde41bb8277047e 0x1b160a0812e8d87 0x51c33d46c781fe 0x33c2c681308d93) (w 0xd542b880c68d97 0xe141c484ce8d9b 0x1b460fe80c68d9f 0xbf2333c1fd0ccd))) (q (q (w 0xe2425c410f821e 0x1b5616c84ba8da7 0x1b5e045838d08b5 0x77a36cc157085d) (w 0x26a082c1fb020a 0xdea36dc003000a 0xab418b46dd85c2 0x81c31342ad840e)) (q (w 0x2440044317861e 0x99a370c0930dbf 0xde2371c19500ca 0x6f436e435f86be) (w 0xdfc1c484d28dbb 0x574131833c8dcb 0xcbc09385468dcf 0xd0435883428dd3))))) (q (q (q (q (w 0x23404783c48683 0x224122829e811b 0x46c063408f8712 0xf161c683f68687) (w 0x22058c0b10901 0xfde0ca859700ca 0x128a358c6c30745 0x1232251c385071a)) (q (w 0x1a4c32346eb871a 0x13d2323c0d705be 0x18ba27ac583023e 0x14205fc151017e) (w 0x14604e80a304fe 0x14742ec82e30525 0x108427141518d26 0xf442a542e38b8a))) (q (q (w 0x160e2e786288a97 0x16422dfc2030b7d 0xb6c2a345cf86aa 0xe4a0a9c0c502a6) (w 0x24c08242db8606 0x151e0218664820b 0xfaa1c0c3810bad 0x6cc32343eb870a)) (q (w 0x18a61c286e68baf 0xbb2323c5b90d75 0xc8c17a42ed86fa 0x199610386ac85eb) (w 0x12e217ac38305e9 0xa3423e43838606 0x1aee06785208d5b 0x582373c1670011)))) (q (q (q (w 0x1fc2b940018002 0x133c19184c682c3 0x134c19184ca898f 0xb9e173853e8997) (w 0x11ca1dec3bd0ca9 0x80428940b18162 0xb9e32482e68403 0x127e24f83230939)) (q (w 0x120e24183230909 0x178a057c0af0901 0x4fc10f44cf827e 0x1284190849c89a7) (w 0x12860a28224893b 0x144e03480410ca5 0x31c06786190b41 0x194e084867303fa))) (q (q (w 0x31a0eec6e703b9 0xe3424c4655819e 0x7760ff81dc8ddb 0x1bbe25583230959) (w 0x4e235ac2630d69 0x52433d4139834e 0x1bc6067812c834f 0x15661e8840d0ab1)) (q (w 0xd1e0238049068d 0x4c409980f10999 0x178608485e08de7 0x109c37ac08b0535) (w 0x2d423d46f789c6 0x10ee36c843a816b 0xb1e163805709b9 0x10ee0f680830875)))))))) (q (q (q (q (q (q (q (w 0x13760dc85650c5d 0x12821c1c3830975 0x8040638565836e 0x2cc24046d9817a) (w 0xfec05346f98952 0x1bee183823c87f7 0x1bda2e0c2290b81 0x22c0e646f7871a)) (q (w 0xb7c34146fd871a 0x171e2ce85c68d07 0x1afa37fc4cd03bd 0x1b7c2e346bf81a6) (w 0xe0c26045c78b3a 0x41608280c68707 0x4b236fc1090011 0x67c0ad470181e6))) (q (q (w 0x1b0636084c082b7 0x16f2354c6a90431 0x55c1ff45bd81e2 0x36c2f881990336) (w 0x173617085cc87ff 0xa12381c313082d 0x138c34847058842 0x7e40b94691814e)) (q (w 0x18ea266c637099a 0x1ada31bc217026a 0xd4053470781e2 0x29201ac05500e2) (w 0xfa40b2402f805e 0x59c33c405586a2 0x65406c86e682cb 0x11942b143e9832e)))) (q (q (q (w 0x15ea232c6750696 0x6222bdc38504c6 0xcba33ac3c90d42 0x140233cc2e10292) (w 0xd6c2b880c70a0a 0x12ec2868533055e 0x12a426c824d0772 0x93431c839e849b)) (q (w 0x12ec12c827d040e 0x12a428685330772 0x93433c80c6849b 0x12a41dc84bb0a66) (w 0xabe31280c6849b 0x93c18a853306ee 0x934194850d060e 0x18e425483b90976))) (q (q (w 0x12a41dc84bb0a66 0xb4415b424d8a1a 0xca62d586dc849f 0x31a213c427053d) (w 0x17cc280450d8a06 0x47406345338286 0x27a312c5710be7 0x5bc0238209000e)) (q (w 0x1184305827c800f 0x96412a835b0ae2 0x126c1958480808f 0x116a04fc24d0952) (w 0x14f416342098a7a 0x934254848f08f6 0xd6e19184b884b3 0xb1a230c30704f9))))) (q (q (q (q (w 0x16414042c7816e 0xa9c21d4639851a 0x10ee0ab8584854f 0x92412383e501f9) (w 0x1bd414f81170042 0xf3c21481d1039a 0x22c19e844b0892 0x3f608186c48043)) (q (w 0x15ca08bc6090261 0x8542728247816e 0xa7e05b841104b6 0x161a1f2c4230509) (w 0x6ac335433b8676 0x15fa224c5bb018e 0x4fc09744e5836e 0xec41ca457f81fe))) (q (q (w 0x4b2181c37d0606 0x3a427943958b9e 0x19e62d5851c8cd7 0x4ba350c10b0d51) (w 0x374099466b8cd6 0x1bd60a6812e8d8b 0x9c4197823b0625 0x1a4c296834501e2)) (q (w 0xa72189c35505c2 0x4ba14ec39905d6 0x3c41a142eb898a 0x88611182210733) (w 0x3408c817b07c5 0x86401a807101ca 0xcaa006c0ab00e6 0xacc2d740358166)))) (q (q (q (w 0x36006821480e7 0x36c2e982b70ae9 0x2ae084810b0b42 0x13da072c541018d) (w 0x5742c4417b863e 0x3fc0fa8668898b 0x1b5a2a0c5bb027e 0x42c335458980ae)) (q (w 0x19a625186cf0ba7 0x42c17d86710c35 0x1b3c26b84a3018e 0x90422a42fb8cd2) (w 0xba03ac07500f2 0x494234402f8062 0x8ac11f835e8063 0x1e60b485d105ca))) (q (q (w 0xe92092c143018d 0xc6406080510b82 0x9e414982290052 0x5241bd83770ba2) (w 0x75c07f86c901e6 0x45c306834303a6 0x59c0b484f30c42 0x6343738067031e)) (q (w 0x11ec05b84a882cf 0x8a627084b683af 0x8a417d83ed0979 0xf9c0b3422b897a) (w 0x18142544167831e 0x24e049843e831f 0x14ec099818b00f1 0x31a03cc1090ab6)))))) (q (q (q (q (q (w 0x1e408481a70a02 0x31c0a286f080f3 0x4262a0844903a6 0x150408481ab018d) (w 0x64c28f86548213 0x150406341098212 0x45a084c1090356 0x164271418b81b6)) (q (w 0x8fe09f864483a7 0x6be09f8441035d 0x130208bc3bd022d 0x18fc2a542418746) (w 0x12dc26f8321071a 0x6b40c584bf0936 0x14c425d823f0336 0x45a084c1af0212))) (q (q (w 0x4260d78109027e 0x392054c3e10151 0x142c37e40e58212 0x126c23d848102c2) (w 0x145433b86608213 0x58607580c6822f 0xa0a0c5c2390649 0xd542c141ad80ba)) (q (w 0x116c237842e835f 0x59e0b381968473 0x151a0cbc0d909e5 0x5820b2c165023a) (w 0x6642db8569023a 0x12c20b0c169032a 0xbec25684ab0d6a 0x59e0b38192847f)))) (q (q (q (w 0x19c06a81b10321 0x3540d981668323 0xb9605581948507 0x1b9218cc6ad0501) (w 0x168406780c703fa 0x194c372432585f6 0x45c343435f85f6 0xbec1a38091056e)) (q (w 0x45e09080c68123 0x2406c86190256 0x754192835f0122 0x1a6c12f83188123) (w 0xfcc2068349083e 0x11f405b86ad042a 0x6cc0d884ad09a2 0x2ac063819b0356))) (q (q (w 0x5842b4805301fe 0xbec1d381e30122 0x31c06786f28123 0x24433980ff05ca) (w 0x4ca048c38905f6 0x24429b40ab8202 0x4ae11081da8123 0x4e20d5c3b30b59)) (q (w 0x6e43234139876e 0xb961d7846483ab 0xb6a18cc3890d69 0xee431b42db8762) (w 0xa9e1bf82a6864b 0x15620adc3b702b5 0x93410b4347876e 0x3140ea420f841e))))) (q (q (q (q (w 0xc0e18f830283ab 0x31a16dc31f05b5 0xe9c204435f836e 0xe261c484ac874b) (w 0x5dc137803700a9 0x6841d28071030a 0xff41eb828d00ba 0xde20f8451084a)) (q (w 0x189a02ac2df056d 0x1b4411783a304a6 0x1c61aa82df05ba 0x14da0c2c13501a1) (w 0xc6a048c09102d2 0x8a4018426f827e 0xc617d84b7097a 0x162a057c0af08f5))) (q (q (w 0x11ec25f81a100ae 0x2f605e82008637 0x123a0ffc1ff0b8d 0x162424d431b8636) (w 0x16321d1c48f08f6 0x2ac22c43a581d2 0xebe02b83fa8157 0x123c23d805708b5)) (q (w 0x22c1c685ca8763 0x2a61c680a88767 0xd82095c1f50255 0x2b4100427984f2) (w 0x157409384168403 0xede0f582c686c3 0x33c35d80f10b41 0xef606286ae8773)))) (q (q (q (w 0xede12683b70951 0x122c23f81f3094d 0x4960a4812483e7 0x19f406d85670bd9) (w 0x177417f43e18be2 0xc8425542f985f2 0x18c24843ed895e 0xe7431282fc87e7)) (q (w 0xbec26c83550a6e 0x189c18786cc873b 0xbec29b84d9073a 0x159427e430f878a) (w 0xbdc096439d815a 0x3cc07781510813 0x105c18685ab06e6 0xc3c1b080c70ae2))) (q (q (w 0xc3617d83c506aa 0x3ac0d984090bfd 0x105c186869301e2 0xf141878361018e) (w 0x1292186c53705f6 0x2d2187c30d071a 0x6c0194373873a 0x117429582ec873b)) (q (w 0x22c1e885870766 0xece131836a85db 0x206040808b08fd 0x15c21e2c4210c71) (w 0x113c1c3441786aa 0xf241ed84010d0a 0x35c0b3442187ba 0x10be34680c681af))))))) (q (q (q (q (q (q (w 0x107c04c813b0501 0x107e15586b28277 0x123a224c127018d 0xd84366444f8b0a) (w 0xd5433c86c288a3 0x7c60da81f088ab 0x11762ed863d045d 0x119609886c90685)) (q (w 0x11be00480d90266 0x75a1a9c44d06a5 0x17bc004447d81ca 0x55c0c8834288ff) (w 0xf3c27d81d108f2 0x64607b80e504b6 0x5240ba861507d9 0x4cc098834301e6))) (q (q (w 0x5d6072800901b2 0x3c40a4867d07d9 0x6441e181750686 0x4c424c8471049a) (w 0x39400480d90266 0x126404586ed08fe 0x65c004417581ca 0x12d20c8c46f02ea)) (q (w 0x15ec1508391073e 0x4178803d0602 0xbd41d68245086e 0xccc06f84ab0dde) (w 0x9340bf84b10576 0xe2425681c70016 0xf60bb834901ca 0xf4122c6f3002d)))) (q (q (q (w 0xf606c813301ee 0x8fa122c0d90489 0xaec06f86ef0b6a 0xe24126803d048a) (w 0x1bbc039403d81ca 0x12c415d80df0956 0xf407284ad049a 0xe2412284b104c6)) (q (w 0x11bc0ba819101ca 0x39427e403d8012 0xbec1b484f680e7 0x31c0a1813082eb) (w 0x24417d41918506 0x64606c81908123 0x4cc09880ff02a9 0xa0c0c880e501b2))) (q (q (w 0x165c0ab822a82ab 0x6460298641002e 0x99c263867f0819 0x66c0c6842d0432) (w 0x39412680530322 0xadc09a8091000a 0x7141f440918c82 0xc07280910d96)) (q (w 0x10ba048c0d90262 0x24607f809100ce 0x24406f82450575 0xf40aa80d90266) (w 0x65c0398003000a 0x1b2436380c68123 0x187406340918122 0x37e06c80030122))))) (q (q (q (q (w 0xa2084c1f30211 0x1b6c084805104a2 0x1a4c06081570416 0x3c438386c90326) (w 0xf407280df01e6 0xc048861d000a 0x7c423e80d90262 0x108c140402981b2)) (q (w 0x6ac26d84e2807b 0x1600283c080a3 0x13c03b8277005d 0xbe019812104ae) (w 0xbc06380d50031 0x2b4039801b0df2 0x31a00cc06701ca 0xc2f7401b834e))) (q (q (w 0xce1c6849a805f 0xca00cc01908f9 0x1140b0404f8122 0x5a42ba82670092) (w 0x42c2a281da808b 0x5a402084f1018e 0x1060b486d30baa 0x43c09383b9018d)) (q (w 0x1b4c02080090046 0xcc17d804f02d2 0x10600185e08047 0xc2400185e70261) (w 0x534097811d0222 0x50c096404f8a46 0x5ea039c0d901fe 0xc841f8407786fa)))) (q (q (q (w 0x7e00f83ee8123 0x180a002c0670009 0x15c27140d5850e 0x426304855681bf) (w 0x31a087c11d025d 0xe3c175865f0c96 0x4bc08e82e6824f 0x586220852282ab)) (q (w 0x1ba40aa81530c85 0x1a720a9c38f0a46 0x43c09781110006 0x1ba40a9864d05b2) (w 0x49c072838f0a46 0x11ec04583ae8007 0x66c064849b091e 0x88405681bb024e))) (q (q (w 0x1a64072812f021e 0x4bc08084590006 0xe00181270d32 0x4c2088c10b0d89) (w 0xa340d641278292 0x55637d846082a7 0x1a9a0bdc23d04f9 0x49431d418d85b2)) (q (w 0x36c32e8130824b 0x4c408d80c70323 0x167a0cbc0db0a76 0x17e20d6c13d0172) (w 0x5741fe83cf0d3e 0x87c2bf82ae838b 0x7ce30481f183f2 0x82e23d805d0cb5)))))) (q (q (q (q (q (w 0x88612681f30d81 0x934115c0e5091d 0xadc34180c6847b 0x12c1aa8129047f) (w 0x7e4101816f02e2 0x93407285310d82 0x4a621080a68097 0x12f20b7c68f0499)) (q (w 0x108406f4171835e 0x6be12680570116 0x8fe2938355047d 0x12f201ec25f0079) (w 0x1a6412642458a12 0x14c40a6817a84a3 0x18cc2988695049a 0x99e12685310a46))) (q (q (w 0x99c09f866d018d 0x133424d4277849a 0x3942478331035e 0x166c28441af849a) (w 0x1bdc1ee825f0792 0xa84110849b01be 0x15c0d784bd0aba 0x16e4072848f08f6)) (q (w 0x99c10f81bb0336 0x93413b8223015a 0x14c4325862281bf 0x93406f8203018e) (w 0x88631980c6835f 0x2b4111c3cd08bd 0x20c072848f0c5e 0x7e424d82050902)))) (q (q (q (w 0xe52133c24d01be 0x73c25e80f70cde 0x20c1338407070e 0x1a64247849b0902) (w 0xe9c06381af0b72 0x81410181e301ca 0x6be12680df03f2 0x6bc0e7c1450d1d)) (q (w 0x37a0d7c24d01be 0xf8a0e7c24d039e 0x3ec07c803b02f2 0xbc419e8339002a) (w 0x10cc21b84450592 0xfd429284050806 0x78c1d483a7070e 0x574064830101c6))) (q (q (w 0x34c25b84b90566 0x14c4324832f0262 0x37c0b781cf035e 0xd9c03f8488802b) (w 0x8141d484330b4a 0xd4a01dc24d01be 0x9a41b28179078e 0x72c19e833901f2)) (q (w 0xe9c01d8405088e 0xacc06f81e3071e 0xbbc14a833c8077 0xec0e284390896) (w 0xe9c0ae82b3002a 0x38c25c81e30752 0x34c25b80c90602 0x14c4324832f0262))))) (q (q (q (q (w 0x37c0b781cf035e 0xee1a084bc802b 0x4c4328839b002a 0x14c40b78649065e) (w 0x7e40d78203039e 0x5612680df01ca 0xce41a4864906ed 0x5741d38403088a)) (q (w 0xaec16784b70566 0x8fc25e83870972 0x9440f181af0096 0x80c00a85b9018e) (w 0x20c0e7824d01be 0x93406f82050902 0x37c0fc849b047a 0x12e2978015849a))) (q (q (w 0x1b02041c6f50499 0x20e04180df802a 0x32e06580cd02b1 0xdbc07f80e50681) (w 0xadc08e8523065e 0x9340a6811f0a0e 0x20c081804b01be 0x1694064861c819b)) (q (w 0xea434283f90866 0x12e407f849b0202 0xcbc16a819b0206 0x53408f8507096e) (w 0x148c0dd847b00ae 0x8f41268083023a 0x33425e40f98096 0x31a066c0df01f2)))) (q (q (q (w 0x93406f804b0b9a 0xf4c29140cd819a 0x12c126811d023e 0x31a041c0cd0106) (w 0x20c128830905c2 0x5606f804b002a 0x5600a86090499 0x78c33182170965)) (q (w 0x10340c4815703b6 0x541ee83d90792 0x134428684d48097 0x14ec26483230642) (w 0x242ce82088107 0x20c216819b03b2 0x4bc099813501b2 0x182c07284b30046))) (q (q (w 0x182c0ef40cd802a 0x32402580a681bf 0x4d403e80cd092e 0x12e09980df025e) (w 0x45a066c55b01bd 0x12a06fc12f0ab6 0x31a07cc55b00c6 0x24c2bd40fb8ab6)) (q (w 0xfa404184bd06ba 0x3e402984970ce6 0x184c23a80b90096 0x15fc0a081230966) (w 0x37c0ed813301f6 0x334097807d0ab6 0x192c1bd404b802a 0x145c14e4083837a))))))))) (q (q (q (q (q (q (q (q (w 0x1532049c0150a56 0x31c36883a10246 0x51c0a080c6819b 0x22c0f581cc81bf) (w 0xa94182839281f3 0x14a425e40fb802a 0x47e1a284bc822f 0x12f20acc2b50979)) (q (w 0xcc415d416f89fe 0x6be19f84bc82f3 0x84a0e2c0150431 0xd5425e41cb802a) (w 0x73e1ac84bc839b 0xc9a0ecc01506d9 0x5a425e41f9802a 0x8261ab84bc82d3))) (q (q (w 0x8520b5c16b0979 0xcc415c4213802a 0x85e00a858a842b 0x12f210cc01508cd) (w 0x541e8423d89d2 0x93600a84ec847f 0x11a2128c0150785 0x542c34267802a)) (q (w 0x9de00a84f684d3 0xdaa13ec0150759 0x9cc25e4283802a 0x9d613a84bc84e7) (w 0x12f2146c01508b5 0x176425e42958826 0x68e00a81a2853b 0xb32152c6070979)))) (q (q (q (w 0x5427742af802a 0xad600a85ae8567 0x12f20b6c16d0979 0x5c25e42b98c1e) (w 0xaee33984bc802f 0x12f2164c5a10979 0x542b142cd8c4e 0xbae1988680859f)) (q (w 0x12f2177c69b0979 0x5423142f18d26 0xc162ae84bc8603 0x12f2193c51d0979) (w 0xbd2199c015072e 0x1a9425e42f5802a 0xcf600a85ca8673 0x12f20b9c33102e5))) (q (q (w 0x13d425e433f8dc6 0x5460a884bc8683 0x152a1a2c5cf0979 0x541c04353802a) (w 0xd5e19886b686ab 0xb1a1acc0150dad 0x541ff42c7802a 0xd962e384bc86bb)) (q (w 0x12f21b3c0150d51 0x56c25e4317862e 0x12f400a82a682b7 0xda62de84bc854f) (w 0x12f21b5c0150af5 0x54216436d8ad2 0xdf62fe84bc86df 0x12f21c0c52d0979))))) (q (q (q (q (w 0x5401a43898e06 0xc4e18984bc806b 0xcaa1c7c0150989 0x54006432b802a) (w 0xa7e00a829e801b 0x12f21c8c0150d41 0xcc42e843938cae 0x8e600a8238872b)) (q (w 0x12f20c5c0150315 0xcc4018407180e2 0xcc417d4031802a 0xcee00a833a85f7) (w 0x12f21b0c3610979 0x541f841ff83fe 0xbb600a82ec872f 0x2a218dc0150635))) (q (q (w 0x105c25e40a9802a 0xe8600a83b28737 0xec21d1c0150745 0xee425e43a7802a) (w 0xeb620f84bc8753 0x12f21d7c4550979 0x5404843b188ba 0x1619880048123)) (q (w 0x12f21d9c4510979 0x5403b4045808a 0x54198817480ef 0x5d6198820a802b) (w 0x82e375819f061d 0x12a2187c0c50a91 0x26c05143318602 0xc7c24a409b8bca)))) (q (q (q (w 0xb5c2d240a38926 0x15cc13183c485af 0x171420782668773 0x8b413f80748783) (w 0x8b60ab811e80eb 0x11a13fc1590c55 0x50c33243c389b2 0xf3e16a81d8878b)) (q (w 0x27a080c101025d 0x5ea1e8c2510822 0x5ee0a18315021e 0x8b218ac2dd0701) (w 0x2840c1422d8692 0xe1c1c7821101ee 0x9a420082670792 0xd2c14140a182ba))) (q (q (w 0x126c02e86848307 0x42c0bc4283891e 0xe1e2b783ea8703 0x12a2141c3fd0505) (w 0x5e4169438f833a 0x84a1e9c4f305a7 0xe0430043e9833e 0x98c19d43818d8a)) (q (w 0x94420881ca87d7 0x158428b82688397 0x66c11c43ed863e 0x138c04584268473) (w 0xd6e1ad84b687df 0x31a1f2c3e504ed 0x32c0c343f1817a 0x89630482248197)))))) (q (q (q (q (q (w 0x894319826f018d 0xf2404380ca844b 0x126c1338217051a 0x123c25b854d0646) (w 0x63428040878226 0x6ec23d8057010e 0x123c25c819b0d32 0x53411280ad01ca)) (q (w 0x13a043c5b90dca 0x148c374866305b2 0x3942dc864d010e 0xb9c374404f829a) (w 0x88a043c04f029a 0x126c240827700fe 0x123c31a82050a6e 0x43c04340cb81ca))) (q (q (w 0x12e425b83230196 0x148c0a68225015a 0x32e35580c6810f 0x21e0a6808702c2) (w 0x5860bd810f8442 0x584187854d018d 0x13e20bdc087029a 0x10fc176809307b6)) (q (w 0x2f424081ed00fe 0x5ec24d810f0386 0x12e40b084c10dca 0x13c11280ad091e) (w 0xe9a027c08701ca 0x2c1af831b003e 0x4bc07b86df05e6 0xd241a6834b02da)))) (q (q (q (w 0x9a42298435076a 0x1304372838304ce 0x2b434c84bf03e2 0x12e402784bb063e) (w 0x66c07284b7038e 0x1534112821b043a 0xfb2005c225043a 0x7dc26086e5087e)) (q (w 0x12ec10f863503c6 0x196400584b9009e 0x32a005c00b0b76 0x2e304800b0afe) (w 0x123c00fc06306b1 0x12ec18f80ad01ca 0x13c112849b0972 0x49c063400b8016))) (q (q (w 0x55c06481e101fe 0xd92027c46d0d2e 0x7140f181350c62 0x13c04c840d0426) (w 0xc041368136809f 0xc7c18183ed072e 0xdf403882b6810f 0xc7c36a84b680e3)) (q (w 0x126c03f828d0646 0x11ec147806300e2 0x14640ce82f1064e 0x12a424784b90336) (w 0xd426d858080e3 0x91201ac0b300c6 0x108c0ab828104be 0x1fe02e8277042e))))) (q (q (q (q (w 0x11ec03f8539091d 0xdd40cd82870b56 0x94c36981cd05e2 0x4c2049c305059a) (w 0x5c411782730596 0x94c04982d905ba 0x12ea049c305059a 0xc14049831f0786)) (q (w 0x1afc0df40938972 0x1a04cc2910016 0x9ec189825d0182 0x168c1c480c70b56) (w 0x2c25d84d90d7a 0x7341ba84b9063e 0x6f422485c8800f 0x264003807f08f6))) (q (q (w 0x123c0e68375050e 0x12e41c581c70336 0x81c37c83d0800f 0x12ec063831f0406) (w 0x66c00382d905be 0x24c25c838b038e 0x1fe15b803a800f 0x1e0e681c7000e)) (q (w 0x174c04cc61f018d 0x4d40f181548167 0x2f60cf81c507d2 0x31a060c20906f1) (w 0xa52065c12f0206 0x5e42bc410f853a 0x10442af81c4824f 0x13040f984a8826f)))) (q (q (q (w 0x5860b5800882ab 0xd242d4416d84ea 0x5c619d82170782 0x5ee16f81b30729) (w 0x15e23d80570519 0x84a00bc687002d 0x1b820c6c0a709b6 0x5e15d81fb002e)) (q (w 0x2e609e80b906dd 0x32a0cfc3590935 0x15f434840cb8672 0x29a0e1c1c70116) (w 0x3cc33d41e18afa 0x7c632582f083db 0x75c05681b90941 0xdca0fbc0830373))) (q (q (w 0x7dc147820384ae 0x155423941b98372 0x7c60de81f083ef 0x78c2608365031d) (w 0x62c1518418840b 0x7bc07d82db0432 0x12ec25c848f0706 0xcc421e84a90982)) (q (w 0x67a07dc4c3047e 0x3ec1d282c900a6 0x1b4c0dc80e30986 0xdec14380e9026a) (w 0x1afc07983770692 0x3ea0c5c149028a 0xa1c1a484a903ee 0x192c369837b06ee))))))) (q (q (q (q (q (q (w 0x6e435f864d01c6 0x95a071c18b0cf6 0x192c1bd80fb851e 0x2c071418b837a) (w 0x38e0de81f10316 0x62e06286d909d5 0x12dc24d83210359 0x12a423984c10976)) (q (w 0x3ec184818b035b 0x192c2e9837b05e2 0x38c19c81bd018a 0xda42e981ac81f7) (w 0x3ec0a48145028e 0x1302071c0e30672 0x22c0f040fb86fe 0x51c07b855a828f))) (q (q (w 0x6e418684770936 0x394071866d03c6 0xbc20c5c00b0ba6 0xb4202ac15100aa) (w 0x38c02a80eb01ea 0x54614e837c80ab 0xe6c0a88055056d 0x15b417b861880ab)) (q (w 0x6f61cd815100aa 0xbdc0de83450259 0xec41b481510ada 0x38c20e80550aa2) (w 0x8ec14940558736 0x156071839b00aa 0x8fc24e84f9091d 0x6e431683d9061a)))) (q (q (q (w 0x546071841d0762 0xa940a88409065d 0xdc407880eb01ea 0x43c07580f5049e) (w 0xc7c10b40f586e2 0x11ec25d84b900ba 0x9c408f8157091e 0xc3c15b85f50526)) (q (w 0x3ac0cd80e30da6 0x1541b8810f01e2 0x6ac316849a81d7 0x1540dc84c10952) (w 0x1034075819b0316 0x52418440eb81ea 0x31419084bb05c2 0x9440ab829e81eb))) (q (q (w 0x12dc07a82170746 0x12a423d819d00ba 0x3ac247837f0d7e 0x6e407180550316) (w 0x1a2a075c0550982 0x38c0d9816b00d2 0x64a07ac0eb0052 0x3ac0d980f5019e)) (q (w 0x6cc0f6837a819f 0xce425b40eb819e 0x7ac04380910972 0x123c254849b033a) (w 0x1304186836308f6 0x15c410482550976 0x3d610482548123 0xdea087c0550981))))) (q (q (q (q (w 0x18b408583df0e02 0x61410240c5818a 0x12e418f830306de 0x67412a84bb018a) (w 0xdfc23d848f0952 0x8240758091021e 0x15406785710692 0x1560dc80e30316)) (q (w 0xf2c355813503f1 0x12e41c1831f04fa 0xcaa048c6e50976 0xe141f540bb8176) (w 0xebc18882b6818b 0x7341b083930a0a 0x40c0918116819f 0x8e41cb40cb8196))) (q (q (w 0x16cc077816681c7 0x1f405940ef8366 0x604142410f88be 0x32416941178566) (w 0x9dc34b83910986 0xf641e683c9081a 0x5c1b6415187ba 0x9341168216802f)) (q (w 0x61618f82d68303 0x117a0c5c0af04b1 0x6220dcc0630e0a 0xc7c24241bd8a22) (w 0x12041aa849a83c3 0xe7a0f6c3830982 0x8440c341ef85ee 0x7c6133833d0792)))) (q (q (q (w 0x77a0fbc3d9014d 0x18420efc11b0242 0x6cc06b41f980fa 0x37c09840d78bae) (w 0x35e06b817a8367 0x4fe0a0813f09f9 0x5ee09883990265 0x3a607480f305a1)) (q (w 0xaca042c0850519 0x622008c0110026 0x1e437340f382ba 0x41608281dc80f3) (w 0x9dc1e681d308f5 0x41429e418985f6 0x1904014824700fa 0xf3407284a908f6))) (q (q (w 0x62424d82fb04ee 0x31c0fc8246820b 0x126c082802900f2 0xbec13b83cd0312) (w 0x394254847b0c82 0x1f430880c6820b 0x5c424d815700ae 0x190417d818904c6)) (q (w 0x11ec082848f00ba 0x1f42ca853c820b 0xb140c38057071e 0x163c02e84b707ca) (w 0xff407782b1091e 0x94424d82b502ae 0xbec0c48263018a 0x4142b8834908f6)))))) (q (q (q (q (q (w 0x31a062c2870c82 0x416057820109ba 0x1904143818783ae 0x332062c0c5015a) (w 0x1641ac40cd839a 0x24c15b41898936 0x6260c4847a8127 0xc9c0e685bf000d)) (q (w 0x1b4433382cc800f 0x9dc1e6824683a7 0x1f40e984c106fe 0x5a425480c70c22) (w 0x31402a847b01ca 0x187a0e9c1890c82 0x15e02b81dd80fa 0x334260837f018e))) (q (q (w 0x1540c481d3091e 0xe4a0c4c0c50c82 0x73418b82070126 0x11f40c440938766) (w 0xa9c100848083a7 0x75c06380070982 0x624143849b03a6 0x1e32080c500aa)) (q (w 0x85c0ab812b018d 0xdfc23e848f03ae 0x15400380cd0982 0x1b405680c50c82) (w 0x1e23d818900de 0x6940d580bb0551 0x89c0d183c70856 0xf64124840d0832)))) (q (q (q (w 0x1641f784e30dee 0x51c08a820e80db 0x1b41ec81e7081a 0x16425481d709c6) (w 0x66c221838680db 0x22c271844f07b6 0x412037c48f02ba 0x1b4072806f015a)) (q (w 0xa2c1d58641050e 0x1c02c82630512 0x144c2f8406f88f6 0x12ec19084b70a36) (w 0x3bc00386d1008e 0x11aa05dc2870c82 0x184403e86e1087e 0x75c06380bb00f2))) (q (q (w 0xa1c07280ef0052 0x16413183ab0c82 0x1bc24d847b000e 0x7ec0fa818a80f3) (w 0x2ee07f817303c6 0xc7c25c8151021d 0xc3a062c3ab0976 0xb8432780f10ba6)) (q (w 0xa1c0ce80c5008e 0x31c247847b0c82 0x1bc24d80790176 0x8543154047800e) (w 0x12a40f982eb06b6 0x190405d80c7008e 0x1e4037849b000e 0x11c0568186808f))))) (q (q (q (q (w 0x27a023c641050e 0x1be19380930336 0x13040d5816301f1 0x1b40d1826500de) (w 0x44c0bf80e50952 0xf6c2008055018e 0x16427183d9081a 0xedc260406d8936)) (q (w 0xf64206808b00de 0x1be24d805909c6 0x1bc03cc4cf0015 0xa24063806d091e) (w 0x11ec00383ab0516 0x11c3208055050e 0x75c10080ae80db 0x190402a80c700da))) (q (q (w 0xccc1ed406d808e 0x1f421f818f0ae6 0x3940b4836d002e 0x32c25b40178982) (w 0x190418f83210972 0x952003c047000e 0x3fc00b81bf0182 0x11ec0368287019a)) (q (w 0x15406380070976 0x10ea037c0470c82 0x17ec0ed807d0336 0x12ec03781f50ad6) (w 0x3fc00b848f000e 0x1b4066847b018e 0x1e320804700aa 0x75c0578201018d)))) (q (q (q (w 0x19040238055000e 0x5e0f580e2800f 0x52023c2c30041 0x1be02c806d800e) (w 0x104412d83d70019 0x6a41408089084a 0x12a413180590772 0x24e00380e5097e)) (q (w 0xf5412d800d02a9 0x4ec212849b081a 0x5d40c1808b0112 0xee41d084770342) (w 0x1c25f848f04c6 0x55414140938126 0x6842e282e5084a 0x2dc02c80e5091e))) (q (q (w 0x1c04984bf03ae 0xd2412f82ee8127 0x109422b8639059e 0x27e0d48169053e) (w 0xe4c25d815909bd 0x7ac26083470c46 0xe5c16a8349026a 0x126c1a9824d06de)) (q (w 0x1c04f84bf0066 0x12a425f81a90126 0x16c04640b781ca 0x98413682810536) (w 0x16e0be81eb06a2 0x113402d809f0935 0x4640be83c70186 0xe5c211842901ce)))))))) (q (q (q (q (q (q (q (w 0x9dc1a9824d06de 0x24c00380b70da6 0x39425484bf0352 0x114c1e7823c80b7) (w 0x6a402c84e307ba 0x23607284a9097e 0xafc05bc45303b1 0x22c271850f07ba)) (q (w 0x12ea05dc4b700b2 0x23425c831f024a 0x24c003849b0176 0x39425484bf0352) (w 0x12fc049809f00b6 0x16e23e80e50952 0x14fa046c159055d 0x27e18386230c96))) (q (q (w 0xf613b803d0301 0xfec1ee82c1016d 0xa5c04684b708be 0xdfc01b81530502) (w 0x1740d086d3071a 0x126c04680ba806f 0x68402e8037007a 0xeb426040b7891e)) (q (w 0xedc24081e304aa 0x12a40458035058e 0x12e418f800b0976 0xdc01e849b016e) (w 0x2de24781a100ba 0x2ee1c884db021d 0x42425440c1891e 0xcb416840c18182)))) (q (q (q (w 0xfec06482af0187 0x31602e81a10a7a 0x1b8430080dd0185 0x12ec25480c5009e) (w 0x12e41ad831f0016 0xdc01e80b70182 0x12fc24781a100ba 0xde02d8093000e)) (q (w 0x75a027c1fb0dfd 0xcc1bf84c103e6 0x30612e84ba816f 0x23425b40c38642) (w 0x2dc01e80b50186 0x123c25f81a100ba 0x1c049805b006e 0xf400581d6807b))) (q (q (w 0x1a5a01bc47b006e 0x11dc036403d8d72 0x3d4351405b81ca 0x1a408d860c80bb) (w 0x17c431d867d0086 0x67c0b486108087 0x31c011828d00fa 0x1bc02c803701d6)) (q (w 0x7340fe86b080db 0x15c247408d806e 0x31c0cf806d00af 0xdc037805900aa) (w 0x1640cf808d01f6 0x15403681bf018e 0x5ea036c03700de 0xb8c24d406f81b6))))) (q (q (q (q (w 0x164049c007011b 0x10e0378042816f 0x1be01b8055018e 0x31624f85030939) (w 0x12dc28183210975 0xdc02a80c706b6 0x1b405b806f01bb 0x15cc044800c80df)) (q (w 0x104412d83d7033a 0xb8c212848d0932 0x12e2006c0590b8a 0xd0425d8059863e) (w 0x1540df80c700ba 0x5040d6405d806e 0x178c1ad40898286 0x31c02e80cf0112))) (q (q (w 0x1bc0068055037e 0x3601b800700da 0x17601b80d7018d 0x172034c16500d1) (w 0x19540b340438086 0x130a02ec0370d12 0x85407f81070a02 0x34036804300ba)) (q (w 0x17635f80c68087 0x18ac1ad406f806e 0x1bc10a800d00da 0x3fc220817280df) (w 0x10e021800d00de 0xa428a8069018d 0x1a601b805502d2 0x4b40b7812103b5)))) (q (q (q (w 0x12a2037c0ff07ce 0x76c03e81e3058e 0xb2c1bb81af0c22 0xf72037c0ff00de) (w 0x55c2b980898cea 0x2de37f81db00fa 0x2dc0f181fb0315 0x32c05186c500de)) (q (w 0x31c0df865f01fe 0x34036806908ee 0x3601b804300aa 0x3402180dd00d9) (w 0x7cc1d1400d83ae 0x15c063404381ca 0x15402183a301f6 0x3402d80e5006e))) (q (q (w 0x39423b80928087 0xbac063405783e6 0x15e006803700ae 0x15cc02b81dd0935) (w 0x1714212825b05c6 0x340728477000e 0x16e16c853280af 0x34034c079018d)) (q (w 0x15e01b805700aa 0x4bc06380ff0119 0xdc00381d5029a 0x1272036c0e508ee) (w 0x854003862b05c6 0x1b426180e508ee 0x1e02b8043001a 0x16e42f180030995)))))) (q (q (q (q (q (w 0x10c02b80c7029e 0x1c01b8055001a 0xc26784c28007 0x3401b8055018e) (w 0xe00380570086 0x2d410080bf018d 0xc0068037015e 0x150c004400388f6)) (q (w 0xc09b819b07ce 0x360bd85f0800f 0x4c11a83bf0835 0xf94042801d046e) (w 0x123c031833508be 0x9dc1e682bd032e 0xdba009c2fb04c6 0xff428c84a9007a))) (q (q (w 0x3200ec48f04a2 0x54029801d01b6 0xd3a006c2fb0026 0xc0da80db02ce) (w 0x139a01bc00d0027 0x170c146807d0132 0x36001800d050e 0x3401ec063091d)) (q (w 0xf400a400d806e 0x3617d8037001a 0x5606d84650a75 0x1a1424d80c907a5) (w 0x123c28c80630d2e 0x13f412883fd002a 0xe043704037801a 0x5742e1849b0132)))) (q (q (q (w 0x18c3018171050e 0x1be401b8197091e 0x98c00182770846 0x2f2006c2fb001a) (w 0x1f404c4037881a 0x5ec1f04043814e 0x22427c405781b6 0x1b6247806302ba)) (q (w 0x57413182b10041 0x15a037c48f00da 0x15a03cc49b0702 0xc03c81c7000a) (w 0x1bc24d4005824e 0x15e24782e90176 0x126a03cc65f018d 0x12ec29a807900da))) (q (q (w 0x15c0bc84b9063e 0xeac25480050a32 0x40c0994005801a 0x5cc2a2805c80af) (w 0x14009849b0216 0xf74158867480bb 0x18c13184f90042 0x1bc02e406d82ba)) (q (w 0x1400983ab05d2 0x169c25d4013801a 0x5e400684b9063e 0x2ca002c0050026) (w 0x1437c81110dc2 0x3dc20181d08027 0x8415882ff0cea 0x98c045806302ba))))) (q (q (q (q (w 0x4c24d8015091e 0x13f400683ab05d2 0xc7c0604013800a 0x13f400680130972) (w 0x18c0794005800a 0xc19480c6801b 0x854185801a8027 0x11c1ac4015800a)) (q (w 0x98c03181b902ba 0x139c25b849b091e 0x5400282fb05d2 0x5600282150c56) (w 0x6e00181b106ad 0xbe2010c10305fd 0x7a00dc62b0036 0x126c25d848f0642))) (q (q (w 0x85400a801b096e 0x1410a862b000a 0x78c0f58240802b 0xdac07183490542) (w 0x98c2738443066e 0x126c1ad822904d2 0x5417d80050952 0xc0338006803f)) (q (w 0x1cc1f38008800f 0xc003842f0b62 0x401c8084808f 0xc6404782b502ee) (w 0x324159823304c6 0x9442148443008e 0xd6c114827704d2 0x71c25484b9096e)))) (q (q (q (w 0xbec002817f003e 0xc8c2494001802a 0x18a200fc3f300c6 0xd6c11482690886) (w 0xbec002849b091e 0x11e0008039802a 0x10e13b83cd0085 0xeec17a82430829)) (q (w 0x23c07b8011010a 0x1344031833504c6 0x10a41e6848f0096 0x31a008c2fb04ee) (w 0xa1c00180110dba 0x45c1b1823704d6 0xc6400e8603056a 0x12dc247822904c6))) (q (q (w 0x9a421184430972 0x197c00a82fb04ee 0xd6c00280470002 0x2e2000c015000a) (w 0x55c01681950336 0x184054808f00a6 0x98c1ac831900be 0x110c13b84290936)) (q (w 0x1c0cc401184d2 0x137c0da8590800f 0xd2400380c90062 0x98c18c82b502ae) (w 0x12dc25d82290022 0x94400184a90972 0x426182690886 0x1e00a82fb000a))))))) (q (q (q (q (q (q (w 0x20c02140118072 0x7406a800300c6 0x1c008848f04c6 0x426182770846) (w 0x6002801505f6 0x1e00282150035 0x3242c88185097d 0x12e400284b70326)) (q (w 0x612008c4bb000e 0x6d40bd84bf0192 0x12dc00184bb0022 0x97400384b9000a) (w 0xc6415a81570692 0x12dc00084fd04c6 0x110c00382290972 0x14133843104d2))) (q (q (w 0x14003835b05f6 0x126c27380a0800f 0x12a4003848f05f6 0x92c14c40118002) (w 0xeec13584150486 0xc6404782b502be 0x4431584b90452 0x98c1f282310466)) (q (w 0x123c10a80630b8a 0x10a421184b7000e 0x9a4221843504ee 0x13f406182fb000a) (w 0x60028001096e 0x4a424d40058456 0x204000800500c6 0xc36c814d0aae)))) (q (q (q (w 0x1b424d40078002 0xbf2002c2fb000a 0x7cc085857f063a 0x1c17480050002) (w 0x159407e80c6800b 0xfc405840078006 0x4600180ad0aca 0x400280ad000e)) (q (w 0x140058000800b 0x31c0db8522800b 0x1664009809f041a 0x1b640028215099e) (w 0x1e0018001029a 0x47429f81bb09a5 0x53409780c70bba 0x1c00540138006))) (q (q (w 0xf414640078002 0xbec00080e5002b 0xc84248401b8102 0x154c006402d892a) (w 0xf7420083c903a2 0xb422f815d07b6 0x394040801b093a 0xbec00380050002)) (q (w 0x1e00180010db2 0x52c2fb85f3025d 0xc05680110aca 0x854315800a801b) (w 0x4002800d000e 0x1604080148003 0x123c28c80350901 0x103402981f6800f))))) (q (q (q (q (w 0x12ec0f4832506ba 0x20424d81250902 0x1c24d40118952 0x5600884a9000f) (w 0x7b200dc1e1090d 0x6c01a8071087e 0x28c22f83db0a2e 0x31c065849b00b6)) (q (w 0x44002801500aa 0x4604080010952 0xbc08081610571 0x140c2f58143056e) (w 0x5600081a7018e 0x12ec0f4832101c5 0x126c00a84b70902 0x58419f401b8102))) (q (q (w 0x140c0a182b70202 0xbe0018001005b 0x432018c1e901c5 0x16440d783f7004a) (w 0x4261802100ae 0x1202010c003036a 0xbc24d80210062 0x6d40148055018e)) (q (w 0x20400180010036 0x25c00880070037 0x7a40e140078952 0x178c07b801f0906) (w 0xbf4261401f825e 0x7c0a183430246 0x1c02a80c7018a 0x12a4008801b000a)))) (q (q (q (w 0x632003c0970002 0x1614031849b0392 0x1c011820b0dd6 0x2aa003c4a90102) (w 0x4606d80c700ae 0x4e41f1401b8322 0xeb412b84730056 0x7940f384bf0982)) (q (w 0x3c02f81e303d6 0x22c054835901c6 0x8fc206849b0002 0x402007c0070046) (w 0x19400fc0090c2e 0x130c02b80d90006 0x6540b5801e8043 0x130c02b80d90002))) (q (q (w 0xc8425b401f8042 0x6c00a800f0976 0x5c260400f8952 0x6d4011808b019e) (w 0x126c02a80c70006 0x56000801b001e 0x4001802d003d 0x5c00a84a8802f)) (q (w 0x6d40148055018e 0x4001801b001e 0x126c1c6801c801f 0x14d41e280c6802b) (w 0x40ac85de802f 0x5c25d80590037 0x146403180510982 0x5424d84a9091e)))))) (q (q (q (q (q (w 0x95200ac007001e 0x27c1de803b039e 0x42f580c70292 0x130401b84ba802f) (w 0x13e4028832107b2 0x12fc00e835b00c6 0x12a42478519096e 0x54007849b071a)) (q (w 0x15402d80c6802b 0x16ac18a401f8002 0xc1b082ad0b26 0x7ac04340218002) (w 0x12a425d84c10972 0x31c00d80210047 0x1541868363003e 0x400380150936))) (q (q (w 0xadc07a803a804b 0xa600081430bc6 0x40e6831700fd 0x8c07e81ac8057) (w 0x31c014802b0002 0xc3402a849b004a 0x1c007801506c6 0x5b412b40078002)) (q (w 0x3f4080800f856e 0x1b2400880c701be 0x4627e80010032 0x294035807504ad) (w 0x7040138441013a 0x15dc06980c7009a 0x37c318812f0262 0xc27e86f9015a)))) (q (q (q (w 0x56a00ac0070022 0xc840e582670d72 0x146425d81eb09be 0x123c25f80010952) (w 0x7bc01d4019896e 0x31c10181cf0556 0x4bc00086f90206 0x12a2011c4fd01be)) (q (w 0x32401184c303e2 0x37c097813101ee 0x5412e80190982 0xcc008848f00c6) (w 0x1c24d808b09fa 0xa840f583ec8023 0x130404d84bb0952 0x8401384410202))) (q (q (w 0x6c06f80c70972 0xcc37c80ad003e 0x154003849b09fa 0x38200ac0010022) (w 0xe7407e8101001e 0x5406f80c70262 0x1be427e801100aa 0x40018007015a)) (q (w 0x1c00d800a800f 0x5c0db854e801f 0x39400186d90026 0x12008c007001e) (w 0x12dc01984bb0642 0x1c006800f01ca 0x1c00186d90022 0x402a8068800b))))) (q (q (q (q (w 0xa002c007000a 0x5ec164400787e2 0x342006c00101b6 0x154066400f81d2) (w 0x151415b40118002 0x3fc00080450576 0x4842f480948027 0x4c020812f03be)) (q (w 0xada00ac0c701fe 0x5e00080450752 0x5400cc5d3056d 0x5600a80048037) (w 0x12e2010c04f018d 0x32c25d84c100ee 0xd9c28c801f0022 0x34254800101fe))) (q (q (w 0x4f42394011800a 0x14640d984bb038a 0x31c02a80d30a6a 0xf641e6840d0022) (w 0x12a424086f90816 0x14000800d091e 0x1b8407f86c4801b 0x340028021018e)) (q (w 0x9fc0ff80908023 0x340088535001e 0x72006c001000a 0x5c31586d306b6) (w 0x1be400a801b00aa 0x3e0068001000a 0x55c03181bd08bd 0x76c247813f0192)))) (w 0x7ec009812f0266 0x84063807d01fe 0x11800a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,115),(1,152),(2,186),(3,12953387165),(5,1917121),(6,1892544),(7,1573020),(8,15436415133),(10,15436415132),(11,126456388051113),(12,126459072438441),(14,9150449851752139046944),(32,126456388042891),(42,16711491698),(104,11812544647),(114,1581239),(143,134154512908402),(183,842271545871089778),(249,16980123835),(257,14228463649),(267,4501500980734158323734),(314,124259109585010),(316,138555110105305),(319,129208119943282),(348,1135043460707270770),(429,15705358447),(626,869297543762387097),(652,136352328237113),(656,129205167063206),(746,129205167079578),(789,15772434619),(816,85772310077578),(873,1917051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x740ab82750405 0x18ac369835b042e 0x1464247801900c6 0x3c0088055002e) (w 0x360028001001a 0x1a007c00104fd 0x2a003c00309ca 0x2e002800d001e)) (q (w 0x3b408f827900f5 0x14843308049007e 0x5bc15c82b70baa 0x6dc0a280d10012) (w 0x2c020801500aa 0x1c0f980e50002 0x18005001a 0x0))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h31 h48 h59 h71 h90 h95 h99 h101 h103 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R (R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103) u119 119)
  have u111 := (R (R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103) u119 119)
  have u40 := (R u104 Z2011 104)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1540,Z3591,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R Z3952 u48 48) u112 112),(R u45 (R u15 Z622 15) 45)⟩,⟨(R u87 Z1052 87),Z2753,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1355,(R u63 Z3128 63),Z1355,Z1355⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1655 u95 95) u128 128),Z3719,(R u1 Z213 1)⟩,⟨Z720,Z2329,Z4061,Z720⟩,⟨(R u82 Z1113 82),(R u63 Z2811 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1404,(R (R Z3225 u125 125) u128 128),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1840 98),Z3830,(R u65 Z443 65)⟩,⟨(R (R Z828 u79 79) u112 112),Z2604,(R (R Z4140 u48 48) u112 112),(R (R Z828 u79 79) u112 112)⟩,⟨(R u87 Z1211 87),(R (R Z2959 u123 123) u125 125),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z1442 u90 90),Z3321,(R Z1442 u90 90),(R Z1442 u90 90)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R u45 (R u43 Z2065 43) 45),Z3875,(R u43 (R u15 Z530 15) 43)⟩,⟨(R Z967 u81 81),Z2691,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1256 u17 17),(R (R Z3017 u90 90) u114 114),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3467,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1547 u90 90),Z3596,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u43 Z2227 43),Z3959,(R u45 (R u15 Z633 15) 45)⟩,⟨(R u87 Z1063 87),Z2782,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u63 (R u45 Z3138 45) 63),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1735 98),Z3739,(R Z296 u66 66)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z2355 u48 48),(R (R Z4070 u48 48) u112 112),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1121 82),(R u104 Z2897 104),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1413,(R u63 Z3234 63),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1910 34),Z3840,(R u65 Z450 65)⟩,⟨Z917,(R Z2620 u59 59),Z4156,Z917⟩,⟨(R u87 Z1215 87),Z2965,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1454,Z3333,Z1454,Z1454⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R u34 Z2125 34),Z3883,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z997 82),Z2700,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1274,(R Z3093 u59 59),Z1274,Z1274⟩,⟨Z1503,Z3525,Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1618,Z3619,(R u1 Z100 1)⟩,⟨Z650,Z2269,Z4044,Z650⟩,⟨(R Z1074 u81 81),Z2789,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z1388 u95 95),Z3194,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u104 Z399 104),(R u43 Z1754 43),Z3787,(R u104 Z399 104)⟩,⟨(R u15 Z779 15),Z2488,Z4076,(R u15 Z779 15)⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),Z2912,(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119)⟩,⟨Z1428,(R u63 Z3266 63),Z1428,Z1428⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u104 (R u98 Z1944 98) 104),Z3858,(R (R Z509 u66 66) u90 90)⟩,⟨(R u87 Z949 87),(R (R (R Z2645 u99 99) u119 119) u123 123),Z4160,(R u87 Z949 87)⟩,⟨Z1225,(R Z2990 u50 50),Z1225,Z1225⟩,⟨(R Z1473 u31 31),Z3341,(R Z1473 u31 31),(R Z1473 u31 31)⟩⟩,⟨⟨Z588,(R u98 Z2145 98),Z3903,Z588⟩,⟨(R u82 Z1007 82),Z2722,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1283 u81 81) u90 90),Z3113,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z1515,Z3561,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R Z1631 u31 31),Z3641,(R (R Z139 u71 71) u99 99)⟩,⟨(R (R Z668 u79 79) u109 109),(R (R u45 Z2297 45) u47 47),Z4050,(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z1087 18),(R Z2802 u114 114),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3201,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1802 34),Z3809,(R u1 Z420 1)⟩,⟨(R u15 Z785 15),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4136 u48 48) u112 112),(R u15 Z785 15)⟩,⟨Z1199,(R Z2934 u59 59),Z1199,Z1199⟩,⟨Z1438,(R u63 Z3273 63),Z1438,Z1438⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R u104 (R u103 Z2043 103) 104),Z3866,(R u43 (R u15 Z519 15) 43)⟩,⟨(R u87 Z960 87),Z2678,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1236,Z2997,Z1236,Z1236⟩,⟨(R Z1494 u95 95),Z3460,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z614,(R u98 Z2157 98),Z3925,Z614⟩,⟨Z1032,(R (R (R Z2747 u101 101) u119 119) u125 125),Z1032,Z1032⟩,⟨(R u18 Z1303 18),(R (R Z3120 u123 123) u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1530,Z3577,Z1530,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1541,Z3593,(R u65 Z24 65)⟩,⟨(R u45 Z628 45),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3955,(R u45 Z628 45)⟩,⟨(R u87 Z1053 87),Z2755,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 Z3135 63),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1656 u95 95) u128 128),Z3722,(R u65 Z237 65)⟩,⟨Z721,(R u45 Z2335 45),Z4062,Z721⟩,⟨(R u82 Z1115 82),(R u63 Z2817 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1406,(R (R Z3226 u125 125) u128 128),Z1406,Z1406⟩⟩,⟨⟨(R u65 Z446 65),(R u45 Z1860 45),Z3835,(R u65 Z446 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2606,Z4153,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u87 Z1212 87),(R (R Z2960 u123 123) u125 125),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z1444 u90 90),Z3323,(R Z1444 u90 90),(R Z1444 u90 90)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R u45 (R u43 Z2076 43) 45),Z3880,(R u43 (R u15 Z531 15) 43)⟩,⟨Z970,Z2693,Z970,Z970⟩,⟨(R Z1259 u17 17),Z3071,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1500,Z3488,Z1500,Z1500⟩⟩⟩,⟨⟨⟨Z88,(R Z1548 u90 90),Z3613,Z88⟩,⟨(R u45 (R u15 Z634 15) 45),(R u43 Z2232 43),Z3960,(R u45 (R u15 Z634 15) 45)⟩,⟨(R u87 Z1064 87),Z2783,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1369,(R u63 Z3139 63),Z1369,Z1369⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1736 98),Z3745,(R u15 Z302 15)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2374,Z4073,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R (R u87 (R Z1176 u71 71) 87) u95 95),(R u104 Z2901 104),(R (R u87 (R Z1176 u71 71) 87) u95 95),(R (R u87 (R Z1176 u71 71) 87) u95 95)⟩,⟨Z1425,(R u63 Z3238 63),Z1425,Z1425⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1922 34),Z3841,(R u65 Z452 65)⟩,⟨Z926,Z2624,Z4157,Z926⟩,⟨(R u87 Z1216 87),Z2966,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨(R Z1469 u31 31),Z3335,(R Z1469 u31 31),(R Z1469 u31 31)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R u34 Z2131 34),Z3884,(R (R Z564 u79 79) u107 107)⟩,⟨(R u82 Z998 82),Z2703,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1277,(R Z3094 u59 59),Z1277,Z1277⟩,⟨Z1504,Z3553,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1628 u31 31),Z3620,(R u1 Z101 1)⟩,⟨Z652,(R (R Z2271 u107 107) u112 112),Z4045,Z652⟩,⟨Z1076,Z2793,Z1076,Z1076⟩,⟨(R (R Z1389 u95 95) u123 123),Z3198,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z400 u71 71),(R u43 Z1766 43),Z3789,(R Z400 u71 71)⟩,⟨(R u15 Z780 15),Z2499,Z4077,(R u15 Z780 15)⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),Z2921,(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119)⟩,⟨Z1429,(R u63 Z3268 63),Z1429,Z1429⟩⟩,⟨⟨Z512,(R u98 Z1948 98),Z3860,Z512⟩,⟨(R u87 Z950 87),(R (R (R Z2646 u99 99) u119 119) u123 123),Z4161,(R u87 Z950 87)⟩,⟨Z1226,(R Z2991 u50 50),Z1226,Z1226⟩,⟨Z1478,Z3385,Z1478,Z1478⟩⟩,⟨⟨Z590,(R u98 Z2148 98),(R (R Z3909 u48 48) u112 112),Z590⟩,⟨(R u82 Z1009 82),Z2724,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1285 u81 81) u90 90),Z3117,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1516,Z3572,Z1516,Z1516⟩⟩⟩,⟨⟨⟨Z172,Z1644,Z3644,Z172⟩,⟨(R (R Z670 u79 79) u109 109),(R (R u45 Z2299 45) u47 47),(R (R Z4056 u48 48) u112 112),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1103 82),(R Z2804 u114 114),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1394,Z3221,Z1394,Z1394⟩⟩,⟨⟨(R u1 Z421 1),(R u104 (R u98 Z1836 98) 104),Z3823,(R u1 Z421 1)⟩,⟨Z789,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4137 u48 48) u112 112),Z789⟩,⟨Z1200,(R Z2935 u59 59),Z1200,Z1200⟩,⟨Z1439,Z3317,Z1439,Z1439⟩⟩,⟨⟨(R u43 Z521 43),(R u104 (R u103 Z2044 103) 104),Z3868,(R u43 Z521 43)⟩,⟨(R u87 Z961 87),Z2680,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1247,Z3003,Z1247,Z1247⟩,⟨(R (R Z1495 u95 95) u125 125),Z3462,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z615,(R u98 Z2158 98),(R (R Z3931 u48 48) u112 112),Z615⟩,⟨Z1043,(R (R Z2748 u119 119) u125 125),Z1043,Z1043⟩,⟨(R u18 Z1305 18),(R (R Z3122 u123 123) u128 128),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z1534,Z3578,Z1534,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1542,Z3594,(R u65 Z25 65)⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3956,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1057,Z2767,Z1057,Z1057⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 (R u45 Z3136 45) 63),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z244 u71 71) u101 101),(R (R Z1657 u95 95) u128 128),Z3724,(R (R Z244 u71 71) u101 101)⟩,⟨Z723,(R u45 Z2337 45),Z4063,Z723⟩,⟨(R u82 Z1119 82),(R Z2880 u40 40),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1411,(R (R Z3227 u125 125) u128 128),Z1411,Z1411⟩⟩,⟨⟨(R u65 Z447 65),(R u45 Z1872 45),Z3837,(R u65 Z447 65)⟩,⟨(R u82 Z906 82),Z2610,Z4154,(R u82 Z906 82)⟩,⟨(R u87 Z1213 87),(R (R Z2961 u123 123) u125 125),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R Z1446 u90 90),Z3325,(R Z1446 u90 90),(R Z1446 u90 90)⟩⟩,⟨⟨Z541,(R u45 (R u43 Z2077 43) 45),Z3881,Z541⟩,⟨(R u18 Z982 18),(R Z2696 u114 114),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R Z1260 u17 17),Z3084,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1501,Z3495,Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1551 u90 90),Z3614,(R u1 Z89 1)⟩,⟨(R u45 Z637 45),(R u43 Z2233 43),Z4034,(R u45 Z637 45)⟩,⟨(R u87 Z1065 87),Z2787,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z1370,(R u63 (R u45 Z3140 45) 63),Z1370,Z1370⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R u98 Z1739 98),Z3756,(R (R Z323 u23 23) u39 39)⟩,⟨Z777,Z2375,Z4074,Z777⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u104 Z2904 104),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1426,(R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63),Z1426,Z1426⟩⟩,⟨⟨Z486,(R u104 (R u98 Z1942 98) 104),Z3849,Z486⟩,⟨Z937,(R (R (R Z2641 u99 99) u119 119) u123 123),Z4158,Z937⟩,⟨(R u87 Z1217 87),Z2978,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R Z1470 u31 31),Z3337,(R Z1470 u31 31),(R Z1470 u31 31)⟩⟩,⟨⟨Z572,(R u34 Z2134 34),Z3885,Z572⟩,⟨(R u82 Z999 82),Z2710,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1280,(R Z3096 u59 59),Z1280,Z1280⟩,⟨Z1510,Z3559,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1629 u31 31),Z3632,(R u1 Z103 1)⟩,⟨(R (R Z666 u79 79) u109 109),(R u45 Z2294 45),Z4046,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z1077 18),Z2794,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3199,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1769 u33 33) u39 39),Z3803,(R u1 Z411 1)⟩,⟨(R u15 Z782 15),Z2525,Z4078,(R u15 Z782 15)⟩,⟨Z1182,Z2922,Z1182,Z1182⟩,⟨Z1430,(R u63 Z3269 63),Z1430,Z1430⟩⟩,⟨⟨(R u15 Z513 15),(R u104 (R u103 Z2040 103) 104),Z3861,(R u15 Z513 15)⟩,⟨Z951,Z2647,Z4163,Z951⟩,⟨Z1234,Z2992,Z1234,Z1234⟩,⟨Z1481,Z3432,Z1481,Z1481⟩⟩,⟨⟨Z612,(R u98 Z2151 98),Z3916,Z612⟩,⟨(R u82 Z1011 82),Z2726,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z3118 u123 123) u128 128),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1528,Z3574,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1649,Z3670,(R u1 Z205 1)⟩,⟨Z718,(R (R u45 Z2300 45) u47 47),Z4059,Z718⟩,⟨(R u82 Z1107 82),(R Z2805 u114 114),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1400,Z3223,Z1400,Z1400⟩⟩,⟨⟨(R u1 Z423 1),(R u104 (R u98 Z1837 98) 104),Z3826,(R u1 Z423 1)⟩,⟨Z815,Z2594,(R (R Z4138 u48 48) u112 112),Z815⟩,⟨Z1202,(R Z2938 u59 59),Z1202,Z1202⟩,⟨Z1440,Z3318,Z1440,Z1440⟩⟩,⟨⟨(R u43 Z522 43),(R u104 (R u103 Z2047 103) 104),Z3873,(R u43 Z522 43)⟩,⟨(R u87 Z962 87),Z2681,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1248,(R (R Z3015 u90 90) u114 114),Z1248,Z1248⟩,⟨(R (R Z1496 u95 95) u125 125),Z3463,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z618,(R u98 Z2160 98),Z3935,Z618⟩,⟨(R (R Z1046 u17 17) u23 23),(R (R (R Z2750 u101 101) u119 119) u125 125),(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,⟨(R u18 Z1306 18),(R u63 Z3126 63),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1535,Z3579,Z1535,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1546,Z3595,(R u65 Z28 65)⟩,⟨(R u15 Z632 15),Z2223,Z3957,(R u15 Z632 15)⟩,⟨Z1058,Z2781,Z1058,Z1058⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 Z3137 63),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z287,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3735,Z287⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u45 Z2339 45),Z4064,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),(R Z2883 u40 40),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1412,(R u63 Z3232 63),Z1412,Z1412⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1875 u33 33) u39 39),Z3839,(R u65 Z449 65)⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),(R Z2616 u59 59),Z4155,(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114)⟩,⟨(R u87 Z1214 87),(R (R Z2964 u123 123) u125 125),(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨Z1447,Z3328,Z1447,Z1447⟩⟩,⟨⟨Z546,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3882,Z546⟩,⟨(R u18 Z983 18),(R Z2697 u114 114),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1273,Z3089,Z1273,Z1273⟩,⟨Z1502,Z3496,Z1502,Z1502⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1606,Z3616,(R u1 Z99 1)⟩,⟨(R u45 Z638 45),Z2265,(R (R Z4041 u48 48) u112 112),(R u45 Z638 45)⟩,⟨Z1069,Z2788,Z1069,Z1069⟩,⟨Z1381,Z3177,Z1381,Z1381⟩⟩,⟨⟨(R u104 Z395 104),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3763,(R u104 Z395 104)⟩,⟨(R u15 Z778 15),(R (R Z2377 u109 109) u112 112),Z4075,(R u15 Z778 15)⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),(R (R Z2907 u119 119) u128 128),(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119)⟩,⟨Z1427,(R u63 Z3265 63),Z1427,Z1427⟩⟩,⟨⟨Z498,(R u104 (R u98 Z1943 98) 104),Z3854,Z498⟩,⟨(R u87 Z948 87),(R (R Z2642 u119 119) u123 123),Z4159,(R u87 Z948 87)⟩,⟨Z1223,(R Z2989 u50 50),Z1223,Z1223⟩,⟨(R Z1471 u31 31),Z3339,(R Z1471 u31 31),(R Z1471 u31 31)⟩⟩,⟨⟨Z584,(R u34 Z2137 34),Z3886,Z584⟩,⟨(R u82 Z1000 82),Z2721,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3112,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1513,Z3560,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1630 u31 31),Z3635,(R u65 Z128 65)⟩,⟨(R (R Z667 u79 79) u109 109),(R u45 Z2295 45),Z4048,(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z1081 18),Z2799,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3200,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z414 1),(R u34 Z1801 34),Z3806,(R u1 Z414 1)⟩,⟨(R u15 Z783 15),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4135 u48 48) u112 112),(R u15 Z783 15)⟩,⟨Z1197,(R Z2933 u59 59),Z1197,Z1197⟩,⟨Z1437,(R u63 Z3271 63),Z1437,Z1437⟩⟩,⟨⟨(R u15 Z518 15),(R u104 (R u103 Z2041 103) 104),Z3864,(R u15 Z518 15)⟩,⟨Z952,Z2652,Z4166,Z952⟩,⟨Z1235,Z2994,Z1235,Z1235⟩,⟨Z1490,Z3439,Z1490,Z1490⟩⟩,⟨⟨Z613,(R u98 Z2154 98),Z3923,Z613⟩,⟨Z1023,Z2733,Z1023,Z1023⟩,⟨(R u18 Z1297 18),(R (R Z3119 u123 123) u128 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1529,Z3575,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1654 u95 95) u128 128),Z3716,(R u1 Z212 1)⟩,⟨Z719,(R (R u45 Z2302 45) u47 47),Z4060,Z719⟩,⟨(R u82 Z1109 82),(R u63 Z2808 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1401,(R (R Z3224 u125 125) u128 128),Z1401,Z1401⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1839 98),Z3829,(R u65 Z437 65)⟩,⟨Z817,Z2600,(R (R Z4139 u48 48) u112 112),Z817⟩,⟨(R u87 Z1210 87),Z2947,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z1441 u90 90),Z3319,(R Z1441 u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z2064,Z3874,(R u43 (R u15 Z525 15) 43)⟩,⟨Z963,Z2682,Z963,Z963⟩,⟨Z1251,(R (R Z3016 u90 90) u114 114),Z1251,Z1251⟩,⟨(R (R Z1497 u95 95) u125 125),Z3465,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z621 15),(R u98 Z2161 98),Z3945,(R u15 Z621 15)⟩,⟨(R u87 Z1051 87),(R (R (R Z2752 u101 101) u119 119) u125 125),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1341,(R u63 (R u45 Z3127 45) 63),Z1341,Z1341⟩,⟨Z1536,Z3589,Z1536,Z1536⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
