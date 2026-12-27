import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2546963 : Store4 := (node (node (node (node (node (lf 548875) (lf 31339772796967) (lf 13208364209916567371814) (lf 3424633)) (node (lf 1237015) (lf 139100905971869) (lf 7449927727) (lf 15436374118)) (node (lf 1482915) (lf 13960298694) (lf 16712016057) (lf 126458199326806)) (node (lf 15906349229) (lf 8120901717) (lf 3522863) (lf 15906349229))) (node (node (lf 13355835527) (lf 66524279136309) (lf 66528037642313) (lf 3506559)) (node (lf 729111) (lf 811075) (lf 1085497268139327664) (lf 128654538260526)) (node (lf 100617059360903) (lf 63227757764691) (lf 114852675792889672658419804) (lf 133056342933606)) (node (lf 96218677297294) (lf 121510733439179) (lf 3293509) (lf 96218677297294))) (node (node (lf 13624369291) (lf 33539064422427) (lf 109412288176133265261609002) (lf 16241623154)) (node (lf 102815008776331) (lf 5973352521) (lf 112434676557187076642734132) (lf 12886425658)) (node (lf 15637815465) (lf 7852433491) (lf 1007727) (lf 15637815465)) (node (lf 1080969475564863656) (lf 139103053766861) (lf 3514795) (lf 1080969475564863656))) (node (node (lf 1812127763) (lf 68723570860085) (lf 68727060930605) (lf 16241639538)) (node (lf 87421510402190) (lf 15772246155) (lf 1990871) (lf 15705047146)) (node (lf 129204361715851) (lf 52232641470535) (lf 3449251) (lf 129204361715851)) (node (lf 8929043885775664726162) (lf 63229100089443) (lf 3375473) (lf 8929043885775664726162)))) (node (node (node (lf 1335431) (lf 11437260579666835947542) (lf 15638257863) (lf 3187075)) (node (lf 47832446984199) (lf 4228341815) (lf 111225898279995991999184976) (lf 16107462768)) (node (lf 98967590600866) (lf 13557612686) (lf 1121530463204868280) (lf 136353804124246)) (node (lf 91276186993368266130636814) (lf 16711885015) (lf 3473719) (lf 91276186993368266130636814))) (node (node (lf 7305658333200028598407) (lf 106115288719541) (lf 132506789404873) (lf 1335452)) (node (lf 50031738707979) (lf 1745101) (lf 13651140117479000129586) (lf 138550143057966)) (node (lf 8486285992611741450374) (lf 102157552558725185994768402) (lf 139104664527069) (lf 133056611369066)) (node (lf 3288719401) (lf 120960977617098) (lf 3359063) (lf 3288719401))) (node (node (lf 3154239499) (lf 94905178124558541550665754) (lf 130307900334251) (lf 1335454)) (node (lf 120409073868939) (lf 15638012103) (lf 139104933028053) (lf 12483076154)) (node (lf 32438747504683) (lf 16443416787) (lf 909375) (lf 32438747504683)) (node (lf 63225878454323) (lf 14832738461) (lf 3359079) (lf 63225878454323))) (node (node (lf 12013707411) (lf 106115557187757) (lf 139104127639757) (lf 12214255651)) (node (lf 87421510402190) (lf 14027432139) (lf 1761463) (lf 16913006716)) (node (lf 8633913990596238000266) (lf 12617996333166656897094) (lf 3383707) (lf 8633913990596238000266)) (node (lf 7852171315) (lf 133606435250403) (lf 3482023) (lf 7852171315)))) (node (node (node (lf 89070240874630) (lf 12416639143) (lf 127008828350631) (lf 3441021)) (node (lf 118208171532423) (lf 106115490054320) (lf 132507057856721) (lf 16912769148)) (node (lf 56628540153895) (lf 1712333) (lf 8389615675) (lf 128657491050586)) (node (lf 91277957943849737030778894) (lf 1794139) (lf 3391803) (lf 91277957943849737030778894))) (node (node (lf 2885902347) (lf 136902151184553) (lf 132506789159081) (lf 1573020)) (node (lf 120407194837147) (lf 14430052551) (lf 16443662547) (lf 117659958689846)) (node (lf 3825541159) (lf 133605361377491) (lf 139104597410012) (lf 136355548954736)) (node (lf 132503030849709) (lf 120410617757850) (lf 3490135) (lf 132503030849709))) (node (node (lf 11745222795) (lf 103916399648923) (lf 129758144512170) (lf 1573022)) (node (lf 121508719730843) (lf 14564270217) (lf 1117027414004367540) (lf 133053390143546)) (node (lf 58827831894059) (lf 16443482325) (lf 8658067569) (lf 58827831894059)) (node (lf 102816619602099) (lf 9298154428528259072156) (lf 3506535) (lf 102816619602099))) (node (node (lf 12013756563) (lf 103916399599773) (lf 1080994218401956012) (lf 1572899)) (node (lf 811043) (lf 15906513101) (lf 13872528070710125199448) (lf 15435874371)) (node (lf 90673421238059478307651596) (lf 119311441748119) (lf 3309861) (lf 90673421238059478307651596)) (node (lf 12685058227) (lf 827491) (lf 3424627) (lf 12685058227)))) (node (node (node (lf 4764917767) (lf 12282290327) (lf 66528037642343) (lf 3383707)) (node (lf 963870386419851410) (lf 12953518256) (lf 132506990739664) (lf 11677491246)) (node (lf 56628540137479) (lf 1974481) (lf 8255266907) (lf 138553095848026)) (node (lf 96218744414351) (lf 104576584825608357357961290) (lf 3522875) (lf 96218744414351))) (node (node (lf 10403045515) (lf 1116998273120764072) (lf 1117024664621220008) (lf 1278053)) (node (lf 120407060603019) (lf 14430036103) (lf 66528306159669) (lf 131953610063926)) (node (lf 12416524455) (lf 1089990970819895442) (lf 1056891) (lf 138555109113976)) (node (lf 132504104607917) (lf 16980353243) (lf 3440987) (lf 132504104607917))) (node (node (lf 11745353871) (lf 103366643826842) (lf 68727060930667) (lf 1294437)) (node (lf 990895282651873420) (lf 15772262603) (lf 2040039) (lf 14362869846)) (node (lf 129204361732267) (lf 52232775721043) (lf 3293443) (lf 129204361732267)) (node (lf 102816619585683) (lf 1802456) (lf 3391851) (lf 102816619585683))) (node (node (lf 99516339626131) (lf 139101174472885) (lf 7584211047) (lf 14362632278)) (node (lf 1859747) (lf 14027415751) (lf 16712114409) (lf 16643981379)) (node (lf 12685025453) (lf 14430036119) (lf 3359023) (lf 12685025453)) (node (lf 16443187381) (lf 1892455) (lf 3277173) (lf 16443187381))))) (node (node (node (node (lf 9518817198302440800262) (lf 31339772698647) (lf 13208364209916567142438) (lf 3449251)) (node (lf 3691175955) (lf 139100905906333) (lf 1974385) (lf 15704342563)) (node (lf 1417385) (lf 114362766901390) (lf 16711884985) (lf 128657222615126)) (node (lf 1433647) (lf 8120901705) (lf 3359031) (lf 1433647))) (node (node (lf 11208417415) (lf 3825655849) (lf 66528037642281) (lf 3539327)) (node (lf 729145) (lf 11953940565911115726914) (lf 1990771) (lf 131953073193006)) (node (lf 127005875364007) (lf 63228026200147) (lf 114852675792889672658419772) (lf 136354877866086)) (node (lf 1450033) (lf 121510733439131) (lf 3342661) (lf 1450033))) (node (node (lf 13624500363) (lf 32439015923739) (lf 109412288176133265261412394) (lf 16644276344)) (node (lf 120407194820747) (lf 7047159881) (lf 139104933028083) (lf 12482797626)) (node (lf 12416524425) (lf 7852466261) (lf 1007711) (lf 12416524425)) (node (lf 1466419) (lf 16980353237) (lf 3162467) (lf 1466419))) (node (node (lf 3422740499) (lf 68723570860077) (lf 139104396091627) (lf 16644292728)) (node (lf 10671571094) (lf 129207314768011) (lf 1990839) (lf 16107700336)) (node (lf 129205167022219) (lf 52232641470487) (lf 3482023) (lf 129205167022219)) (node (lf 8929061900174174208146) (lf 106993846205060452603936802) (lf 3408241) (lf 8929061900174174208146)))) (node (node (node (lf 1204363) (lf 11437260579666835849238) (lf 15638257831) (lf 3375485)) (node (lf 100615985488019) (lf 4228341807) (lf 111225898279995991999184944) (lf 16241279011)) (node (lf 1368103) (lf 1712209) (lf 8389615731) (lf 138552827412566)) (node (lf 91277957943850287122169894) (lf 16711885013) (lf 3506487) (lf 91277957943850287122169894))) (node (node (lf 73735) (lf 106115288719529) (lf 132506789404841) (lf 11678220334)) (node (lf 87421711769747) (lf 14228750536) (lf 13651140117478999998514) (lf 102266795671606)) (node (lf 8486322021408760414342) (lf 118211795902611) (lf 139104664527037) (lf 136355146301546)) (node (lf 62125695688745) (lf 990912328639266970) (lf 3408215) (lf 62125695688745))) (node (node (lf 3154239495) (lf 94905178124558541550600218) (lf 130307900137643) (lf 11678236718)) (node (lf 6862900449933387776138) (lf 14564335817) (lf 139104933028021) (lf 126456320278586)) (node (lf 58827026571307) (lf 14832836821) (lf 778303) (lf 58827026571307)) (node (lf 32439284424723) (lf 16980353181) (lf 3408231) (lf 32439284424723))) (node (node (lf 10403111059) (lf 106115557187741) (lf 139104127639725) (lf 12215148598)) (node (lf 319523) (lf 14832738507) (lf 1117025763931635894) (lf 14362001475)) (node (lf 7315234859) (lf 12617996333166656897046) (lf 3522823) (lf 7315234859)) (node (lf 4094107701) (lf 128658297348258) (lf 3539313) (lf 4094107701)))) (node (node (node (lf 1105927) (lf 12416639127) (lf 15503777959) (lf 3473789)) (node (lf 118209782210711) (lf 106115490054320) (lf 132507057856689) (lf 100067235512366)) (node (lf 30239724199943) (lf 16174948557) (lf 8255332459) (lf 131956025983066)) (node (lf 97318524510375) (lf 52233044189211) (lf 3440955) (lf 97318524510375))) (node (node (lf 5033385995) (lf 1116998273120780468) (lf 1117024664621465768) (lf 1278019)) (node (lf 102814874558611) (lf 15503794375) (lf 1099011914909499570) (lf 119858981978166)) (node (lf 3825606697) (lf 133605361344659) (lf 139104597409980) (lf 138554572243056)) (node (lf 106114751783081) (lf 1810525) (lf 3539287) (lf 106114751783081))) (node (node (lf 96217938911367) (lf 103916399583387) (lf 129758144315562) (lf 1294403)) (node (lf 846763051944411276) (lf 1663051) (lf 1135041812513849524) (lf 136351925076026)) (node (lf 58827026554891) (lf 14832803989) (lf 8658034801) (lf 58827026554891)) (node (lf 100617462112403) (lf 6376087639) (lf 3539303) (lf 100617462112403))) (node (node (lf 14161240211) (lf 139100906021037) (lf 1135037413930401964) (lf 1573027)) (node (lf 1368227) (lf 14027432077) (lf 13872528070710125199416) (lf 15704342595)) (node (lf 11879686315) (lf 14564384967) (lf 3326245) (lf 11879686315)) (node (lf 16443154611) (lf 860261) (lf 3473779) (lf 16443154611)))) (node (node (node (lf 79187223900077411688054791) (lf 828762948696850582) (lf 62129454243881) (lf 3408255)) (node (lf 963870385950048390) (lf 581699) (lf 132506990739632) (lf 117659421818926)) (node (lf 100617059377319) (lf 16174948557) (lf 8255266875) (lf 16643981413)) (node (lf 96768768688294) (lf 104576584825608357357961242) (lf 3326269) (lf 96768768688294))) (node (node (lf 11476787339) (lf 1531963) (lf 1925227) (lf 15436316774)) (node (lf 120409073885339) (lf 15503777927) (lf 68727597867093) (lf 133053121708086)) (node (lf 15637749927) (lf 1744981) (lf 1056879) (lf 15637749927)) (node (lf 132504104607913) (lf 14832853149) (lf 3473755) (lf 132504104607913))) (node (node (lf 783713206178758790) (lf 103366643761306) (lf 68726792478797) (lf 15436333158)) (node (lf 990895282651824268) (lf 129207314784459) (lf 2040023) (lf 14631305306)) (node (lf 129205167038635) (lf 52232775721031) (lf 3326211) (lf 129205167038635)) (node (lf 133603213631667) (lf 1802448) (lf 3441003) (lf 133603213631667))) (node (node (lf 117108525670547) (lf 106115557073053) (lf 7584210991) (lf 14630469667)) (node (lf 10773348927599370633250) (lf 14027415695) (lf 16712114393) (lf 16912449603)) (node (lf 11879686285) (lf 972895731106496662) (lf 3408175) (lf 11879686285)) (node (lf 12685058197) (lf 57731273482279) (lf 3342709) (lf 12685058197))))) (node (node (node (node (lf 1138823) (lf 30239992635415) (lf 13208364209366475784230) (lf 3473785)) (node (lf 5838921751) (lf 9298010295745849426076) (lf 62129856946281) (lf 15704809578)) (node (lf 1482921) (lf 13960298638) (lf 136905641238745) (lf 131955757547606)) (node (lf 26941189349415) (lf 14564384981) (lf 3408183) (lf 26941189349415))) (node (node (lf 13355901063) (lf 66524279136297) (lf 108807456308923179341512744) (lf 1294492)) (node (lf 1269787) (lf 1679561) (lf 64329148424243) (lf 133052584837166)) (node (lf 127005338427527) (lf 63228026216531) (lf 114852675792889672658288700) (lf 138553901154406)) (node (lf 3288719405) (lf 121510733373595) (lf 3342667) (lf 3288719405))) (node (node (lf 112161729912970) (lf 67623924949035) (lf 109412288176132714901618730) (lf 16912711804)) (node (lf 120409073901723) (lf 14027399367) (lf 139104664576213) (lf 117660227125306)) (node (lf 15637881001) (lf 14564368595) (lf 1007679) (lf 15637881001)) (node (lf 32439284441139) (lf 14832803997) (lf 3309923) (lf 32439284441139))) (node (node (lf 5570256915) (lf 1423171021246464044) (lf 132507057873101) (lf 16912728188)) (node (lf 10671571086) (lf 1053962173263995018) (lf 1892567) (lf 16241918066)) (node (lf 6862972516324592599178) (lf 47834326425623) (lf 3514795) (lf 6862972516324592599178)) (node (lf 1482805) (lf 106994141352965631956762658) (lf 3441009) (lf 1482805)))) (node (node (node (lf 1335435) (lf 11437260579116744491030) (lf 15504007367) (lf 3391869)) (node (lf 118208171532435) (lf 4228309039) (lf 111225898279995991998988336) (lf 16241680498)) (node (lf 30239724216359) (lf 7583965261) (lf 8389615723) (lf 14630559834)) (node (lf 91277957943850287122169870) (lf 16711885001) (lf 3522871) (lf 91277957943850287122169870))) (node (node (lf 13423149193) (lf 136902151184567) (lf 136905372803273) (lf 12215091254)) (node (lf 87421711769739) (lf 1630279) (lf 13651140116928103333938) (lf 12886392886)) (node (lf 8486322024707295297670) (lf 133605361361107) (lf 139104664395965) (lf 138554169589866)) (node (lf 7583703087) (lf 120960977617050) (lf 3424599) (lf 7583703087))) (node (node (lf 96217938911371) (lf 94905178124557991190806554) (lf 129207851638955) (lf 12215107638)) (node (lf 8043492070650799079562) (lf 15638077641) (lf 139104664330421) (lf 128655343566906)) (node (lf 58827831877675) (lf 16443449557) (lf 14093889000143992897598) (lf 58827831877675)) (node (lf 63225878470707) (lf 139103053717661) (lf 3424615) (lf 63225878470707))) (node (node (lf 12013723795) (lf 139101174472891) (lf 139104396091597) (lf 12482723875)) (node (lf 352291) (lf 15906480331) (lf 2039929) (lf 14630469699)) (node (lf 4094042157) (lf 12617996333166656798742) (lf 3178789) (lf 4094042157)) (node (lf 7852204085) (lf 133056343859362) (lf 3359091) (lf 7852204085)))) (node (node (node (lf 1543626759) (lf 12282388647) (lf 1044962122311188646) (lf 3539325)) (node (lf 819742003734659206) (lf 12953551032) (lf 132507057660081) (lf 102266258800686)) (node (lf 56628540203047) (lf 1712329) (lf 8255332443) (lf 133055537627226)) (node (lf 97318524510351) (lf 51133398278171) (lf 3473723) (lf 97318524510351))) (node (node (lf 9597722763) (lf 1116994424628740264) (lf 1080992019110232232) (lf 14362574934)) (node (lf 120407060603027) (lf 13490512007) (lf 2007157) (lf 126456051843126)) (node (lf 7046897705) (lf 981902380739747986) (lf 139104597278908) (lf 136355683172466)) (node (lf 132503030849705) (lf 14832853205) (lf 3359067) (lf 132503030849705))) (node (node (lf 10671480967) (lf 846779546229620890) (lf 129207784521898) (lf 14362591318)) (node (lf 990878240020267148) (lf 12175328511995280900106) (lf 1135043461982617780) (lf 138550948364346)) (node (lf 90067113590792198824411146) (lf 9003002018649834406036) (lf 3162371) (lf 90067113590792198824411146)) (node (lf 133603213615283) (lf 14832836817) (lf 3342697) (lf 133603213615283))) (node (node (lf 14161436819) (lf 139100906021021) (lf 1135039063399170220) (lf 1335363)) (node (lf 1400995) (lf 15906611405) (lf 13872528070710125068344) (lf 16107044931)) (node (lf 12684992683) (lf 14564384919) (lf 3162411) (lf 12684992683)) (node (lf 12685090997) (lf 893029) (lf 3506547) (lf 12685090997)))) (node (node (node (lf 10134610055) (lf 1515577) (lf 66527500755017) (lf 3441023)) (node (lf 963870386419851398) (lf 614467) (lf 132506990543024) (lf 119858445107246)) (node (lf 96218610196615) (lf 16174948553) (lf 8255135803) (lf 128658296356966)) (node (lf 96768768688270) (lf 104576584825608357357895706) (lf 3350935) (lf 96768768688270))) (node (node (lf 13624270987) (lf 33539064487979) (lf 59930565173291) (lf 15704752234)) (node (lf 102815008776339) (lf 1035945575462789254) (lf 68727597867061) (lf 136351656640566)) (node (lf 12416589993) (lf 5973385299) (lf 1056863) (lf 12416589993)) (node (lf 864788446912544936) (lf 139103053766869) (lf 3490139) (lf 864788446912544936))) (node (node (lf 5435940877) (lf 102816283967642) (lf 68726792478765) (lf 15704768618)) (node (lf 87421577519247) (lf 15772377291) (lf 2039991) (lf 1572965)) (node (lf 102816082649227) (lf 52232775720983) (lf 3350935) (lf 102816082649227)) (node (lf 133603213598867) (lf 1769680) (lf 3457387) (lf 133603213598867))) (node (node (lf 117110136348821) (lf 139101174472877) (lf 7449960551) (lf 14631067738)) (node (lf 1384611) (lf 14027382927) (lf 16712114361) (lf 119861129461846)) (node (lf 15906250925) (lf 1777753) (lf 3440943) (lf 15906250925)) (node (lf 16443220149) (lf 57731273252903) (lf 3375481) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 11437260579666835947558) (lf 128108608643271) (lf 3539321)) (node (lf 47832446984211) (lf 9298023808193998979228) (lf 62129722695729) (lf 16107044899)) (node (lf 1482925) (lf 13960265870) (lf 136905641107641) (lf 133055269191766)) (node (lf 34637770743847) (lf 14564384969) (lf 3424567) (lf 34637770743847))) (node (node (lf 13356032135) (lf 8120639543) (lf 136905372803303) (lf 1277987)) (node (lf 50031738707987) (lf 1745097) (lf 13651140117479000129618) (lf 136351119769646)) (node (lf 6715398561535624495238) (lf 63227757748243) (lf 114852675792889672121417788) (lf 131957099724906)) (node (lf 62125695688749) (lf 120410684874907) (lf 3293523) (lf 62125695688749))) (node (node (lf 1171471) (lf 94905178124558541550665770) (lf 130307900334283) (lf 1294371)) (node (lf 120409073868947) (lf 14564270279) (lf 139104664576181) (lf 119859250413626)) (node (lf 1400875) (lf 14832804051) (lf 909407) (lf 1400875)) (node (lf 63225610018867) (lf 16980353229) (lf 3342691) (lf 63225610018867))) (node (node (lf 10134659219) (lf 106115557187765) (lf 132507057873069) (lf 11678277678)) (node (lf 10671538318) (lf 6241787981) (lf 1892535) (lf 16644571256)) (node (lf 8633859947400709554314) (lf 52232641372183) (lf 3547567) (lf 8633859947400709554314)) (node (lf 4094074931) (lf 106994141370980030466244642) (lf 3457393) (lf 4094074931)))) (node (node (node (lf 1335443) (lf 12416639155) (lf 15504007335) (lf 3416479)) (node (lf 100615985488007) (lf 106115557171377) (lf 111225898279995991730552880) (lf 16644333688)) (node (lf 56628003282983) (lf 7583965257) (lf 8389615707) (lf 126458467762266)) (node (lf 91277957943850287122137102) (lf 1117012018962530504) (lf 3359035) (lf 91277957943850287122137102))) (node (node (lf 1812062219) (lf 136902151184565) (lf 136905372803241) (lf 12483526714)) (node (lf 102815008792731) (lf 56630687883271) (lf 16443662563) (lf 12214362166)) (node (lf 1384489) (lf 120410819158163) (lf 139104127525053) (lf 133057014022256)) (node (lf 106114751783085) (lf 120960977551514) (lf 3473751) (lf 106114751783085))) (node (node (lf 10671480971) (lf 103916399648939) (lf 129758144512202) (lf 12483543098)) (node (lf 8043618171440365453450) (lf 15638143177) (lf 1135043461982863540) (lf 131953878499386)) (node (lf 32438747488267) (lf 14564368533) (lf 8658067577) (lf 32438747488267)) (node (lf 63225610002451) (lf 139103053652125) (lf 3457383) (lf 63225610002451))) (node (node (lf 14161207443) (lf 139100906021045) (lf 139104396091565) (lf 12483584058)) (node (lf 417827) (lf 14832771277) (lf 66528306077753) (lf 827459)) (node (lf 7315365933) (lf 12617996332616565440534) (lf 3260709) (lf 7315365933)) (node (lf 12416622771) (lf 133056612294818) (lf 3391859) (lf 12416622771)))) (node (node (node (lf 4764852231) (lf 12282388631) (lf 1908841) (lf 3359103)) (node (lf 963857191810515078) (lf 12953551024) (lf 132506789224625) (lf 12886327342)) (node (lf 56628003266567) (lf 16174948553) (lf 8255332411) (lf 136354072559706)) (node (lf 97318524477583) (lf 52232909905947) (lf 3506491) (lf 97318524477583))) (node (node (lf 10403029131) (lf 1116998273120780456) (lf 1117020816129196200) (lf 14631010394)) (node (lf 102814874558603) (lf 15503909063) (lf 68727597867123) (lf 128655075131446)) (node (lf 11879653543) (lf 1089988771796639890) (lf 139104060407996) (lf 138554706460786)) (node (lf 132504104607919) (lf 14832853197) (lf 3391835) (lf 132504104607919))) (node (node (lf 11745222791) (lf 103366643826858) (lf 1941613) (lf 14631026778)) (node (lf 990895282651873428) (lf 14698520779) (lf 2040051) (lf 1572931)) (node (lf 102816082665643) (lf 1761367) (lf 3187075) (lf 102816082665643)) (node (lf 133602810945683) (lf 14765719760) (lf 3359083) (lf 133602810945683))) (node (node (lf 7748434236364146507923) (lf 106115557138589) (lf 7584211051) (lf 14362001443)) (node (lf 1466531) (lf 14832738445) (lf 13872528070709319761976) (lf 16241279043)) (node (lf 15906218155) (lf 118211661586583) (lf 3457325) (lf 15906218155)) (node (lf 12416622741) (lf 958565) (lf 3539315) (lf 12416622741)))) (node (node (node (lf 11208351879) (lf 3825655861) (lf 66527500754985) (lf 3473791)) (node (lf 466967) (lf 680003) (lf 132506722107568) (lf 126455514972206)) (node (lf 127005338443943) (lf 1728595) (lf 2072701) (lf 131956831289446)) (node (lf 96768768655502) (lf 104576584825607806998102042) (lf 3547567) (lf 96768768655502))) (node (node (lf 11476885643) (lf 33539064487963) (lf 109412288176133265261609034) (lf 16107405424)) (node (lf 120407194820755) (lf 1646665) (lf 112434676543674628493180980) (lf 138550679928886)) (node (lf 11879653513) (lf 6241820755) (lf 1056831) (lf 11879653513)) (node (lf 1080961229026328744) (lf 121510733455517) (lf 3318163) (lf 1080961229026328744))) (node (node (lf 1204243) (lf 1548349) (lf 68727060930637) (lf 16107421808)) (node (lf 87421510402190) (lf 14698504331) (lf 1990887) (lf 15436611686)) (node (lf 129205167055019) (lf 48934106488855) (lf 3416479) (lf 129205167055019)) (node (lf 6863008549520194945170) (lf 1859683) (lf 3285391) (lf 6863008549520194945170))) (node (node (lf 116560313360530) (lf 139101174472861) (lf 7449960495) (lf 15435874339)) (node (lf 1417379) (lf 13624729743) (lf 16712016089) (lf 14362124374)) (node (lf 12684992653) (lf 8120901719) (lf 3457327) (lf 12684992653)) (node (lf 1499191) (lf 13208364209916567371846) (lf 3408249) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaaa39dc1ad0d2d 0xb14182473d8596 0x1cec247473f8612 0x1c7c23d869e8e83) (w 0x11e424086a28e87 0x18642e447438e86 0x1d1e301857c8e8b 0x17923a4c6030c01)) (q (w 0x123c3a5c6010c06 0x18642bc474d89e6 0x1d4620c84f08e9f 0x1d4e2b486170a99) (w 0x13d23aac6190bf9 0x185a3abc5610c02 0x1d142fe47598c32 0x10643a883ff0eb7))) (q (q (w 0x18642c7475d88f2 0x1d7e2b185ce8b1f 0x1d642fe4761880a 0x160a3b1c54d0eb3) (w 0xb741d447558eaa 0x1d9e174873c8ecb 0x18642f04769860e 0x6823b6c6170ed7)) (q (w 0x4540c5476f82be 0x62c3a785e08ee3 0x1dd6310854c8ee7 0x1dde325815f0c9d) (w 0x1b1a3bcc28b0d2d 0x1c7a3bdc5190a36 0xc223bec47708fa 0x10643a047698ed2)))) (q (q (q (w 0x1dfe0a8818c8e83 0x1e0607b81dd0021 0x13523c1c09301d1 0x984291478583f2) (w 0x122a3c3c54f097a 0x17223c4c1ab0846 0x1d2c24545c98ed6 0x153c22c841909ee)) (q (w 0x7bc0ef478b88fa 0x1b6c1dc86e88f1b 0x1e4623184988f1f 0x1e4e31b82dd0c79) (w 0xf641ed83450ecd 0xa623cac3af075a 0xc641ee4797836e 0x1e6e02c80e48f33))) (q (q (w 0x1a4a3cec6790021 0x134008479f80b2 0x19923d0c6930cd6 0xf723d1c65104fe) (w 0x15842c347a5863a 0x1ea61e986568f4f 0x423d5c2890c9d 0x16d205ac0b50172)) (q (w 0x9fc06d45b58c32 0x143c36a47ad8796 0x15942cb47af8d8e 0x1ec630785908b2f) (w 0x422cbc5970b79 0xf4c385467d8cfa 0x1a4400847b38e32 0x1ede33980108f6b))))) (q (q (q (q (w 0x168a337c66f0021 0x1ee62b982a30aba 0xf0c3ddc3150555 0xf641ee87bd878e) (w 0x1f0615b83008f7f 0x15323ddc3b70f75 0xf0c155461d8c3a 0x5f414b47c3878e)) (q (w 0x1f1e02c869c8f8b 0x15fa3e4c04f0cf9 0x87410547cb8ac6 0x1f3e18882aa8f9b) (w 0x1f4635883d30d65 0x1f4e05f80c30021 0x82a3eac6190b05 0x15942c547d78eaa))) (q (q (w 0x16b630185ac8acb 0x17f42d4c6190b51 0x134417885308fb3 0x19ac00847db8556) (w 0x15fc2f4861e8cd7 0x1f760c7857f8a9a 0x63c2c0c5670b01 0x1f860d782968fbf)) (q (w 0xf0415547e384fa 0x1f9e307860c8fcb 0x3923f4c3b50555 0x1fb606087eb809e) (w 0x1a4435481af0211 0x1fc602c819c8fdf 0x1aa23f9c50b0a49 0x4223f7c7ef0366)))) (q (q (q (w 0x1a4408446798cf2 0x11ec24084248d23 0x3ec2ae8572884b 0x15ce16f83ae8abb) (w 0x3923fac06f0759 0x32412d47f7809a 0x1fee06280e88ff3 0x19f23fec04f0f6d)) (q (w 0x1ffe06280c1017a 0x164400c28d0d2d 0x2f43db48038d5a 0x2f400848058182) (w 0x16407448078182 0x202e3d885849013 0x1f0a406c20d0492 0x183c2db480f863a))) (q (q (w 0x1992408c5ab0b6f 0x203c32f48138a9e 0x153c37348158cca 0x20662e68402902f) (w 0xf6a40dc5530dcd 0x207615587c30636 0x195a40cc5611031 0x1d7c2d7481f864a)) (q (w 0x161a410c36d0806 0xbac1ed47478e8e 0x208e02c8311060a 0xaaa412c1b9052d) (w 0x209e1ed830105d6 0x1dec366851d0e21 0x20a618888268ef7 0x20ae325828b0c9d)))))) (q (q (q (q (q (w 0xea23d4c7a90ca9 0x11dc32e482d85be 0x48c0d0482f8cbe 0x20ce2e4848e9063) (w 0x1b6a41ac6670021 0x1ff436c80bf07a6 0x20e61f0865c906f 0x3cc094483b8cc2)) (q (w 0x126c16684368253 0x11e4393483d893a 0x1704310483f88fa 0x99c0e882568c43) (w 0xb2c167849e9083 0x21162b185e69087 0x211e393847f0d45 0x211c23d84770d41))) (q (q (w 0x21261788474908f 0x175a425c4b709e9 0x213e2fe884d8c32 0x1224428c74b09ed) (w 0x215615d830690a7 0x8ce11b81050465 0x8de08181070469 0x95c12d807103c1)) (q (w 0x17c630185f090af 0xc2442cc2e905c9 0x1dac2eb485b860e 0x1dae22085d78916) (w 0x11ca42ec6190bd9 0x217e24f849b05e2 0x4f40de4861828a 0x1acc08a870e90c7)))) (q (q (q (w 0x17bc307858490cb 0x21a60fa828490cf 0x17f2435c5fd09ed 0x234008486d8b1e) (w 0x1384390486f8122 0x137c383487189ca 0x214a439c8710e02 0x151c29e84590832)) (q (w 0x7bc0fa825890a7 0x21de3f385fe90eb 0x59a43cc747040d 0x96412e887b82ea) (w 0x21f60278055100e 0x96412e803b10f5 0x15b4304855490f7 0x54c43fc0fb0006))) (q (q (w 0x12dc331414b8296 0x220630785ee82a7 0x150c25488670411 0xd7410448838a96) (w 0x157c2fe858509ea 0x14f42f685ef0ad2 0x1d5427a435d8a96 0x12ac1b183590412)) (q (w 0x152c2a1853d06ba 0xd8e0a8819086bb 0x2fc2f6c08b01c5 0x21f60ec887c910b) (w 0x150c25488670419 0x183c2e548678a96 0x2fc3ce45ef8bde 0x1c8c2728708910f))))) (q (q (q (q (w 0x136426d87009113 0x54c33248899112 0x135c26d870682a7 0x1cd427087089117) (w 0x138c383488b9116 0x138435d488d8d62 0xa446c88d09d2 0xaf22aac5570aaa)) (q (w 0xc142738557858a 0x2c16f809b0612 0x22c008488f800a 0x1d5c3084891811e) (w 0x224e05880e48eaf 0x222a44ac7b10b95 0x82c1068227039a 0x22663f385e2912f))) (q (q (w 0xc1a447c88f01d1 0x1fd4074489b804a 0x30c44747f5817e 0x82c3aa84f6911f) (w 0xc242ab83048eab 0x22760b981688aaf 0x164444fc60f0af5 0x68444e819e9143)) (q (w 0x3cc07a81a09147 0x1a9a451c8a3114b 0x82a453c6d302a2 0xc5c15548a9822a) (w 0x150c0e6824c9157 0x4540c848ad8a96 0x159e2b38598915f 0x151c3e388af0e1d)))) (q (q (q (w 0x10122ccc0470a96 0x3e41f648b1822a 0x22d602a80e69167 0x22de01f804108a9) (w 0x115245cc2dd0611 0xd7245dc03b007a 0x1064435435d896e 0x22fe20c84f6917b)) (q (w 0x12a2460c46308a1 0x12d429848c3896a 0xb4409f802c918b 0x123a09fc3730052) (w 0x202c103485190a2 0x23262318530918f 0x12b2465c0470319 0xec07248cd839a))) (q (q (w 0x135c1f648cf807e 0x139c1f648d189b2 0x201c0b248d389c6 0x39c01f805500b2) (w 0x59246ac0f501c6 0xef43f248d784b2 0x152c2a388ae8fcb 0x236e1a684d091b3)) (q (w 0x231246ec1b70cbd 0xeb246fc4a708ae 0x202c12348e1818e 0x17762f485dc91c7) (w 0x23960ba81790339 0x4aa473c1370339 0x6740d081370046 0x23ae01f81a091d3))))))) (q (q (q (q (q (q (w 0x225445648ed9146 0x23be0e68248912b 0x1762478c4570a61 0x23d62c288f38c1e) (w 0x39a47bc32d0751 0x8ac14948f98046 0x23f618b830691f7 0x14da47fc49508e1)) (q (w 0x92c221825f08ae 0x16442a585470a86 0x159c12345918bb2 0x240e21484989203) (w 0x1762482c10b0829 0x150c222818d113e 0x81a44fc54b0a8e 0x2340714907822a))) (q (q (w 0x242e22b84989213 0x822486c3510a6d 0xed43dd490f810a 0x24461ec83dd0f77) (w 0x20d2489c31907ad 0x2fc48ac05500b2 0x39c07180390f8e 0x16142a5890e922f)) (q (w 0x246616e83b0921f 0xc6424f841709ed 0x68c38b871306fe 0x16640c684d9035a) (w 0x152c2a3853d0f8e 0x11c2ff857b07a6 0xb3c20a86ca8b33 0x1a541f782ab022a)))) (q (q (q (w 0xbec17f887b07ba 0xec416e83b5076e 0x3c0378599075a 0x39400e809b00b2) (w 0x214105810b01c6 0x21ee2c2854b03fe 0x16643ff80bf0cdd 0x16661e9803900aa)) (q (w 0x13ac24784170829 0xaac34a838b035a 0x1b3c1ec88ed07de 0x14f406283a505ba) (w 0xc24174830b0a8e 0x246e1838319062a 0x246c36380af0c6d 0x1ac04d8009004a))) (q (q (w 0xf4c43d859901ce 0x82c08584a30bc6 0x243c0e181cd010a 0x16662c2854b03fe) (w 0xe34331815309e9 0xed41dc83b70556 0x105c482487b86fa 0xbe427b820b07de)) (q (w 0x198c275808505ba 0xaac1a2838b0752 0x21ec1ed8311062a 0x152c29e891106fa) (w 0x7fc25185ff0b0a 0x14d243dc6490f52 0x166443d490584da 0x194402c86968b33))))) (q (q (q (q (w 0x243e1dc815290f7 0x22fa48dc37f09ed 0x1164293491d8a7a 0x1cc06187b6923f) (w 0x1152490c3a9075e 0x1d4459828711ae 0xec41998103020a 0x13c41b87fd0252)) (q (w 0xc54159830500b2 0xed41db83b90556 0x19cc01389210776 0xf4c36d82dd0ca2) (w 0x1fa449048d78db2 0xc0402a83150622 0x194416e88d70612 0x1fa636c83d30db6))) (q (q (w 0xedc15583150601 0x194449088d7876a 0x248636c83d30db6 0x2484491c05511f1) (w 0xb1c1ee49218ca2 0xed41db82ab062a 0x194401387d3075e 0x248436c83d30db6)) (q (w 0x1f4c07249218ce6 0x123422c86e8924b 0x15a42af85e10b22 0x5440c585790af6) (w 0x151c29e86970e76 0x89c37345918a96 0x24a60738650924f 0x194433989250046)))) (q (q (q (w 0x249636c83d30db6 0x54412f88570d81 0x12dc22c84430a46 0x19cc2a385430a7a) (w 0x236c29848578dca 0x215c3c786e907ae 0x15a42af860b0bb2 0x1cec0c785790af6)) (q (w 0x59c24f86e308e2 0x40c08281370dce 0x49c20584df09b2 0x19cc2a58547025a) (w 0xb4c3f486e10216 0xf4c36d82d705be 0x194402a8059008e 0x1b6449282fb10f6))) (q (q (w 0x6b4371455f9242 0x54424f889f0bb3 0x1b041f081370276 0x21f437286df0252) (w 0x19cc2af84e309ce 0x11c16987e90dc2 0x1ff417d887b00b2 0x1944492892100aa)) (q (w 0x3a23c7c4e90abf 0xcc41d843a7874e 0x215e22c848c8fd3 0xc222e6c6030b99) (w 0xc543e7487b856e 0x21f61db82aa8f9f 0x674490c03f01c9 0xadc096812b026e)))))) (q (q (q (q (q (w 0x23443787fd0612 0x51c44a49258ce6 0x201c0ce84030d82 0x3a409b8419014a) (w 0x4b409586e50dce 0x136c15682fd0dbe 0x151c1bd841309c2 0x1ab42af810b0ce6)) (q (w 0x1b8c3c789250f1e 0x19442af83850632 0x9c1bd48958f9e 0x1f3c1c288950046) (w 0xd2c15548958abe 0x24ae02c8304924b 0x19cc496c12d0ca2 0x157c44a87c10f1e))) (q (q (w 0x7c0138302925f 0x225644a892f1263 0x39a3fec0550ff9 0x19443fe830906ee) (w 0x225644a855f0656 0x1f3c3e089311259 0x22543c7855f0ce6 0x10c43780e6912b)) (q (w 0x22542af8673033a 0x4b409581370ca2 0x1e3c2af8673056e 0x239c095492d804e) (w 0xbfc496492f825a 0x13942af492d912a 0x4b402c86509263 0x4b63c786731262)))) (q (q (q (w 0x1f3c195838506f5 0x24b42af886f060e 0x19443398011025a 0x10c272892e9263) (w 0x1e3c09688951262 0x702096c6730abe 0xd1c1ec478f820e 0x1f3c1c2837b112b)) (q (w 0x4b4011892d0abe 0x100421e848a8abf 0x157c183443d8316 0x4b6096801f125a) (w 0x126424e8141086d 0xe141c382aa8abf 0x24be3a3818a925b 0xe3415549318416))) (q (q (w 0x24d616382aa9267 0xbfc15282a91051 0x24b41ee48299252 0xf4c36c8829126f) (w 0x20a649482fb0db6 0x18c249cc92d06f5 0xf6c414893b8776 0xf6a414c92905f6)) (q (w 0x18c2494c2eb05d2 0xcbc3fe493d8162 0xea418083090f9e 0xc0249fc8290ca2) (w 0xc243fe832b0f9e 0x194441483d30db2 0xc02195c93f0db6 0x1b6419589390622))))) (q (q (q (q (w 0x20a449f86db07a6 0x1f3c1a389388657 0xd1c155493985de 0xc0449c832a927f) (w 0x235c36d49399052 0xcac49c86d907a6 0xed443e432b9052 0x1f7e3ef860691af)) (q (w 0x13d249cc37307b9 0x20dc071494186fe 0x20a418280211272 0x39a414c6510656) (w 0x1944414832b05fa 0xcae0e1825c85fb 0x20a636f83e10dc1 0x10fa405c80b0411))) (q (q (w 0x173c21e483791be 0x15842b185e10afa 0x160c2c385890ad2 0x14f411384190416) (w 0x10f608a854b0a8e 0x100a2b0c04101c9 0x151c29e848f0b92 0x10f60d6843c8ac7)) (q (w 0xf622c1c1610341 0xb84437458786a2 0x62c0a384550ca2 0x1d042f085690af2) (w 0x14f418c86e3035a 0xbf4339854b0a8e 0x136c37384e11166 0x139436f81150306)))) (q (q (q (w 0xf7418584e90d5a 0x1b8a2b4c2fd06ea 0x13c1838319087a 0x204339865110de) (w 0x13a435682fd06f2 0x139436f84db0dce 0xc2221ec5690dc2 0x21bc02688e90086)) (q (w 0x13a417e83790ce6 0x194421e869709ca 0x22b43d88598887b 0x1b7c11384df0dca) (w 0xe2c08a81510dce 0x23b448885910d2e 0xb7437082d3025a 0x19cc16f88910d5a))) (q (q (w 0xbf406e83a5014a 0x1b6c32880c50d82 0x1b8c3e7830b07a6 0xc1c21e86d90632) (w 0x1b6c3e9802501ba 0x10f432886d907a6 0xeb2096c2fd0ce6 0xf4c36d812d1276)) (q (w 0x3922b4c43d0db2 0x16461ed857985f6 0x1bc3fe812d01c9 0x4b617e86510ad2) (w 0x4b436d893d075d 0x10f432886d907a6 0x37401283028ad3 0x1ff407243038fa6)))))))) (q (q (q (q (q (q (q (w 0x1f3c18183b100de 0xbf43398569076a 0x1b641e986db0ca2 0x6fa096c12d087a) (w 0x6043e242fd8632 0x16418443039092 0x15a618c8300887b 0x151c08a87df1239)) (q (w 0xf4c3ce45998a96 0x73440545c98cfa 0xa5a2e7c54b115a 0x82a339c29903ea) (w 0x7c414a47c58e8e 0x21fa3c6c78d03be 0x10023e9c1c50396 0x1f7e20c81151066))) (q (q (w 0x135629681fd09a9 0x202e136826b07a1 0x1f7e2a3853d0fbd 0x4207ec0fd0021) (w 0x4f411a46298c52 0xf62419c297052a 0xe3c424c3dd05de 0x18da437c2a50552)) (q (w 0x22b2448c7cf078a 0x1ac07348ad9142 0x3ea49cc0e511bf 0x5e414a47b98f72) (w 0x21b448e493b8532 0xf6c16583d890db 0x250e1a68530927b 0x251649d8141037d)))) (q (q (q (w 0x251e36283d30d8d 0x252638083d30e1d 0x252e34d83d30d39 0x253638283d30e25) (w 0x1a5a4a7c06f0135 0xb74180495184da 0x25561dc853492a7 0x1d662a6875909e9)) (q (w 0x13941f64957896e 0xbd423943ed89c2 0x256e062825892b3 0x10fa4aec1bb0935) (w 0x257e286847708b2 0x24ca4b0c427093d 0xc6c45549338716 0x12640be89589157))) (q (q (w 0x239c0d04963893e 0x10401c830491cf 0x156c2ce85a492cb 0x113a16ac00305aa) (w 0x259e16c85a588d2 0x8242b2c5650b61 0x1a8c23186a892d3 0x4a24b5c5530a9e)) (q (w 0x9fc14a496d826e 0x25c6115829892df 0x18842d849738376 0x186c2a646218a9a) (w 0x1834307861a92eb 0x183e290860d8a9a 0x13da2d1c5a30545 0x1d0c20c83ff0eb6))))) (q (q (q (q (w 0x3a230dc69f0d46 0x5dc22a475b809e 0x89c349497788ea 0x17a430284e31236) (w 0x1d0c20c84890bce 0x135c35385690d46 0x1a6c15e83010616 0x179e34f845709c2)) (q (w 0x161a2d8c5c10b61 0x2c0b24587869a 0x14d40f8824f03be 0x11540bb84750f86) (w 0x89c30d49798966 0xaa4333897907be 0x159c311461b8d26 0x25ee2a6824d12f3))) (q (q (w 0x2d633380b50c55 0x10643a8874b0911 0x25f634f86a30e86 0x115c1eb830b0632) (w 0xd3425a84d70d4e 0x138434d837f06a2 0x16324bfc4d70d4e 0x824311858d8b3e)) (q (w 0xf407249818a9a 0x1a5440387811307 0x1a4c33382890c96 0x2141138980900f) (w 0x1a6c4c3c693130b 0x70c26b86a709c2 0x262627184b3100e 0x18aa4c5c34b07b5)))) (q (q (q (w 0x262c1aa898d878a 0xb8418c801100d2 0x199c28789890e86 0xc2c24440698966) (w 0x14744a886949313 0x118c29a8743130e 0x201c03486a90f86 0x135c353869b09c6)) (q (w 0x70c270894b0d3a 0x179c223897f0966 0xefe1df862a80d3 0x1a41df80b50759) (w 0xc14010830080d3 0x2d601283088043 0xa622f3c21d0531 0x201e0dd849f028a))) (q (q (w 0xab418480550c95 0x135c35384e30c36 0x8230dc06912fe 0x2bc31549878632) (w 0x1a44c3861a931f 0x135c353869b06fe 0x263c325461b89c2 0x147c23a818104b6)) (q (w 0x1f0c4a885349323 0x14d24c8c9910d52 0x7c423a89938f86 0x199c4c881df020e) (w 0x940734667800e 0x192c48a83071323 0x1415486670632 0x112c25984e3000e)))))) (q (q (q (q (q (w 0x1a44bf861b088e 0x186e062864a80d3 0x1a9a034c4df00d1 0x1a6034896b09ae) (w 0x199e18080210579 0x25ae17a82f107b5 0x1a52034c0690556 0xbd41ed497f8c36)) (q (w 0x1db63b6854c932b 0xaac44ac3451129 0x1a6034896b132f 0x14824b5c41907fd) (w 0x266e24489999132 0x25fa4cec4c30a61 0xb64333497f8512 0x268615587cf133f))) (q (q (w 0x268e16d83b70751 0xa8a4d2c37d07b1 0x9ac31542a38b42 0x269e455855e8b43) (w 0xec22dec5c10b79 0x25e42a645c18192 0x26a618c855e92f3 0x14c24d5c2890d29)) (q (w 0x25e412449ad877a 0x252c1df876492f3 0x26be1e18530877f 0x153c35489b1898a) (w 0x26d6058862a9367 0x123a4dbc3ad0c96 0x1a6a4dcc1a30616 0xa5a4ddc6a706fe)))) (q (q (q (w 0x179424781a30b42 0x89c27b86010c06 0xd2c1ee46018616 0x1a54300860387b6) (w 0x138c34982890d2e 0x180a300c4d70d4e 0x87434b82991372 0x18642f085fd09ee)) (q (w 0xdfc300854d0c2e 0x1aa4270869b0a1e 0x10643a18069135e 0x1a7c26b86a70d46) (w 0x185e1da87648c03 0x185c34e89a90c01 0x962300c4d700d2 0x26a6057861984d6))) (q (q (w 0x26824dcc7c30a61 0x180630089bd89c2 0xaaa1dfc3bf1341 0x12bc22785871252) (w 0x1a427083bf0c02 0x26cc4d386a2877f 0x135c35383bf0aa6 0x13c2034c4df00d2)) (q (w 0x109c24c43bf882e 0x161e1e4862a895f 0x1a2300c7d906d1 0x3e41f54069932e) (w 0x78e07b81e287d7 0xfba093c0f3024d 0x3dc0f043ef81f2 0x59607a816483c3))))) (q (q (q (q (w 0x59a0b4c0f502d1 0x3cc095416781ea 0x77e07b81de8257 0x234248ac04f1229) (w 0x3d444e48d181f2 0x234e07c88d2913b 0xfb226ac35109a9 0xa344bf43ed81f2)) (q (w 0x1d462a987509253 0x1e1a25fc3f7097d 0xfdc26047878a22 0xca614f83288983) (w 0xf920aac0ed02a9 0x3c41f143e581e2 0xf9e07883e687c7 0x160a212c3f30849))) (q (q (w 0x154c3c44583809a 0x1d762a9875c8f13 0x223a452c8a511d1 0x3dc3c6488f809e) (w 0x225e14488968f1b 0x1d0216ac29d05a9 0xa24406474188f2 0x52e076814a901b)) (q (w 0xa09fc375027d 0x156c00143758ab2 0x6e2b5801a8007 0x3ea2acc56d01f5) (w 0x15c407d455b8ade 0x5c62bb817081f7 0x15322b5c6230a99 0x17a40b8454d8c3e)))) (q (q (q (w 0x6e2cf801a82e3 0x15d22b6c6090b85 0x177c2ad456f8c12 0x15c62df85a68ab7) (w 0xa8a1bac5bf06e9 0x16742cd42a38b7e 0xe2ce80028aeb 0x42079c0f30021)) (q (w 0x3e400841018202 0x3d607a801081f3 0x4207bc0f70021 0x19d400840ff81fe) (w 0x166e32480108aef 0x422cec6810021 0x1a24008459f8d1a 0x16fe34780108b4f))) (q (q (w 0x422008c6850021 0x3408440098012 0x3e0078108801b 0xf8a084c2a107c9) (w 0xa841f343e38542 0x4261f8810887cb 0xf921f1c3f107c5 0xbc447f43e587e2)) (q (w 0x170e23d878887cf 0xc022efc5530e81 0x18043a845e9855a 0x1a415489bc8c03) (w 0x26e4354406989be 0x1064244845708b2 0x182603486a108fa 0x127a30fc30b07b5))))))) (q (q (q (q (q (q (w 0x11cc0be8103086e 0xf62324c55f0c47 0xd341ec4675931a 0x3400480f68d03) (w 0x1a2630486a28d0b 0xf6a346c3b307b5 0xb043dc45878b0e 0x1a3e43b87508583)) (q (w 0x107620e841f0f71 0x394071801d0135 0x1e2601f81668e83 0x97412c817502cd) (w 0x23fe3b6848c91d3 0x25fe27a87d906d5 0x199a4cbc31107b5 0xc6434449a785ae))) (q (q (w 0x1a2626b86a70616 0x35a4c6c98d0555 0x18ac4d9c26b015e 0xf643258695069e) (w 0x138c34982890d2e 0x26124dcc98d0556 0xf5c1a284b30386 0x1d4c2f086810d12)) (q (w 0x11f41f5898d1372 0x1a6c27186930d3e 0x252c15584d70d4e 0x1a8434e851909c2) (w 0x9fc315468980d2 0x13144dec5351373 0x153c35486970f86 0xaac26b86a70d12)))) (q (q (q (w 0x17ac2c682088d13 0x182404282270386 0x1a8c488834d0966 0xfac34f830b0632) (w 0x1a6c271869300d2 0xcb426b86a709c2 0xcb41d689290c06 0x1a4c34482ab076a)) (q (w 0x1c40ef460989c6 0x14d4259827904da 0x153c3548697098a 0xcb41da83ad0c12) (w 0x1a41f582ab0d12 0x1a626b86a709c6 0x138403484d710dd 0x1826236855e80d3))) (q (q (w 0x11c344c0a501c9 0x26fe01e82e49253 0x11ca4e0c3070602 0x11ce24c849f02fa) (w 0x11c24e1c31907b5 0x271e29a89c58302 0xd406a49af935e 0xe3a4e4c0ad01ca)) (q (w 0x7ec03f49cb8552 0x38c06a80d900ce 0x273e00185c6939b 0x9a44e8c03b02cd) (w 0x274e072825904ba 0x3400780091069 0x275e00380ce93ab 0xa124ecc9b90d2d))))) (q (q (q (q (w 0x21ba4edc1bf020a 0x23fa4eec3a90662 0x137c03448ff88b2 0x27664ec853480d3) (w 0x25fa408c81106d5 0x87414a497f810a 0x8bc11889d493bf 0x278e0d185e693c3)) (q (w 0xf400282bd060d 0x279e33382e513cb 0x11d24f4c98d07b1 0x25dc22749eb82ee) (w 0x27be22b848893db 0x25fa4f8c01f01e5 0x39c325497f844e 0x113c1b582fb0102))) (q (q (w 0x11642fe86a10b52 0x234c34f897d0ea2 0xc0c4bf869309ce 0xc2c351851f096e) (w 0x25f44de86a892fb 0x1a4a4bec697064a 0x25f430149bd89ce 0xd341be86a7131a)) (q (w 0xaac4f483850d36 0x180a4bec0690d4a 0x25f64be82ab0632 0x257a4e7c9cf07c5) (w 0x12dc1f08751109e 0x186e30d83ac909f 0xeb430d89b51055 0x263415583d9068a)))) (q (q (q (w 0x261230dc97d0d3a 0x1a540478693039a 0x2fc06280e7106a 0x144c1ed82fb0c96) (w 0x1043b286a1108e 0x1a6c4e183a9075a 0x186c4f48385068a 0x2634155897d0d3a)) (q (w 0x186e03486a50d4e 0x252a350c08f01cd 0xf641c28345136e 0x186e4c682ab0c36) (w 0x1ee6230845f0f71 0x13bc14c81a3091d 0x5e40df44ef843a 0x13da4bec299052a))) (q (q (w 0x13c42f085fd09de 0x20407144ef8bfa 0xa524dac0a5131b 0x87429189b784be) (w 0x182c27884f5090a 0x9a414b44858bfa 0xe2c4f449f38372 0x14c230dc2ab0c36)) (q (w 0x132429849c7938e 0x27b616e89ec93d3 0x13424fac1fd0a6d 0x27de298853703fa) (w 0xf361e683cf0555 0x250a1e7c5150ee9 0x27e64fb89438696 0x157a4fdc4590a41)))))) (q (q (q (q (q (w 0xb3424d49fd89ca 0xfa422749ff893a 0x119416d844e9403 0x27ee25b89fa9407) (w 0xb8e06482e3075d 0x782502c2790a65 0x974503c25b03e2 0xb2c16787909413)) (q (w 0x1a4c11382089417 0xcda506c1c303b6 0x268c507c3af00e6 0x284615483b705b6) (w 0xf6a509c3bb0c55 0xb3c2394a159156 0x28662718692942f 0x11d2509ca131279))) (q (q (w 0x286e22a844f02b6 0x2876134815b04b5 0x287e50a838507b1 0x2886152842908e5) (w 0x18aa511ca0b0f49 0x145c3a94a258796 0x115417a89ea944f 0xb4c41b49eb889e)) (q (w 0x20de1d683af063e 0x1cf2514c465089d 0x126239ec34b05de 0x283c1d44a2b88ca) (w 0x169616d85a4941f 0x28b623582730a6d 0x28be265826f0a69 0x95c12d807103c1)))) (q (q (q (w 0x15642b781549463 0x18742f884a682ab 0x283c3b383da8adf 0x28d60fe84d29467) (w 0x28de15382a90c35 0xf6251cc8ab0f21 0x22ac5154a3b8f86 0x28f61658a209457)) (q (w 0xaaa51fc1810a69 0x11bc2994a4185de 0x27be42289ee9487 0x17a204ac0050129) (w 0x16d41b4839905a6 0xaa450745e98b52 0x283a522c9ed13d6 0xaaa523c765068a))) (q (q (w 0xb1c3334a4988ca 0xd143b24a4b8602 0x293e16b8a0e949b 0x14ca528c17702c9) (w 0xd243b24a5388d6 0x27a41554a5586a2 0xb7452249e98fca 0xaac23489f6948b)) (q (w 0x295e01d830488d3 0x293252cc2e108aa 0xacc1804a4d8696 0x28a616c8a2894b7) (w 0x10023f9c4b70fe5 0x17a220fc41f0222 0xbac49245e9864a 0x29761708304924b))))) (q (q (q (q (w 0x297e19980c70761 0xc02530c2ed0931 0xa944cf4a6385b2 0x282c4a182aa933f) (w 0x26fc1834a6588c6 0xc224dfc2b70f82 0xac44e045618ac2 0x188e176862294cf)) (q (w 0x157a530ca6108e5 0x10ac4ae46238c46 0x29a60ee825c92bb 0xeb249fc2eb127d) (w 0xcb429a84b304a2 0x137c3a14251898a 0x29ae354850f0ea6 0x1da197c32f0759))) (q (q (w 0x16c42fa40778156 0xaa423689f694db 0x29c609b812694df 0x2712539c2f10555) (w 0x271629a853105e2 0xdaa53ac2a908e1 0xc941b44a77864a 0x28dc3e783da86d3)) (q (w 0x12dc192897e94f3 0x1a8c53588bc94f7 0x9dc06948bd8d4e 0x38c033880713aa) (w 0x126423380450156 0x1a9426f869f117a 0x17b4349822714f6 0x1a5c32589150156)))) (q (q (q (w 0x2704183830105c2 0xb3c16386a70d36 0xf741be8933125a 0x186c3548a370f9e) (w 0x29e41dd869d0792 0xedc50748bd8c56 0x29ee3e183da94d7 0x28dc3e78a7d871a)) (q (w 0x1f0c2344a7f917a 0x1d0c04289bc88d3 0x16dc2d6897506d6 0x29e41d983990b72) (w 0x1a6c180832505a6 0x1f3c2348387058e 0xdf428a88bd146e 0x22f22dcc6a514fe))) (q (q (w 0x26f651b87cf14f6 0xa9453cc2c71381 0x28dc3e785b9137a 0x282c4e045b98d3a) (w 0x26f453fc2a5058e 0x22f451b87cf0b72 0x16e651b87cf07ba 0xe3435382271431)) (q (w 0x254412c49bd80d2 0x28343258915017a 0x1a542718693010a 0x17f42c687530a3a) (w 0x10644de84f70c0e 0xc1c26f869f0e86 0x22f434e8a370f9e 0x1a9c163837d0d46))))))))) (q (q (q (q (q (q (q (q (w 0x1a41c683870d36 0x28dc3e783dd0b72 0x254453f83dc92a3 0x28dc3e785b900d2) (w 0xee41ed45b9917a 0x1f3c45e85b912a3 0x161c49945b9946e 0xf742dc854f0d4e)) (q (w 0xe2c33a45878d52 0x161c2a786a71156 0x16e435485510d46 0x19d653e83dc8b0f) (w 0x16e42a986a70b0e 0xbc44dc8536917b 0xf624dcc9330e7a 0x1a5c45e89b9144a))) (q (q (w 0x16e435185530d4e 0x28941ed45b98b0e 0x26e62638532917b 0x276245ec8bd0b0d) (w 0xf6445583c3069a 0x16e445e88ab0786 0x159c12545878b0e 0xaac17a84988b73)) (q (w 0x24cc3e18996917b 0xc444994997871a 0x27661dc89c2937b 0x14ca506c1f90529) (w 0x50421c4a1982fa 0x12ec3dc4a25859e 0x5842294a7d897a 0x2a0e055866a9503)))) (q (q (q (w 0x51c0c64a858072 0x2a2623d879e950f 0x972545c01d01c5 0x11643b54a8d82be) (w 0x108421187b88ed7 0x1ee623b88568843 0x97242bc0ad1505 0x143448f4a8382c6)) (q (w 0xf241e282aa923f 0x96c0f8825c951f 0x3c006866a9523 0x2a5654483069527) (w 0x105254bc1b70d59 0x137c3b483ef032e 0x11fc23e86930d6a 0xa9c3c886b71086))) (q (q (w 0x2a6616582c7059e 0x29c600f819714e1 0x120454dc79f0c99 0x29c422384150d6a) (w 0x2a76180849f0932 0x2a7435c8a890c99 0x1ad454c8a3c953b 0x1adc23b847d0d72)) (q (w 0xb1c1658769153a 0x66a51ec2a7059e 0x2a6c1834a99836e 0x2a4a54dc6b708fe) (w 0x13fc24c4a9d8012 0x2a7c2328932953f 0x262c1554a9f9536 0x2a6c51e84651543))))) (q (q (q (q (w 0xb4c34683989547 0xc9425383df089e 0x1ac2552c5470a82 0x16d442e8aa513fa) (w 0xdf425b84f10bfa 0x105c35d8a9b0a76 0x2a7c35e8aa30932 0x1f0c53749fd947a)) (q (w 0x2a7c4fe86bf14ca 0x1aca4feca9b147a 0x27f654d89fd12a6 0x6d424f813b0335) (w 0x112c25981d71526 0x135c2af8467088e 0xaac335834d068a 0xc1c16c82e100ae))) (q (q (w 0x2a6c4fe8a3d0602 0x137c35a84810d26 0x2a5432641d793fa 0xc640ebc1d70d72) (w 0x204408839e93fb 0x3940738325014a 0x1acc35d892d0d62 0xaa452682d309be)) (q (w 0x2a2435a87690612 0xdf44fe86b908f2 0x204632685470a82 0x1ae24fec497033d) (w 0x2a2635b84770632 0x27f20ebc1d71022 0x144184440b8816 0x75c20881a09023)))) (q (q (q (w 0x1ad435b816108aa 0x14435c847908ee 0x239c09581a08823 0xc1418c841093fb) (w 0x7c429a441180a2 0x10c54b819c9527 0xb8435b84770d72 0x1ada208c0510822)) (q (w 0x13c3264a9594ba 0x1044349847f152a 0x1a4c23d86b90632 0x121435644118822) (w 0x26f435c86bd096e 0x150429d837d0632 0x12161b485a91316 0x151c0eb82ad06fa))) (q (q (w 0x24ae495864c9317 0x120435c86930626 0x2a5616c86b508f2 0xc4c23284070931) (w 0xb6449544079452 0x101c35c847b0d26 0xaa43e781d7152a 0x2a5622581a0880f)) (q (w 0x1afa54dc37303ad 0x11e435c8a651316 0xaac52686b30d6a 0x1ac435d8a3d080e) (w 0x1a241254a9f9536 0x262c35f853504be 0x6840a3815f0d56 0x15042a480590826)))))) (q (q (q (q (q (w 0x16cc2b3834d0696 0x193454d86b106d2 0x101c1558a4d0d66 0xab435d837d147a) (w 0x1a2654f854703ae 0x1acc54d84850d61 0xdf451e82ab149a 0x151c0eb82ad0d76)) (q (w 0x11ec35c8a650d7e 0x121620386890d26 0x2a52344c0270341 0x157c15e82ff004e) (w 0x24cc49683190cce 0x1a4c23c86b903ae 0x121426f86b50902 0x291a203ca3d080e))) (q (q (w 0x29ac155448585ba 0xc6451e8aa09317 0x101c35b84770d72 0x262c19983a8948f) (w 0x291c15482d7076e 0xaec33582b7147a 0x101c35b847d0d6a 0x21f24c5c41103ae)) (q (w 0x1cc1d4487d8696 0x28f44e54a47875e 0x1adc23e86b5056e 0x24aa0ebc1d7080e) (w 0x1a4c20881d705ca 0x262c20386b708fe 0x10462038a8883af 0x75c2138a97093d)))) (q (q (q (w 0x1a4c35c86b50822 0x1adc23f847708fa 0x28ac49941d7880e 0x2bc07244078716) (w 0xd2c1a283ac8823 0x262e02c83069257 0x272e1f584b309d5 0x24d251ec1d504ad)) (q (w 0x24d6182830705d6 0xa522f4c5150bd1 0x9dc54e4a6b84ee 0x136c21b4a8984f6) (w 0x102620482c90cce 0xde601283790135 0x25de50083e912ed 0x95a500c11f0335))) (q (q (w 0x127254ac25b00e2 0x5fc0224a9782f2 0x134254dc0d501ae 0xb21a4c4b10692) (w 0x1f941d6402d8286 0x12c647a820a8287 0x1f5e08a87d71239 0x151c4798881106d)) (q (w 0x73425448378a86 0x2a7e18b830091eb 0x12322f7c5ef094d 0x7407b4aa188ae) (w 0x6c441e4aa380da 0x89c4414aa58206 0x6142204aa7896e 0x1d7c2ee848b0802))))) (q (q (q (q (w 0x150c2a3853d108a 0x3da554c613030b 0xd1c5204aab80da 0x5a2520c3b1075e) (w 0x228c4fe812b0206 0xc1a556c9fd007e 0x27f242cc43d10b2 0x10401f843d056e)) (q (w 0x2ac60ae8a08955f 0x682559c1211145 0x158255ac0f501e6 0x2440734561809e) (w 0x151c2a58930956f 0x1a8602a86a09263 0x782463c8c70491 0x2ae612d825d04ce))) (q (q (w 0x22860c688a1048d 0x151c2a588ad0319 0x1154528844e915b 0x2aee156840494a3) (w 0xc2418282c51481 0x45c087887e957b 0x2afe1f084a6821f 0xcaa560c1cd0955)) (q (w 0xcae0c5820d028e 0x62a561c1ad0fbd 0x7341034ac58b02 0xa841f8887e958f) (w 0x21de43b84f29593 0x2282296c52d1469 0x22862a185470a96 0x28d6047808b0f39)))) (q (q (q (w 0xeba543ca8704b9 0x1704565c337068e 0x14005809a8b83 0x2b3e0e6835c959b) (w 0x172247ec2b511f9 0x394183802500d6 0x2152568c7a901ce 0xb6423a4ad380aa)) (q (w 0x2b560b2845114a2 0xf7c4688aa70e2d 0x22840a8871115aa 0x2a9e38c8183039a) (w 0x2524113837f0b31 0x1c5426b84df0e2e 0x3c0dd894d154e 0x1ea402380550f92))) (q (q (w 0x2144a381a307a6 0x1c5426f8948954f 0x89c1ef8acf0fbe 0x26f4172871715aa) (w 0xde41ec894d0612 0x34418583190622 0x39c0728ad100d6 0x9fc4a38719154e)) (q (w 0x60c3d4826b14d6 0xa640bc81a304be 0xf4c3e886db052a 0x33c02a80e48fbf) (w 0x265c3df4aa78cfa 0x1f5e2a587d695a3 0x1f7e1e987df0c6d 0x1ea4047808b0b91))))))) (q (q (q (q (q (q (w 0x1f24055863695ab 0x2b5407380e300aa 0xf4c3d487df0f93 0xf4c3e487a88fbf) (w 0x1cf453c87c28f93 0x1f3c238894295af 0x8dc56b83db0632 0x2b663df8ad110de)) (q (w 0x137c3a4884b0e29 0x214c3dc89490bca 0xc6438b894d035a 0xf6c1be85030616) (w 0x212e10e853d07b2 0x1c5425b875713f5 0x6b42cc894909be 0x10223abc5430a7a))) (q (q (w 0x514155882705d6 0x1d5c4a68963059e 0xd2c38b8935008e 0x8741be85030e7a) (w 0x1c4438c884b0766 0x102444883dc8813 0x1c4456c87191096 0xd6c3eb44098fa2)) (q (w 0x45420c856306ce 0x1484210848e86cf 0x17fc30287e7108a 0x158e2a185470a7a) (w 0x13cc21089990919 0xd7425b81c70ac6 0xd9c4a484df0e2a 0x1c342a185470a7a)))) (q (q (q (w 0x158e1e986ed0cf6 0x51c4228aa108a1 0x20410589310b12 0x252417d811501ce) (w 0x1c5c46884d913d6 0x253419d81ad0ac6 0x14f418583190f9e 0x1c643d485470a96)) (q (w 0x2a1a2b1c3b307a6 0x251c30387ff0b02 0x12dc56781c309ea 0x137c38a835d86ba) (w 0x14f40d685991292 0xf4c3d485470a96 0x152c29e835c8b33 0xd761e987a90a8e))) (q (q (w 0x4540c780850f89 0xd7438a84df1292 0xdf41e985470a96 0x12744218a4886bb) (w 0x16644a6835d0346 0x24d438b804700aa 0xf74301837d0a06 0x1c643d4821d0ac6)) (q (w 0x26cc31b435d87a6 0x137c38a8acf128e 0x6b41b382331292 0x1f3c38b894d069e) (w 0xf6c281830b0632 0x87438c835d07b2 0xd761e987a90fa2 0x1f3c1a787ad0c6d))))) (q (q (q (q (w 0xf6c1e5863686cf 0x8dc119804506ce 0xd743df8ad110de 0x1f7c1e987c90812) (w 0xd9e4de83da86bb 0x150c55f440987b2 0x166629e891a8ac7 0x148a33dc2c90579)) (q (w 0x7c40f1470d88b2 0x1eb616382bc8eaf 0x18dc3e2c0ad01c9 0xf4c3d4835d009e) (w 0x2b3441882bc86bb 0x39c0028561007e 0x21b412547c981ca 0x1054113825f1292))) (q (q (w 0xd3c512871701b6 0xf141ec840906fa 0x11344a38aa7008a 0x21640a3815f02b2) (w 0x940d0819f087a 0x2b5433e87d10046 0x2942a1854b0f92 0x252c07380e500d6)) (q (w 0xc443d4835d0f8e 0x253418a83d30f9e 0x9433e47c98632 0x1ac3e4830712ca) (w 0xf4c3e380e701ca 0x12a21aec35d0f52 0x12623e3c54307c2 0xbb422a47c9885a)))) (q (q (q (w 0x200435647d788a2 0x1ffe146864c8fbf 0x200616d83b7075d 0x1142425c0af01c5) (w 0x1544244486d88ce 0x1ffe3ff864a9123 0x167a480c9010ad5 0x2248dc00d0012)) (q (w 0x19ba498c1b3035e 0x9724a3c00d0012 0xa243374949818a 0x292602980e69333) (w 0x19324ccc9990cd5 0xa344d547ab8f56 0x3d4079819a9357 0x27c2543c00d0012))) (q (q (w 0x27c60ce819b0072 0x27c2550c00f128d 0x3c54349f1952a 0x27c64f8825a950f) (w 0x3c004800d0b35 0x14cc1a884d0954f 0x3400787b6957f 0x14c3db4ad98012)) (q (w 0x134029810095b7 0x2b6e0268ada95bb 0x39c45a80590251 0x1de63bc86c095bf) (w 0x66a570c1f504ad 0x28b2571c13d0272 0x28b6139846b157e 0xcd255fc2731461)))))) (q (q (q (q (q (w 0x24342684335868e 0x6840ac88a2921b 0x2a962378aa495cb 0x133a570c1ef15c1) (w 0x119c41e44cf921a 0x2436455849e88cf 0x2b9e02688eb01d1 0x2ba636082890d59)) (q (w 0x251e4a382891539 0x2a160718a850c59 0x18b2575c27b0c5d 0x3940488aed90ae) (w 0x2bbe14484e901ce 0x2a12578c4630935 0x2bbc02987a1011a 0xa24274828b0d26))) (q (q (w 0x15742e381088f43 0x2a1647680e48213 0x2bbe35580591355 0x2444cc803f1149) (w 0x2bce07380e5011a 0x1aac4d584e515de 0x24223d0c4e90f42 0xbcc06d4aef8156)) (q (w 0x242257ac3c907b6 0x136c1194909817a 0x8c4004423389d2 0xb440164af7845e) (w 0x242402980f4805b 0x2bc3144af982ba 0x39c072809115f7 0x1e840ae890915f2)))) (q (q (q (w 0x2440608afa95f3 0x1e8448480e701ca 0x1340298afa95fb 0x2bf63d0890915fa) (w 0x21d412e84e103c1 0x242457c84e915fa 0xa344f04af98f42 0x8c4117822d153a)) (q (w 0x20d4146866a95fb 0x96a57fc4e9106b 0x2c0606080e50076 0x18aa581c38700d1) (w 0x13a4582c62d051a 0x2be404880e3015e 0x21241e84b078f42 0x9ac582484987b2))) (q (q (w 0x30407180930466 0x1e844848b0715fe 0x39401d825b15f2 0x24245838aff0182) (w 0x2c12119c7a115f2 0x2be643a87a1815e 0x9560728aa304a9 0x4f44ea8173131e)) (q (w 0x2a8c12c4aff852e 0x2bfc3ef4aa381ca 0x2bfe57c8233159a 0x18b2261c4c30a65) (w 0x5cc12a8b05815e 0xa3414b813d153a 0x2b343ef8af915fe 0x2c143ff42558466))))) (q (q (q (q (w 0x2bfe135862c95f3 0x1f7c57c80e304aa 0x263c3ff4af98ffe 0x9524c7caf9051a) (w 0x1ffc3ef80e30b42 0x9564c78af9051a 0x1f7c41a803b1571 0x16862d087de931f)) (q (w 0x1fa2551cb011545 0x242441a898f007a 0x1ffc07180e5003a 0x1fa63ff80e3159a) (w 0x2aac037891913a5 0x168414687e90cd6 0x38c072801d1546 0x27aa2d0c7ff0fbe))) (q (q (w 0xc041ed8a4b081a 0x6ec51b87cf1092 0x14fc316828d13aa 0x9a413687ff1212) (w 0x1f7c12a829904ce 0x2aac3ef87ff1352 0x1f7c55189d3106a 0x38c3ff8aab0b42)) (q (w 0x3943ff440d8ffe 0xbac1a583d08cd7 0x168417d859107ba 0x9ac3ff866b081a) (w 0x1f7c14a87df04da 0x38c3ff440d84aa 0x164400e80e48b23 0x2bfc3ef45918ffe)))) (q (q (q (w 0x784581809a8cd7 0xa3451b884904ba 0x14fc072803b0cd6 0x103400585a10ffe) (w 0x99c136826b0b22 0x9543ef82950fbe 0x1ffc3d087ff01c6 0x1036133829484ab)) (q (w 0x57c2c8c2f508e1 0x2b842d0c5350a66 0x3dc12e466b83f2 0x1f7e02681950f43) (w 0x34c06b82f70089 0x95456d841085ef 0x14c3ef82908fd3 0x8cc04d80e28523))) (q (q (w 0x9ac07280530522 0xa4612a80af0fd2 0x954029804d0c51 0xf723efc0e50522) (w 0x57c22a47e986fa 0x39c011876e906b 0x245455a484980a6 0x272a424c1831092)) (q (w 0x212431e498f89be 0x1f7c060829104aa 0x39c01288589093 0x10ec3ef80c50182) (w 0x212612a80531092 0x9a41338ae3150d 0x30442486289353 0x392148c2910fbe)))))))) (q (q (q (q (q (q (q (w 0xe3a148c291017a 0x24f4298894309f6 0xa9c1e847df87b2 0xa42424c93d054a) (w 0x1942148c25500b2 0xa624e9c291052e 0x9ac3124ab98462 0x19444e9c9d315f3)) (q (w 0x2cc17b4aff8522 0x6bc0fb86250016 0x2a9c133829504ce 0x194457f81af0366) (w 0x14d257fc29104aa 0x26922c8c5330b22 0x57c42f4b018766 0xc2c3f44b038336))) (q (q (w 0x99c33582948fd3 0xb4c18580208cd7 0x21344228443091a 0xcd2221c60b0c26) (w 0xe8e25984e10746 0x19841d184df07d5 0x151429f83b313f6 0xaec01446138cba)) (q (w 0x4fc3c580990cb6 0x184c1ec837d005a 0x7e40f7821d10ea 0x64c0ca822f0cc6) (w 0x57457f80f50886 0x19ac3328459028e 0x2a9c13382950cba 0x6dc32f81af0366)))) (q (q (q (w 0xa440d182550ca2 0x95c29f85450a92 0x2a9c133829503de 0x194412a81af0366) (w 0x1ddc12b402d8522 0x8ec14a81ef005a 0x6cc55382670306 0xa443288255035e)) (q (w 0x4fe092819e805b 0xa44328802d13a5 0x74011819e805b 0xa460ac886c84ab) (w 0x4cc0f582e70581 0x148c290848902da 0x123a099c5510916 0xec0b4416d88f6))) (q (q (w 0x40c57182c1833e 0x122a173c13d0272 0x9b414944438832 0x198428a86568c27) (w 0xa9c4558a208eef 0x118c4fa88c890db 0x27d63e1853693a7 0x14ca213c4270935)) (q (w 0x1e92510c4cb04de 0x28bc3e18aff871a 0x14a409e8508945f 0xe342178499093e) (w 0x120c28f87c3102a 0x2c1e45583d6960b 0xf62584c1bb0ca1 0x9d43124b0b960a))))) (q (q (q (q (w 0x2c1458584fb0a6a 0x207a27dca2f154e 0x161444084ad12aa 0x73423182091076) (w 0x198429980850a2e 0x7d432687ab0caa 0x137426d84d7043a 0x136432d864f0a12)) (q (w 0x118c299481f8996 0xf5c2488530945f 0x132c40f842d0f86 0x13ee27d8b0b154e) (w 0x13ec216838b1039 0x207e2978498903b 0x14cc585c46d1265 0x207e39e881f0996))) (q (q (w 0x13ec40f8b05154d 0x2c2c24d481f903a 0x207427d8aa71612 0x2c2c2658530903b) (w 0x13ee27d881f103a 0x14d22f7c5ef07fd 0x54422042818502 0x207e288854c903b)) (q (w 0x12fa4bfc37f12fd 0xecc30f44bf8bf6 0x2c1616e83048bf7 0x15c1da8a470b35) (w 0x254c18487cf00a2 0x14443324b0985ba 0x1d842a64b0b8c9e 0x1b4a3b0c51307c2)))) (q (q (q (w 0x13a44dd4b0d86fe 0x39a4ddc69309ba 0xdfc3318b0f80b2 0x2c4614582891376) (w 0x160e2c1804d1509 0x19545878219146a 0x1645794b0f89d2 0x2c3c35887ab09ca)) (q (w 0x2c4e1bf86bc961f 0x23c10c85830b7d 0xdfc3318b110116 0xa2c4dd8b0f1626) (w 0x27aa2c1c2890476 0x2a2413c80cf074a 0x6cc49881b7052a 0x2b94542819f15ee))) (q (q (w 0x2b340358ab50046 0x22cc26d80e701ca 0x1e7c26e84d709b2 0x137435687ab07b2) (w 0x8ec1be89bb0b06 0x10e22c1c2890516 0x6cc4b849bb859a 0x6bc13e8292961f)) (q (w 0x2c5601d819a9623 0x2c5e13d8277154d 0x2a9a58acb15033d 0x198258cc1bb0372) (w 0x29b42564b1b89be 0x67a536c32514ee 0x1cfa09dc1410276 0x4239fc2a505ca)))))) (q (q (q (q (q (w 0x8bc57b800d001e 0x11e43b14af78462 0x6e454e47638ea2 0xeec3ca4b1d8376) (w 0x2c861c287ce963f 0xaaa591c8ab037d 0x11fc3bf4b25899a 0x11413b80da8eff)) (q (w 0x1a4c0cf8ae51262 0x2c9e11d8ae90516 0xf9a1aec35706b9 0xd4429643e782fa) (w 0x200e40186508a5b 0x26b251ac0931469 0x15443dc49ad898a 0x1a1600786848f73))) (q (q (w 0x1fca18bc3170f91 0x154448f47c98a9e 0x247e1e98a768fe7 0x29fa4a3c00f128d) (w 0x3c45644a778596 0x28b60838a2c94ff 0x27ea40ec51b1039 0xd2c49a49fb8a26)) (q (w 0x19ae083866a926b 0x1d8a233c10308cd 0x153c4ab47638aa6 0x266e2a8899a92af) (w 0x10824d3c2a5134d 0xef4128442187e6 0xef61fa8a7c84a3 0x1072087c0eb021d)))) (q (q (q (w 0x2bcc3d543f587e6 0x1d8623e8760883b 0x272277c55309dd 0xda204cc099000e) (w 0x11fc40e409d87a6 0x20762a989fa86d3 0x2ac24fdc73d1269 0x142c4ab4a7d8016)) (q (w 0x216602c885892af 0x17a220ec4e50839 0x5dc2384ab187a6 0x1041d282e49593) (w 0x1400380ca95e7 0x2ca620c84ee8197 0x1eaa595ca890c59 0x8ec144828b0f3e))) (q (q (w 0x6dc59486b8965b 0xfc4cc8023033e 0x135c35a88a50d7a 0x1a4c2c1854909be) (w 0x39403582890516 0x8ec3d58ae901ce 0x9dc3164b29965a 0x14cc25b86be965f)) (q (w 0xa5410e81f909ea 0x2ba42c1853f165e 0x2cc622b82890476 0x33c2848a111265) (w 0x29ac01f889d03fa 0x136411788a5052a 0x251c20b8b310d7a 0x6bc0d9848f091a))))) (q (q (q (q (w 0x17842a4853f0346 0x39c072806b0bfa 0x1eac20e8b290d76 0xa2c3498b2d15d2) (w 0x26a452c23b0512 0x1ae2594c19f0046 0x107459481b7114a 0x1ac144828b0d26)) (q (w 0x1eac57480e701ca 0x2ca220ecb2d0476 0x39403582990466 0x22963d58ae901ce) (w 0xbda594cb2f0529 0x2c13b80790156 0x2ca61178b2885ef 0x1a4c0d781b3128e))) (q (q (w 0x8ec57482890516 0x1f41e28b26965b 0x228c16e87cf019e 0xab4011843d060e) (w 0xdb404d8acd10de 0x251c2c1854b06ae 0xa2c34981af0366 0x20449c80e50512)) (q (w 0x8ec3d58ae901ce 0x2abc4cc407d965a 0x24e403e86b10122 0x1a4c3cf80e701ca) (w 0x10742d482890516 0x229203ec23b0f56 0x8ec3d5807d0f3e 0x1f6144828b0d26)))) (q (q (q (w 0x275a1abc3e10801 0xb7455e441d800a 0x251e11b8292914b 0x26661ee89fb07b5) (w 0x1eac3cf807d0616 0x1f6144828b0476 0x12740c08a8713a9 0x1e7e0bb81688513)) (q (w 0x1e7a4ebc44b0086 0xa4a3cfc19b162a 0x8a45434aaf8452 0x24cc1ee4ae98456) (w 0x2cb62e383e4964f 0x2b64318807900ed 0x1944045811b042a 0x8ec3bc88d30522))) (q (q (w 0x1640cf407780fa 0x1de4328807700f3 0x1cc40440778476 0x22c11d877900ee) (w 0x20f203bc07d0ca2 0x67408d816902ee 0x139c26e8059033e 0x1944005823b0ef2)) (q (w 0x1eda03bc07700fa 0x6740cf81211242 0x1de403b8adb00fa 0x1a9a03bc6510476) (w 0x85610e822d09ee 0x2486115822913a9 0xa62597c67300ed 0x48c21b8b31845a))))))) (q (q (q (q (q (q (w 0x6040cd849b13fe 0x2cbc543807d02ea 0x25c403b829700ee 0x186a4b8c07700fa) (w 0x8b4144886f063a 0xa5c33982330456 0x1f4145853f0532 0x4a2144c97100ee)) (q (w 0x20f2094c10509ce 0x234c10882910f3e 0x20ac1158ae909ce 0x8ec03e80770512) (w 0x48c08d883c8513 0x86c27187568523 0xa623abc007003a 0x1dc59880770512))) (q (q (w 0x2c5c312407780fa 0x25c626e807c8513 0x38a58bc0ab0bd9 0x1cfc15e4b2f8156) (w 0x155a598c8590e7f 0x2b43184b338086 0x1edc0558630966b 0x48402c819d007e)) (q (w 0x1f4328823b0ef2 0x194411d877900f2 0x152c2a48820966f 0x2084156843c9043) (w 0x48c02186df0832 0x1edc0cf819d0216 0x24c04586d915b6 0x1f42c18081011e)))) (q (q (q (w 0x1b9c11d87790ca2 0x48e4b880770dc6 0x48c3bcc0e30ca1 0x139c03e4123966e) (w 0x2cde14c81229043 0x2cdc14b817515d1 0x2ce6091807d0336 0x1ce24f7c9ef0c09)) (q (w 0x2cda59dc7250832 0x2cde03e8b390422 0xecc3e484e30d49 0x97c437861b127a) (w 0x1f414c82970466 0x1f9c11d882b0246 0x1a8c20c84f70bfe 0x25c459b86a700ee))) (q (q (w 0x1de2c1853f0516 0x1f403b84e70d3d 0x248203bc28b166e 0x1aa414c829704fa) (w 0x2cdc091807d00ee 0x10c0b240778516 0x1da354c451089e 0x14ca03bc1230bce)) (q (w 0x248414a4123851e 0x160c29f82148bcf 0x856145869700fa 0x18aa4b8c05511f9) (w 0x6ec49089d514d6 0x1a5c03b807d0372 0x41c0df4b378516 0x4dc10d4b39820a))))) (q (q (q (q (w 0x22c2f6897d00e2 0x27ec2fe8915042a 0x1dc2c1854b0bd2 0x1a7434b823b1056) (w 0x13a434d84e30d4a 0x1f426e86a70832 0x2cdc35188210d3e 0xf741ed83b30516)) (q (w 0x1a3455842158616 0x85427787cf0bd3 0x160c2a4853f146e 0x138c352869d0d2e) (w 0x1a9c20c84e90d36 0x208434f807d09ba 0x8561458b370d46 0x1a43ed8389141d))) (q (q (w 0xf6c49e83d90ece 0x2452034c3b904f2 0xa1405888930bda 0xa540348b3902f2) (w 0x21bc509861a80d3 0x28dc034822d0466 0x1f429f8b37042a 0x1a5c11d882b00ee)) (q (w 0x23c55a40698516 0x8ce07382158116 0xb74451428b80b2 0x39410c88ea8d1b) (w 0x1a403e804d01ce 0x1a74145807c8d3b 0x243c32b428b80d2 0x16c42fe809d0ea2)))) (q (q (q (w 0xb1c2e8874507ae 0xc1c15682bd0806 0x74c10d810b032e 0xc2c2c18549000e) (w 0x6cc0d78aa70452 0x198403480770ca2 0x1064274865509c6 0x139c32d84dd0cc6)) (q (w 0x166a0e9c28b00fa 0xc1416f82dd1566 0x15c028859a8ba3 0x9e41e585348d3b) (w 0x180425a81530c4a 0x17441568657064a 0x8ec2a5869d060e 0x6bc553830b0b06))) (q (q (w 0x1a403b86510366 0x138c33084e70cb6 0x13a432a84dd0cc6 0x54a2e8c28b00fa) (w 0x1d4422b84b5140a 0x16a442285fd0916 0x160c2a4853f0b5e 0x6cc0d78aa70346)) (q (w 0x198403b80690ca2 0x1374331841909c6 0xa2c03e84e70cb6 0xee442786648c03) (w 0xc041d6865d05a6 0x247c15686571612 0x1ac037860106da 0x19542e881d30102)))))) (q (q (q (q (q (w 0x13a432d86610cc6 0x152c27384e309ba 0x1a4185807d0b06 0x15c44d41d38516) (w 0x180613c82948ba3 0x17943a4875102a6 0x19843318419091e 0x139c27184dd0cb6)) (q (w 0x6bc0d98aa70452 0x160c2a4853f0ca2 0x1a403b81a300fa 0x584119469d83a6) (w 0x1f5c23a4233832a 0x234c11986a388a2 0x39c10c8a848467 0x1c8420c87348433))) (q (q (w 0x1c7420c872a8d4f 0x208602c80688fb7 0x9e441082330431 0x1a403b823b052a) (w 0x41c03e869d0906 0x23c45b87b68467 0x39c07282190116 0x8cc0e0421991a6)) (q (w 0x120c03b8105020e 0x22de0078ab48467 0x6bc0d98931001a 0x8cc34e882111d7) (w 0x86a119c07700d2 0x65c04585ed00e2 0x8ec119821915b6 0x1a74034807700fa)))) (q (q (q (w 0x34007859c832f 0x8660d981af1262 0x16742df841910a1 0x68c2c185490a7e) (w 0x137427381d300ee 0x1a41098ae7043a 0x1a7403e81970422 0x65c03482131492)) (q (w 0x2142119c69d00fa 0x68c2c185490a7e 0x8620e9c1d300ee 0x74a2c1c6df0452) (w 0x65c2c1821d0832 0x1f403b806909ce 0x6bc114800e83a7 0x4f411981d30dce))) (q (q (w 0x1dc03e84dd032e 0x3c2df407d80d2 0x8b40cbc009001a 0x74e09e81af0452) (w 0x8ce00282e10aad 0x18ea34ec08b01d1 0xef4293482194d6 0x1c1c25b870a90a3)) (q (w 0x24561148294921f 0x1f414588dd0ca1 0x2ba2034c07700d2 0x6dc016829913e6) (w 0x2a1a03bc0690c9e 0x96203ec26904ce 0x99c48a428b80d6 0x1dc3ff882b11bb))))) (q (q (w 0x23ee0dd88fa922b 0x2a9a502c9151631 0x20ac14c89f30456 0x281448a80770ffe) (w 0x11bc2678a4280ef 0x20ae1e4892c8fff 0x246a2fdc5fb091d 0x3c2df87b5096e)) (q (w 0x3e248ac009001a 0x2816004800d001e 0x1cba0e8c1d10d09 0x1982509c733096e) (w 0x6cc1494a4382a6 0xa498462 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(13,130868802688602808906743815),(16,13960298631),(22,12550848575),(52,516155),(59,132504104452159),(60,96768768655519),(62,7121294495597609738408),(74,819742003734659211),(76,117659959279767),(78,12618090910408166268998),(90,111060809007239),(101,837756402579759239),(121,91819019944070),(122,94018043199622),(123,98416089710726),(124,124804368777350),(125,14905419600110310195234),(126,92918531571846),(127,95117554827398),(128,99515601338502),(132,282281160255261575416230772770),(135,2089335797133173826439968242941962),(145,9335151509361437122737),(147,819750800968704134),(148,824258249289425030),(149,1035927981128999046),(150,1572959),(153,2329668603827992449123508991316224334333540157312899424290),(157,128104850071694),(159,1040428282691043463),(161,1139531116342476954),(165,2170465435547780508135207559380998),(169,1135043456143368307),(170,2028384577127457100133599765872650),(178,837765199746654346),(179,1053937981860438154),(180,1053944578930204810),(182,111225898279992691584794671),(184,128452353101016640017219596),(194,8620303888645783627377463232553007),(203,1116991675178483832),(232,842273747646120104),(233,7121276479000144109688),(235,119309226336310),(239,837769598330101906),(240,1089971177462849682),(241,1089973376486105234),(266,6752296548333794738314),(268,8486371567602402451558),(281,1058472370631721099),(283,136351858475181),(296,9335147000265996673211),(298,96768768532615),(320,1139544860908757149),(324,106115557032094),(325,846779546229465235),(328,74962293209700666021634215),(337,14942313105852063088706),(352,70729023428980979902275750),(362,32039338462675541940060166),(369,1058466873409495179),(371,1053944579802652841),(379,7121258458553112567955),(382,941349640577843368),(385,1135039063399211201),(395,136905372827849),(404,12470404365078758055954),(405,422000317131996489931496581726536313651222),(407,990912328840200339),(410,995415378779332754),(420,136355885244596),(427,108203104102101054196080678),(430,14630510679),(433,747749033136291575730863915022),(435,16711909593),(436,13355929156955920621615),(442,14942159955973048975366),(444,109413622014098),(465,73753441132047226266411154),(467,8080624275417260540046),(478,2535600817311215543840439949131810),(479,13873000952519625441368),(486,139103053611165),(487,129359785583222627934887998),(497,194620672491619),(498,194621209395299),(499,130307833077937),(501,15705358563),(502,1859799),(503,16242262243),(506,2454431560583041301546289728946210),(515,1121528814138884313),(516,2040028),(517,8892380109248801398926),(518,106115422945461),(520,102815008792718),(526,981886983818403975),(527,108203325463027739284398121),(528,2535600816102142132265419658395682),(530,13282155690358707970088),(531,1121528814205984944),(542,111063963394207),(545,911162559004888583535338512432),(563,9150670557278186635437),(564,9335169527061300281544),(569,9298244509318241714380),(578,8929282598548832723158),(599,1121528814205984976),(600,13392615451480048320534),(607,15053101674829869383732),(608,13724936103172250435636),(609,1139547611231781052),(615,9150688575525389566132),(618,136355885326525),(631,1020120927506570785450281861200),(637,1139547611097039006),(662,134706416558269),(678,15643415502335595233342),(682,14351864145614343323654),(683,1035945575596540038),(684,14315123789751604543522),(685,14794739135668052885538),(686,15089887040847405711394),(687,9150670557827942711496),(688,13288857739),(689,111829918476951087208980562),(690,2810167),(691,3547451),(692,16174891206),(693,15938563407514948059198),(694,3187043),(695,2596450521700091462463364203692094),(696,3318099),(697,120960977158283),(698,3350845),(699,80273610948675),(700,114912589504666),(703,11179303436497883742270),(704,3547439),(705,8486335540454650929254),(707,95663820357678),(710,3547447),(711,3383611),(712,9335151511563211866284),(715,2842939),(716,13872496536165475344440),(717,86871217619078),(718,1035908187906162790),(719,1089951383434608754),(720,626471413208682846405227020459),(721,15052993570294320398402),(722,1139539913509396685),(723,1080944184179867760),(724,3383639),(726,3449175),(728,3514711),(730,3383643),(731,3416411),(732,130870721258093759498108954),(734,3514715),(735,1116972981198831736),(736,599229175598864247485581377675),(737,13577348635934796931113),(740,8043744266731232739423),(742,3449191),(743,284754923200821343185946230806),(744,114360954577031),(747,109714741005477705530802224),(748,131954280636463),(750,3481963),(751,111228259737963051740880976),(755,7121289989798824869934),(756,15237947416834608922711),(758,100615985512595),(759,2474741208495294065993138800574534),(760,3449203),(765,111225898279995991730659376),(768,139101174431925),(769,1745104),(772,76473708761179823231574216),(774,14056995511996573794366),(775,2596457951153752797660602337820734),(777,1139516821147680944),(779,129207314850002),(780,869297544366366874),(781,918844286824349742),(782,15495841549745918820414),(783,1802321),(784,12655042962394647871550),(785,623996742093032377856596467912),(788,85771705991302),(804,623996742093032377856596476104),(819,1035945575999684808),(821,9335133471323024957615),(823,837749804301860922),(825,12953493680),(826,16980582608),(828,963869287847886934),(829,1049465171377447046),(830,981864992377716826),(832,16443474133),(834,98968060395688),(836,896312544523829383),(838,66196178839760622492696714),(839,14056963983500848717912),(840,1135006073687965820),(846,824246153319178382),(848,12282224775),(849,9298240006267967209642),(851,9150675058121249792105),(852,8707921672960638042284),(902,940873120095352198418110701628),(925,105564794134577),(926,14832836817),(927,579425459663930105698895085702),(928,963870386486984850),(929,131956831797359),(930,3383655),(931,2548015),(932,3449209),(933,3088753),(934,2596448045819939104729817162383408),(935,3383599),(936,13872496542763753201752),(937,15237587132713985097790),(938,2596448042192239092483072089964566),(939,57128607994349596349423751),(940,2596450523211285630467598665105464),(941,87421510402187),(942,36574286196931022469922886),(943,3481959),(944,316947410622438425180156444710),(945,302093943871829718097587798078),(946,129207382008018),(947,119311240405195),(948,119311240315022),(949,21270183535850636224066445277879730218),(950,13614273654227544555582),(951,1058448728514674830),(952,747749032988717620942231429162),(953,111527465422395325798498342),(954,15790989454925271646270),(955,133055537987707),(956,12886163606),(957,128657491705979),(958,131956831281259),(959,91277847263391892245962766),(960,1094477525801844870),(961,968374535870169230),(962,1135043461982617785),(963,14020088512500382261301),(964,1053937981860438171),(965,309521583996834513706558095408),(966,869296994879168658),(967,1080969475833340072),(968,1139543212648366288),(969,111610900070490),(970,14765744282),(971,132504104665263),(972,1974488),(973,11745353882),(974,963850593868234838),(975,8744810635517526139046),(976,6899847980176219652230),(977,103914453311612),(978,16175005897),(979,3449143),(980,119861130018911),(981,102266796490815),(982,1035947225669755014),(983,1135026965348048954),(984,3416379),(985,1135026967227105375),(986,1134987379708313724),(987,105562915291270),(988,13577366650333239574576),(989,14832853201),(990,16980353233),(991,2072792),(992,127008023118026),(993,16980353224),(994,87421711663243),(995,111829918476951087208980530),(996,14020088512500852293692),(997,3481903),(998,11437814525719537303574),(999,1736913),(1000,981902378725531702),(1001,16616688732438838669006218255830958086),(1002,3383607),(1003,129207784546474),(1004,3088727),(1005,9150639029324163661929),(1006,2596450519885927753590051581509646),(1007,139104060408022),(1008,106115489980589),(1009,139101174358189),(1010,139103053766856),(1011,3416445),(1012,729169),(1013,10671571083),(1014,12550660235),(1015,9298028306845622304814),(1016,96768768688287),(1017,14020088508102268911676),(1018,990912325216264334),(1019,96217939001483),(1020,986391685037899915),(1021,986391133402873998),(1022,105563787772047),(1023,76473708765689468830515373),(1024,129207314784410),(1025,105565331251263),(1026,864793943463911558),(1027,132505111371945),(1028,96217939001494),(1029,66801195268999683409158331),(1030,302075505649890532680580415510),(1031,139104395960529),(1032,111063963394187),(1033,138549069357177),(1034,995410427218198640),(1035,136352327803005),(1036,15532653963203970646054),(1037,136352327802993),(1038,114852565094406983399596124),(1039,128150859808643995033649211),(1040,1035934029516808294),(1041,13758750879),(1042,132504104698029),(1043,116562192826566),(1044,1053968769527734371),(1045,121510599254173),(1046,120960977617035),(1047,131957100101743),(1048,1040432130981970062),(1049,1116998823077920948),(1050,1058470170803527855),(1051,8458391268881625415531563850678367),(1052,1053929181941653603),(1053,1089999763288154211),(1054,9150670557827942449320),(1055,131957099716711),(1056,869297544702107818),(1057,132505715417264),(1058,3481969),(1059,131957100232815),(1060,138553096478876),(1061,102815008792726),(1062,3383659),(1063,309521584070648513799190675530),(1064,34712091304463106909084798928324087585759786500130),(1065,2535600816102068336287974356025400),(1066,127007552815239),(1067,6715331001493094449206),(1068,8634058120078233428106),(1069,1053962172860842122),(1070,3383667),(1071,9298244509318241452204),(1072,76171219020309195453202601),(1073,864792845160399020),(1074,8486484158686758821927),(1075,287236849347511855016967454742),(1076,9298010295746184970396),(1077,15200693644016407478328),(1078,1135039612953878729),(1079,16644751565),(1080,14429339750),(1081,7651246166),(1082,102816753819802),(1083,14056995511447220715576),(1084,11179006162634902224934),(1085,127008023068814),(1086,121510733488328),(1087,2028404384168011861222355525255174),(1088,3416435),(1089,287236849347511855567058911254),(1090,120408805466259),(1091,66196584546522057168437334),(1092,8053899350),(1093,8053997654),(1094,7651115062),(1095,120410885841035),(1096,111225787599531549741875280),(1097,120407194837134),(1098,1745107),(1099,11437368667707160182806),(1100,3121521),(1101,114359343890567),(1102,1053944579265749130),(1103,264948790594866604011866636302),(1104,235226743528457478738983337998),(1105,8633913992245169733770),(1106,129207314366606),(1107,9150422825756194070571),(1108,93695551328666912121282582),(1109,16174973137),(1110,2332712330861091518368676564910094),(1111,747749032988717620942164279310),(1112,108202919603130169624551471),(1113,16242229475),(1114,10671538311),(1115,54408119017795615619891334),(1116,129207314727054),(1117,129207784038539),(1118,8892375600151817486536),(1119,113643749955255696299327544),(1120,1139543212648317098),(1121,13651694063531701583922),(1122,139104060407925),(1123,2474607494346439441127606554247194),(1124,1139544862318485724),(1125,91279175645139630714904618),(1126,111830139837875022511693879),(1127,11476918411),(1128,2040035),(1129,1859767),(1130,94569476907158),(1131,14832853192),(1132,91277699838055891182370830),(1133,1117027414004408500),(1134,106115422937269),(1135,87421577486478),(1136,990912328639144083),(1137,93998483759847569669636138),(1138,103915594293390),(1139,96218677321870),(1140,8633918497494601515146),(1141,869293696008708238),(1142,8633913992245169840270),(1143,777463221151747451945881100314),(1144,139104597278829),(1145,3416427),(1146,111830139842387969061642295),(1147,1094495670428672202),(1148,91819892392071),(1149,1085473625686335657),(1150,132504641192071),(1151,21270183535850636224066439779113746480),(1152,2596450519885927753596649456681002),(1153,1085497268072218825),(1154,1139544860908855483),(1155,93695551328666912121307183),(1156,118210050646163),(1157,132506722107501),(1158,132506722140336),(1159,9298249001915302977622),(1160,1794264),(1161,16175038680),(1162,76171477310752275358351477),(1163,87421241475118),(1164,129207314825370),(1165,8929034874177625145458),(1166,113643491664804369251631160),(1167,12618090910408166268950),(1168,7121276478999942758446),(1169,11208482951),(1170,121510599155912),(1171,136352327213111),(1172,10670530575),(1173,120411087610010),(1174,14564384972),(1175,93998041037983202765258790),(1176,869293696008708231),(1177,16711885004),(1178,121510599196814),(1179,14430109900),(1180,10671513742),(1181,12953518253),(1182,1802441),(1183,121510196502728),(1184,13872528070710125060152),(1185,139104060383445),(1186,8855486600208983662766),(1187,9150454358654328373421),(1188,986391134678106271),(1189,981902378188660782),(1190,1080983771698561119),(1191,963886330949066886),(1192,16980336848),(1193,129207314809030),(1194,139104597270716),(1195,309521584070634995852476137528),(1196,1135037413930541228),(1197,986391685037965471),(1198,1085497268072095913),(1199,13356005721448725102666),(1200,1121528813870252208),(1201,9298244509318241820880),(1202,13959913611),(1203,139103993348301),(1204,12654745688531666354198),(1205,108203325476542386793103430),(1206,1035925232752582790),(1207,139101174431901),(1208,132504641331335),(1209,132504104657065),(1210,15348267597156242407486),(1211,76171292834334579537576138),(1212,2596450519885927753596649456680986),(1213,2596450519885927753596099096821786),(1214,1080970025790455976),(1215,38690090862203210962714679),(1216,2596450519885927753594450164989974),(1217,111611101790347),(1218,2596450523211064197477270076973106),(1219,16174891143),(1220,111228886720091576758796392),(1221,114362498277535),(1222,10671570967),(1223,614092012926716688527107997874),(1224,109412078436487),(1225,139104597115068),(1226,15906504909),(1227,16980582617),(1228,1704078),(1229,2535603292889062664220725840937040),(1230,1139547611231781084),(1231,1058472370632261837),(1232,1058472370632294600),(1233,129207314825421),(1234,1802329),(1235,1035948325181456589),(1236,58337644507940566846529706),(1237,102266258841655),(1238,1139544312226996437),(1239,76473561182725833756418252),(1240,139104530301141),(1241,8117436689975294009492),(1242,10670530583),(1243,12953518141),(1244,1139544312226742453),(1245,1117024664621293736),(1246,16711885009),(1247,8634116677871190278348),(1248,1053962173532438726),(1249,1974492),(1250,9335151511563212128465),(1251,9335151511563212128460),(1252,990879339733221515),(1253,614092012594657280801826586802),(1254,8117522242974917017740),(1255,262474119589653374185372729350),(1256,1053937981860438159),(1257,1139543212648267957),(1258,810743601982406702),(1259,130305752514731),(1260,16980517083),(1261,623994322322715563010999812252),(1262,9150679556230366208202),(1263,12953550905),(1264,9187347845151943131182),(1265,12952477745),(1266,8486466158589485056139),(1267,70730646931632093585309896),(1268,9335174027361318961352),(1269,9298240006267967611082),(1270,9298240006267967594700),(1271,113950002831892620136742992),(1272,846779546095444138),(1273,132504104689837),(1274,139104060244156),(1275,9335169527061367455956),(1276,9335169527061367455961),(1277,14832836750),(1278,8486322025257252274310),(1279,132506990485680),(1280,1040428282691272873),(1281,1085496717980950733),(1282,124806650757288),(1283,73146911988722182323912850),(1284,8929066404872709161106),(1285,1139543212648243401),(1286,134703127953589),(1287,8929215044004330766538),(1288,1090000317138518221),(1289,9298249016208954138736),(1290,16175038676),(1291,76171219020326789786992841),(1292,1139544858761240749),(1293,76171182131347189529133243),(1294,1058452027854921882),(1295,16175038679),(1296,1139547610761617589),(1297,139104396075209),(1298,1117024664621359281),(1299,124826313759667768529502267),(1300,132506923581645),(1301,1085496718383546573),(1302,9335169527061300076717),(1303,1139544862318485692),(1304,8929070911221921120426),(1305,8929215044004532109524),(1306,824246153117778006),(1307,117109666349102),(1308,1139543212648366292),(1309,16980312264),(1310,1094478076094881962),(1311,1139544862049927341),(1312,986403230916870298),(1313,1135043461780848757),(1314,76171255940846431783051478),(1315,120960977551507),(1316,1121502422705234089),(1317,1035947225669828810),(1318,129207314882773),(1319,8929215044004330766541),(1320,8670987639222433071242),(1321,1139544861915447469),(1322,134705946779861),(1323,114362766680203),(1324,129207784571019),(1325,127007553306825),(1326,129206576070795),(1327,1094495119531794579),(1328,9298244509318241714379),(1329,129206576586950),(1330,1139543212648243404),(1331,8634058129426297225417),(1332,1094477525197996179),(1333,106115221594269),(1334,2474738727476690407505014072688662),(1335,9335169527061703000269),(1336,100067437764751),(1337,130306356682952),(1338,1080994218402029740),(1339,1139543211507392713),(1340,8634058130525808853193),(1341,16980246728),(1342,8929066404873044705419),(1343,29922832695026112912244742),(1344,1062978718233125003),(1345,1058448728715903115),(1347,810744701695393960),(1348,7121294492848293650486),(1349,87421510344839),(1350,1058448728716075162),(1351,14832697501),(1352,102816485294234),(1353,1139544860908757171),(1354,103366643761299),(1355,1085497266528559277),(1356,1085473624813813926),(1357,8117486213078185050250),(1358,819754099772031030),(1359,132504708784326),(1360,837768498281513018),(1361,846779544954421399),(1362,9335169526511208620205),(1363,98967590600862),(1364,7727877866085110128723784175968303),(1365,98416425255046),(1366,579425458483194356600140841094),(1367,869298094457921712),(1370,788210208669253766),(1371,118208171458695),(1372,136902151110825),(1373,13208765033581938229286),(1374,120410080493710),(1375,76473487157030168680571050),(1376,111830139842387967987900471),(1377,299615645461936823979594932271),(1378,130870278536229392593797158),(1379,93695994050526330485137446),(1380,1080994218401956011),(1381,73148092724475682144600210),(1382,117659959222411),(1383,309521584070567438007828676663),(1384,2072825),(1385,127007552954503),(1386,8043744287073070301279),(1387,9335106465120504193228),(1388,105565197271208),(1390,815247750492995727),(1391,1035920284480430230),(1392,102816753819818),(1393,101716571013289),(1394,6862977020473640075402),(1396,7121276479000077000876),(1397,869298644414996538),(1398,819742553758810166),(1399,118208171581587),(1400,1139543212648366256),(1401,1053963822531436699),(1402,112712559599764),(1403,9187532497135450030186),(1404,106115557187742),(1405,6899798441130074390662),(1406,9187347845151943131199),(1407,16712081609),(1408,761945),(1409,623994626140594960057253593254),(1410,129207314808974),(1411,132505916866772),(1413,138550948642939),(1414,1116994968142667834),(1415,106115154436265),(1416,1139516820946280621),(1417,1116992769119412278),(1418,96768768655499),(1419,100615985537171),(1420,1085473625149415582),(1421,15503442034),(1422,8892199938323725557814),(1423,14698127514),(1424,14564384977),(1425,7822360836893427728552),(1426,1139545409590984885),(1427,16711811276),(1428,1121502422302629942),(1429,869298644146520118),(1430,224308023345251),(1431,87421711728787),(1432,4746653365566915317808303602483334),(1433,8486466138244425801862),(1434,105563787845771),(1436,131953543487662),(1437,9298276032309361516649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546963,get4 s2546963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5412d80410199 0x2ac658986b0950b 0x1eaa559c41909e5 0x137452147ab805a) (w 0x22643dc4a4389c6 0x95a56dc7f31133 0x8b414a41db83b6 0x2c2600e859a95cf)) (q (w 0x13cc253833d0265 0x17c42f0860b09e2 0x11042ed884d0e92 0x191c329883b0832) (w 0x15242a2853f0cb2 0x198c330865d08b2 0xcf633284dd1486 0xcf2323c22b0ca1))) (q (q (w 0x56c0bb84cf0a66 0x8a432f8aa702ea 0x196c323865100ee 0x1a432784e709c6) (w 0x9a411c4077828e 0x95c5708647154e 0x1eac26e820f00ee 0x14ca03bc0690c9e)) (q (w 0xdfc48f4239899e 0x8e453a84d0867b 0x9ac32846478b22 0x196631280690c9e) (w 0x191e323817d0471 0x194432c80770529 0x1a8c0be845080ef 0x1eae2d4833c8cb3)))) (q (q (q (w 0x1f2253ac37f0ec5 0x18362a7850b0c1a 0x2c4e41d84190801 0x196a500c1b31401) (w 0x2aa42914b3788f2 0x11642a884b70832 0xdfc04287549553 0x7341044755844e)) (q (w 0x2b845718a04967b 0x30c4c183b0967f 0x3400480109307 0x2407a4b41801e) (w 0x11fc38e4b43801e 0x1a434a4b458902 0xd942564b478b0e 0x1e9c2f88405041a))) (q (q (w 0x91c2ca85930ebe 0x2a644ea8151022a 0x23045a0847d07c2 0x97c07980f50b3a) (w 0x73428b8069140a 0x9e4136827d1542 0x9f413c800886cb 0x341b24b49852a)) (q (w 0x19e426c84d71236 0x9e426e8a9d09b6 0x3c5a4829504fa 0x2d2614a827904fa) (w 0x2ae25a5c51b0495 0x2d265a48b4d8376 0x2a841b481150961 0xf8412b89e115fa))))) (q (q (q (q (w 0x3d41b280851532 0x246c33c80f30b3a 0x3c0048b41153a 0x118c237800d0d0a) (w 0x8b4117821d08ae 0x136c26b8b490462 0x48c24d422d89b2 0x2d2428084fd045a)) (q (w 0x8b613682568247 0x1b321b2c27d1049 0x1ada258c5170a26 0x18a227ec6ab02a2) (w 0x2786006800f0012 0x36c06b80370089 0x2a660348ac6806f 0x3400780090b39))) (q (q (w 0x2bf6113872a958f 0x15aa48dc00f1235 0x4543914ac5958a 0x154440f4b498d7a) (w 0x1a44bc481f80d2 0x454497820692f3 0x1840e5820c925f 0x7b407d4b4f80d2)) (q (w 0x2b025a8c3f70262 0x45438e4ac1864a 0x63c3bf86b716a7 0x2d5e22c836896ab) (w 0x1f3c02a82b5060d 0x2d660928414856b 0x38a08ec11d033d 0x8842ae4aa39546)))) (q (q (q (w 0x2cc3ce4b5b844a 0x1c1c48788f496bb 0x1fe25afc70b0a22 0x177422047f982c6) (w 0x143423b88fe96c3 0x2d8e16e802091ff 0x261a5b2c2df0609 0x2d8440f4b6785ba)) (q (w 0x2da6288847708b2 0x114a2dcc5b90ad5 0x1ea25b5c46505b2 0x9ec33c4b6d85ba) (w 0x2dc609c867896df 0x269a5b9c1f7006d 0xedc5274b758622 0x9dc5b743b78552))) (q (q (w 0x26c15a82aa949f 0x21bc0738037078a 0xbdc11781f715ba 0x2dc256eca4f14d6) (w 0x19cc02c819f11ca 0x26025b7c2970532 0x18d25b8c979136a 0x2b7431a4b77949e)) (q (w 0x6cc0d786790caa 0x4e403c4add8db2 0x2b745b7865480f3 0x7bc33c4add8db2) (w 0xa5c14a81b3035e 0x2de620c887296df 0x13025bdc9ff0fc9 0xee43d444c18682)))))) (q (q (q (q (q (w 0x28541c583d896fb 0x2e061a780da96ff 0x23be034851711dd 0x7e429a83cb0c69) (w 0x51457882e69707 0x2e16117829485cf 0x25e25c3c27d0cf1 0x15ac2c681cb169e)) (q (w 0x53c0014b4f80d2 0x91c08980610b8e 0x2a6459e88ef07c6 0x1bac3838b5f039a) (w 0x1c2c28880690cee 0x210c17a82aa80c3 0x238c1034b89893a 0x21e40c448e380d2))) (q (q (w 0x89408682068313 0x2e2e0a8870290f3 0x244c24c837d077d 0x1f2429183b308ae) (w 0x164c2c787490c16 0xc642888069048e 0x44c08687d2877f 0x1c025c6c149029e)) (q (w 0x2e462408b8f89be 0x1c0404081150419 0x1f4a5c9c4df01c6 0x2fc3ce80130352) (w 0x1bac07180e70072 0x82a0d4c6770dfe 0x39c0408b95844e 0x11fc0a88900972f)))) (q (q (q (w 0x90c457490180d2 0x1a426f8b930e02 0x16342c080a51722 0x1444034856b115f) (w 0x242c3824b939722 0x181c30a891d0a4e 0xb3c26f88af0e02 0x1f3c15583dd06fa)) (q (w 0x21bc1138a9b078a 0xe4c027879d00ce 0x144437e86351726 0x7402387090a9e) (w 0x19e05280e501c6 0x19c3ca83bb0c69 0x278c1054067814a 0x38c0238081031e))) (q (q (w 0x4c3e9439381ca 0x2ac527879d025e 0x22be33b86ff0dd6 0x20407380390c6a) (w 0xa5c14c821d0416 0x2e341c98149029e 0x25e44ba87b10496 0x1bac37f867700ce)) (q (w 0x14442b585810b1a 0x2e4438587090a9e 0x2b7434d86d90caa 0x242e36280690d62) (w 0x171c00b83e50809 0x82c1128b5b0fa6 0x1a402380e70102 0x63c0d1890a844b))))) (q (q (q (q (w 0x2e3426f8701044a 0x92c0a8814f0292 0x1ec42c0858d0b9a 0x25d42b5861d12f2) (w 0x1a433b86ff0dd6 0x153c5c884a30a22 0x1c2c32a80670e12 0x1b143588add0d36)) (q (w 0x2e4e10e82089217 0x39c14c82250102 0x11c02481a3034a 0x1d7c3d388d90316) (w 0x92c2ca85930f96 0x19e2024c11500d2 0x1c142338319100e 0x8960d181ad0ce6))) (q (q (w 0x201e0718081112d 0x13c3ce86350156 0x2e5c2be87a700aa 0x1b14034857d0f4e) (w 0x8dc17e8306912f 0x9414b829505fb 0x33c3ce812f115e 0x39449c82330fa6)) (q (w 0x63c023804b01ce 0x19dc37f86eb112e 0x45438486c500d2 0x195411286b10e02) (w 0x225e56e869b0db2 0x39c457c047031d 0x20342ca80810f96 0x52411288970492)))) (q (q (q (w 0x1bfc3758049029e 0x128c28880690cee 0x1c2c03387091722 0x454485843b0d8a) (w 0x195436c84df0e02 0x12656e869b0d62 0x1e9c46c8047172d 0x92c2ca85930f96)) (q (w 0xef2112c11500d2 0x119c15f87050356 0x149c29288690556 0xecc1dd83b50fce) (w 0x82c3ca88010b0a 0x19dc375808101ba 0x153c362851100d2 0x1c0408a870b0e12))) (q (q (w 0xa5c56e869b0d62 0x19540d18299043a 0x1a446340dd8db2 0x200611b886888cf) (w 0x119c0d480dd1126 0x68c14b8299043a 0x1b64362870b0a22 0x1ac438081150caa)) (q (w 0x107a06ecadd0d36 0x72c3e98003165a 0x2034009875f0353 0x204061879d0b12) (w 0x39c0728939172e 0x1a433b86ff0dd6 0x201c01c88868397 0x173412481a90026))))))) (q (q (q (q (q (q (w 0x15ec2be87b10f4e 0x3740e58047031e 0x124112814f0292 0x10ec26f8701022a) (w 0x1a433b86ff0dd6 0x1c245c884a30a22 0x1a6c385865500ce 0x242c36286b115ba)) (q (w 0xa6404087cc8093 0x62c02381a301ce 0x72e08a88d901bb 0x21ca06ec0dd0321) (w 0x164c3e587a70396 0x1c0c0a8824b0b2a 0x1a4033890b0092 0x128c36285110d62))) (q (q (w 0x1a6c32a86d91722 0x622024c70b15ba 0x90411f80e5008e 0x1e72033c069014a) (w 0x39c01c80ab116a 0x82c040818981c6 0xbf20e5c57d0f4e 0x24e4056879d004a)) (q (w 0x63c02380e701ca 0x137c38081150396 0x89c34d8b9100d2 0x4f40d186b10e12) (w 0x72e12f8297052a 0x18d2112c11510e5 0x1b6436280490396 0x2d2a024cadd0caa)))) (q (q (q (w 0x161407287b1014a 0x1a40c880dd008e 0x1f3c59341cb82a2 0x18d411fc3c50792) (w 0xbf611f84088483 0xf6c1ee83c91265 0x12626b8048883f 0x25e42c680a50725)) (q (w 0x26d410647cd8ad6 0x15f43d887a711de 0xfe427548078af6 0x15642b683e2910f) (w 0x21740f2887916be 0x185430586790b1a 0x2e243e481bb0372 0x180c1ed81490766))) (q (q (w 0x1c1418c8799077e 0x1a433b86ff08f6 0x1c2c2a78707039a 0x24043e683bf921e) (w 0x1c1c0e6851100d2 0xca22b6c70b0a9e 0xe5c032833f0ae2 0xf8c25587c90b8a)) (q (w 0x161443388810fce 0x29407183930102 0x68c45743298a8e 0x874040829901ce) (w 0x72c1948467101a 0x1444034856d0a8e 0x243c38381cd0e16 0x8840328a7e8653))))) (q (q (q (q (w 0x2d7c255814f0292 0x22042c6824700c2 0x25d42b589790f62 0x14440348901077e) (w 0x1c2c2a78707039a 0x1860868113121e 0x68c3d38b930531 0x1a412388a10b26)) (q (w 0x18d458f86fc80cb 0x220a19fc0a5014e 0x15642e2822107c6 0x52419f855506ea) (w 0x11c0408065029e 0x1bac05280e501c6 0x1960e686770dfe 0xf641be822709e9))) (q (q (w 0x1d2430587c90766 0x23bc1c9c5930b1e 0x153c383851100ca 0x5441c98246872f) (w 0x153c0e6851100d2 0x1a440383288727 0x182194c707039a 0xca4089810d072e)) (q (w 0x1ac438388870726 0x186384890f0e16 0xdf420c87990e09 0x1f542fe84f509e6) (w 0x1c12194c1151532 0x15741e284231156 0xdf42e383d907ba 0x13d4279815107c6)))) (q (q (q (w 0x22042fe824d16be 0x19c2c287d50f62 0x1a433b86ff1532 0xca41308263039a) (w 0x89c31a82970346 0x1c1c2a7890f04be 0x1092033c70b0a22 0x25d427a84f30586)) (q (w 0xb0e42e88810bfa 0x5444c089b512f5 0xb0c5af83e308fe 0x1c1c0e6851100d2) (w 0xb0e487870b0a9e 0x5443bf89290b9d 0x220c2c483e30f96 0xb0c0c480810412))) (q (q (w 0x4342ae85c70baa 0x18d40d1832900ce 0x98c1308227052e 0x153c487806104be) (w 0x1a433b86ff0e12 0x1ac438381cd0e16 0x734034880680c3 0x11c0d688a080cf)) (q (w 0x98608a88888313 0x184161c2fd0c69 0x1b1436c86550092 0x1c12024cadd0d36) (w 0x1304256406195e2 0x6940d443298952 0x19dc37f86eb002a 0x6445ca802f0902)))))) (q (q (q (q (q (w 0x1204034824b0316 0x1064030402f822a 0x63c20181a3082e 0x5624080150032) (w 0x1c140c781a315e1 0x101420b8419002e 0x2d6c2e383e50802 0x5240d480150416)) (q (w 0x1bac381802f029e 0x120403486770dfe 0x37c32a4017822a 0x2e5402380a50102) (w 0x1a40a88b4b0322 0x88400a887e805f 0x81c106814f0292 0x1bfc375824710f2))) (q (q (w 0x5608a80690cee 0x1c0c00a81cd002d 0x16042c685cd005e 0x15ac30e8b4f0f62) (w 0x1a4240811512ea 0xbe13c8b86802b 0x3ec1f184b90951 0x6ec57840618b8a)) (q (w 0x37e20b84190e0a 0xbc33c84631371 0x37e20c80df0e0a 0x37c38281b915e1) (w 0x127206fc4170832 0x2e4434d41a588c6 0x38c32a41a995ba 0x88610580a50102)))) (q (q (q (w 0x15f43d887a70496 0x22aa125c0690af6 0xe4e23181a51362 0x68c1c981ad0e09) (w 0x1c1c034824b0316 0x544394397839a 0x26e433c43bf8d62 0xe4c0dc81bb005e)) (q (w 0x1d1400b439388c6 0x7343a787d50b1e 0x123c3f4891c802f 0x5c2f085fd0807) (w 0x1c0c1c9870501be 0x12fa212c1cd0e0e 0x2474279855d0686 0x5c21285fd0356))) (q (q (w 0xe4c382887301be 0x8941cb8149077e 0x147c33b86ff0e06 0x1ac40e68707038a) (w 0x6ae0e58654802f 0x5c11281510496 0x2d2a00bc6b1039a 0x15f43d887a70442)) (q (w 0x5440d580690af6 0x72e1a58b888357 0x6ac110c115171d 0x154c38283930e06) (w 0x1ac40e68707002e 0x163406e8654802f 0x100a06ec0690b02 0xe4c382855301be))))) (q (q (q (q (w 0x6b438388730357 0x3742f586070ad6 0xe4c3828553044a 0x37638386b100d2) (w 0x14d425980730745 0x92e0dc870480e7 0x1e9c039898d0415 0x62c11a857d098e)) (q (w 0xa5c1f581a3027a 0x1a432a829509be 0x374112825f0d62 0x70c3848017047a) (w 0x89c35881cd0e0e 0x1b140e687070352 0x12456e869b0d62 0x238a00bc6d90e12))) (q (q (w 0x1ce25186b1044a 0x11441ec852f052d 0x6ac1ef837d0346 0x1d7c2fe8401123a) (w 0x81c2c487d5108a 0x1c0408a801501be 0xe4c382855309be 0x1cc0a381510e06)) (q (w 0x1ac411386b100d2 0x1a41108206802b 0x6ac5c540738d62 0x21cc0d181150316) (w 0x1f2c2fe856b052e 0x16243ea858d108a 0x128c358806900e6 0x1c02039c01504be)))) (q (q (q (w 0xa5c26f81a3125e 0x1c141c9870302a2 0x1ac403480730aa6 0x6a4113801504be) (w 0x2b7434d86b10d8a 0x5c36c87090092 0x14cc1ef88c2802b 0x54438184631182)) (q (w 0x1ec4440824d028e 0x1f0c3ef407380d2 0x1c1438184631446 0x18d206ec47b08fe) (w 0x63c0d1829704fe 0x1a405280e5008e 0x8dc0df41a981ba 0x6ae14a8297027a))) (q (q (w 0x6a4233825f00e6 0x81c2c485850f96 0x1ce34d86b100d2 0x127a110c06916e1) (w 0x62438282258632 0xa5c14c802f028a 0x11c05288ad0346 0x82404080e701c6)) (q (w 0x1a412385930f4e 0x62632a87070d62 0x824030808306e9 0x3ea041c7a70be2) (w 0xcfc03283750972 0x524041859311de 0x8840c48151029e 0x1a433b86ff0dd6)))))))) (q (q (q (q (q (q (q (w 0x37438387090d62 0x2e0c33c40658caa 0xa5c11b813d01f7 0x434032825f052a) (w 0x1ac403981150226 0x19634d86550e0e 0x1ac423380670351 0x18419f837480cf)) (q (w 0x91c0a8814f0292 0x8242c287b11102 0x1bac05280e30102 0x1ce03486770dfe) (w 0xbc0c4c1450449 0x20a017c2970532 0x6343bf814f0292 0x39c023802f0346))) (q (q (w 0x1f2c3d382090102 0x1cc12485950b26 0x19c08a8113021a 0x1a433b86ff0dd6) (w 0x195406e87070d62 0x1942a987050d36 0x6e407d402f8e12 0x97c14a8297027a)) (q (w 0x1942a98705005e 0x5c00a82270e12 0x1ac436287090db2 0x135c00ac04915ba) (w 0x14d428383d8802f 0x8744b78634805f 0x13b4130806680cb 0x1c1c3588655039a)))) (q (q (q (w 0xa543de802e80cf 0x19433a806704be 0x1b1400a86d9002e 0x560248add0d36) (w 0x1c1429c8b7909ed 0x145c38386d90726 0x1b1400a851b0e06 0x27bc4d840178092)) (q (w 0xe3c18580df002e 0x24f41ed870106fa 0x1c2411384df07b2 0xee42a085390d62) (w 0xe4c382851d0dfa 0x146c38185170e0e 0x1b1402480150db2 0x5428b870709ae))) (q (q (w 0xfc55e40158d8a 0x91a00bc4551176 0xf845b4402f82a2 0x1960fa85328093) (w 0x66a033c1b505cd 0x7e403240738522 0x20e1f084ac80cb 0x1c7206ec4310555)) (q (w 0x1c4206fc77d107e 0x1c5207dc50d0a1e 0xc94255410d8a16 0xa6c14f836e8353) (w 0x4fe02b813e8413 0x1ca2086c50f0219 0x109a110c50d0a16 0x68211ec18102f2))))) (q (q (q (q (w 0x11dc389426180ae 0x1c6428a87368523 0x345a1410d821a 0x145428c872885cf) (w 0xd0e3b6816c867f 0xe4e24081150fb9 0x6a21cbc5150ad5 0x144438c41a98a82)) (q (w 0xfdc1f984f08747 0x1c442898714877f 0x2dc5ae433f867e 0x1400380cc8807) (w 0xe8e28e83a2819b 0x5b2212c8a70e55 0x7344bc416d8842 0x1c6428c872c884f))) (q (q (w 0x143c38940fb81f6 0x3c2d344678e66 0x12b225fc00d0012 0x217a260c1cd064a) (w 0xdd227bc49b0302 0x266a2aac0a70152 0x145c360455988b2 0x15b60b982e68abb)) (q (w 0x1ca21abc11506ad 0x15c625886d10a36 0x1cb22c2c27d0ffd 0x6b432f45898a26) (w 0x173e28886cc8b1f 0x175628d850d0da9 0x185636781510e4d 0x109a34dc1ad0d9d)))) (q (q (q (w 0xe8c3d744278a2e 0x193c28e86568747 0x145c28887368dfb 0x1b5428586d08edb) (w 0x143c387476d8eda 0x145428e86d08efb 0x1b1c28b87148f5f 0x147435547158f5e)) (q (w 0x2433e47af8d66 0x257233ec00f001a 0xb9c11647b188c6 0x14923e6c1d10f7b) (w 0x14963858709121e 0x34c06c835300fd 0x3662ea85ce81a7 0x1d0a1a9c2dd14a1))) (q (q (w 0x41c2c245cf89ce 0x1f5623186a88b0b 0x1cda3eec8bb0465 0x1cb2110c2210b12) (w 0x1cba06cc5d501b2 0x1cb22c4c73312ae 0x1cc22eac6d502a2 0x1c8c39584250092)) (q (w 0x12636987390e6a 0x21aa2c4c5890e61 0x28642c847df8ea6 0x203613e8a52900f) (w 0x203241fc4190fbd 0x133e13e846b099e 0x40c0dd842b10bd 0x219e0be81be901b)))))) (q (q (q (q (q (w 0x5b623d816d0919 0xd0a435c45708a5 0x12dc38643438832 0x1c7c39287210e3a) (w 0x1c8622c860e8e1b 0x283a43cc0f508a9 0x21fe15482db13d6 0x1faa441c88f06a5)) (q (w 0x233c0b24887815a 0x222603487de82cb 0x2bca412c27b1049 0x3ac5a8489385d6) (w 0x9260348248912f 0x91a126c0690499 0x1a43bf424780d2 0x161609185848eff))) (q (q (w 0x289a267c107099d 0x7c3ab48a180d2 0xa2e036828a8eaf 0x110a17bc10705ed) (w 0x146c01744438aa6 0x229e1e189ae805f 0x5523ffc1070ffd 0x1454560415581da)) (q (w 0x22be28d8900915b 0xe4a45dc0ef1719 0x14542604393851a 0x230e034897a8983) (w 0x1f4a463c06916a9 0x1a42dc40ef81de 0x1f4e1f08aa88b73 0x1c3215ac2a70569)))) (q (q (q (w 0x153c0b6470d8442 0x233e23c896a82db 0x110a471c0691679 0x1a4017444388f2) (w 0x229e26288a6805f 0x231a1e9c3d314d9 0x154447f48c7968a 0x1f4e28687d291df)) (q (w 0x170243fca0310fd 0x1a1412b48ff807a 0x22c07a48419082 0x284c4a04901811e) (w 0xa62485c7310e0a 0x24043d0491d928a 0x38c2f6801d11fe 0x6fa3d0c0c501ca))) (q (q (w 0x2c5c069829702f6 0x8a411580af04d6 0x23fe0bb82e681a7 0x2c923dec6850f79) (w 0x24a63f2853514de 0x2aba497c10b0435 0x59a4a2c2791672 0x8a4300495d82e6)) (q (w 0xc840e483f48c03 0x15bc254845b08ba 0x177425b83e106d2 0x142c30e85f10a9a) (w 0x11040c384008643 0x1d14426875307c2 0x142c22c84430bc2 0x106431e818788f6))))) (q (q (q (q (w 0x61a1fac63b0c7e 0xfd432141878832 0x58c48088d48883 0x190445984410d46) (w 0x9a413586450346 0x2782220c2950532 0x83c12b445b84d2 0xa5c107c1bf02e6)) (q (w 0x34c114822b08b6 0xe3a220c1830882 0x11761ee845b8c06 0x42220c4e70881) (w 0x1b1a46ac59d030e 0x1f24034860b0f56 0x272407e47ab8c1a 0xf6449e838f069e))) (q (q (w 0xcf4034862092d7 0x18863d586d50e32 0x1ca440f87cb0efd 0x1eae36887370e5e) (w 0x1c0438281870e05 0xeec310481f8e16 0x39402387ab103e 0x23c4b583b301a2)) (q (w 0x1aa410d80490102 0x11d41428b1703c6 0x68c0bc8b39026e 0xa5414c897d04be) (w 0x22cc220876d10de 0x2072068c1830e86 0xfd402446219132 0x2c044ab43f58306)))) (q (q (q (w 0xa5c034825f0c1a 0x23523d5c1a30d36 0x22842fe48998d42 0x2262450c6cf1216) (w 0x38a44ccb17015a 0x1eac1fa88990426 0x1d0c068821d1142 0x84e22081830092)) (q (w 0x1b5459d837f1111 0x124109870b07eb 0x34410e88a10eda 0x84e0c184410e86) (w 0x19623d5c0cf01c9 0x1142444c1bf02e6 0x222414b886902ea 0x8ac424845d0606))) (q (q (w 0x219c0b9845090d3 0x1a42433c297037e 0x65c034837f12ae 0x219c13d8a4f1542) (w 0x22cc220821310d2 0x8ac10e81830e86 0x1b32109c0d10452 0x1d620c3c6cb030e)) (q (w 0x61c433c06906fe 0x1d0c40f83f5096e 0x1db402481ad0306 0x1260c187431142) (w 0x1220c3cb0d0d89 0x22cc2208213148a 0x1f7a024c0d1043a 0x1cbc1bf80690d4e))))))) (q (q (q (q (q (q (w 0x12438387350da2 0x60c3a180d1043a 0x18ba024c4410eda 0x139c02440d180d2) (w 0x65c43386788093 0x84e3b68aa1122a 0x20407180af13c1 0x25042fe85a9067a)) (q (w 0x24540cb867d0cf2 0xfd610e82291236 0xa54135826713c1 0x25cc4f987a107ea) (w 0x17f418c85e887eb 0x19f433c837f1282 0x6e448d8915032e 0xa5414b821d0452))) (q (q (w 0x270a220c04912e6 0x17a612f860d0766 0x3407984150b39 0x117415a82cf058e) (w 0x17a424087990632 0xa145508b1700d2 0x25cc3488a05032e 0x86a2f4c29902f2)) (q (w 0x39a094c1f10252 0x11720f8c08f0eae 0x29ac424881f8632 0x1241fa84410bd2) (w 0x246c53586408bd3 0x25cc14c81790bd2 0x1d622f4c4410092 0x34625b837f01a2)))) (q (q (q (w 0x1e6418c884308b5 0x17a42208049051e 0x11061dd89c2851f 0x180c19b89830201) (w 0x39401e83aa88b7 0xe3c1a281010186 0xed4455403d87b2 0xa1422d831d007a)) (q (w 0xa640f881790882 0x2d0201ec885052a 0x84c502847f1106 0x139c41e43ab8306) (w 0xeac0dc82970302 0xa3c01e821d0452 0xf6024897307ea 0x1263ef89571675))) (q (q (w 0xa3e1e28b8107b1 0xa5c1158183041d 0x83e01e8af9052a 0x1dc332837f12ad) (w 0x87433186550cc2 0x1b3a1d5c03d052a 0x1bd434387270642 0xf641be875109e2)) (q (w 0x199430684b70766 0x139c45986a90e1a 0x1d4c30585fd0306 0x198412f8077021a) (w 0x1954312827b08ea 0xf4437820f0cc6 0x11ec32f420f8756 0x1952107c03d041e))))) (q (q (q (q (w 0x874332895706fe 0xf43318077052a 0x1c3420c865e8643 0xe3c27884e7149a) (w 0x182c1ec893d06fa 0x18343a983b30bfa 0x97c33284b70a16 0xf403b86630642)) (q (w 0x99c0cb420f841e 0x83c330432184d2 0x83e0c185cf007a 0xeae08188d30d51) (w 0x83c4b9803d0511 0xa5c1148b188513 0xa24107803d052a 0x2b5c4fc403d89ba))) (q (q (w 0xbec49c420f88e2 0x1f7429780fd07b6 0x1efc10783ab08aa 0x5940f888d309ce) (w 0x60c14a827d04da 0x30c07e428990de 0xa241dc88850f2a 0xf414a826d03e2)) (q (w 0x14bc30f848c8513 0x83c3df43b588ae 0x178432f83b50756 0x139c3a187150ea6) (w 0x83e03b886f0306 0x28cc4fc8a4d07cd 0x83c1dc83db07b2 0xa6413e81a30512)))) (q (q (q (w 0x278401e829504da 0x180414a827d04fe 0x744116420f807a 0x8e4323846b11fe) (w 0xf6446d853483a3 0x1efc3e78a788513 0xeae1e183b90f86 0x60c0df84cf100d)) (q (w 0xa5c14483c309a2 0xf4300820f0456 0xed613f89e0837f 0x83c11581bf04fa) (w 0x27820dfc03d0c02 0xd94144820f8796 0x25cc1da860112e6 0xf430081bf06ca))) (q (q (w 0x29e422e403d89ba 0xfc408441bf87ba 0x11645ab85c30f0e 0x6fe43781be8213) (w 0x2a821b2c2090dd5 0x60435143c395d6 0x11061bf863487eb 0x76c14b81730f99)) (q (w 0xf20edc60104da 0x1d2c3a8403d89c6 0x76407b445b8886 0x116425b845a88d7) (w 0x133e0af884088eb 0x1a9a268c15f13e1 0x1c02024c7df0092 0x12dc33045c386fe)))))) (q (q (q (q (q (w 0xdfc23a45cf8cca 0x1b5436886cf0d96 0x134223ac6cd0d8a 0x1d8a267c4cf035e) (w 0x2cdc02445e98b9e 0x187e32780690eda 0x1a8a099c13309e5 0x2b1a343c26902be)) (q (w 0x148c30887490ea2 0x1a4425f845906fe 0x9a45a08679122a 0x1a9e110825f04ce) (w 0x2d1c133826913a9 0x1a1c35383208d53 0x84c23c84be8d0f 0x6cc10e82290b06))) (q (q (w 0x1e8403b4213835e 0xf42c3861b1092 0xdfc3c546a790de 0x2d043f784bf0cf2) (w 0x87411481d30b06 0x6cc0d18295099e 0x6cc34381d3835e 0x139c01e88b30d4e)) (q (w 0x161c0698076899f 0x34c27381d281a7 0xf4267826b052a 0x9a4574892081a7) (w 0xf406982970532 0xf74163898a81a7 0x1064277830b08ba 0x182c38680df0c7e)))) (q (q (q (w 0x1a43a984410c4a 0x97c3b680df08ea 0x21142fd87c883a7 0x1d442ff86050fce) (w 0x1b2c58684b70832 0x1b1436a86d10d9e 0x2ad223ac0690a92 0x7c402c89390466)) (q (w 0x139c109829503a6 0x34c01e8b470346 0x197c2f4863a83a7 0x97c23a876d03a6) (w 0x2d1c2738213052a 0x110406981a3007a 0x1a453a41d38c86 0x86425f8197122a))) (q (q (w 0x74c13b8a4f1542 0x6cc3b68213052a 0x34c5a384e7035e 0x14411941d3807a) (w 0x1b5406886d083e3 0x1db403485490d8a 0x126024858881a3 0x11e447280590cbd)) (q (w 0xdfc29240498092 0x11e448542138eda 0x182c30887530e92 0xdf41ec83b30426) (w 0x97c068876d0092 0x239402c861e8093 0xa14024871f0b86 0x3461158a868093))))) (q (q (q (q (w 0x34413d80490c85 0x19cc01e80d3168e 0x74c14c821d052e 0x1aa42f3404989ce) (w 0x34e3398a8681a3 0x3464b980d1036e 0x2d1c0c0817500e5 0x3440dc89f3052e)) (q (w 0x20fa024c03d0092 0x9ec3f0407388f2 0x126271804883a7 0x196a109c1ad0e3d) (w 0x86606f865f1626 0x276a142c1950609 0x8a4535447582f2 0x1262748048899f))) (q (q (w 0x237414a822b03a1 0x138c024826d052e 0x1ffc30087cc83a3 0x23ec0ed826d11f6) (w 0x746024826d03a2 0x7445a384e90079 0x1b3c23c86ca807b 0x46c160819a89df)) (q (w 0x145c48d411b8366 0x115c22d42c19542 0x8741da82948a4b 0x2a8403482c100e6) (w 0x1f8c3008b0f09c6 0x19e40cb8ac706fe 0x18043f18b0f097e 0x74601e81d10092)))) (q (q (q (w 0x742107c20f07b1 0x2a9406841d189d2 0x1240e8803d0306 0x191c11581da807b) (w 0x18041368297052a 0xf2c13f82888093 0xa5c1f3853681a3 0x7461e5827f07b6)) (q (w 0x1a8a01ec4e70079 0xb7452341db81ea 0xb0628c86da8513 0x3d21dac0af1545) (w 0xf9e12d825903b2 0x9722c1c0bd15f5 0x144c372458983b2 0x147436d45c38dc2))) (q (q (w 0x147438945e78d82 0x3042df45e98d9e 0x11f437045fb817a 0x10c52b46018dbe) (w 0x4a643a81288c23 0xaaa041c3250105 0x5d43ff46098c12 0x157a30fc7d51182)) (q (w 0x270418082a505da 0xaa4189860885db 0x23040ba87d48627 0x1a1e2978b7a8c8f) (w 0x155a0f9c1f31525 0x24ba351c0410072 0xcb43e746a7843a 0x1456a88b48d53))))))))) (q (q (q (q (q (q (q (q (w 0xb5c499470d8f52 0x2d5c22c85d685af 0x19942ebc5470a7a 0x14dc25a85248e97) (w 0x163c3a545258a6a 0xd2447884428e97 0x17841d6858f128a 0x1114332884d16fa)) (q (w 0x151c55e82d3109e 0x192c26e86630a86 0x1984273865b07c2 0x1e1e350865f09c6) (w 0x1e1c06581d10e95 0x193c0a8865f0832 0x139c32d83e10c96 0x234c1a9865d0cc2))) (q (q (w 0x198c271837f000a 0x11723a5c4dd0d42 0x1c2a3c3c31911fa 0x6b42eb863503a2) (w 0x1c141f087958832 0x1d2c44687010d8a 0x137433181ff0f0e 0xd4c32e864b09ce)) (q (w 0x4b4350800511a6 0xebc3d180ca8e97 0x19941698b7d0a4a 0x163c20c85d7113e) (w 0x32e32781510cbe 0x166410e87570525 0x68c3a4849f082e 0xb4c222889f0bb6)))) (q (q (q (w 0xdfc06589870632 0x198432d815107c2 0x198c2a185470c9e 0x11c32584e709ba) (w 0x32e35084e30e96 0x175e32e87950e09 0x19523a5c3bb07b5 0x4b4350865d0196)) (q (w 0x32e469800506a6 0x2c143e78a4d1221 0x32c09080571146 0xd6c2f740cb800a) (w 0xd662a1854706b2 0x11640c2860509e2 0x20ec024866502a6 0x192c32e853d0cc2))) (q (q (w 0x198c273865b0832 0xd6422d435b8cbe 0x13741ad812c88b7 0xd6e35084e30196) (w 0xd6e1ad86a10ca9 0x17be18c8b7d07b5 0x192453082cf1221 0xd6c4c383190bde)) (q (w 0x1a842738b7509ba 0xd24153814286b7 0x14c44fb825304de 0x116a0a1cb7d0a6e) (w 0x290c22c84191076 0x138c32f865b0cc2 0x10643b5434989ce 0x2234380870507c2))))) (q (q (q (q (w 0x2b240a186650692 0x7fc2a185470a7a 0x138c32e84dd0cc6 0x9840a384e716ea) (w 0x32c090819f0346 0xd26350835b00ae 0x1924004826f1251 0xd2418c88fd036a)) (q (w 0x15c130819f02ae 0x139c5ba835b0242 0xd2606584dd09c6 0x11544f6825312a9) (w 0x290452a88d305ba 0x8418a83110f9e 0x32c1a482dd130e 0x32e274870d09d2))) (q (q (w 0x1d6a1a4c3bb0c49 0x16455a435b8186 0x17be35180e488b7 0x196c330884f0cbd) (w 0xeb416983b90cca 0x198c035806f0762 0xedc1be8933012e 0x24443d440978f52)) (q (w 0x32c271865d012e 0xd8442e8562812f 0xd643a8875d0bfa 0x198441d815306c3) (w 0x13c22b1c6630832 0x9f43a48471118a 0xdfc22285250bb6 0x20ec327858f02a2)))) (q (q (q (w 0x10642a185470a7a 0x1b141f085d689e3 0xedc02484f10e0e 0x198c32e865f0f52) (w 0x4b45be864b09ba 0x1ea45be8a4705a6 0x1d42024c0cb0b36 0x290c0c283590c0a)) (q (w 0x13c620c86611076 0x86c4b682930db1 0x13cc3e3821d0386 0x61412f86050be6) (w 0x1c1c48783e10fa6 0x124332845909e2 0x1974271853d0c96 0x25c26e86630832))) (q (q (w 0x12632d865f0196 0x1d42cc86a70431 0x20dc1d685ff0b96 0x1e7a0c2c4e30cc2) (w 0x11c458881af0422 0x9f408d800e8423 0x14c429b89f7099a 0x31c08dc4dd0422)) (q (w 0x19743d483b7030a 0x197c26e86630832 0x138c32d883b16fa 0x166c04b8049025a) (w 0x2b240a140978196 0xedc06381d904ba 0x1b620a1c4dd0f52 0x2df40a1811b012e)))))) (q (q (q (q (q (w 0x166c3d484e3076e 0xd82024c0490196 0x1064330883b1486 0x17843058132812f) (w 0xe042ed884d0e92 0x151c29e884f12be 0xf8422c84190a86 0xab43a288ce8237)) (q (w 0x1eec40e83010c16 0x4ce1f08a470766 0x243c09982d30235 0x19dc37586ff0e0e) (w 0x198c0248665012e 0x1ea4271865d09ba 0x32c2cd865f0cb6 0x29145be8a468093))) (q (q (w 0x32c2cd804905ba 0x1263d484e31166 0x25e00580c90b81 0xec2064c5630cb9) (w 0xb7c351811b9596 0x12427187a90016 0x2622024c4e90196 0xb4c3028a4b108a)) (q (w 0x14f41be884f0ea2 0x4ce20c84590a8e 0x41c0c088db12a9 0x11c20a1c3b913f2) (w 0xee44fc8143090a 0x2fc1974143876e 0x50e0a18910830b 0x30c2b9421189c6)))) (q (q (q (w 0x137427482108433 0x167c25b81328423 0x169c2df80110b3a 0x291406588850f6a) (w 0x86427188b30422 0x122149c3d90092 0xd64347432f910a 0x1164290841907c2)) (q (w 0x442ce859f096e 0x1ed42d3879d0b7e 0x46a008c5430a7a 0xcbc00880c305be) (w 0x84452280490196 0xa4c1d984e31166 0x17ba008c4dd09d2 0x46e024804f0196))) (q (q (w 0x1e742f680ab0c69 0x12408d835d0196 0x2764008c4e90022 0x285a08dc7a90093) (w 0xf6c525887d16da 0x1ea418c89a70f32 0x192208dc0110236 0xbb4158855f05ea)) (q (w 0xe1c4ca855e8423 0x4449683890632 0x46e00887990236 0xb7431182cf14c1) (w 0x13743cc82939496 0x12602480110632 0x1eb41898a6505d9 0x32c26e879914ee))))) (q (q (q (q (w 0xc4e02480110632 0x19ec15e82a508e5 0x2c5c1e842bd85da 0x17243cc83db0696) (w 0x137415e899f14b2 0x46c00883190196 0x12418984e31166 0x85c12e401189d2)) (q (w 0xb7c4b283ae8093 0x46e0278a5c8197 0xe2449682f113f1 0x152c3b987b8842f) (w 0x24b43df42bd8a8e 0x4627380108627 0x89c429432f8c9a 0x20410e88e286b3))) (q (q (w 0xc4449683d886c3 0x89c567447187b6 0x4400a864f0cc2 0xa544934473865e) (w 0x148c27a825f043a 0x178c2f287e70e92 0x192a242c5430a7a 0x12242c7841716b2)) (q (w 0x11642a3853d0f72 0x198c19784850cbe 0x12161be865f08b2 0x196c06481330e0d) (w 0x11cc470859b090a 0xd1441683a905f2 0x1f3c18c865f0616 0x198c2e7866507b6)))) (q (q (q (w 0x326238865d07de 0xf6204bc2df012d 0x51c43540c98192 0x1604422818d091a) (w 0x152c29e85f70be6 0x29341ec41338a8e 0x12161ed84738f9e 0x50a064c4090192)) (q (w 0x3241ed84710632 0xb6449640c98812 0x157c232892c8287 0x244c1c381430f82) (w 0xf6449687a8899b 0x324278c3db0622 0x148e18883128193 0x166a292c4e10191))) (q (q (w 0x32e0658a470042 0x197c26f83590cb5 0xdf41ed830b0632 0x198c32e832f0192) (w 0x19521acc3d90cca 0x229c3e74563810a 0xf6c2b9c3190622 0x32426b80c906b2)) (q (w 0x1d9435480ca86b3 0x3241ac852516da 0x32e1a480c989e2 0xb4c1008abb0601) (w 0x213442e895f0952 0x14f4290860b0e8a 0x11641f085430a8e 0x1f0417589be8403))))))) (q (q (q (q (q (q (w 0x32418c821106b3 0x1f0a108c0cb0f52 0xc6410882ed0562 0x32c3d484e50192) (w 0x207410088768423 0x3241d9853d096e 0x299a100c419065e 0x80433287c3078e)) (q (w 0x32c32e87a90192 0x199425b85588403 0x80418583110756 0x1974108865f0832) (w 0x3241d985430a8e 0x139432d86610cc6 0x1e62100c0cb0f52 0xfb45148211925a))) (q (q (w 0xf72158c0cb0f52 0x3243e189eb124a 0xeae1c383dc85db 0x80415883ed05da) (w 0x192a176c0cb0f52 0x82c327811502be 0x13cc303858d11c6 0xdec2288081044e)) (q (w 0x12dc4cd82f908ae 0x1efc1a3866513d6 0xbb418583d50f9e 0x804158865f0832) (w 0x19841f684e50cb6 0x150c2a3854b0a7a 0xcbc3d480c90766 0x1ea427080cb0cc6)))) (q (q (q (w 0x32c3d484db0196 0x32e05589cc8193 0x11a449683311345 0x235c1ed4201870a) (w 0xbb654786428563 0xf743018373104d 0xbb617683da865f 0x32415c809106f5)) (q (w 0x76e07f81da8663 0x3a2197c32f08b9 0xb9417f8965159a 0xeac19743739382) (w 0x2a8c405812c8757 0x6fc08d85c9017a 0xeac00a893d056a 0xa9c15280c90022))) (q (q (w 0x76a234c35d065e 0x1e1414a41db81f2 0x38c55589cb09aa 0x254c1d083a500aa) (w 0x292c3b4888f0772 0x4b41ee893d058e 0xa9c064801109be 0xe861d58469065e)) (q (w 0x29c409381390531 0x1541f784eb082a 0xb1c3b489531316 0x4409683dd059e) (w 0x11a419782a70192 0x902153c3a10756 0xf741ed838906ba 0xe341584241854e))))) (q (q (q (q (w 0x90612082a707ba 0xac61ec82a79642 0xf6431a834f1365 0xf62197c6210766) (w 0xc54188892d151e 0xc6431f83a18482 0x1e411a43ab8482 0x6b433982990d3e)) (q (w 0x1c9438e86210346 0xeac064801110e2 0x904272830b0766 0x392234c2a707b2) (w 0x3240088059155a 0x9041858ac289ab 0x27f406080f489e3 0x16426a80e51272))) (q (q (w 0x1afa26ac0c90022 0xf840d684f10c42 0x90418580110c82 0x6b425b874c89e3) (w 0x1adc394872d044e 0x151c234841909e2 0x28dc1d083ab0022 0x14f41a3833109aa)) (q (w 0xa9c1ec83b30f9e 0x1394270830b025a 0x17ec55143a18482 0x2b6c15e825f084a) (w 0x2d243958739035a 0xcc426a8a370742 0xf641d987cf068e 0xc2c008853d054e)))) (q (q (q (w 0x13941d580c90482 0xa9e12083110626 0xa5c4a5807900f9 0x3240d181ad0532) (w 0xc644a68011002a 0xcbc03cc35d0482 0xc2c0648873025a 0x1c0c00880150e12)) (q (w 0xd743e78319129a 0x1f615387b30482 0xa544a5821d120d 0x12cc12f81c316de) (w 0xecc1a383510fe6 0x443e8835d0a96 0xdf4113878a857b 0x4b403c82bd07b2))) (q (q (w 0x17ac2f1858d0fce 0x106427583eb0912 0x1ecc22c807d07f2 0x1c2418585470a7a) (w 0x253438180110fa2 0xd7415387cf0632 0xd343df407d8482 0x1f3c03e87c3138e)) (q (w 0x90418a83190622 0x27f2153c4db00fb 0x26c07342bd82ba 0x135c518432f9272) (w 0xd74161807c8743 0xeec31f407d854e 0xa644008296854f 0xac43dd82408757)))))) (q (q (q (q (q (w 0x1eec03e42b180fa 0x6143c644698482 0xe3c1a2834d1396 0x32400883d909be) (w 0x1f412083150562 0x1052244c12d08d2 0x39c512809b0046 0x2c417d82f90756)) (q (w 0xd1449581850752 0x441ec84eb071e 0x11a4158807d0192 0xfbc12083150632) (w 0xeba158c489025a 0x32415880c50af2 0x1f6120846900fa 0x1f44e386810f9d))) (q (q (w 0x90423483110632 0xe2c3e7824080fb 0x1f623483d900fa 0x185a158c2f11339) (w 0xb744bb89a1065a 0x44270801506ba 0xc5418c831100fa 0x2340ed42f18482)) (q (w 0xcc417d82e101ce 0xf643e7834713d6 0x90418c807d0192 0xfb41208311125a) (w 0x441ae801505f3 0x15415d88b88663 0x235c10c8a4703b6 0xcc416e89ed1166)))) (q (q (q (w 0xc4403e80c905e2 0x76e12083150632 0x186a10cc7ed0191 0x11c02c814711b2) (w 0x14f449c80bd14d2 0x32412083150622 0x1dbc08a861a85e3 0x22d404080230416)) (q (w 0x163417885c900aa 0x1e424785eb0b02 0xc2c2a3854b0a7a 0x1ac410c83150622) (w 0x21cc44584190022 0xd7425180c900fa 0x4b41208319129a 0x1384358888b044e))) (q (q (w 0xd740ed80110946 0xbc604888b480f3 0x1d3c0e385e102d9 0x6b4099818d0952) (w 0x286c30d814707be 0x11c17d805904ba 0x2f407180e51556 0x151c2a5853d0f3a)) (q (w 0xc54188830b0a86 0x1ac438382190192 0x19dc4a687b30022 0x76c3e7833b0dd6) (w 0x243c120807d0632 0x1e61ae807905f2 0x1e402a84110c69 0xd7417c80c90e12))))) (q (q (q (q (w 0xd7417c82c303b6 0x31416e8a4080f3 0x32418a81db00f2 0x273a03cc07d0482) (w 0x9b409640c98542 0x148c120412d8a6a 0xc5451d413380f2 0x4b20e3c0790482)) (q (w 0x1f3c3e181c7069a 0x441ae8133002a 0x46120831500f2 0x1e400883b908e5) (w 0x190a008c24100fa 0x249c35640798a9e 0x154c2a7873280fb 0x153c2a88730825b))) (q (q (w 0x71e13b8b848267 0x6420edc7a5151d 0x86600881150afe 0x90617782f50abd) (w 0x1b8a161c17502c9 0x4b439c42ef8aa2 0xbe60f7829485eb 0x27fa198c81b0dc5)) (q (w 0x154c393434788c6 0x154c321435d8e56 0x1f0a234c63f0753 0x205c3744473870e) (w 0x4ce09982f48913 0xed217ac78111d1 0xbbc37443b584d6 0x13560ae80f485df)))) (q (q (q (w 0x13c638f81150d71 0xe72137c26f15b1 0x441cd439d8022 0xe6600883988737) (w 0xdba1b6c01106d9 0x441b5436f8022 0xe7e008839e86d7 0x2602291c01112ad)) (q (w 0x444c245258022 0x150e00887528a7b 0x15aa2a3c0110eb1 0x4430e454b8022) (w 0x15ae00889748ab3 0x15322bcc0110ee9 0x444bf454d8022 0x163e00888c28aff))) (q (q (w 0x161a1e7c011079d 0x443b045878022 0x15be008856e8b33 0x183a2cdc0110ec5) (w 0x445a345c18022 0x172e008860c8b93 0x22ba2e7c01112f1 0x4447745d78022)) (q (w 0x178e0088ac48bb7 0xe4a1cbc011072d 0x442dc43938022 0x82600882088b73) (w 0x1ca213c011084d 0x4439040738022 0x17ae00887de8bcb 0xf21b2c01106c9)))))))) (q (q (q (q (q (q (w 0x441a1403d8022 0xd0e052839e8023 0x2d3441281c71235 0x19322f7c6e50c82) (w 0xb5c52545638ac6 0xdaa16bc3890632 0x17ba2f9c53f12d2 0x256425045ef89ae)) (q (w 0x235a2fbc103027a 0x125c28445fb95fe 0xa645bf83dd0a5a 0x18162f784a3052a) (w 0x18141c688d716fd 0x7e00f812a8c0b 0x140c5bf87a511ad 0x8bc543412b8c0a))) (q (q (w 0x154434846058462 0x8c41178607897e 0x57c54284548c1b 0x244046859e8c1f) (w 0x2a5a30dc7c501ce 0x182c428461d88de 0x11ec310c5430a8e 0x4bc0d980690d4a)) (q (w 0x9ec135891b0da2 0x29ac14a829904be 0x1882311c68b0dee 0x8d4368812f00d2) (w 0x1bdc12f827704d6 0x1cd435d82270d16 0x20cc4c58b388c43 0x89c3118621052e)))) (q (q (q (w 0xeec086803d0d76 0x120c0968a8f057e 0x107c39a83cb0e6e 0x4b633083db0766) (w 0x152423d898b0b0d 0xf6c54782c7025a 0x23aa096c37d0cc2 0x26c01b825504ee)) (q (w 0x24e407382bf869e 0xc443e7803d0c36 0x161c0e989bd00b2 0x198429d854908f6) (w 0xafa310c12d0e7a 0x24e407387c5042a 0x1cf402c83110f9e 0x32c2cf42bf83a6))) (q (q (w 0xe14026805305e6 0x198415f861b125a 0x21c2065c12d0e7a 0xf438a86bb0726) (w 0x27342a980af0162 0xe2402382f30e6a 0x198430d892d070a 0x1a940d6812d0e7a)) (q (w 0x250c39b42bf8196 0x1784246816d08ae 0x14f42a1854703d2 0x2a6c11380b10e2a) (w 0xf44e489b30d76 0xe3c2a9833b069e 0x1a2c37b873510de 0x1cf4185837d0cc2))))) (q (q (q (q (w 0x6b4310812d0596 0xafc38380cb0d4a 0x7a64de812c8197 0xd3c03489b30da1) (w 0xafc0f4838f0196 0x1984096873d0596 0x32c4e1872e8197 0x7a60dd81ca825b)) (q (w 0xbdc4b885610b3d 0x2a3c16381e91236 0x1cbc412812d07aa 0xf2065c6610196) (w 0xc54547412d89ba 0x32c0f4c3d907ba 0x30454140cb8c82 0x32e06586e4857f))) (q (q (w 0x254a19dc1510b1d 0x3da246c2cb058e 0x97207bc26100a2 0x25020ecc1d900d6) (w 0x167e19e84b70fb2 0x1a4360808b0059 0xb4360461b8ca2 0xec024462180d2)) (q (w 0x1a4360880501ca 0x188430d808f0f6e 0x18c2024c7790ca2 0x1a43608049015e) (w 0x12dc4a040498ca2 0x28ac21586088c37 0x182615282a90636 0x14d206ec0dd1471)))) (q (q (q (w 0x107c318462183ea 0xbbc24489330636 0x161a177c2ef0f32 0x2445b4489831e) (w 0x136436f400d801a 0xb9414281668c47 0xe6a142c1730c22 0x2cca2dbc5b7014a)) (q (w 0x18460b389d1000a 0x267a320c7bf05dd 0xc5c45582ab095e 0x192e5708a308c93) (w 0x1986217813d093d 0x127c236842d13cd 0x6960d2849d12c2 0x198621786610a11))) (q (q (w 0xf6a33bc38d0661 0x190417783b90596 0x1904177867714ee 0xbbc18c8a7a8597) (w 0x265c19842cb8596 0xb2e32082ef0596 0x263a177c0a51011 0x1ab2198c4b311a6)) (q (w 0xf1c1ed4641810a 0xf1e1e38a6e8cef 0x18c22f9c1cd0be5 0xf2c1ec46818796) (w 0x1a3e3d28a3a8d17 0xf5c29489030f85 0x1b2c1c986aa8d3f 0x1f9429a46a5918e)))))) (q (q (q (q (q (w 0x107440484fa8d4f 0x654183867b004a 0x23041738a210c8e 0xbac1e6861d05ca) (w 0x199c298853313ca 0x10b421784f90926 0xf3626d81a511a2 0x14ac54a87cb0d49)) (q (w 0x2d1428480fd0a9a 0x1542c38863037a 0x11c4018059009e 0xc120dec1a30596) (w 0x13ec14281bd06e6 0x11bc26b833f09ba 0x126423684db034a 0x69626c83cd0f22))) (q (q (w 0x3c3fa85290cc1 0xaac2648660850b 0xa143db88fd0012 0x136c4d3830505be) (w 0x14ac5188570850b 0x10bc330849f037a 0x15430887b7001e 0x135c1428059009e)) (q (w 0x69426c84db09ba 0x1f940c2428588c6 0x6f407241858556 0x142443a81690ae2) (w 0x2fc0c2842d093e 0x269c26e84d70202 0x118c26c84db034a 0x2d920b4c2850996)))) (q (q (q (w 0xe9c1aa4185809e 0x1a9c18381fb004a 0x8402a82ab0fca 0xa14265816912e2) (w 0x6940c284db134e 0xc5c4f4402189b2 0x11bc01084fa82d3 0x136c0d289a702d2)) (q (w 0x27d2010c31909b2 0x17c42ac416988c6 0x1df439241858952 0x6f62d8836e834b) (w 0x6dc4f889a90531 0x2a2c20841fb82be 0x154c1254285815e 0x92e384803d0cf2))) (q (q (w 0xa5c14a8ae70456 0x19541428015099e 0x1d5a182c6350db2 0x39c1828a4f0456) (w 0x19541428015146a 0xa1600286d90c6a 0x9fc38585510259 0x2ddc4b987050c6a)) (q (w 0x8ac114824a860b 0xc1414b829515ce 0x1954057825a8453 0x54117856d0c6a) (w 0xa5c14a813d0452 0x8ac11488328457 0x38c17b809a8457 0x8ac31a84030caa))))) (q (q (q (w 0x8ae1148015050a 0x54115826b0c69 0x127a00ac6d90452 0x6bc4f842298856) (w 0x1532115c15704d2 0x7c0cd424b8bba 0x1634195401f833a 0xacc4a942858b02)) (q (w 0x130c32543058556 0x9820b9c17302fa 0x132c2c8417d824a 0x19411c4317820e) (w 0x21d423187888657 0x1dc2032c06515c2 0x204c33143558902 0xf2c231853686e7))) (q (w 0x1afc31681d104fe 0x1af42a986b90a9e 0x72c1ed43a78596 0x100e1e5862c879b) (w 0x1046034802d0d55 0x1b6a215c2eb0601 0x1ad2216c6e50a2a 0x10be35e8553117e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,810744151738220686),(7,98967590600851),(8,21270122686145945190466385291262689327),(10,1753174),(11,1058470171944501387),(13,130868802688602808906743815),(15,8486322025807343861928),(16,1139547611097399488),(22,12550848575),(23,11585037196439035723823),(27,8117486230121823314068),(30,136352395354240),(36,1572927),(48,4505254168279410255556399132841752717999538210),(50,76473450263543670596026540),(51,9335137971074227364009),(52,516155),(57,316949526759176625790363615288),(59,1294399),(60,136349911883901),(62,136352328237113),(65,916112505551912728359462428722),(74,819742003734659211),(75,1089991520709730443),(76,117659959279767),(78,12618090910408166268998),(90,111060809007239),(100,32040297801453765893636102),(101,1982578),(102,981871590655615111),(104,9335169527058481447069),(105,869291496851210408),(108,138554170097787),(110,9335137998014074421417),(111,131957100691567),(119,2028404386284037923462673126735878),(121,91819019944070),(122,94018043199622),(123,6604722601792438943887),(124,124804368777350),(125,138554170359931),(126,92918531571846),(127,95117554827398),(128,99515601338502),(132,34714767716475112885402438281566097306805923577890),(134,138554707230843),(135,2089335797133173826439968242941962),(141,129206576210059),(142,792729753027199111),(145,139104932995265),(147,819750800968704134),(148,467997858884264306003884032134),(149,136905372688577),(150,12953510016),(153,138555110064257),(157,128104850071694),(159,127005405601927),(161,129207180648651),(165,2170465435547780508135207559380998),(169,1135043456143368307),(170,247605539200129040543652315146),(178,837765199746654367),(179,1053937981860438154),(180,1139543212648104124),(182,500916415749506919409726149589796422803490),(184,128452353101016640017219596),(185,626472922447491476327232839853),(190,127005338452103),(194,316949526574718196101484625970),(195,1117010367815032890),(196,132503567728809),(203,1116991675178483832),(210,1135033564565299302),(212,111829918476953285426864178),(213,9150666030585996558510),(222,1932092074401251350),(223,1117021365079818448),(227,136902151151773),(229,1085489020795486384),(232,139103925969053),(233,106114617548957),(235,119309226336310),(236,842273747041968275),(237,132505983975581),(239,837769598330101906),(240,1089971177462849682),(241,1089973376486105234),(244,1769629),(248,1058472370631991435),(249,139102986346675),(253,1085496715766096047),(256,76473708734152178757460168),(260,188022327369750),(263,1139529465061540008),(264,16174997708),(265,1080990361251618863),(266,6752296548333794738314),(267,9335142493367700218065),(268,2596450519886259794987226644168718),(272,138554707361915),(274,16175136944),(276,1085494517749383337),(277,106115422871725),(278,1139516821147631786),(281,1058472370631721099),(283,136351858475181),(284,9335169527061367193780),(286,1121528813870096557),(287,16711917725),(288,9150670554528803823816),(291,11585104750433446281258),(292,11585104750433446281242),(293,1634877041667850302),(294,11585104749883086422042),(296,9335147000265996673211),(298,96768768532615),(304,96218677297287),(311,9334917296341887844520),(320,1139544860908757149),(322,71948258463773234330868351755822088214),(324,129207382007955),(325,103366643605651),(327,117110606110860),(328,1080983764786307162),(329,623996742093014357411377103056),(337,14942313105852063088706),(339,131956228186224),(344,9335174031209676808397),(346,13490184327),(350,69520134529876093897367686),(351,1058448728715944075),(352,119859653337195),(353,851282595832750239),(357,1572993),(362,32039338462675541940060166),(363,1121528813803233497),(369,1058466873409495179),(371,98967590625448),(374,136353402126456),(375,96217938968603),(376,14429708423),(378,73450877460084016599351430),(379,869294244556415123),(380,106115490029747),(382,2039965),(385,1135039063399211201),(386,8671010166568163868876),(393,16980304076),(395,9335174029561348718773),(400,9150454359204419666040),(404,7545972485668694533214476156960818),(405,9335169527061367193785),(407,963870386486886534),(408,74962403921718345767469234),(410,995415378779332754),(413,316949526353321210379183185946),(414,12618117945200271351830),(415,133056612221051),(417,12765845024025569017930),(419,1139543212648112304),(420,14832853150),(425,8670987648568281907338),(426,91277699689437103546294314),(427,886399828804411835974293053487),(428,8634116679520659103952),(429,120407194779787),(430,1117024664687747178),(432,11437814574651831443511),(433,747749033136291575730863915022),(434,188030850195478),(435,16711909593),(436,13355929156955920621615),(437,1540279456911474710),(438,1540279456911376406),(439,1540278906820018198),(441,138555109392513),(442,14942159955973048975366),(444,109413622014098),(457,38690127697123120131727374),(459,15938563403666657337406),(460,12765696388745191374922),(461,12765696388745191374874),(462,12765696388745191309338),(463,12765696388194831515674),(464,9187325328253854843050),(465,138553096355963),(467,136351656714294),(468,136349911883889),(469,76171477090079192823234716),(474,106115422740637),(475,133055605555405),(478,2535600817311215543840439949131810),(479,1693423836756484184),(481,7121294495048122302522),(483,1139547061408899277),(486,132505715474608),(487,15790989451076980924478),(489,302092129818918422061672448022),(497,194620672491619),(498,194621209395299),(499,6936818045460759527558),(501,15705358563),(502,1859799),(503,16242262243),(506,76171182140359338062487722),(513,139103053463606),(515,1121528814138884313),(516,2040028),(517,8892380109248801398926),(518,106115422945461),(520,12214329398),(526,981886983818403975),(527,16711811229),(528,2535600816102142132265419658395682),(530,9150639005139001606187),(531,38689869474234035106930714),(533,121509995192518),(534,133055538266235),(535,931005871429744064899861381174),(542,111063963394207),(544,117658214146137),(545,13577348635934797389872),(557,788217355763269766),(558,136353804845256),(563,1135039062123438192),(564,136355549249665),(565,842273747645841542),(568,1802455),(569,139103053750487),(570,76171181924159614625366172),(578,15772385499),(580,91280319343272200707031054),(582,129207314882761),(599,1121528814205984976),(600,128655343706227),(607,1080962878159519856),(608,111829881506892948957519927),(614,9150670557277515866320),(615,106115154485405),(616,1058449279075877039),(618,842269349062525062),(631,1080990366889271354),(632,8855473083357954695207),(635,9298244509318241558704),(638,8633913996085943459883),(657,37783396492997435614281784),(658,316949526353118546747019640854),(662,134706416558269),(670,316949526759163106193643593778),(673,1860057023036375102),(675,316949526759190140437536423992),(677,1945625415956414526),(678,1909596618937450558),(682,122407096840672632358789126),(683,1035945575596540038),(684,1891582220427968574),(685,14794739135668052885538),(686,105565599522931),(687,9150670557827942711496),(688,13288857739),(689,117659959279639),(690,2810167),(691,3547451),(692,16174891206),(693,1873567821918486590),(694,98967926169768),(695,316949526574718196101484789822),(696,133056611958907),(697,139104530284753),(698,3350845),(699,80273610948675),(700,1927611017446932542),(703,4722911482202070597687),(704,3547439),(705,842260551895695494),(706,1139543762806513837),(707,11677450286),(708,842273747041992851),(710,3547447),(711,38690127728650516680753178),(715,2842939),(716,38689869460746876463071270),(717,36876702132791713634910270),(718,1035908187906162790),(719,316950433453550337364362461206),(720,626471413208682846405227020459),(721,15052993570294320398402),(722,1139539913509396685),(723,1080944184179867760),(724,3383639),(726,3449175),(728,3514711),(730,3383643),(731,15385282682492392530002),(732,38690127728651067040546842),(734,3514715),(735,1116972981198831736),(736,316950433490448339558178979902),(737,133056612008059),(740,12483674158),(741,37783396492997435882717244),(742,3449191),(743,38690127728651067040612378),(744,114360954577031),(746,9298212957725321977899),(747,4722848401019082522671),(748,131954280636463),(749,4612194984014522073136),(750,3481963),(751,111228259737963051740880976),(753,316949526353118542348436193318),(754,2596457951153752811172501603975230),(755,119859653853307),(756,1080983769819603056),(757,316949526759163115541237317688),(758,100615985512595),(759,16712081522),(760,3449203),(761,2616715591679679256470698315931670),(763,623994626214584623076549796009),(765,136905372704987),(768,128658297061487),(769,1745104),(770,9187347845152077373612),(771,9298239976027773534337),(772,9335169526511544410281),(774,76171514195240371220742273),(775,581900130816564151434351984796),(777,1139516821147680944),(778,8855491099955487432747),(779,129207314850002),(780,869297544366366874),(781,113643749973274493660618808),(783,626472622208528154501192302766),(784,1139544860908789941),(785,16711680102),(788,85771705991302),(800,105565330792471),(804,9187564045975697408212),(805,8929070911222122463402),(812,9298240006267967250602),(821,9335133471323024957615),(823,837749804301860922),(825,12953493680),(826,16980582608),(827,16980246733),(830,981883686357368922),(832,16980353216),(834,98968060395688),(835,9335137990317962666160),(836,896312544523829383),(837,16980312221),(838,66196178839760622492696714),(839,16980517080),(840,1135006073687965820),(845,1080966169043017775),(846,824246153319178382),(847,9335156015712393953488),(848,12282224775),(849,1035945572442398854),(894,119859250970747),(906,133055538217083),(925,105564794134577),(926,14832836817),(927,579425459663930105698895085702),(928,963870386486984850),(929,131956831797359),(930,3383655),(931,2548015),(933,14698545309),(938,38690090808156165465628710),(943,3481959),(947,119311240405195),(950,138554706968699),(951,1058448728514674830),(955,133055537987707),(957,128657491705979),(959,11142315338119512449038),(960,1094477525801844870),(961,968374535870169230),(967,1080969475833340072),(969,111610900070490),(971,132504104665263),(972,1974488),(973,11745353882),(978,16175005897),(979,3449143),(981,65893320073950822432620682),(983,981886985562972214),(984,9335137998015349399721),(986,1134987379708313724),(987,105562915291270),(989,14832853201),(990,9334921798841533825192),(991,2072792),(992,127008023118026),(993,16980353224),(994,87421711663243),(997,3481903),(999,1736913),(1002,76473450479738993033724076),(1003,129207784546474),(1005,9150639029324163661929),(1009,139101174358189),(1011,3416445),(1012,729169),(1013,10671571083),(1014,12550660235),(1016,96768768688287),(1019,96217939001483),(1020,1058466321573306507),(1021,986391133402873998),(1022,105563787772047),(1023,9335169527061702738093),(1026,864793943463911558),(1028,96217939001494),(1030,9298244509318174482601),(1031,139104395960529),(1032,111063963394187),(1034,995410427218198640),(1036,15532653963203970646054),(1039,136355616833736),(1040,1035934029516808294),(1041,13758750879),(1044,1053968769527734371),(1045,121510599254173),(1047,131957100101743),(1048,1040432130981970062),(1049,1116998823077920948),(1050,1058470170803527855),(1052,1053929181941653603),(1054,9150670557827942449320),(1058,3481969),(1059,131957100232815),(1060,138553096478876),(1061,102815008792726),(1066,127007552815239),(1067,6715331001493094449206),(1068,8634058120078233428106),(1069,1053962172860842122),(1070,3383667),(1071,9298244509318241452204),(1072,76171219020309195453202601),(1074,8486484158686758821927),(1078,1135039612953878729),(1079,16644751565),(1082,102816753819802),(1084,8670987639219748421766),(1085,127008023068814),(1087,76171255918323485374070989),(1088,3416435),(1091,10671595659),(1093,8053997654),(1096,111225787599531549741875280),(1097,128657693171867),(1098,1745107),(1099,1819518574713471015),(1101,114359343890567),(1102,1053944579265749130),(1105,8633913992245169733770),(1106,129207314366606),(1108,93695551328666912121282582),(1109,16174973137),(1110,111829918476942290041921591),(1112,108202919603130169624551471),(1113,16242229475),(1114,10671538311),(1116,129207314727054),(1117,247607957310063223079140941863),(1118,8892375600151817486536),(1124,1139544862318485724),(1125,91279175645139630714904618),(1126,111830139837875022511693879),(1127,13208413754460270772294),(1128,2040035),(1129,1859767),(1131,14832853192),(1133,1117027414004408500),(1135,87421577486478),(1137,11437499272096421175318),(1138,103915594293390),(1139,96218677321870),(1140,8633918497494601515146),(1141,869293696008708238),(1142,8633913992245169840270),(1145,3416427),(1146,111830139842387969061642295),(1147,1094495670428672202),(1148,91819892392071),(1151,130304208887976),(1152,824252750724522122),(1153,1085497268072218825),(1154,1139544860908855483),(1156,118210050646163),(1158,132506722140336),(1160,1794264),(1161,16175038680),(1163,87421241475118),(1164,129207314825370),(1166,1080992016627073198),(1167,12618090910408166268950),(1169,11208482951),(1170,121510599155912),(1174,14564384972),(1176,869293696008708231),(1177,16711885004),(1178,121510599196814),(1179,14430109900),(1180,10671513742),(1181,12953518253),(1182,1802441),(1183,121510196502728),(1185,139104060383445),(1187,9150454358654328373421),(1188,986391134678106271),(1191,963886330949066886),(1192,16980336848),(1193,129207314809030),(1194,139104597270716),(1196,1135037413930541228),(1197,986391685037965471),(1198,1053939631262097546),(1201,9298244509318241820880),(1203,139103993348301),(1207,139101174431901),(1209,132504104657065),(1214,1080970025790455976),(1221,114362498277535),(1224,109412078436487),(1225,139104597115068),(1228,1704078),(1231,1058472370632261837),(1232,1058472370632294600),(1234,1802329),(1237,102266258841655),(1238,1139544312226996437),(1240,139104530301141),(1243,12953518141),(1245,1117024664621293736),(1246,16711885009),(1248,1053962173532438726),(1249,1974492),(1250,9335151511563212128465),(1254,8117522242974917017740),(1256,1053937981860438159),(1257,1139543212648267957),(1259,130305752514731),(1262,9150679556230366208202),(1263,12953550905),(1264,98967590600860),(1265,12952477745),(1273,132504104689837),(1277,14832836750),(1278,8486322025257252274310),(1280,1040437628540108969),(1282,124806650757288),(1283,73146911988722182323912850),(1284,8929066404872709161106),(1285,1139543212648243401),(1286,134703127953589),(1287,8929215044004330766538),(1288,1090000317138518221),(1289,9298249016208954138736),(1290,16175038676),(1294,1058452027854921882),(1295,16175038679),(1297,139104396075209),(1301,1085496718383546573),(1302,9335169527061300076717),(1303,1139544862318485692),(1304,8929070911221921120426),(1305,8929215044004532109524),(1308,1139543212648366292),(1310,1094478076094881962),(1311,1139544862049927341),(1314,76171255940846431783051478),(1315,120960977551507),(1316,1121502422705234089),(1317,1035947225669828810),(1318,129207314882773),(1325,127007553306825),(1327,1094495119531794579),(1329,129206576586950),(1330,1139543212648243404),(1333,106115221594269),(1337,130306356682952),(1339,1139543211507392713),(1342,8929066404873044705419),(1344,1062978718233125003),(1347,810744701695393960),(1348,7121294492848293650486),(1350,1058448728716075162),(1351,14832697501),(1352,102816485294234),(1354,103366643761299),(1356,11437499272096421175334),(1357,8117486213078185050250),(1358,819754099772031030),(1359,132504708784326),(1361,103366643671194),(1363,98967590600862),(1365,98416425255046),(1368,1117010367546597430),(1369,113643749955257346237980728),(1370,788210208669253766),(1371,118208171458695),(1372,136902151110825),(1375,76473487157030168680571050),(1379,1035926881885814886),(1382,117659959222411),(1384,2072825),(1385,127007552954503),(1391,1035920284480430230),(1392,102816753819818),(1393,101716571013289),(1394,6862977020473640075402),(1398,819742553758810166),(1399,118208171581587),(1402,112712559599764),(1403,9187532497135450030186),(1406,1117021357562339383),(1409,623994626140594960057253593254),(1410,129207314808974),(1411,132505916866772),(1412,711651764051501194),(1413,138550948642939),(1418,96768768655499),(1419,100615985537171),(1421,15503442034),(1422,8892199938323725557814),(1423,14698127514),(1425,7822360836893427728552),(1427,16711811276),(1428,1121502422302629942),(1429,869298644146520118),(1431,87421711728787),(1432,4746653365566915317808303602483334),(1434,105563787845771),(1436,131953543487662),(1439,8375664084311025746090),(1440,1053941280395296874),(1446,136905372475561),(1449,8634112112688173015079),(1453,123617129618052973334986786),(1456,128452869835063674763231274),(1457,129207314808967),(1459,132506923524231),(1461,132506923409578),(1465,66498447197165125025235101),(1466,126458535788749),(1471,16712081628),(1474,136902151209141),(1482,11437526295343385591830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5c14a813d0ad9 0x125c09d89ba8987 0x1a32265c4d9082a 0x1ca27cc059018a) (w 0x87435e83a71562 0x1ae453581c70d6a 0x24c43d780cf0996 0x1ab40af844d036e)) (q (w 0x98418484f910b2 0x9412a85d10822 0x1402c80910046 0x164073879b000e) (w 0x27f420981a0874f 0xe9c576441380b2 0x17021d3c05901ca 0xb2a27cc50b096e))) (q (q (w 0xe1c10044fb9276 0x137401e80488403 0x9b414b403d8a7e 0x92e12584448a53) (w 0x58e15f8163140d 0x20f215fc1d50985 0x163a295c10308de 0x15944714533839a)) (q (w 0xdfc042836d0adb 0x19cc3358b388b1f 0x192c09e88fe8b23 0xa5c14a85910656) (w 0x2994010432b84da 0x164623286488043 0x17063b683b90e29 0x1f0a308c8b30c3d)))) (q (q (q (w 0xb7400b461d9446 0x16941f68a0e802f 0x130a1f6c2a905b6 0x9d412d896f10ea) (w 0x4dc3b7461f815e 0x130a09bc15f033a 0x18da323c29503de 0x43438a842d0c3e)) (q (w 0x4363bb80cb0a2a 0x1a12216c73d0395 0xf840c2461f8362 0x19260af8450830b) (w 0x9455a87c50c5d 0x1643cd80e700d6 0xdb2330c069087a 0x198403b436d810a))) (q (q (w 0xb2330c1ff005a 0x248c337466783fe 0x19ee03482e10cf3 0x39c02080230cdd) (w 0x1a3602c80690f36 0x33c535827716e5 0x227416e82d90f36 0x6bc34681a10086)) (q (w 0xb66024805911d6 0x1a3602c88df0f35 0xb6602c893905b1 0x1b2c20c81c70da5) (w 0xc2c2478417082a 0x113442280250ba2 0xe740d085bb01ce 0x1b1c067866f0cf6))))) (q (q (q (q (w 0x2941d280411126 0xb641d9868d0f36 0x68c0db88eb0d9e 0x1242a485450a7e) (w 0x33e03482d300b2 0x10c0cf80690cf1 0x1a3402c80cf033a 0x10e03b86610cce)) (q (w 0xa34021802d0d29 0x1042021c06903fe 0x20c201ec043007a 0x24c10a81f102c2) (w 0x14351404380b2 0xc241748306819f 0x12fc2a9819683e3 0x34626780d0842b))) (q (q (w 0x18fc09984e30752 0x4b409984e301a2 0x153c34840d189ba 0x133c174c19705b3) (w 0x72c49281b91092 0x1e641ed8a4b0526 0x1374273812d0632 0x3444b980d109d2)) (q (w 0xa4e53b87c28397 0xc643df895107b6 0x34606881cb074b 0x72e13382d90641) (w 0x1b6437280830db5 0x20e08686e10dbe 0x1b7c37285c30309 0x2afa0c2c2cb0dc2)))) (q (q (q (w 0x9b42e142d9820e 0x4b2190c5710442 0x28ca096c5c30a72 0xf644a8834d042e) (w 0xd3614580e8842f 0x28341d4c4c31461 0x4b41908221120a 0x15c406585130dc2)) (q (w 0x4b6110833f0772 0x1b82110c26d0c61 0xcc2190c6c10a36 0x4b4262832d070a) (w 0xaaa196c77b01b2 0x4b4196876713ba 0x1dec1dc83d9127a 0xac4499432d81b2))) (q (q (w 0x4b41dc83d9065a 0x1dec4a8877b01b2 0x2ec12c42b181b2 0x29ca110c22104ea) (w 0x24f44aa8537098a 0x254409682210772 0xb0437042218562 0x6dc33542218442)) (q (w 0x96401f895d0986 0x884136822d052e 0x31431242218562 0x18f213ac2590176) (w 0x143432242c184d6 0xac413582210582 0xac411080fb04ea 0x3ec11086e881f7)))))) (q (q (q (q (q (w 0x88428686e08443 0xaa451540fb81f6 0x9d606085828443 0xb2a158c60d0595) (w 0xa341aa412b8256 0xcb628a83d28583 0xe8219fc54f0c35 0x9b40e5435589ba)) (q (w 0xe862d2887e8397 0x8621e9c3190999 0xa9412042198902 0x12fe0a285f68483) (w 0xd5a262c54f0b3d 0x41c032435788fa 0x1336113858e80cb 0x5ca010c1230041))) (q (q (w 0x164598417382f2 0x144e2a885e4899f 0x58a008c5530021 0x1240c241638016) (w 0x6760af819c830b 0xb2a158c2b10265 0x154c03941cb8396 0x866146821880e7)) (q (w 0x144a27cc54f09f1 0x11ec008451388ee 0x8061c482008023 0x1b0a0c2c6010309) (w 0x191228ac6f30a36 0xeec321451b8776 0x1c5c2a787188a8b 0x6bc47282968ae3)))) (q (q (q (w 0xa5c0c0849c8b07 0x1e432241818372 0x1b4c2a786d480f3 0x1b3c2a986d28b1f) (w 0x19142a8863e8b3f 0x16ee06886308b4b 0x1afa2e1c0d10ca1 0x89c2a345d18a1e)) (q (w 0x14c651f85308a8f 0x198a0acc159003d 0x12622f2c65b1566 0x20ca24ec49d0282) (w 0x174443245f784fe 0xa022e8c1a5022a 0x6d430f4281898e 0x3de07b81a08c1b))) (q (q (w 0x64031803305a9 0x1f3c3dd88f68033 0x22a2019c95305ba 0x3a4356807d0102) (w 0x1eda031c0490f06 0x228a16ac0c3017e 0x30c01180251172 0x39407380c505aa)) (q (w 0x165c12642d580b2 0x93619281cd073e 0xdfc03983190dc5 0x1b7c26b86e700fa) (w 0x179c12686e509be 0x1dbc36c81470d82 0x1edc01180910342 0x10f4183856105a6))))) (q (q (q (q (w 0x1a3416a86db0092 0x10c35680e5014a 0x1eda021c05901ce 0x1a340218025166a) (w 0x10e02c80e701ca 0x936106856506dd 0x1b7a19dc47f0675 0x126a1b7c6e308f2)) (q (w 0x1640ce87f113ae 0x11340c984ca8acb 0x68420784508327 0x10f42b284950326) (w 0x64e02c898b0816 0x234408683a11265 0xfb21d0c4db025a 0x4b4086876d0782))) (q (q (w 0xe842e083d88783 0x1b0428b86e48743 0x1ba2205c0d107db 0x1cf445e45658a22) (w 0x1444322434b8696 0x135c1d045978c5e 0x1b4c28e87168743 0xc942bf45c18742)) (q (w 0x1f0c16387be8c37 0xc544c586248c3f 0x187c1d287430f86 0x125c21a461f8796) (w 0x1442d4435859a 0x1b3c23b86cc8cc3 0x10d621a83dc8ccf 0x2242337c68107b1)))) (q (q (q (w 0x5442dc467988b2 0x8a60dd82288cf7 0x372348c0d10bed 0x1a4206ec4631362) (w 0x166c31d469583f2 0xf62351c63f0c86 0x14c408384dd11b6 0x15642f880828d4b)) (q (w 0x43406882cb09d2 0x5dc12b81c3007a 0x139c30f83b904e6 0x137411c40838d4a) (w 0x20e13981070106 0x138c04184dd1459 0x5de1bf86628107 0x89c11cc5bb0c59))) (q (q (w 0x16ee0fc862084e7 0x14ec15781190809 0x96415f825a8233 0xafe117840c84b3) (w 0x188609681d501f5 0x4c609a81310801 0x1b2a09ac2a90b21 0x19822c8c6cd07c2)) (q (w 0x1640d089fd004e 0x1a960a882c08cc3 0x1236526848d0555 0x2462353ca8f07b5) (w 0x1aa63fe8333017e 0x2a322b2c5650d81 0x1aa432846b18f02 0x17ac1af820a8d53))))))) (q (q (q (q (q (q (w 0x10041f285c716b6 0x152c2c6854d0ebe 0x4b406288a486bf 0xb2c1cb854b0db6) (w 0x18a1cbc6e50092 0x18e27286df09b6 0x177c1d983d30dc5 0xb94169830b073a)) (q (w 0xc2418385bd108a 0xae41e7854d03e2 0x31440286db021a 0x163403180a50182) (w 0x1b9c02482cb072e 0x60c27086e509b6 0x18e27286df0902 0x18e03189090ff9))) (q (q (w 0x152c2c6807d1531 0x194403186c107da 0x1241658481022a 0x1ab427286df09b6) (w 0x18e27086e509d2 0x16e20f8c2671479 0x204215cc5cf1176 0x7340d4439785c2)) (q (w 0x1a84328439d896e 0x1c00280d10f6e 0x10dc167879887a7 0x54c2f243e58866) (w 0x10ce2d8836a87db 0x78a2e3c01d1135 0x12720f1c21b09c6 0x25a10dc9ad1156)))) (q (q (q (w 0x76407c409789d2 0x1bc07a41d988aa 0x25c0ec82530762 0x4b408682dd07a6) (w 0x3d40ec449d89c6 0x4b408682dd07a6 0x1fe424e828b09c6 0x138c086812d093a)) (q (w 0x3e4063858883b3 0xeec143428b88aa 0x4a4469844f0a5e 0x56c06883af07ce) (w 0x76404b828b02be 0x4b41e9810d05ba 0x31c3db412989c6 0x138c08680970252))) (q (q (w 0x138c20583d301a2 0x31e1708a80812f 0x1ae037806b1231 0x14600280510579) (w 0x18b2094c1050f1d 0x98c31880d116b6 0x76631386390c5e 0xb8c0af817d0c51)) (q (w 0x10840f3806084c7 0x154c2798ab30846 0x18623084b70a16 0x7ac0ec823b04c9) (w 0x168c151857500c2 0x13e42f8846108be 0x189c31c85590b96 0x12dc28985530c66))))) (q (q (q (q (w 0x1f3c18240618a16 0xf7c253831f0c2e 0x76625183b7148a 0x12dc2a9827309e9) (w 0x27400c839a83cf 0x6a41928399123e 0x189c31a81d90c6e 0x148422f84e50c7a)) (q (w 0x16d442e85430fce 0x79c2fe85ff0b52 0x147c2a984830d46 0x142c32184b70a26) (w 0x11e4272863a8033 0x643218441013b 0xe0c1c080608353 0x640d485430bfa))) (q (q (w 0x66321850b0aa6 0x190c13989a50a45 0xcfa030c0190766 0x76431b41a984e6) (w 0x12dc285851f073a 0x17f40d441d98c6a 0x8e431a81d910ba 0x11e431d84830c5e)) (q (w 0x11420d4c4770c7a 0x12dc30d41d987ea 0x291c13141e78c5a 0x139c0f386370f26) (w 0x18f404e86350352 0x11e423b862b0c76 0x641d9806108f6 0x17ca00cc6430aa6)))) (q (q (q (w 0x2342df4061864a 0x26ac208409d8122 0x27cc42f402d805a 0x27cc0a28a868353) (w 0x6a60d482990ce6 0x13420f3c4470829 0x7ae0af81d90cb2 0x8e609689190219)) (q (w 0x1862131cb850985 0x97c4ef42658176 0xa1e2fd8b7e84e7 0x1e6200bc01706a5) (w 0x1134265428b879a 0x4940be88550612 0xa8e02b813f0576 0x1dba15ec0ad0fed))) (q (q (w 0xdb2170c023003a 0x1a1c46442e386fe 0xcfe49a83dc860b 0x5a21a9c3191331) (w 0x20c16c4169868e 0xacc54f408382ae 0xdb621681da868f 0x217a1c0c5d90efd)) (q (w 0x3440db84f7128e 0x282c4a1838e8707 0x137c065439988c6 0x2b405580f48737) (w 0x7c426385a0873b 0x6dc0d981af0f7a 0x1ef21e6c26d0a52 0xa5c0db81b30cd6)))))) (q (q (q (q (q (w 0x55c16c43e784da 0xb6606883cd07ce 0xa5414b81731065 0x5ce083826d01a2) (w 0x9b406884d70751 0x95a17cc26d05f2 0xbe613682f904c6 0x9b40d5c0d10355)) (q (w 0x20ca1d4c2f905b2 0x3441d4829500ca 0x19617c82d904da 0x77c03880750759) (w 0x1dec07d83b903e6 0xf14455841e80e3 0x1c9c5bf863d00eb 0x1a3c2398a1e83bf))) (q (q (w 0x153c1d285d483e7 0x1c9c0c181df084a 0xbe603282ca85b3 0x27cc5a08af70819) (w 0x1cb42a7872b169a 0xb2c39382d905f2 0x120c568835c85b3 0xb6616c85510e5a)) (q (w 0xb640a883a50b3d 0x5cc3de42f995a2 0xa5c32581d5027a 0xbe4136822d052a) (w 0x5ce0a382cb01a2 0x24b450f83c900f1 0x1e60b983890266 0xb2c1338ae10529)))) (q (q (q (w 0x6ec25f829883ab 0x4cc4f981d505d2 0xa1217cc3d50596 0x247c2d985ab0b6e) (w 0x454095867d064a 0x2c742578ac7010a 0x14ec29c85ef169a 0xecc16580d10a7e)) (q (w 0x256413585a50346 0xdf414c84fb052a 0xbe41ea82cb002a 0x140c0a3817300f2) (w 0xafc0a3817305f2 0x5cc0a382cb05f2 0xba40dd88608257 0xa16165813313e6))) (q (q (w 0x16c448f82d70cf9 0x2b1c08a820b0b16 0x27cc54e84d9010a 0xb2c068853f0bde) (w 0x36c2d242d786fa 0xa5c0bd8a9500fe 0x8c416b860704d2 0x75410e82850716)) (q (w 0xb2c03c80150256 0x169203cc14702e6 0x9ac0b9812b1386 0x1e61658079052a) (w 0xa6429684350a11 0x1e6203fc2cb052a 0x136c00a40db80f2 0x41c13483548257))))) (q (q (q (q (w 0x14b40a0850883ab 0xac414c829500fe 0x4cc16584d903aa 0x1afc2a886b880ff) (w 0xf620eac2cb01a2 0x4cc26b814700fe 0x1e60b9807901b6 0x247c06dc37d0f31)) (q (w 0x174a142c58b0b62 0xac08c82af0036 0x88c0e7814b0096 0xa14105820d043e) (w 0x1b0c364853f010a 0xa1c363811502a2 0x544365858f0bde 0x17bc26c85910256))) (q (q (w 0x17542c785510d9e 0x3440b9807909fa 0x6e16c81510596 0xae35f854f0d79) (w 0xb2a025c0d11065 0x3440154079852e 0x278c54c402b8596 0x164c3e587a70582)) (q (w 0x14e40e682470b2a 0x32a08cc1150596 0x8dc430412b89ae 0x52e16580d1046a) (w 0x17bc11881191655 0x97c00d80d10296 0xf0a08cc1f50596 0x7d408c858f0462)))) (q (q (q (w 0x46616582990596 0x27820a5c42d16fd 0x99c134826b0462 0x5ce16581190532) (w 0xa640b988610395 0x466165811904d2 0x5ce392854f0e45 0x190a0a5c14b0f31)) (q (w 0x72e16582e904ee 0x20340e5827b0c85 0x153c08c81730596 0xc6414541cb8296) (w 0x9dc13d82e8839f 0x5cc40681cb0c8a 0x1e416581190296 0x2b1c11788208233))) (q (q (w 0x136408c81b90376 0x2ca458e414b8596 0x34408c814b022a 0xab42b441cb8596) (w 0xf84222840505a6 0x15ec47985ef0a72 0x14fc0c5857d0b9a 0x72c0ef814b0a76)) (q (w 0x6c08c81a30906 0xf944b183da8037 0x138400a414b8632 0x6ec0a541cb8196) (w 0x46600d82cb0232 0xaac46b835910dd 0x21b418c860307b6 0x6e1d2801b0232)))))))) (q (q (q (q (q (q (q (w 0x278208cc4a309d5 0x52e13f827d04f2 0x7520efc5510e25 0x74423441f5810a) (w 0xb2c506821483a3 0x2b440e882ca843f 0x9e410a41d18036 0x134a111c2cb04fa)) (q (w 0xf6428483c509ae 0x26f416582990282 0x71c0c1897d083e 0xb2c00d81d10266) (w 0x5ec14787ce8463 0xac413d841f052e 0x74409982cb0462 0x6c0e885a50036))) (q (q (w 0x5ee49c87aa8037 0x74636785510da9 0x225a0efc1df0e31 0x2a4053814906ea) (w 0x92412388ad0226 0x159c440825f041a 0x3c415082950b1a 0xcb410e85b30b56)) (q (w 0x14fc29c8061123e 0xf62030c1cd0596 0x1841be85a5047e 0x77c09581f503aa) (w 0xb2c280891c80c3 0xac428440a78306 0x1fc3e7815b06a2 0x6c05383d907ba)))) (q (q (q (w 0xe2c1c689a080ff 0x136400d84db00fe 0x5403081d109ae 0x1692030cad109b6) (w 0x18456884090776 0x1e6427f840680c3 0x18600d806100ff 0x344174823509f5)) (q (w 0x36c1b540a78596 0x212422e40a98266 0x101415683190066 0x2a418f84b307be) (w 0x137c270888b02e6 0x7f42c781cd0196 0x89c14a8a6b04ce 0x83410581c3043a))) (q (q (w 0xb2c099801b0a7e 0x1e9c030853b0056 0x842019c5cd0b5a 0x13940998a1f0482) (w 0x15f40198085002a 0xd4a019c0610056 0x68c019818f008e 0xb2c29f853b0ce6)) (q (w 0x1e2019c0610266 0x274a054c2cb04f2 0xcc06dc01b0c3a 0xcc05481831672) (w 0x240c272838e8067 0x2a603083dd0c06 0x3c618e8a8f0c89 0x4540b9854f0152))))) (q (q (q (q (w 0x1912054c0610056 0x22ac1ec834f006e 0xf6c2a781070636 0x9dc32240a98152) (w 0x2a6165854f0152 0xf6c0adc4950ce5 0xa2a0e8c0a90596 0x11720eac4910926)) (q (w 0x19cc24a83dd058e 0x77e165841509ca 0x7342c7826704ad 0x7d601582cb0386) (w 0x7d4196851b0ae1 0x24dc1be8015010a 0x32c030802b07ba 0x77c1ef844901e2))) (q (q (w 0x11940e884df03aa 0x6c085854f0152 0xcc015811502e6 0x15c2054c0db00c2) (w 0x2140fa832d0a8a 0xf7449b837d002a 0xb2a078c02b07b6 0x77c1ef80f102b6)) (q (w 0xac08a81730216 0x18406d80a90066 0x3c60ea801b08ca 0x3c422481d503bd) (w 0x4540b9801b0216 0x36c03080330056 0xac08a81730736 0x3c606d80610066)))) (q (q (q (w 0xb2c339849705d9 0x4540b9842900c2 0x1262015c0610056 0xcc06d802b0632) (w 0x11a2015c0a901e2 0x87c019c5350796 0xac0998223020e 0x88c419402b80c2)) (q (w 0xb2c06880610056 0x28143de87d48153 0x36e00d81830596 0x36c0dc827d02d1) (w 0xac00d82cb0152 0x2a427d82e88153 0xb2c068802b046a 0x6ec0e7402b80c2))) (q (q (w 0x184099802b0596 0x36e0c181aa8153 0x6c01580a90f62 0x11a2078c0610596) (w 0xb2c3d880f104fe 0x2a4015801b00c2 0x11a434882ca81e3 0x18401581050152)) (q (w 0x374136861082b7 0x56c0dd860902d2 0x18401580a901e2 0x6e00d81830596) (w 0x85414a81f90065 0x1e40db81af0366 0xb2c29f801b0b0e 0x83c09183168057)))))) (q (q (q (q (q (w 0x6c2c3802b1492 0xb2a019c2cb0a7e 0x14fc00d85870fc6 0xe34283899280c3) (w 0xac03082950066 0xbec33a40338596 0x281447582e708aa 0xac524822f0c0a)) (q (w 0x14fc00d85870596 0x1f8c16582950066 0xb2c29f801b0b0e 0x161c0d989e08057) (w 0x9fc13e853f0036 0xce165802b04f2 0x186165814b0055 0xb2c03080331571))) (q (q (w 0xb2c019829880c3 0x6c543858680f3 0xac13c827d0a7e 0x19c23440a98596) (w 0xac136827f00f2 0x161c01980610152 0xae165853f0036 0x6c2c387970265)) (q (w 0xce01582cb0a7e 0xe741b6807b01a9 0x34402983ab01ea 0x67c581890d15c6) (w 0x40c1c18221008a 0xcc0a28139162a 0x14fc00d8587036e 0xdcc01581330596)))) (q (q (q (w 0x19cc05340338056 0x161c0158133036e 0xcc165853f0036 0xac453585a48067) (w 0x6dc0d981af0c0e 0xb2c29f801b0b0e 0xac2d240618056 0x161c14c82b103a6)) (q (w 0xac165853f0036 0x7a033c0610057 0xa5c5a68605047a 0xcc16580d10532) (w 0x6c2c3806700c2 0x5d4302401f8a7e 0x7c0198299052e 0x6c2c382cb036e))) (q (q (w 0x6e030802b0a7e 0x1c9a00fc02510b5 0x232c07240258fb6 0x32a015c2970346) (w 0x1384065403389c6 0x19e25980ca80c3 0x32a03cc3e90195 0x128c1f7407b8f02)) (q (w 0x2a625181e0814f 0x13ca078c4a30671 0x128c19b41238036 0x4e619980ca8267) (w 0x122a0a5c01b0a4d 0x774065415b8036 0x6e600d848e82e7 0x14920e8c4a31165))))) (q (q (q (q (w 0x6c29e41d38036 0x7764d880ca83ab 0x152a0efc01b0a85 0x6c2ac41e18036) (w 0x7f600d856a83eb 0x1532107c01b0af1 0x6c2bf42118036 0x87e00d83ce842b)) (q (w 0x32a110c4a3141d 0x128c508422394be 0x8c612880ca845f 0x166211bc4a314f9) (w 0x6c2b7423d8036 0x94625187fe847f 0x1d52142c4a31425 0x6c2eb42b18036))) (q (q (w 0xb5e25183b68597 0xefa16cc01b0bc5 0x6c1c942e78036 0xbb600d85b885d3) (w 0x1db217cc01b084d 0x128c2c243178946 0xc7e00d85ea863b 0x32a10cc01b0431)) (q (w 0x128c1e342f585ea 0xcce2518a30865b 0xcaa198c3310195 0x6c299432b8946) (w 0x92e00d824a866f 0x6120b1c4a302c5 0x128c50441858946 0x85e25182168673)))) (q (q (q (w 0x4b2086c4a30219 0x128c1e0412d8946 0x37606e80ca86a3 0x32a140c2810195) (w 0x6c19d425984b2 0xd4e00d85468677 0x32a1aac01b0c35 0x7c4065421b8436)) (q (w 0xd6600d867a83e3 0x32a15cc01b0571 0x6c1f6435d8d52 0xdce35880ca86db) (w 0x8e2065c5730195 0x6c1af42398946 0x20e25180828037 0x2ada1afc73b0911))) (q (q (w 0x6dc0d4438380a6 0xe0c13a879a8353 0x1340b089fc84eb 0xf845b0404d800a) (w 0x11fc2c341618422 0xa4438843838a92 0x1b2c1ab86aa8523 0xd5c356438b8d9a)) (q (w 0xcea1abc6df0dc2 0x51c125433b839a 0xaac17989cc871f 0xd3c5668a9a85e7) (w 0x38c17982a9070a 0x2c41dd893d07b6 0x5fc01a80448727 0xd606a80d701c2))))))) (q (q (q (q (q (q (w 0x20401a88b510ad 0x87c19285b106d6 0xaa41c2834f002a 0x1acc20881d706fa) (w 0xd6326862d0726 0x35648f85ad03e9 0xd61ed80350f9d 0x172c10e89b700f9)) (q (w 0x107c35f86bd0a46 0xd41d9873d0796 0x18b420881d706fa 0x14d42838694806b) (w 0x25bc201827f07b2 0x10ba06bc62d0d5a 0xa62070c5fd0736 0x18b414b8a890312))) (q (q (w 0xdf4070417f8d5a 0x5fc35c81df006a 0xa64544821d1572 0x1ab40eb8411052e) (w 0x19341c986b30a1e 0x38606b86bf0c5a 0xc3c2f083bd02b5 0x166c008841903be)) (q (w 0x6cc349839b0d6a 0x1af44198a89025e 0xdf420886af0cd2 0x1acc287803503ae) (w 0x1afc316864d0726 0x2c7435c81a301ae 0x107a008c6ad01c2 0x463168011137a)))) (q (q (q (w 0x4600881e90c59 0x1ab2070c277052d 0x2c8a0adc0110ce6 0xf641ee83c5074e) (w 0x18b40ad8107020a 0xd632680350022 0x19c24c84470601 0xb3c16383350662)) (q (w 0x6ac59187a5126e 0xdc54783c5074e 0x7e40fb8af505ee 0x9dc0e38a6b03de) (w 0x4408381050c5a 0x1ab201ac6ad006a 0x44316803501c2 0xd60588b1e8023))) (q (q (w 0x46326862d0022 0x2a3c1e48315126d 0x9ac12c403788e2 0x5e41cd852a80cf) (w 0x4ac23783b90a6e 0x41605282f881c3 0x14c428284c9160d 0x22ac250415b8772)) (q (w 0x14c40bc84c902b6 0x56e23783b90a6e 0x18c20bcc4b50245 0x56c1288283063a) (w 0x11c17440e181c2 0x203c14983dc82b7 0x386070846f0a6e 0x384141827d0c61))))) (q (q (q (q (w 0x1cc05081d281c3 0x89c3178069039a 0x18ec30f86430656 0x7cc27284db0c7e) (w 0x43434080d101ae 0x352050c3cb0772 0x28e04281d30146 0x89c06ac4d90c85)) (q (w 0x16c419e80d482ff 0x187c0bf88e30b16 0x18bc03481cd0146 0x28400a8065010a) (w 0x1a0408680d101ae 0x2861e583b90c6e 0x238a051c4b70429 0x17c40fa40d5810a))) (q (q (w 0x5fe060823681af 0x62602981250341 0xd320e3c0650d2d 0x9bc05e8a950332) (w 0x47c092817f01e6 0x1643b740f389ce 0x5044dd419981e6 0x2b4c15d8415092e)) (q (w 0x50434684d48283 0x29c02c81a1033e 0x71c26c80f30332 0x4940a040f380ca) (w 0x29c346845b027e 0x4fe273817f09b2 0x104c207819303d5 0x1640af876f0312)))) (q (q (q (w 0x3ce079813f09ce 0x3cc2c384e70059 0x3ce0de820e805b 0x2c2204cc5c30131) (w 0x24fc1ec413f80de 0x4fc1838309062a 0x25404c837706e2 0x1f3a04ac06f0b86)) (q (w 0xdc41ee4099912a 0x4fe04c85c7129e 0xf741a281330065 0x25409f809300de) (w 0x3c403040938132 0xaa416d8220812b 0xa945478a148133 0x2145ca40f18552))) (q (q (w 0x97c05283588267 0xa5c13681a8827f 0xe6c32d4141836e 0xb8c19e831f07fa) (w 0x7fc2b182270266 0x83c2d881e10b1a 0x13b432a817700ee 0xe0c0a8824a80ef)) (q (w 0x1454150829d0b92 0x5de36180690876 0xa7c15085171199 0x16c4042820882ff) (w 0x64e1cd817f0bea 0x64e0c984e50dd5 0x64c36180650dad 0x64c05186fa8327)))))) (q (q (q (q (q (w 0x136427286f90dd6 0x64e1cd80a3853e 0x39c2bb83190b8d 0x7fc02680590d1a) (w 0x194a0ccc6530326 0x1b5a0d0c39f05de 0xa740d041a9836e 0x105c0bc41a1853e)) (q (w 0x68c24d8169060a 0x1bec376818b08c6 0x144428e82450df2 0x194a0bcc6c30742) (w 0x6f602388a5018a 0x71e02387fb0ca5 0x6440a389490ca5 0x82c04081c3038e))) (q (q (w 0x8442c6820702f2 0x16043a285fd0ebe 0xa6c15084050ba6 0x66434c8481022a) (w 0x1b5a0e3c1930de2 0x1bb428786fb045a 0x1d7c1088179038e 0x70c2c087450bfa)) (q (w 0x10142e9858d040e 0x45414d82a10902 0x64c37881990d32 0x5a413686d68387) (w 0x70c0a3818b0346 0x71c376850f0df6 0x17f4108820702f2 0x1d143af85810b1a)))) (q (q (q (w 0x120408a84050ba6 0xa8414d81990d32 0x1b5a0b4c1930de2 0x1bb20bcc1a30c26) (w 0x5e437d850f037a 0x160410881910582 0x45420285d30ebe 0x1bc4150829b0902)) (q (w 0x5e60b4821d0326 0x6a40af87f10ca5 0x5e60bc86990317 0x84095850b0df5) (w 0x66611386f88043 0x5e40a38b6b0042 0x454202875f0422 0x1a64240829b0542))) (q (q (w 0x62c0b481930de2 0x8743cb86d68043 0xe840cc417982d2 0x454202875f0422) (w 0x840bc86990902 0x1bc4150829b02d2 0x7ec34c40218326 0x1a414680490d86)) (q (w 0x47400440218042 0x1ec30680e100ae 0x3ec09686210df6 0x14401086f30a1a) (w 0x3a004c19303fe 0x15dc0d881b503ca 0x5ac130819b02aa 0x101421f810b0222))))) (q (q (q (q (w 0x92c2e685dd028e 0x14400481f50422 0xa8414e829b0476 0x11f40ff80010dde) (w 0x64c37880210de6 0x126a000c03d0306 0x10fc20b84570352 0x8442e685dd07fe)) (q (w 0xf4000851503ea 0x11f4150829d0536 0x64c37880210de6 0x127c0dd86d68003) (w 0x11b445582ab0862 0x384342821b0462 0x146431086fb0dda 0x1d7c108850d01f6))) (q (q (w 0xa3408a823d080a 0x11f4000869902ee 0x1bc401086f307d6 0x6150829b0326) (w 0x1bc4004c8cf0df1 0xa8414d839b0256 0xa8414d88b08043 0x12600086f508f6)) (q (w 0xa8428584b7047d 0x142c0304069853e 0x12427286f081f7 0x11ec14681f50b9a) (w 0x1bec07d80010dea 0x163409940fb80ca 0x8437885d3022a 0xa3409586f90736)))) (q (q (q (w 0x3ec37580010dea 0x12426c86f08043 0x1a40fa86f90b9a 0x11ec14680210a16) (w 0x19437d80010dea 0x35a010c6d70d32 0x184034c17f0a2e 0x1bd434c847b051a)) (q (w 0x35e01086c30002 0x1a6423d828d00d1 0x8436180010dea 0x1bb403c801681f7) (w 0x124379851d0de2 0xa340bb80fb041e 0x437a869908f6 0x1d7c2d880210d86))) (q (q (w 0x2141b240218b5e 0x8601080d70dd6 0x42c052826106e5 0x17342de8405073e) (w 0xa7414d81f5041e 0x57c01e829f0542 0x16f404081a08093 0xa6c28e820f01e6)) (q (w 0x198203cc03d053e 0xa7402486f3071e 0x1b0c028803d0542 0x18437586ed00f2) (w 0x437a86f108f2 0x2b7a024c02103fe 0x1dbc09b89fd0046 0x12428c86f302be))))))))) (q (q (q (q (q (q (q (q (w 0x7fc37680790d86 0x437a86f108f2 0x8402c80610dd6 0x1d7c09580088047) (w 0x202404082090b5e 0x1bd437882a10536 0x8403086eb0002 0x2405886328013)) (q (w 0x20d2004c6530046 0x8e096810d05ba 0x1be410284db06c9 0x17c44678405095a) (w 0x8c0fa85ad0b9a 0x8414f82a10536 0xf400086f508f2 0x8403486c28043))) (q (q (w 0x11e401e800903a2 0x600086f50de2 0x28c00040098736 0x6d40cf40018012) (w 0x1abc06886d68013 0x235c48940018002 0x2608f80088043 0x8e048808d0f69)) (q (w 0x1b8a024c10302b1 0x2fc32f406981a2 0x1e415383ac80f3 0x38c32f40918272) (w 0x1c0058aab0147 0x1e4051400b80f2 0xac37140a380de 0x8e442382110f96)))) (q (q (q (w 0x1c9c165825f0122 0x161c03c80a31232 0x1ae40e6865f007a 0x2442c3861500d2) (w 0x1b3c03c80a31232 0x1e43cd402b807a 0x992015c65f0056 0x1b8c31f802b0016)) (q (w 0x1a341cd87428017 0x1a4414282148057 0x1b8c17e82f70e62 0x1ae40058713064a) (w 0x1c1401580ab0bda 0x2bbc31f402b8c7e 0x2cbc31f402b8056 0x82c1cd84f080d3))) (q (q (w 0x7842c686b911c6 0x1cc203cc03d0a3a 0x161c03c822705fa 0x2c389802b0d1a) (w 0x1a4040808b0d72 0x4ca005c63f007a 0x1b8a015c03d022a 0x18fc425806d0c32)) (q (w 0x2e00586cf017a 0x19dc49b40698cbe 0x119c03285e880f3 0x28e01e818e8123) (w 0x642055c03d0319 0xf410540b1807a 0x3ce01e820c81af 0x74a07dc03d0a45))))) (q (q (q (q (w 0xf40ea4103807a 0x47601e81de8223 0x7d208fc03d03c1 0xf40fe412d807a) (w 0x4e601e820e826f 0xdd20aac03d0421 0x400141598002 0x5a600085a28007)) (q (w 0x10820bbc03d0b0d 0x408741798002 0x5fe01e82b0821f 0x176a0c5c03d0b95) (w 0x4077418d807a 0x63e01e82d881df 0x1ca0c8c0010aa9 0x40b64073807a))) (q (q (w 0x64e01e831e82db 0x9320ccc03d06a5 0x415c419b807a 0x6601e80188003) (w 0xd7a00dc03d0035 0xf40b041a1807a 0x6a601e836282c3 0x19e201ec03d0265)) (q (w 0x25419a413388ee 0x58623e8160812b 0x2dfa0d8c0d1065d 0x3441d5407580ea) (w 0x2e40618624836b 0x24c1ad83488173 0x2e416f83b1075e 0x2e414488788173)))) (q (q (q (w 0x6f652380b901f2 0x40c09c84a50865 0x70e11380850332 0x320e3c0530b85) (w 0x360cf81e3027a 0x340cf80d10251 0x71c3b7800515ca 0xa2002c0070242)) (q (w 0xf7422e82d1058e 0x1426e84e90632 0x170a002c121038e 0x922002c005011e) (w 0x8d2003c2470062 0xa64339849f028a 0x2d8c16e81bc801b 0x360db800c8053))) (q (q (w 0x1b82018c8f908b5 0x11ec23b81770086 0xa8c22d41218dc6 0x139400a41298d1a) (w 0x5161fd84a8827b 0x4b20cfc2270325 0x27c07941bd8f4e 0x40a04fc1cd1532)) (q (w 0x71e0e682f904e6 0x18ea0e9c5bb0d21 0xe4056848110f6 0x71c03040418082) (w 0x10428e80e70102 0xe406186370c5e 0x34400880a5015a 0x10626d86428073)))))) (q (q (q (q (q (w 0x24da01cc0390fd5 0x18ec18c82b714c6 0x120401b863f0c7a 0x2b60c1847b0706) (w 0x24940dd87c107c9 0xa2c1c383890696 0x71e18c8799143e 0x165c0bd815b0c75)) (q (w 0xe14189891109ca 0x1ca0adc7cf0622 0x190c31d817b844e 0xbac1be83890f82) (w 0x24dc1ed83dd0b2e 0x18fc0d6815b00f2 0xe40688011038e 0x6ac23a81b482b7))) (q (q (w 0x12f425d816c83ab 0x436a816d8d9e 0x2adc02380a301d6 0xa644be81a301fa) (w 0x160408e85e10306 0x3ba0ebc3a3023e 0x9241768149029e 0x5b2077c11f0ace)) (q (w 0x3bc36a866d0d36 0x8d409780fd0026 0x344173819903ae 0x17840c181ab04be) (w 0x5b61d1811d0bfa 0x65c009812f01dd 0x5b42df86d30e36 0x9fc13b827b0746)))) (q (q (q (w 0xbcc0d580a504be 0x20ac35380f10616 0xe1c1c4892d0726 0x60c068837d070a) (w 0x62c04e401395de 0x6ac1bd825f0046 0x22ac04a82c509b6 0xf1454780610776)) (q (w 0xf641ee868b0766 0x2b40ad8aef0026 0x60c06880110072 0x18427680188027) (w 0x9ac13686450c7e 0x4c0c184ed0356 0x4e01b8041038e 0x6dc011c0190c7d))) (q (q (w 0x28432284db036a 0x5dc13a803700c2 0x24b201cc3d90026 0x4c0bb80391046) (w 0xe601b86248027 0x1d1c06b40138026 0x8c32240418582 0x25616184c28047)) (q (w 0x5da04ec20107b1 0xbc401c406380c6 0x2b61b6865e8143 0x28605080130f6d) (w 0x282078c0130c61 0xaf403140a195de 0x4e07880130142 0xe2031c0690b4d))))) (q (q (q (q (w 0xba40bb40138026 0x20640964069808e 0x8ac0bb401b8036 0x3c60ab81768143) (w 0x122097c56d123d 0x5da024c0d1035e 0x97c0824157906a 0x3b407580b0820b)) (q (w 0x3b6173871a8163 0x820adc42b1381 0x1eec52d4021868e 0x90c079416d91ae) (w 0x85c4e289508317 0x25420cbc3b9074a 0x12343df41af8196 0x37630480dc83af))) (q (q (w 0x1c5a038c07101b1 0x77e2548719096e 0x24420f0c319037d 0x78e009822f091a) (w 0x79648888d706cd 0x7be184868913f9 0x43418b835103ad 0xf2c14085f683e7)) (q (w 0x6dc11241f581a2 0xa446b82c900b6 0x2e45b38b0512a6 0x1a419f40298632) (w 0xa2c1ed800d0346 0x3618c80d105fa 0x244402dcb750919 0x21bc4fd8b7280d3)))) (q (q (q (w 0x4c0f48a6b04ee 0x7e6167896283ef 0xa1c1d283db08ba 0x7f618c81c71222) (w 0x1b2c367817b0da5 0x1d401b81e08403 0xcfc17f8a4a83c3 0x71c3cc83db02b6)) (q (w 0x324260415b8632 0x2261fc813d0112 0x4f2064c14f066d 0x10f2044c089010e) (w 0x5dc48b868d06f2 0x2fc03580e2827b 0x1541bc88b880d7 0x5c03580f9116a))) (q (q (w 0x34416e813d0306 0x23b205fc0b90722 0x1e6c02c868d0062 0x38c1b082948063) (w 0xcec01780a504be 0x414071402f839a 0x3cc10e8081052a 0x6a079c1cd1532)) (q (w 0x41622182c102d6 0x1e6c0188061019d 0x198401f8030827b 0x4fc14b416b8f36) (w 0x63c02381a301ca 0x54408f85810352 0x17602e8170827f 0x5c6346804d08b5))))))) (q (q (q (q (q (q (w 0xa8c01f8413072d 0x31a01fc79b0252 0xa8c22d811b0606 0x2406940c78d1a) (w 0x2602c81b70b06 0x25604a810702c9 0x344363886501e5 0x34e086811f0b1a)) (q (w 0x442094c1110029 0x13040ef4165839a 0x3520c7c1cd021a 0x64a06ac717044e) (w 0x51409141a987fa 0x48e0e684b71532 0x7cc37e806100b5 0x1efc1be82270326))) (q (q (w 0x197c32d841908f2 0xdf40cf405b8cc6 0x196c20c84790f7e 0x198c02d80d100e2) (w 0x259c189405b8cbe 0x2761dc809c828b 0x67e4b783cb03a5 0x70a0a2c1d10289)) (q (w 0x51408c41d386fe 0x77e030814581a2 0xb8c01e82270351 0x163409c85b106fa) (w 0x7ce00a8643023e 0x8160b8841d0f35 0x1704103c41902fd 0x540f981150122)))) (q (q (q (w 0x7d410281770c76 0x16c06880bf0f7e 0x6ba048c1df028a 0x2d4c0794145832e) (w 0x47c2b3858d005e 0x8041be87be832f 0x5dc06f8071032e 0x34402d814502d6)) (q (w 0x32c03c81be835f 0xe2a03cc145035e 0x1b3c36586d30832 0x4b42e680d1032e) (w 0x61c10040cb81be 0x6be17e8624832f 0x17f433182270159 0x197c32d8479023a))) (q (q (w 0x18403440ad9616 0xe403b40ad815a 0x2b403bc6570073 0x196c3318b0b08f2) (w 0xdc01140ad8cbe 0xaac13b828e837f 0x22d412a8931008a 0x1344118205056a)) (q (w 0x11606881710092 0x163408a80f3032d 0x22b2026c3a3023e 0x1c8c39281df896e) (w 0x54069804d0d96 0x4b42f88177037e 0xe8c05680450e86 0x1a6c20c8104809b))))) (q (q (q (q (w 0x1b2433686cf0da6 0x4742f0811f0b02 0x62c16040d3822a 0x106c0d6808501de) (w 0xabc1f9802b0e62 0x45406988b10802 0x173408f858d0b02 0x1fa40c940d3825a)) (q (w 0x178420c82270372 0x54c47a40ef823a 0x416327865b1072 0x41401880cb02ed) (w 0x1c406f812d0be2 0x1d2c312410581a2 0x197420c81330616 0x197c32d86650cc6))) (q (q (w 0x1c406f811d0bc2 0x3bc393413381a2 0x3be08a813f0e56 0x65c0da81a30c76) (w 0x4cc09e803502ee 0x37c05c810500c2 0x5ea082c0d100e2 0x198c31281e906fa)) (q (w 0x344038865f0cb6 0x940d3801a8267 0x3bc341872b0e4e 0x6e06f8115027e) (w 0x4240c6805d0efd 0x84c12f845902a2 0x19fc391871d0e4a 0x3b400d81ab0e3e)))) (q (q (q (w 0xdc1be8015032e 0x5dc06581d503d2 0x554082813302d6 0x17f42f0811f0b02) (w 0x4dc479811d0c16 0x6e068807101be 0x1cac39681df0e21 0xe2448840258d9a)) (q (w 0x136c04d405d80d2 0x39449c80e7083a 0x3cc34d82e9008e 0x163406882fd022a) (w 0x1d0c31d83a1023e 0x174095820502ee 0x1760d780d105fa 0x32e488838d03c9))) (q (q (w 0x163409580f30c5d 0x3be1d080df023e 0x3bc082c1150c75 0x34417e816b02ee) (w 0x3be06581af00ba 0x426072841d0361 0x288c532831b0abd 0xf42099c4630d1e)) (q (w 0x180c1ed899f001a 0x1672006c319038e 0xf4402a8ac705ee 0x267c49a81bb001a) (w 0x60408d860307b6 0x71c3cc81cf0746 0x56a08dc0bf0632 0x20ac0ed413d83fa)))))) (q (q (q (q (q (w 0x4d4593413f943e 0x1fc09e41358632 0x27404c81d680ff 0x89c09740998772) (w 0x13941be80150ac6 0x2c6c32780d10f7e 0x2c6c33180990cae 0x139416b848c8133)) (q (w 0x5204ecb1b1222 0x6401b812f86aa 0x19940a9809d0cae 0x2c6c331865f0132) (w 0x89c07d839a8033 0x514488866506fa 0x198c03b882f0cc6 0xde0688071105e))) (q (q (w 0x247a03bc1c30da5 0x73406a80070112 0x159c2f880b100ee 0x4b42d885810b1a) (w 0x11ec12f8139023e 0x1540bb81ab00c6 0xdf401f8047009e 0x3443df819f0212)) (q (w 0xe6c05f810d0876 0xd52003c4e5002a 0x1b5436986c7096e 0x97c0c882f8807f) (w 0xf8c2e281ab01aa 0x3cc0c780eb0226 0x4b42c685f1007e 0x5dc00a810d023e)))) (q (q (q (w 0xa141aa8712807f 0x5dc01f847b0e62 0x139400a8007018e 0xe6c21d83f9017e) (w 0x540c38076800f 0x18e0c18126807f 0x5da044c15f02ed 0x4940bb405780ae)) (q (w 0x14e02981768133 0x59a04ec1b702ed 0x5740bb40d58306 0x3ce0c1874281d7) (w 0x5da092c1b302ed 0x6540bb405980b2 0x5460c185de824f 0x5da0aec183108d))) (q (q (w 0x21640bb415f91ce 0x5ee335817682cf 0x5da0c0c80902ed 0x4ec0bb41879316) (w 0x62e26781768277 0x27420c6cb3f02ed 0x60c00b41918306 0x6563fb8176802f)) (q (w 0xbd20cfc18311d1 0x183c0bb41a78306 0x6c60fd81768357 0x5da0d9c79b02ed) (w 0x5f40bb41b58c92 0x6760ce817682fb 0x5da0dbc2d502ed 0x10c0bb40f781ee))))) (q (q (q (q (w 0x14602881768087 0x5da0dcc1eb02ed 0x20c0bb41bb85c2 0x6860c181a08107) (w 0x5da0dfc4d502ed 0x116c0bb41898312 0x76e13a817683af 0x5da0efc8ed02ed)) (q (w 0x28040bb41418282 0x16002817683cb 0x5da024c04902ed 0x60c04a40098012) (w 0xc60188176812b 0x5da0b8c17102ed 0x5ac0bb41eb83de 0x31e063817682d7))) (q (q (w 0x752022c04502ed 0x4c00a41778306 0x7560a988ac8307 0xc2027c04f0465) (w 0xa5a0b5c16b0172 0x3220f7c1d90cb2 0x21c0718159014a 0x4c3a040878102)) (q (w 0xb740b68484814b 0x32406580368193 0x1caa0b6c0c903fa 0x32c1be8afd01f6) (w 0x3ea065c72d1222 0x1b1c369891f0406 0x43409c85b10daa 0x564193836a81f7)))) (q (q (q (w 0x53c1f185c5010e 0x2ac08980fb031e 0x21e02380b10146 0x16401887c50211) (w 0xe9400c80908147 0x3405640b195a2 0x4c0d780690cb6 0x752056c0b11616)) (q (w 0x32458d8657035e 0x2c2c09685f1015a 0x2b60c1864f0162 0x2b441d280070121) (w 0x5e40a54091815a 0x64c1a08001072a 0x66401e836b038a 0x1c7c0428111044e))) (q (q (w 0x19fc39187250e1e 0xdf41ef80ed01a6 0x36c0f481ef04be 0x46c026819702ee) (w 0x182c2fe843b0026 0x163409c85b1023a 0x60c04883a3023e 0x2b405f8045012a)) (q (w 0x403f805c8003 0xdf40d180868003 0x1e640e783db067e 0x10ec00383190012) (w 0x47c2c081390b62 0x2441d1812d0be2 0xe6c1fc8183017e 0x426c80ad0002)))))))) (q (q (q (q (q (q (q (w 0xe9401b80788003 0x6bc00d403795a2 0x198a01bc037027a 0x195c01c862505fa) (w 0x4038803702da 0x70c395403781a2 0xdf41cd8077005e 0xe943df80a300f2)) (q (w 0x1634009814515a2 0x4038811f0ace 0xe601b818301a2 0x6e09e80ef0035) (w 0x1c4009803f0735 0x401c801b01a2 0xc401780ca807b 0x159c2c680b90736))) (q (q (w 0xdc0688071023e 0xfe00080390036 0x4c012802f0145 0x17c408f85670b1a) (w 0x3440008071025a 0xfc01c80370306 0xe400d839b007a 0xe400d84d90002)) (q (w 0x4cc02d40018002 0x9611386428037 0x62017c4d900fd 0x20bc23c865b035e) (w 0x31a00cc0010cbe 0x199c23d800715a2 0x6400084ef0d9e 0x3cc05f8044806f)))) (q (q (q (w 0x64003803981be 0xc940cd40078002 0x2040858291055a 0x77c0618561002a) (w 0x6cc01884e501ce 0x734003815d00b2 0x400c8039006e 0xde1cd8038800f)) (q (w 0xe401b84d9000d 0x28ba003c0010032 0x9e453288150d3e 0x1ec4553832d13a6) (w 0x120c28f80e10266 0x78c0064019800e 0x1c00085410cb6 0x13940978656806f))) (q (q (w 0x640a980370192 0x2740e740198cc6 0x432e847f006f 0xa40064039800e) (w 0x6458d865b0036 0x1c00085410072 0x1c099811a801b 0xacc0f34019801a)) (q (w 0x117421483471206 0x24569822900c6 0x6406884e50632 0x18f200cc00d000e) (w 0x240fe847f03c2 0x1c0068019027a 0x44003802f0002 0x1e328800181a2))))) (q (q (q (q (w 0x1f4039837d0cdd 0x260ff86df0dc6 0x36345813f0731 0x48c1bf80610db1) (w 0x163408e85fd00e6 0x1b0409685f1023e 0x1b7c03e80010dd2 0x5200cc1ff0002)) (q (w 0x18c400dc13f0c82 0x16340ff80d70053 0x45403e8001023e 0xbe0ff80010dbe) (w 0xe618c80591331 0x180c120848d07a1 0xf618c879907b6 0x1c00081b70bcd))) (q (q (w 0x1840bf8014807f 0x1b8c2ae81150832 0x1592022c0010dbe 0x4004404d8002) (w 0x77421b8a388013 0x2423180dd1446 0x2600981ff0232 0x114004403f807e)) (q (w 0x62004c133007e 0x2400086e306de 0xe400cc009009a 0x1204017403f800e) (w 0x6401f80010dbe 0x1b9a004c009009a 0x10a004c0090002 0xfc425440198002)))) (q (q (q (w 0x4360402f87ee 0x400c8650807f 0x1b7c08a809e8033 0x3cc08f858d0002) (w 0x2400c803f0742 0x18c2021c0090256 0x24022c00100ea 0x73409440098086)) (q (w 0x4c00086e70a2e 0x1c0908043807e 0x131436d404d8002 0x1f4373801b0dd2) (w 0x7fc318800d006a 0x13400080070306 0xb742468020801b 0x2200dc4e5045e))) (q (q (w 0x2426c800d0736 0x7fc0b580068013 0x121c1b4400d8012 0x1b8441483570d4a) (w 0x1b040ff86df0dc6 0x173408f85810002 0x37c09b88f3025a 0x3600680090962)) (q (w 0x1b8423b84d90085 0x3400480010dc6 0x72a010c12b001b 0x1b7c03e807306fe) (w 0x1b8c0ff86e70736 0x40048321001a 0x4318400d8042 0x5415684cc8043)))))) (q (q (q (q (q (w 0x18042728319030e 0x1b0400680090086 0xd600086510dce 0x35c1bf81a905c5) (w 0x16342d8807d0c82 0x1b7c300811f0272 0xd4030839b002a 0x1b9c004832103fe)) (q (w 0xa447140358002 0x11fc08f858d03fe 0x1b7c01581ca8053 0x11fc08f858d0dce) (w 0xd40ff807d0052 0x1b0400486e10642 0xe6c021c001001a 0xc8401a807d0052))) (q (q (w 0x240ff86c10dc2 0x91a014c00d0002 0x156c0a6816102de 0x7b419481310bf2) (w 0x1b840c286df1052 0x173408f85670ce2 0xbe09685f1005e 0xfc0e680850205)) (q (w 0xbc01483a10306 0x147c000803f039a 0x2401483a109da 0xbc30f8b7e805f) (w 0xa40958029001a 0x32014c02909b2 0xe6a017c043008a 0xbc36086e702ca)))) (q (q (q (w 0x2401480d90002 0xa601784d90306 0x432880390019 0x3423f86e0801b) (w 0x2601480090002 0x4c01880cf0329 0xa639f885a801b 0x400c800d0ca1)) (q (w 0x662738010801b 0x1ab2006c00d0012 0x1a72017c0010012 0xc943db82d30686) (w 0x13a400a804f0aae 0x74400b86db012e 0x12aa018c001001a 0x12e40e481690646))) (q (q (w 0x53c0a4810f0006 0x45c055830d061e 0x6842ec815100be 0xf4c01880470ffa) (w 0x1b8c36f86e70db6 0x436086710dba 0x4e42de81d1002e 0x47c2c0811d0bc2)) (q (w 0xbc04b812d0be2 0xcc003800d01e6 0x11c1c04003805e 0x1edc4438630802f) (w 0x5c073808f0116 0x47c2c086c10dc2 0xc328809701e6 0xe0178001001a))))) (q (q (q (q (w 0x1edc58b83a50079 0x1c3508013009e 0x2400880030002 0x292c0fc89248003) (w 0xc643cc83a507b6 0x6400180130002 0xbf401040018012 0x15c07c40018002)) (q (w 0xb740f5822302ae 0xcc000808900a2 0x416e815703a2 0x1e13380008007) (w 0x2004c0890001 0x2ec000400d80f6 0x660628000802f 0x2010c0c10001))) (q (q (w 0x2bc000402f816e 0xd605e80008063 0x201cc26b0001 0x95c000403f8166) (w 0x11612e80008087 0x2026c0f10001 0x9b4000404f81d6 0x176134800080b7)) (q (w 0x202fc1730001 0x9c40004061849e 0x1c6129800080c7 0x2039ca1d0001) (w 0x5ec0004075952a 0x1e6551800080ef 0x203dc25b0001 0x634000407d9212)))) (q (q (q (w 0x2161da800080ff 0x2043c19f0001 0xccc0004089834e 0x2460d580008117) (w 0x204ac6190001 0x6d400040978362 0x27e0508000813b 0x2050c1630001)) (q (w 0xce400040a3833a 0x2be4ad8000815b 0x2058c1f10001 0x6e4000405180a2) (w 0x2de0dd80008167 0x2032c0650001 0xafc00040838106 0x2ee54880008173))) (q (q (w 0x205ec9490001 0x19c00040bf837e 0x3060ed800080cf 0x2061c7ed0001) (w 0x504000402d805a 0x62358000818b 0x22a013c02710b5 0x9a03bc05b00ee)) (q (w 0x1d400680f700ae 0xfc080400d8086 0x26440144027805e 0x30402c805102ce) (w 0x1c5c2878738805f 0xbc05b81708087 0x3a2017c05901ce 0x462029c08f00a6))))))) (q (q (q (q (w 0x16629783d70286 0x1d60af81c10145 0x1641eb83cb0121 0x4640a1807505f6) (w 0x115405980770106 0x46202cc1d1013a 0x1f5c02c8319126e 0x334014405983a2)) (q (w 0xc00480588053 0x16603286508007 0xa6203ac0970ca1 0x2c403f8a05024a) (w 0x2cc32880090092 0xe001805900ea 0x1892024c0130231 0x19e024865100ce))) (q (q (w 0xa200bc0170c49 0xa5c261812703ee 0xa600b801300e2 0xa400680390c49) (w 0x19c328809f002e 0x6bc00180510092 0xba006c1b30007 0xe001800d0032)) (q (w 0x24040c0400d8b86 0x1140068003009e 0x5c0ca8000802f 0x6006800300a6) (w 0xd4010800503ad 0x3041e9818a800b 0x400280210032 0x1892000c00d0006)))) (q (q (w 0x10e2001c651012a 0xc1c20a82cd0276 0x1604c82bb00ae 0x194400180610c8d) (w 0x2b404f800e8007 0xc00081e50176 0x3603186308007 0x41cd80030ca1)) (q (w 0x5e06286508007 0x2fc01f80590045 0x240538001000a 0xe6c00480170006) (w 0xe404540058002 0x5f402c8023004e 0x194400180050002 0x7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1884206),(1,9150666024536668790830),(3,12953559221),(5,131952066846832),(6,12886450349),(7,98967590600851),(8,1490998),(9,215),(10,1753174),(12,14698143899),(13,1085496718316494963),(15,8634058094237495410823),(16,10671579275),(17,1135043461646614643),(18,136349911294007),(21,11437526317885521584175),(22,1040426082593824814),(24,10671595675),(25,1499250),(26,10671579283),(27,16174817326),(28,12953559197),(30,9298276038364125511836),(32,255032575083620988169172074518),(33,1135043460169949304),(34,11946770586),(37,136352395395252),(38,11611234350),(45,16980123837),(46,12953559213),(47,12013690994),(50,2072769),(52,129208053096662),(53,129207314407571),(56,12684976283),(57,129205569691802),(60,12617769114),(61,12617859226),(62,14429708435),(66,12953313437),(67,1053940179675463727),(68,8633769856713981050927),(69,846776797584769139),(73,1728663),(79,12953428014),(80,8670789457197181001843),(82,100066229698706),(84,819754100241612915),(85,11142328842871013457934),(86,819748601005752435),(87,120409141166239),(88,106115020177522),(90,111060809007239),(92,16711688373),(94,120408470012063),(97,1302667),(104,1581239),(106,1053936882281431087),(107,1396146674501730326),(109,1117024661936767023),(121,131956831281199),(122,94018043199622),(126,92918531571846),(127,95117554827398),(130,1035913679893553191),(149,2039922),(150,28186722414),(154,136905372819670),(158,132506856505537),(169,1135043456143368307),(170,28455157870),(173,1085496168493564097),(191,544992735355396134),(193,86),(196,1040424983082360878),(200,1053936882281472047),(210,1135033564565299302),(215,2039966),(222,20871856238),(227,16174997697),(233,4501550552769343709239),(236,9298240006267967348906),(259,4464621029226292109350),(265,1080990361251618863),(268,4501469454986473979918),(284,115459056689267),(305,136902151209131),(385,1135039063399211201),(426,4464634546622512685111),(430,1058466321841381490),(461,1892466),(466,2072817),(558,136353804845256),(563,1135039062123438192),(689,117659959279639),(744,76170813119880326979903527),(748,131954280636463),(785,16711680102),(825,12953493680),(972,1974488),(979,3449143),(997,3481903),(1039,136355616833736),(1060,138553096478876),(1079,16644751565),(1106,129207314366606),(1114,10671538311),(1128,2040035),(1152,824252750724522122),(1264,98967590600860),(1359,132504708784326),(1365,98416425255046),(1372,136902151110825),(1382,117659959222411),(1384,2072825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0xe00180370ca1 0x139c001839b0001 0xe00084d90002 0x3fa002c09f0059) (w 0x84000804d0312 0xa004c003006a 0x1ea002c001000a 0x1340048005001a)) (q (w 0xe6c0018001005a 0x84c05540018002 0x1f2c05540038432 0x764045400582aa) (w 0x197c23d81d28013 0x142c06880110306 0x194400080650cca 0x1972006c1af0cc6))) (q (q (w 0x11fc32b865b0036 0x340e983550902 0x142c0d7866302a6 0x34403280110cca) (w 0x3600081830ca2 0x35200bc0f50159 0x21c05680a9020e 0x3405080168037)) (q (w 0x9e5558086802f 0x6e00d803b0159 0x2ae407981a30009 0xa600084d9026a) (w 0x2c23d81ad0009 0x2124014845d0632 0x3c0a3806b0472 0x1b4003805b008a)))) (q (q (q (w 0x21403c807d00de 0x3440008073002e 0x38c072801d008e 0x23400d400b801a) (w 0x38c07280d10002 0x21a007c00b001a 0x3c04d8acd00da 0x7406880010016)) (q (w 0x2e00680e301ca 0x240400882190c45 0x30c5558045028e 0x38c0498239003a) (w 0x3400580e5008e 0x11ec002400f8002 0x1262002c6e30bb2 0xb1c1678a9f0896))) (q (q (w 0x1418c879908ba 0x2aac0228147001e 0x406180930472 0x39400e80470026) (w 0x16006800b01c6 0x38c072801d004d 0x4002800d0186 0x140188630800b)) (q (w 0x3e032800b801a 0x2200bc07104c5 0x3f44f0400991a2 0xc401080ff0037) (w 0x9e0068005006a 0x9c02a801f1169 0x34400c80210012 0x3400280170172))))) (q (q (q (q (w 0x136409a815a8013 0x640058009038e 0x26007800d000a 0x212400481c7103d) (w 0xc400c800b001e 0x24011800d000a 0x340028031001e 0x642004c12b000b)) (q (w 0x2f405780e502ea 0x454103400b8032 0x1ab437186df0dce 0x641ae88a4801b) (w 0x6f4015400f800a 0xe6c00640178902 0xcc00083a515a2 0x1b6a006c183000a))) (q (q (w 0x143428786e1001e 0x7e002839a801f 0x1b7c00b812b0dcd 0x34374800f003e) (w 0x440c186510002 0x292006c0050066 0x400c800b00be 0x141cd80688017)) (q (w 0x106418c8466801f 0x2124021817f08ba 0x5400781a50ba2 0xe6c004801300ca) (w 0x1404280d10002 0x740444015801a 0x407180e5159a 0x5e00680d1000a)))) (q (q (q (w 0x1e9c040810501ad 0x51c0014019825a 0x3cc02382fb08a6 0x9400c40038002) (w 0x5543e5800301ce 0x117401e80f30606 0x214000800f1092 0x4c00f800d00ca)) (q (w 0x8400d40038012 0x2d445a400f806a 0x102007c00f00aa 0xa540d18147043a) (w 0x1400386730162 0x4408a80130ac6 0x196c000800d01a2 0xe6c31280390096))) (q (q (w 0x66004800d000a 0x34400880150005 0x2a001c019001a 0x6400680d1000a) (w 0x17400740058006 0x4f417280db000e 0x7c00b886f0186 0x21400180050012)) (w 0x400680130032 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h8 h12 h16 h95 h97 h103 h111 h112 h114 h123 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546963 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1343,(R Z2616 u59 59),Z3860⟩,⟨Z512,Z1545,(R u63 Z2824 63),Z4006⟩,⟨(R u82 Z903 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R u123 Z3106 123),Z4118⟩,⟨(R u82 Z1120 82),(R u12 Z2239 12),Z3543,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1398,Z2664,Z3885⟩,⟨(R u16 (R u12 Z572 12) 16),(R u34 (R u1 Z1669 1) 34),(R Z2911 u128 128),Z4029⟩,⟨Z960,Z2067,Z3198,Z4155⟩,⟨(R (R Z1181 u95 95) u119 119),Z2307,Z3639,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1455,Z2722,(R Z3958 u14 14)⟩,⟨Z658,(R u34 Z1810 34),Z2991,(R Z4050 u32 32)⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),(R u63 Z3238 63),(R u82 Z1009 82)⟩,⟨(R Z1234 u72 72),Z2363,Z3763,(R Z1234 u72 72)⟩⟩,⟨⟨(R u1 Z417 1),Z1507,Z2768,(R Z3978 u15 15)⟩,⟨(R (R Z772 u80 80) u111 111),(R u103 Z1894 103),(R u127 (R u123 Z3056 123) 127),(R Z4074 u32 32)⟩,⟨Z1065,Z2181,Z3333,Z1065⟩,⟨Z1285,Z2499,Z3826,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1364 u59 59),(R u123 Z2628 123),Z3866⟩,⟨Z532,(R u63 Z1566 63),Z2880,Z4010⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R (R u103 Z2010 103) u111 111) u119 119),(R Z3123 u128 128),Z4122⟩,⟨Z1150,(R u112 Z2255 112),Z3577,Z1150⟩⟩,⟨⟨Z139,Z1421,Z2679,(R Z3942 u14 14)⟩,⟨Z638,(R u98 Z1739 98),(R Z2934 u59 59),Z4033⟩,⟨Z966,Z2086,Z3220,Z4159⟩,⟨(R u8 Z1188 8),(R (R Z2323 u111 111) u125 125),Z3716,(R u8 Z1188 8)⟩⟩,⟨⟨(R u8 Z303 8),Z1470,Z2733,(R Z3962 u15 15)⟩,⟨Z664,(R u98 Z1828 98),Z3003,Z4057⟩,⟨Z1025,(R u98 Z2151 98),(R u63 Z3245 63),Z1025⟩,⟨Z1242,(R u112 Z2370 112),Z3784,Z1242⟩⟩,⟨⟨(R u65 Z440 65),Z1528,Z2787,Z3983⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1932 98),(R u127 (R u123 Z3063 123) 127),(R Z4078 u32 32)⟩,⟨Z1074,(R Z2191 u59 59),Z3341,Z1074⟩,⟨(R u18 Z1297 18),Z2525,Z3830,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u123 Z1376 123),Z2636,Z3876⟩,⟨Z556,(R (R Z1653 u80 80) u95 95),Z2897,Z4016⟩,⟨Z926,(R u112 (R u103 Z2039 103) 112),(R u63 Z3128 63),Z4128⟩,⟨Z1155,Z2276,Z3591,Z1155⟩⟩,⟨⟨(R u1 Z211 1),Z1438,Z2692,(R (R Z3946 u14 14) u32 32)⟩,⟨Z648,(R u103 Z1777 103),(R u123 Z2941 123),Z4039⟩,⟨(R u18 Z972 18),Z2102,(R (R Z3224 u125 125) u128 128),Z4163⟩,⟨Z1212,(R (R Z2328 u111 111) u125 125),Z3722,Z1212⟩⟩,⟨⟨(R u103 Z342 103),Z1479,(R (R Z2748 u119 119) u125 125),(R (R Z3966 u15 15) u32 32)⟩,⟨Z707,(R u98 Z1840 98),(R Z3015 u114 114),Z4062⟩,⟨Z1038,(R u98 Z2160 98),(R u63 Z3266 63),Z1038⟩,⟨Z1262,Z2380,Z3791,Z1262⟩⟩,⟨⟨(R u65 Z449 65),Z1534,(R Z2802 u114 114),(R Z3987 u32 32)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R Z3092 u59 59),Z4091⟩,⟨Z1100,Z2200,Z3495,Z1100⟩,⟨(R u82 Z1319 82),(R u34 (R u18 Z2551 18) 34),Z3837,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u123 Z1387 123),Z2652,Z3881⟩,⟨(R Z561 u76 76),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2906 u119 119) u128 128),Z4020⟩,⟨Z937,(R u112 (R u103 Z2045 103) 112),(R u63 Z3138 63),Z4132⟩,⟨Z1167,Z2297,Z3596,Z1167⟩⟩,⟨⟨(R u65 Z231 65),(R Z1446 u76 76),(R Z2699 u114 114),(R Z3953 u14 14)⟩,⟨Z653,(R u103 Z1790 103),Z2969,Z4046⟩,⟨(R u82 Z998 82),(R Z2115 u97 97),(R u63 Z3232 63),Z4167⟩,⟨Z1223,(R u112 Z2358 112),Z3737,Z1223⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z1496 u95 95) u125 125),Z2755,(R Z3973 u15 15)⟩,⟨(R Z721 u80 80),(R u103 Z1881 103),(R u127 (R u123 Z3049 123) 127),(R Z4068 u32 32)⟩,⟨Z1053,Z2171,Z3325,Z1053⟩,⟨Z1273,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3803,Z1273⟩⟩,⟨⟨Z491,Z1539,(R u63 Z2811 63),Z3996⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1985 103),(R u123 Z3099 123),Z4099⟩,⟨(R u82 Z1113 82),(R u123 Z2216 123),Z3536,(R u82 Z1113 82)⟩,⟨(R u82 Z1329 82),Z2594,Z3847,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1349,(R Z2619 u59 59),Z3861⟩,⟨(R u12 Z515 12),Z1546,Z2859,Z4007⟩,⟨(R u82 Z906 82),(R (R u103 Z2006 103) u111 111),(R u123 Z3107 123),Z4119⟩,⟨Z1129,(R u12 Z2243 12),Z3572,Z1129⟩⟩,⟨⟨(R u65 Z128 65),(R u12 Z1402 12),Z2665,Z3886⟩,⟨(R u16 (R u12 Z584 12) 16),(R u34 (R Z1729 u2 2) 34),Z2912,Z4030⟩,⟨Z961,Z2070,Z3199,Z4156⟩,⟨Z1182,Z2309,Z3641,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1464,Z2724,(R Z3959 u14 14)⟩,⟨Z659,(R u34 Z1813 34),Z2992,Z4051⟩,⟨(R u82 Z1010 82),(R u34 Z2131 34),(R u63 Z3239 63),(R u82 Z1010 82)⟩,⟨Z1235,(R u112 Z2367 112),Z3765,Z1235⟩⟩,⟨⟨(R u1 Z420 1),Z1509,Z2781,(R Z3979 u15 15)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1898,(R u127 (R u123 Z3057 123) 127),(R Z4075 u32 32)⟩,⟨Z1069,Z2183,Z3335,Z1069⟩,⟨Z1286,Z2511,Z3827,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1366 u59 59),(R u123 Z2629 123),Z3873⟩,⟨Z550,(R u63 Z1568 63),Z2881,Z4011⟩,⟨Z917,Z2011,(R u63 Z3125 63),Z4123⟩,⟨Z1151,(R u112 Z2261 112),Z3578,Z1151⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),Z1425,Z2680,(R Z3943 u14 14)⟩,⟨Z645,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2935 u59 59),Z4034⟩,⟨Z967,Z2094,Z3221,Z4160⟩,⟨Z1189,(R Z2324 u111 111),Z3718,Z1189⟩⟩,⟨⟨(R u8 Z306 8),Z1471,Z2736,(R Z3963 u15 15)⟩,⟨Z665,(R u98 Z1836 98),Z3004,Z4059⟩,⟨Z1027,(R u98 Z2154 98),(R u63 Z3246 63),Z1027⟩,⟨Z1247,(R u112 Z2371 112),Z3786,Z1247⟩⟩,⟨⟨(R u65 Z443 65),Z1529,Z2788,Z3984⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R u123 Z3068 123),Z4081⟩,⟨(R u18 Z1083 18),(R Z2193 u59 59),Z3349,(R u18 Z1083 18)⟩,⟨(R u18 Z1299 18),(R (R Z2537 u97 97) u114 114),Z3832,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨Z88,(R u123 Z1377 123),(R u123 Z2640 123),Z3877⟩,⟨Z557,(R (R Z1654 u95 95) u128 128),Z2898,Z4017⟩,⟨Z934,(R u103 Z2040 103),(R u63 Z3135 63),Z4129⟩,⟨Z1156,Z2280,Z3593,Z1156⟩⟩,⟨⟨(R u1 Z212 1),(R Z1443 u76 76),(R Z2695 u114 114),(R Z3947 u14 14)⟩,⟨Z650,(R u103 Z1778 103),(R Z2963 u125 125),Z4040⟩,⟨(R u18 Z981 18),Z2109,(R (R Z3225 u125 125) u128 128),Z4164⟩,⟨Z1213,Z2329,Z3724,Z1213⟩⟩,⟨⟨Z343,Z1481,(R (R Z2750 u119 119) u125 125),(R Z3967 u15 15)⟩,⟨(R Z718 u80 80),Z1852,(R Z3016 u114 114),Z4063⟩,⟨Z1039,(R u98 Z2161 98),(R u63 Z3269 63),Z1039⟩,⟨Z1264,(R u63 Z2394 63),Z3792,Z1264⟩⟩,⟨⟨(R u65 Z450 65),Z1535,(R Z2804 u114 114),(R Z3988 u32 32)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),(R Z3093 u59 59),Z4093⟩,⟨(R u82 Z1103 82),(R u123 Z2204 123),Z3496,(R u82 Z1103 82)⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3839,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨Z113,(R Z1388 u95 95),Z2654,Z3882⟩,⟨(R Z562 u76 76),(R u34 (R u1 Z1663 1) 34),(R (R Z2907 u119 119) u128 128),Z4023⟩,⟨Z948,(R u112 Z2051 112),(R u63 Z3139 63),Z4149⟩,⟨(R (R Z1177 u95 95) u119 119),Z2299,Z3604,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1447,Z2700,(R Z3955 u14 14)⟩,⟨Z654,(R u103 Z1791 103),Z2977,Z4047⟩,⟨(R u82 Z1000 82),Z2117,(R u63 Z3234 63),(R u82 Z1000 82)⟩,⟨Z1226,(R u112 Z2359 112),Z3738,Z1226⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z1497 u95 95) u125 125),Z2761,(R Z3975 u15 15)⟩,⟨(R Z723 u80 80),Z1886,(R u127 (R u123 Z3050 123) 127),(R Z4069 u32 32)⟩,⟨Z1058,Z2175,Z3327,Z1058⟩,⟨Z1274,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3805,Z1274⟩⟩,⟨⟨Z492,Z1540,(R u63 Z2815 63),Z3997⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1988 103),(R u123 Z3100 123),Z4101⟩,⟨(R u82 Z1114 82),(R Z2218 u111 111),Z3538,(R u82 Z1114 82)⟩,⟨(R u82 Z1331 82),Z2598,Z3849,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1355,(R Z2620 u59 59),Z3862⟩,⟨(R u12 Z522 12),Z1551,Z2860,Z4008⟩,⟨(R u82 Z907 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3111,Z4120⟩,⟨Z1130,(R u112 Z2250 112),Z3574,Z1130⟩⟩,⟨⟨(R u65 Z129 65),Z1403,Z2670,(R (R Z3940 u14 14) u15 15)⟩,⟨Z618,(R u98 Z1735 98),Z2922,Z4031⟩,⟨Z962,Z2076,Z3200,Z4157⟩,⟨(R u8 Z1185 8),Z2311,Z3670,(R u8 Z1185 8)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1465,Z2726,(R Z3960 u14 14)⟩,⟨Z660,(R u98 Z1826 98),Z2997,Z4054⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),(R u63 Z3240 63),(R u82 Z1011 82)⟩,⟨Z1236,(R u112 Z2368 112),Z3773,Z1236⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1521 u14 14) u32 32),Z2782,(R Z3980 u15 15)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z1903 u97 97),(R u127 (R u123 Z3061 123) 127),(R Z4076 u32 32)⟩,⟨Z1070,Z2185,Z3337,Z1070⟩,⟨Z1288,Z2512,Z3828,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1367 u59 59),(R u123 Z2634 123),Z3874⟩,⟨Z551,(R u63 Z1571 63),Z2883,Z4012⟩,⟨Z922,(R u8 Z2027 8),(R u63 Z3126 63),Z4125⟩,⟨Z1153,(R u112 Z2266 112),Z3579,Z1153⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1427,Z2690,(R Z3944 u14 14)⟩,⟨Z646,Z1746,(R Z2938 u59 59),(R Z4035 u32 32)⟩,⟨Z969,Z2096,Z3222,Z4161⟩,⟨(R u8 Z1192 8),(R (R Z2325 u111 111) u125 125),Z3719,(R u8 Z1192 8)⟩⟩,⟨⟨Z340,Z1473,Z2745,(R Z3964 u15 15)⟩,⟨Z666,(R u98 Z1837 98),Z3010,Z4060⟩,⟨Z1032,(R u98 Z2157 98),(R u63 (R Z3247 u59 59) 63),Z1032⟩,⟨Z1248,Z2374,Z3787,Z1248⟩⟩,⟨⟨(R u65 Z446 65),Z1530,Z2793,Z3985⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3071,Z4083⟩,⟨(R u18 Z1087 18),(R Z2195 u59 59),Z3488,(R u18 Z1087 18)⟩,⟨(R u18 Z1303 18),(R (R Z2538 u97 97) u114 114),Z3833,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u123 Z1382 123),(R Z2643 u119 119),Z3879⟩,⟨(R Z559 u76 76),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2901,Z4018⟩,⟨Z935,(R u112 (R u103 Z2042 103) 112),(R u63 Z3136 63),Z4130⟩,⟨Z1158,Z2283,Z3594,Z1158⟩⟩,⟨⟨(R u65 Z221 65),(R Z1444 u76 76),(R Z2696 u114 114),(R Z3950 u14 14)⟩,⟨Z651,(R u103 Z1779 103),Z2965,Z4044⟩,⟨(R u18 Z985 18),(R Z2112 u97 97),(R (R Z3226 u125 125) u128 128),Z4165⟩,⟨Z1215,(R u112 Z2356 112),Z3733,Z1215⟩⟩,⟨⟨(R u103 Z344 103),(R Z1494 u95 95),(R (R Z2752 u119 119) u125 125),(R Z3970 u15 15)⟩,⟨(R Z719 u80 80),(R Z1875 u39 39),(R Z3017 u114 114),Z4064⟩,⟨Z1044,Z2166,Z3317,Z1044⟩,⟨Z1268,(R u112 Z2472 112),Z3800,Z1268⟩⟩,⟨⟨(R u65 Z452 65),Z1536,(R Z2805 u114 114),Z3991⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),(R Z3094 u59 59),Z4095⟩,⟨(R u82 Z1107 82),(R u123 Z2206 123),Z3517,(R u82 Z1107 82)⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),Z3840,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1394,Z2655,Z3883⟩,⟨(R Z563 u76 76),(R u34 (R u1 Z1666 1) 34),(R (R Z2909 u119 119) u128 128),Z4024⟩,⟨Z949,(R u112 Z2054 112),(R u63 Z3140 63),Z4153⟩,⟨(R (R Z1179 u95 95) u119 119),Z2300,Z3613,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1452,Z2707,(R Z3956 u14 14)⟩,⟨Z656,(R Z1796 u97 97),Z2978,Z4048⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),(R u63 Z3235 63),(R u82 Z1007 82)⟩,⟨(R Z1229 u72 72),Z2361,Z3739,(R Z1229 u72 72)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z1499 u95 95) u125 125),Z2762,(R Z3976 u15 15)⟩,⟨Z761,(R u103 Z1892 103),(R u127 (R u123 Z3051 123) 127),(R Z4071 u32 32)⟩,⟨Z1063,Z2177,Z3328,Z1063⟩,⟨Z1280,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3806,Z1280⟩⟩,⟨⟨Z504,Z1541,(R u63 Z2817 63),Z3998⟩,⟨(R u82 Z901 82),(R u103 Z1991 103),(R u123 Z3101 123),Z4114⟩,⟨(R u82 Z1115 82),Z2223,Z3539,(R u82 Z1115 82)⟩,⟨(R u82 Z1332 82),Z2604,Z3858,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1363 u59 59),Z2623,Z3864⟩,⟨Z528,Z1552,Z2872,Z4009⟩,⟨(R u82 Z910 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3113,Z4121⟩,⟨Z1140,(R u112 Z2254 112),Z3575,Z1140⟩⟩,⟨⟨(R u65 Z130 65),(R u12 Z1404 12),Z2678,(R Z3941 u14 14)⟩,⟨Z637,(R u98 Z1736 98),(R Z2933 u59 59),Z4032⟩,⟨Z964,Z2080,Z3201,Z4158⟩,⟨Z1186,Z2320,Z3704,Z1186⟩⟩,⟨⟨Z300,Z1469,Z2732,(R Z3961 u15 15)⟩,⟨Z663,(R u98 Z1827 98),Z2998,Z4055⟩,⟨Z1023,(R u98 Z2148 98),(R u63 Z3244 63),Z1023⟩,⟨Z1239,(R u112 Z2369 112),Z3774,Z1239⟩⟩,⟨⟨(R u65 Z434 65),Z1527,Z2783,Z3982⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z1916 34),(R u127 (R u123 Z3062 123) 127),(R Z4077 u32 32)⟩,⟨Z1072,Z2188,Z3339,Z1072⟩,⟨(R u18 Z1293 18),Z2513,Z3829,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u123 Z1371 123),(R u123 Z2635 123),Z3875⟩,⟨Z555,Z1643,Z2884,Z4014⟩,⟨Z924,(R u8 Z2030 8),(R u63 Z3127 63),Z4127⟩,⟨Z1154,(R Z2273 u76 76),Z3589,Z1154⟩⟩,⟨⟨(R u1 Z205 1),Z1433,Z2691,(R Z3945 u14 14)⟩,⟨Z647,Z1766,(R u123 Z2940 123),Z4036⟩,⟨Z970,Z2097,Z3223,Z4162⟩,⟨Z1210,(R (R Z2326 u111 111) u125 125),Z3721,Z1210⟩⟩,⟨⟨(R u103 Z341 103),Z1478,(R (R Z2747 u119 119) u125 125),(R Z3965 u15 15)⟩,⟨Z669,(R u98 Z1839 98),(R Z3013 u114 114),Z4061⟩,⟨Z1037,(R u98 Z2158 98),(R u63 Z3265 63),Z1037⟩,⟨Z1251,Z2375,Z3789,Z1251⟩⟩,⟨⟨(R u65 Z447 65),Z1533,Z2794,Z3986⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),Z3086,Z4087⟩,⟨(R u18 Z1094 18),(R Z2196 u59 59),Z3493,(R u18 Z1094 18)⟩,⟨(R u82 Z1316 82),(R (R Z2539 u97 97) u114 114),Z3835,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u123 Z1383 123),Z2647,Z3880⟩,⟨(R Z560 u76 76),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2904,(R Z4019 u32 32)⟩,⟨Z936,(R u103 Z2043 103),(R u63 Z3137 63),Z4131⟩,⟨Z1161,Z2289,Z3595,Z1161⟩⟩,⟨⟨(R u65 Z225 65),(R Z1445 u76 76),(R Z2697 u114 114),(R Z3951 u14 14)⟩,⟨Z652,(R u103 Z1789 103),Z2966,Z4045⟩,⟨(R u82 Z997 82),(R Z2114 u97 97),(R (R Z3227 u125 125) u128 128),Z4166⟩,⟨Z1217,(R u112 Z2357 112),Z3735,Z1217⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z1495 u95 95) u125 125),Z2753,(R Z3971 u15 15)⟩,⟨(R Z720 u80 80),(R u103 Z1880 103),(R u127 (R u123 Z3045 123) 127),(R Z4065 u32 32)⟩,⟨Z1051,Z2170,Z3318,Z1051⟩,⟨Z1271,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3801,Z1271⟩⟩,⟨⟨Z455,Z1538,(R u63 Z2808 63),Z3995⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1949 98),(R Z3096 u59 59),Z4097⟩,⟨(R u82 Z1109 82),Z2211,Z3531,(R u82 Z1109 82)⟩,⟨(R u82 Z1328 82),(R u34 (R u18 Z2561 18) 34),Z3841,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u12 Z1397 12),Z2656,Z3884⟩,⟨(R u16 (R u12 Z571 12) 16),(R u34 (R u1 Z1668 1) 34),(R (R Z2910 u119 119) u128 128),Z4028⟩,⟨Z950,Z2064,Z3177,Z4154⟩,⟨(R (R Z1180 u95 95) u119 119),Z2302,Z3620,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1453,Z2721,(R Z3957 u14 14)⟩,⟨Z657,Z1799,Z2990,Z4049⟩,⟨(R u82 Z1008 82),(R u34 Z2122 34),(R u63 Z3236 63),(R u82 Z1008 82)⟩,⟨(R Z1231 u72 72),Z2362,Z3756,(R Z1231 u72 72)⟩⟩,⟨⟨Z406,Z1500,Z2767,(R Z3977 u15 15)⟩,⟨(R (R Z771 u80 80) u95 95),(R u103 Z1893 103),(R u127 (R u123 Z3055 123) 127),(R Z4073 u32 32)⟩,⟨Z1064,Z2179,Z3331,Z1064⟩,⟨Z1282,Z2488,Z3823,Z1282⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z1542,(R u63 Z2821 63),Z4005⟩,⟨(R u82 Z902 82),(R u103 Z1997 103),(R u123 Z3105 123),Z4116⟩,⟨(R u82 Z1119 82),(R u12 Z2233 12),Z3540,(R u82 Z1119 82)⟩,⟨Z1341,(R Z2615 u59 59),Z3859,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
