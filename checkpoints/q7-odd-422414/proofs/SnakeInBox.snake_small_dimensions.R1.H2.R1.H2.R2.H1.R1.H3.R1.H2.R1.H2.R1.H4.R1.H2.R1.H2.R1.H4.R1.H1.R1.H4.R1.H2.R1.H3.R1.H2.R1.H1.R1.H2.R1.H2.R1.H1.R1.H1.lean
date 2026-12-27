import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2546780 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369502784) (lf 90119) (lf 90119)) (lf 1360113478899384334) (lf 133605361361107) (lf 3424537)) (node (node (lf 12013723795) (lf 133056342933606) (lf 12013723795) (lf 12013723795)) (lf 12416622741) (lf 121510733373595) (lf 3473761)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 1908841) (lf 13825064984)) (node (lf 1482925) (lf 129207314784459) (lf 66528306159669) (lf 14631067738))) (node (node (node (lf 5033385995) (lf 16643981379) (lf 5033385995) (lf 5033385995)) (lf 62126769446959) (lf 14564368595) (lf 3326245)) (node (lf 47832447000599) (lf 828762948696850582) (lf 123709890977949) (lf 3285391)) (node (lf 87421510402190) (lf 12953559225) (lf 132506789159081) (lf 102265050841116)) (node (lf 1035923583082487970) (lf 14832771277) (lf 16712114409) (lf 11677491246))) (node (node (node (lf 96217938927759) (lf 128657222615126) (lf 96217938927759) (lf 96217938927759)) (lf 106114751733905) (lf 118761685926038) (lf 3522871)) (node (lf 84628054252200188107210760) (lf 66524816023577) (lf 15101305049) (lf 3162491)) (node (lf 53328528777233) (lf 1745101) (lf 110016824868412175078228012) (lf 10940039198)) (node (lf 12416524425) (lf 53331750412365) (lf 876603) (lf 113261912113206))) (node (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8929043885775664726162) (lf 66526963769369) (lf 3440975)) (node (lf 120409073885339) (lf 103916399648923) (lf 1876195) (lf 123154966773776)) (node (lf 1008911880453062800) (lf 7047028807) (lf 1990771) (lf 136350046027806)) (node (lf 4094042157) (lf 123709085573265) (lf 1974465) (lf 119859250413626)))) (node (node (node (node (lf 9518817198302440800262) (lf 133053792796736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524477583) (lf 120410953375891) (lf 3326235)) (node (node (lf 14161436819) (lf 133056611369066) (lf 14161436819) (lf 14161436819)) (lf 1499191) (lf 120410617757850) (lf 3309923)) (node (lf 18144022454295) (lf 106115557187757) (lf 66527500755017) (lf 827416)) (node (lf 1368103) (lf 128657491853515) (lf 112434676543674628493180980) (lf 15704342563))) (node (node (node (lf 1171471) (lf 123159127523406) (lf 1171471) (lf 1171471)) (lf 62126769446929) (lf 16443449557) (lf 3326251)) (node (lf 30238650327047) (lf 35737953558581) (lf 123709890863261) (lf 3482023)) (node (lf 35736342749213) (lf 12953526433) (lf 1925227) (lf 117658213859356)) (node (lf 3825541159) (lf 1695823) (lf 136905641107641) (lf 123156980039726))) (node (node (node (lf 95668115996815) (lf 14362312790) (lf 95668115996815) (lf 95668115996815)) (lf 63225610018867) (lf 1777753) (lf 3473729)) (node (lf 32437673631771) (lf 136902151184567) (lf 15101272225) (lf 3383707)) (node (lf 53330676293657) (lf 1630279) (lf 132507057627309) (lf 105563719991326)) (node (lf 90068884532266470469812234) (lf 53331750412305) (lf 8389566557) (lf 12214640694))) (node (node (node (lf 1812111379) (lf 15435874405) (lf 1812111379) (lf 1812111379)) (lf 4094074931) (lf 136904298930391) (lf 3162451)) (node (lf 120409073868947) (lf 103366643826858) (lf 1892455) (lf 133050571571216)) (node (lf 811043) (lf 14564270279) (lf 7718199347) (lf 12214255651)) (node (lf 12684992683) (lf 123709085524113) (lf 3187075) (lf 126456320278586)))) (node (node (node (node (lf 1543626759) (lf 14362001475) (lf 1543626759) (lf 1543626759)) (lf 96768768655502) (lf 1089988771796639890) (lf 3473695)) (node (node (lf 116560313360530) (lf 136355548954736) (lf 116560313360530) (lf 116560313360530)) (lf 1396146674501730326) (lf 68725987057755) (lf 3457383)) (node (lf 1288047087694561294) (lf 864795044787683500) (lf 108807751456828358694338600) (lf 16107044888)) (node (lf 56628540203047) (lf 5167996941) (lf 1117027414004498612) (lf 16241279011))) (node (node (node (lf 43432789811215) (lf 128656685744206) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783081) (lf 48934106488855) (lf 3506479)) (node (lf 118208171532435) (lf 35737953558553) (lf 995415378645057692) (lf 3277173)) (node (lf 53328528793625) (lf 614467) (lf 129758144512202) (lf 15369207836)) (node (lf 7046897705) (lf 1504245711217672206) (lf 1024115) (lf 128654538260526))) (node (node (node (lf 1187857) (lf 126458467762266) (lf 1187857) (lf 1187857)) (lf 102816485367955) (lf 66526963769431) (lf 3178821)) (node (lf 50029859659787) (lf 1531963) (lf 133606435250403) (lf 10939924496)) (node (lf 123705863954589) (lf 118211393167559) (lf 1657386792527921232) (lf 119857371365406)) (node (lf 129205167055019) (lf 62128917192721) (lf 8389369917) (lf 131953610063926))) (node (node (node (lf 5570224147) (lf 16108003440) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 1008925627905638600) (lf 3359063)) (node (lf 51131384569883) (lf 1548349) (lf 1612345298024710182) (lf 10603446296)) (node (lf 1859747) (lf 15638077641) (lf 134706483585203) (lf 12885426211)) (node (lf 15906250925) (lf 8855446076609772716176) (lf 3326211) (lf 136351925076026)))) (node (node (node (node (lf 1812062219) (lf 15435874371) (lf 1812062219) (lf 1812062219)) (lf 62125695688749) (lf 7852433491) (lf 3195173)) (node (node (lf 30238247673875) (lf 16644014200) (lf 30238247673875) (lf 30238247673875)) (lf 101717107859607) (lf 68725987057741) (lf 3211625)) (node (lf 87421577519247) (lf 1441187618913452064) (lf 132506789404841) (lf 86871887822876)) (node (lf 127005338443943) (lf 14027432139) (lf 1693419988130267224) (lf 1335420))) (node (node (node (lf 43433863536651) (lf 13825441870) (lf 43433863536651) (lf 43433863536651)) (lf 132504104607919) (lf 1540278906820018198) (lf 3359031)) (node (lf 117658348609682) (lf 66524279136281) (lf 12986944727638820388896) (lf 3424633)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 1941613) (lf 133051376877596)) (node (lf 15637749927) (lf 114363102478478) (lf 942187) (lf 11677958190))) (node (node (node (lf 114909770817679) (lf 136354072559706) (lf 114909770817679) (lf 114909770817679)) (lf 133603213631667) (lf 66526963769429) (lf 3162443)) (node (lf 102815008792731) (lf 3959840811) (lf 827491) (lf 105562780467216)) (node (lf 106113677893777) (lf 117661570236615) (lf 16175177961) (lf 126454441230366)) (node (lf 3288703019) (lf 123709085573321) (lf 2040049) (lf 105565599039546))) (node (node (node (lf 10134659219) (lf 1015909) (lf 10134659219) (lf 10134659219)) (lf 12685058227) (lf 6241869899) (lf 3539287)) (node (lf 121508719763613) (lf 68723839311931) (lf 127558852821158) (lf 12214255640)) (node (lf 1482915) (lf 58829979639883) (lf 134156727763122) (lf 13825064995)) (node (lf 1433647) (lf 102158438020455122562727954) (lf 3514795) (lf 117660629778496))))) (node (node (node (node (node (lf 155659) (lf 126456722931776) (lf 155659) (lf 155659)) (lf 1360112928808026126) (lf 120410819158163) (lf 3490073)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 120960977617098) (lf 3490145)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 66528037642343) (lf 14362001432)) (node (lf 1876141) (lf 129207314800843) (lf 68727597867093) (lf 15033720928))) (node (node (node (lf 5033517067) (lf 1015875) (lf 5033517067) (lf 5033517067)) (lf 62125695688721) (lf 14832804051) (lf 3162407)) (node (lf 30238650327059) (lf 101167352037526) (lf 121510733455517) (lf 3375473)) (node (lf 1318945) (lf 12953559217) (lf 8855486620552901755048) (lf 105563585773596)) (node (lf 1035927981128999074) (lf 15906513101) (lf 16712114393) (lf 113261375242286))) (node (node (node (lf 113810124972175) (lf 131955757547606) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 972895731106496662) (lf 3350935)) (node (lf 1269787) (lf 106115288719541) (lf 123709890961569) (lf 3187075)) (node (lf 53330676293661) (lf 1876173) (lf 132507057873101) (lf 95668115193886)) (node (lf 15637881001) (lf 62127843434573) (lf 745531) (lf 117659958689846))) (node (node (node (lf 7674638256168252833928) (lf 133055940280416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8929061900174174208146) (lf 123709622509781) (lf 3457359)) (node (lf 102815008776339) (lf 103916399583387) (lf 1908965) (lf 126453501706256)) (node (lf 319523) (lf 7047094345) (lf 7852679251) (lf 10604216350)) (node (lf 7315267629) (lf 132505178595473) (lf 1843393) (lf 123157785346106)))) (node (node (node (node (lf 1335443) (lf 136352327729216) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 133605092909203) (lf 3522845)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772698647) (lf 1810525) (lf 3342691)) (node (lf 18144022454287) (lf 106115557187741) (lf 66527500754985) (lf 1875992)) (node (lf 30239724216359) (lf 1679437) (lf 136905641320661) (lf 15704809578))) (node (node (node (lf 17043571204107) (lf 13825253454) (lf 17043571204107) (lf 17043571204107)) (lf 106114751783085) (lf 14564368533) (lf 3359023)) (node (lf 47830836371463) (lf 31339772813337) (lf 1008927827197329612) (lf 3506545)) (node (lf 53328528793629) (lf 12953460897) (lf 130307900334283) (lf 119857237147676)) (node (lf 3825606697) (lf 1504246261309063238) (lf 16712016089) (lf 11677769774))) (node (node (node (lf 113260302041231) (lf 123159932829786) (lf 113260302041231) (lf 113260302041231)) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3506497)) (node (lf 50029859676187) (lf 136901614297257) (lf 1013430876934635680) (lf 9663873040)) (node (lf 53330676293649) (lf 47834058006599) (lf 1067481769849749676) (lf 10603749406)) (node (lf 102816082665643) (lf 62127843434513) (lf 8389566525) (lf 15369420854))) (node (node (node (lf 3422724115) (lf 15436914790) (lf 3422724115) (lf 3422724115)) (lf 7852171315) (lf 136903762043081) (lf 3277139)) (node (lf 981871590655615122) (lf 103366643826842) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 1368227) (lf 15638012103) (lf 63228563054643) (lf 12215148598)) (node (lf 11611234445) (lf 132505178546321) (lf 3227907) (lf 128655343566906)))) (node (node (node (node (lf 2617368583) (lf 14630469699) (lf 2617368583) (lf 2617368583)) (lf 96218677297294) (lf 1089990970819895442) (lf 3490079)) (node (node (lf 116560313417877) (lf 16107143280) (lf 116560313417877) (lf 116560313417877)) (lf 1396146124410372118) (lf 53332555816989) (lf 3506535)) (node (lf 1288046537603203086) (lf 864795044384964764) (lf 108807751488355205353373736) (lf 16241279000)) (node (lf 56628540137479) (lf 6241787981) (lf 1103514964915290292) (lf 16241680498))) (node (node (node (lf 43433863553039) (lf 131955220676686) (lf 43433863553039) (lf 43433863553039)) (lf 97318524493969) (lf 1540279456911474758) (lf 3522863)) (node (lf 118209782145171) (lf 66524816023607) (lf 1008927826794610844) (lf 3309941)) (node (lf 35736342749201) (lf 680003) (lf 129758144512170) (lf 126454307012636)) (node (lf 11879653543) (lf 114912858300559) (lf 1024107) (lf 131953073193006))) (node (node (node (lf 44532435656719) (lf 128657491050586) (lf 44532435656719) (lf 44532435656719)) (lf 133603213615283) (lf 53332287348761) (lf 3260741)) (node (lf 50031738740763) (lf 4094124083) (lf 1053968771944571042) (lf 95667175669776)) (node (lf 106113677910161) (lf 127007486189767) (lf 1657386792527921200) (lf 123155906297886)) (node (lf 837765199746654370) (lf 123709085573325) (lf 68727329366077) (lf 133053121708086))) (node (node (node (lf 3422773267) (lf 16241279077) (lf 3422773267) (lf 3422773267)) (lf 4094074901) (lf 1117015867454554312) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 35738222026805) (lf 128108608643239) (lf 286744)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 133605898215603) (lf 12886237248)) (node (lf 12684992653) (lf 1728595) (lf 3350935) (lf 12483264570)))) (node (node (node (node (lf 2885804043) (lf 15704342595) (lf 2885804043) (lf 2885804043)) (lf 35737416622121) (lf 5704933397) (lf 3227941)) (node (lf 30238650343447) (lf 100617327796375) (lf 68725987057693) (lf 3309929)) (node (lf 87971601793174) (lf 1441187618913386528) (lf 136904835915977) (lf 10940022812)) (node (lf 127005875314855) (lf 14832738507) (lf 1693419988130267192) (lf 100067235512366))) (node (node (node (lf 25840603750407) (lf 119861129461846) (lf 25840603750407) (lf 25840603750407)) (lf 132503030849681) (lf 119311441748167) (lf 3424567)) (node (lf 117659959222418) (lf 35737953542169) (lf 1585320401323098144) (lf 3449251)) (node (lf 35736342732825) (lf 1679561) (lf 68727060930667) (lf 136349911810076)) (node (lf 12416589993) (lf 114363102445710) (lf 942171) (lf 102266795671606))) (node (node (node (lf 7674566190327676371080) (lf 14630748250) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133602945163411) (lf 53332287332377) (lf 3244363)) (node (lf 120407194837147) (lf 3959840795) (lf 860261) (lf 9664225296)) (node (lf 123705863938193) (lf 126457663258823) (lf 16175177905) (lf 128653464518686)) (node (lf 4094009387) (lf 132505178595529) (lf 2040033) (lf 12482797626))) (node (node (node (lf 12013707411) (lf 1876092) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 6241869851) (lf 3318163)) (node (lf 121508719730837) (lf 68723570860061) (lf 1044962122311188646) (lf 12482723864)) (node (lf 1417385) (lf 99740291233316286277107722) (lf 133605831098546) (lf 13825761358)) (node (lf 26941189316623) (lf 120410953392339) (lf 3547567) (lf 119859653066816))))) (node (node (node (node (node (lf 548875) (lf 128655746220096) (lf 548875) (lf 548875)) (lf 97318524510375) (lf 133604958691475) (lf 3522841)) (node (node (lf 12013756563) (lf 15436054630) (lf 12013756563) (lf 12013756563)) (lf 12685058197) (lf 120960977617050) (lf 3514795)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 62129454243913) (lf 14630469656)) (node (lf 1876149) (lf 119860593524939) (lf 68727597867061) (lf 1876131))) (node (node (node (lf 112710479126669) (lf 117661569302606) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 16443416787) (lf 3162411)) (node (lf 47830836371475) (lf 100617260679318) (lf 121510733389981) (lf 3441009)) (node (lf 18144022470681) (lf 12953559201) (lf 9150634525732254580904) (lf 10469531676)) (node (lf 1035927981531652258) (lf 15906611405) (lf 16712114361) (lf 117659421818926))) (node (node (node (lf 113811198713999) (lf 133055269191766) (lf 113811198713999) (lf 113811198713999)) (lf 8855301943827363070096) (lf 118761685827734) (lf 3375425)) (node (lf 17044376608787) (lf 136901614297269) (lf 15101305041) (lf 3219847)) (node (lf 35736342700049) (lf 1876181) (lf 132507057873069) (lf 100066161770526)) (node (lf 15637749897) (lf 53331750412361) (lf 13946297028757492023354) (lf 119858981978166))) (node (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 136903762043093) (lf 3490127)) (node (lf 120407194820755) (lf 102816351084699) (lf 1941733) (lf 128652524994576)) (node (lf 352291) (lf 7047028745) (lf 7852679219) (lf 11677319203)) (node (lf 7315365933) (lf 123709085556881) (lf 136355549806784) (lf 12483076154)))) (node (node (node (node (lf 1327250) (lf 12885917760) (lf 1327250) (lf 1327250)) (lf 96768768688294) (lf 133605361344659) (lf 3359007)) (node (node (lf 29139004497941) (lf 15704490090) (lf 29139004497941) (lf 29139004497941)) (lf 1396146674501828646) (lf 53332555817045) (lf 3359079)) (node (lf 1288047087694594070) (lf 103916399665309) (lf 66528037642281) (lf 15435874328)) (node (lf 56628003282983) (lf 5436448843) (lf 136905641320629) (lf 16107044899))) (node (node (node (lf 17043571204103) (lf 15369617486) (lf 17043571204103) (lf 17043571204103)) (lf 97318524526737) (lf 16443482325) (lf 3440943)) (node (lf 47832447049751) (lf 66524279136309) (lf 1008927827197329564) (lf 3539313)) (node (lf 18144022437905) (lf 869298094524989600) (lf 130307900137643) (lf 123155772080156)) (node (lf 3288670217) (lf 1504246261309063182) (lf 16712016057) (lf 15369355310))) (node (node (node (lf 113261375783055) (lf 14630559834) (lf 113261375783055) (lf 113261375783055)) (lf 102816619602099) (lf 66526426882133) (lf 3522881)) (node (lf 32437673615379) (lf 1116994424628740264) (lf 1859683) (lf 85771570872336)) (node (lf 88521357631633) (lf 56630151028807) (lf 1080994217999302828) (lf 113260301500446)) (node (lf 129204361732267) (lf 62128917192781) (lf 8389501021) (lf 126456051843126))) (node (node (node (lf 1812127763) (lf 15705350250) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 136904298930377) (lf 3293523)) (node (lf 1286173) (lf 103366643761306) (lf 1612345848116297766) (lf 9664692240)) (node (lf 1400995) (lf 13490512009) (lf 134706483716307) (lf 12482723875)) (node (lf 15906218155) (lf 132506252353681) (lf 3285391) (lf 131953878499386)))) (node (node (node (node (lf 2617434119) (lf 15033172035) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 5973385299) (lf 3522847)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 68725718605853) (lf 3539303)) (node (lf 88521357615255) (lf 1581121) (lf 136905372803303) (lf 16643981336)) (node (lf 88859811120682653817520134) (lf 7315529805) (lf 1117027413064843444) (lf 16644333688))) (node (node (node (lf 25840603750411) (lf 133054732320846) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849705) (lf 1540279456911474710) (lf 3277107)) (node (lf 118209782210711) (lf 31339772715033) (lf 1843297) (lf 3252619)) (node (lf 53328528793617) (lf 811075) (lf 129758144315562) (lf 128653330300956)) (node (lf 12416524455) (lf 113813078204559) (lf 1024091) (lf 133052584837166))) (node (node (node (lf 82209907429036952849072140) (lf 131956025983066) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133602810945683) (lf 66526426882121) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 4094124075) (lf 1089997568963535010) (lf 100065222246416)) (node (lf 123705863954577) (lf 127008023060679) (lf 1657386792527724592) (lf 10604027934)) (node (lf 1053937981860438178) (lf 132505178595533) (lf 68727329235005) (lf 136351656640566))) (node (node (node (lf 5570256915) (lf 16242221170) (lf 5570256915) (lf 5570256915)) (lf 7852236853) (lf 1794139) (lf 3473751)) (node (lf 121508719730843) (lf 35738222026797) (lf 127008828350631) (lf 1335320)) (node (lf 1384611) (lf 15638012041) (lf 134156727894226) (lf 548899)) (node (lf 15906349229) (lf 47834460741651) (lf 3449251) (lf 12885450816)))) (node (node (node (node (lf 5033287691) (lf 16107044931) (lf 5033287691) (lf 5033287691)) (lf 62125695688745) (lf 6241853525) (lf 3260709)) (node (lf 47830836387863) (lf 101167352135846) (lf 123709890978005) (lf 3342697)) (node (lf 87971601793166) (lf 1441187618644951072) (lf 136904835915945) (lf 95667980976156)) (node (lf 127005875364007) (lf 15906480331) (lf 1693419988130136120) (lf 102266258800686))) (node (node (node (lf 43432789794823) (lf 123159664394326) (lf 43432789794823) (lf 43432789794823)) (lf 106114751766673) (lf 118211661586583) (lf 3473719)) (node (lf 48930482233367) (lf 66524816023605) (lf 1585320401323032608) (lf 3506553)) (node (lf 53328528777241) (lf 1745097) (lf 68727060930637) (lf 10469998620)) (node (lf 11879653513) (lf 113813011087502) (lf 942139) (lf 105565330604086))) (node (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213598867) (lf 66526963769417) (lf 3342667)) (node (lf 102814874558611) (lf 3959775259) (lf 893029) (lf 113259361976336)) (node (lf 123708011454621) (lf 126458200129735) (lf 16175145137) (lf 131951999451166)) (node (lf 3020251149) (lf 114912858284177) (lf 2040001) (lf 113262180548666))) (node (node (node (lf 14161191059) (lf 128658296356966) (lf 14161191059) (lf 14161191059)) (lf 16443154611) (lf 6107586587) (lf 3375457)) (node (lf 121508719730829) (lf 35738221977629) (lf 127558852591782) (lf 12885426200)) (node (lf 1482921) (lf 120410416455883) (lf 2007157) (lf 14362632278)) (node (lf 1360113478899417126) (lf 133605092925651) (lf 3383707) (lf 123158187999296))))) (node (node (node (node (node (lf 548883) (lf 131954281152576) (lf 548883) (lf 548883)) (lf 97318524510351) (lf 133605361377491) (lf 3244315)) (node (node (lf 14161240211) (lf 131957099724906) (lf 14161240211) (lf 14161240211)) (lf 16443220149) (lf 120960977551514) (lf 3539297)) (node (lf 1302559) (lf 106115557187765) (lf 62129454243881) (lf 15033171992)) (node (lf 1026919682631073954) (lf 128656686547147) (lf 66528305913909) (lf 15436374118))) (node (node (node (lf 112161730035853) (lf 119860592590926) (lf 112161730035853) (lf 112161730035853)) (lf 62126769446953) (lf 14832836821) (lf 3244331)) (node (lf 47832446984211) (lf 1515577) (lf 123709890928797) (lf 3457393)) (node (lf 18144022470673) (lf 12953526449) (lf 9150666052578913616040) (lf 113260167282716)) (node (lf 1384489) (lf 15906480269) (lf 136905641238713) (lf 119858445107246))) (node (node (node (lf 113811198828687) (lf 136353804124246) (lf 113811198828687) (lf 113811198828687)) (lf 1466419) (lf 118211594469526) (lf 3440961)) (node (lf 17044376608779) (lf 106115288719529) (lf 15101304993) (lf 3342715)) (node (lf 53328528744465) (lf 125358554317000) (lf 130307900154029) (lf 102265185058846)) (node (lf 1400875) (lf 62128917192783) (lf 8389566573) (lf 123157516910646))) (node (node (node (lf 1543675923) (lf 15033401440) (lf 1543675923) (lf 1543675923)) (lf 3825639475) (lf 123709622509769) (lf 3539279)) (node (lf 120409073901723) (lf 846779546229620890) (lf 2007269) (lf 131951059927056)) (node (lf 417827) (lf 14027399367) (lf 64329148424243) (lf 11678277678)) (node (lf 11879686315) (lf 132505178579089) (lf 3162371) (lf 15369453626)))) (node (node (node (node (lf 1006706695) (lf 13825065027) (lf 1006706695) (lf 1006706695)) (lf 96768768688270) (lf 981902380739747986) (lf 3440927)) (node (node (lf 46731190542357) (lf 133057014022256) (lf 46731190542357) (lf 46731190542357)) (lf 1396146674501828630) (lf 53332555817037) (lf 3424615)) (node (lf 1288047087694594062) (lf 103916399599773) (lf 108807456308923179341512744) (lf 15704342552)) (node (lf 56628540153895) (lf 6241755211) (lf 134706483601589) (lf 16107462768))) (node (node (node (lf 25840603766799) (lf 126457662455886) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849709) (lf 1761367) (lf 3457327)) (node (lf 100615985488019) (lf 35737953558569) (lf 1008927827197264028) (lf 3178869)) (node (lf 35736342749209) (lf 581699) (lf 129207851638955) (lf 10469810204)) (node (lf 7046832169) (lf 1504246261309030414) (lf 1121530463204868280) (lf 126455514972206))) (node (node (node (lf 113261375897743) (lf 15369715802) (lf 113261375897743) (lf 113261375897743)) (lf 133602945179827) (lf 53332287348809) (lf 3547567)) (node (lf 32437673615371) (lf 1116998273120764072) (lf 106994141370980030466244642) (lf 86871082516496)) (node (lf 106113677910173) (lf 56630687948871) (lf 1974385) (lf 117658348077086)) (node (lf 129205167038635) (lf 62128917192777) (lf 8389500989) (lf 128655075131446))) (node (node (node (lf 3422740499) (lf 16107044965) (lf 3422740499) (lf 3422740499)) (lf 3825639445) (lf 9150593986187843240136) (lf 3342675)) (node (lf 33537051025429) (lf 102816283967642) (lf 1612345848116068390) (lf 10469212184)) (node (lf 1466531) (lf 14564335817) (lf 134706483716275) (lf 12483584058)) (node (lf 12685025453) (lf 8855446076609906966728) (lf 3293443) (lf 133053390143546)))) (node (node (node (node (lf 13423149193) (lf 827459) (lf 13423149193) (lf 13423149193)) (lf 35737416622125) (lf 6241820755) (lf 3178789)) (node (node (lf 17044108140563) (lf 16241361010) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957911) (lf 68725987057749) (lf 3178857)) (node (lf 88521357615247) (lf 1441187618913452080) (lf 132506789404873) (lf 1015832)) (node (lf 100617059377319) (lf 7315628109) (lf 2039929) (lf 1015843))) (node (node (node (lf 43432789794827) (lf 136353267253326) (lf 43432789794827) (lf 43432789794827)) (lf 106114751783057) (lf 1540279456911376406) (lf 3309875)) (node (lf 100066162565266) (lf 66524279136297) (lf 1585320401323098192) (lf 3375481)) (node (lf 53330676293663) (lf 696397) (lf 129207784521898) (lf 131951865233436)) (node (lf 11342766217) (lf 114363102478534) (lf 1024059) (lf 136351119769646))) (node (node (node (lf 114908697059469) (lf 133055537627226) (lf 114908697059469) (lf 114908697059469)) (lf 102816619585683) (lf 66526426882073) (lf 3342661)) (node (lf 87421711769747) (lf 4094124059) (lf 1089999767986790562) (lf 102264245534736)) (node (lf 123708011454623) (lf 127008023109831) (lf 1657386792259289136) (lf 15369224222)) (node (lf 1053944578930204834) (lf 114912858316945) (lf 68726792364093) (lf 12214829110))) (node (node (node (lf 5570453523) (lf 16644874360) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 6241869907) (lf 3490135)) (node (lf 103914654638229) (lf 35738222026781) (lf 127558852821190) (lf 11677319192)) (node (lf 1417379) (lf 1663051) (lf 134156727894194) (lf 1335363)) (node (lf 15906218125) (lf 63228026216531) (lf 3482023) (lf 113262583201856)))) (node (node (node (node (lf 2885902347) (lf 16241279043) (lf 2885902347) (lf 2885902347)) (lf 35737416622097) (lf 7852499029) (lf 3309861)) (node (lf 30238247673863) (lf 101167352135830) (lf 123709890977997) (lf 3244397)) (node (lf 87971601760398) (lf 11806208974138999439392) (lf 136905372803273) (lf 100066027552796)) (node (lf 819750800968704162) (lf 13758980237) (lf 1693419987324829752) (lf 105564793733166))) (node (node (node (lf 43433863667727) (lf 126458199326806) (lf 43433863667727) (lf 43433863667727)) (lf 132503030833297) (lf 118761685926086) (lf 3506487)) (node (lf 84628054252200188107210772) (lf 35737953443865) (lf 1585320401054597152) (lf 3539321)) (node (lf 35736342732817) (lf 1876169) (lf 68727060930605) (lf 10603487262)) (node (lf 15637815465) (lf 1712209) (lf 876635) (lf 12214362166))) (node (node (node (lf 7674638256168252850316) (lf 128657893703776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6863008549520194945170) (lf 53332287234073) (lf 3359055)) (node (lf 120407060603027) (lf 103916399648939) (lf 958565) (lf 119856431841296)) (node (lf 123708011454609) (lf 1646665) (lf 1085497268139327664) (lf 133051511095326)) (node (lf 7315234859) (lf 132506252353743) (lf 1974497) (lf 117660227125306))) (node (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 12685090997) (lf 121510733439179) (lf 3440993)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 127008761233574) (lf 548888)) (node (lf 1876137) (lf 129206509478091) (lf 68727597867123) (lf 14630469667)) (node (lf 1360113478899417102) (lf 118211795902611) (lf 3457297) (lf 12885729344))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x150244dc407087d 0x8a43cf454189ba 0x88436c489d8446 0xeaa44ec89d0da6) (w 0xdbc1a3489f878e 0xef41b383b89143 0x229644e85569147 0x1a32453c02f03fd)) (q (w 0x22ae32288a98d92 0x1914306c6c90c19 0x18b2457c10d115b 0x22ce34788b18d76) (w 0x22d642e850310c9 0x43245bc6c90c89 0x1fc17548b981a6 0x22f61eb83b89177))) (q (q (w 0x192a326c5fb0c99 0x22fe309831d0bf2 0x1ae2460c0c305d5 0x231632388c38d76) (w 0x231e35c86bb0d49 0x13da464c36f08e5 0x1b2431548cb89a2 0x233e35d867e919b)) (q (w 0x234e25f88d18d72 0x4dc25f48d58b3a 0x2366281859891af 0x44446dc60d0cf9) (w 0x237e36486b691bb 0x1ae62fa86b90b39 0x19f2470c8c311b1 0x22a435b48e38d92)))) (q (q (q (w 0x140c46c84eb11cb 0x23a635d864691cf 0xa7a475c5f70d21 0x22dc31548ed836a) (w 0x23be46f8638916f 0x120a478c4610e05 0x6e429348f38706 0x23de203848291eb)) (q (w 0xeec47cc3991141 0xf5c1ee834691f7 0x15ec27a82a487af 0x228c1ae48fd84b6) (w 0x17ec30a48ff877a 0x240e0e882129203 0xa7a482c19103f9 0x2334351490784b2))) (q (q (w 0x242e22b87069213 0xc72486c25905d1 0x1aa4308490f8442 0xd241de49118c5e) (w 0x22e605688b89227 0x245608f807f0239 0x245e12e80e305d5 0x24663a181d10e8d)) (q (w 0xa7a48dc5c31095 0x17043f0491d812a 0x394242491f8b7e 0x23ee47d83bc9243) (w 0x66c27e81c30539 0x229628188a49247 0x249609b81330dc1 0x249e0b7825d0019))))) (q (q (q (q (w 0xa32494c155023d 0x10a42ba492b8566 0xc5a496c3fd0882 0xa0c2ca492f85f2) (w 0x87428685529263 0xd9c1b784448a1b 0x231e46385529267 0x244408749358b3e)) (q (w 0x43c17888c0926f 0x17dc32286110632 0x17f6315862f0bfa 0x18ae098809b0221) (w 0x47a460c27704bd 0xe0c39a493982ae 0x23e249dc72b0e4e 0x67427c48f98842))) (q (q (w 0xc6c4568110927b 0x1df63be800c927f 0x25063cd80470f81 0x1a0a3b5c76b0019) (w 0x251632589438d0a 0x1aa43314947897a 0x252e34286649293 0x17d431d494d8c62)) (q (w 0x254646d84bc929f 0x1fca4a9c0df0019 0x1f824aac7e10b6a 0x324a9c76f12a6) (w 0x38406e87818f02 0x251c18d495392a6 0x255e3cc800c928f 0x323b9c7730019)))) (q (q (q (w 0x1dbc00647838f06 0xce42f986568edf 0xf641a349598c42 0x25761ab83b692b7) (w 0x18ba4adc49f12b5 0x1924100862f8bee 0xf4e1e9834692bf 0xd1c3c2c7850019)) (q (w 0x258e072800c92c3 0x16724b2c6c90c71 0x25943224967918a 0x18fa4b5c29112d3) (w 0x184c148896d8bf2 0x25c635d867292df 0x25d621b89738c1e 0x1adc4bbc6c90ce1))) (q (q (w 0x25ee4a7860e92f3 0x1ab62ab85fb0d59 0x25f6309896d0525 0x19822fdc5fb0c65) (w 0x674152497f92e2 0x1f0c22887d49303 0x25dc33e49838f8e 0x17e62fc8612930b)) (q (w 0x1e643dc822b030d 0x17b431a461390f6 0x1ee22f6c61d0496 0xce2309c6130462) (w 0x1e640c3461d8ca2 0x17cc310463590f6 0x139c2bb45f382e6 0xc6a3ccc4e10c43)))))) (q (q (q (q (q (w 0x39c0904987928a 0x262e20484409313 0x26360b5816f0549 0x14d24c7c1d10419) (w 0x11c090499183a2 0x2656042800c9327 0x46a4cbc4d10a65 0x266e057899981ca)) (q (w 0x197a4cec5dd0e29 0x268633e899f8d92 0x13442bd49a3875e 0x269e34784ee934b) (w 0xebc4d4c9490c21 0x17d62fa89a69357 0x269e0cc851909f9 0x18ea4d6c8eb0ce9))) (q (q (w 0x26ac08848b19162 0x4424d7c7430f46 0x170c42949b192ea 0x84a48fc91f0fd6) (w 0xbdc39e49b3833a 0xc143dc49b585f2 0xc1444649b78e3a 0x22fc08849b98e6a)) (q (w 0x26f63b3800c9377 0x324c6c98d0019 0x139c2ba477b8ef6 0x244408849bf89c2) (w 0x15242af49c18402 0x5ac0d0454987aa 0xc1c12682e88343 0x271612b829e9387)))) (q (q (q (w 0x1eda4e3c5f70d4d 0x212a4e4c7a508a2 0x12563968867092a 0x272e0f481f50a69) (w 0x12224e6c21f0639 0xe641c449cf87e6 0x12241cd838693a3 0x64442849d3890a)) (q (w 0x91c17449d58f8a 0x276635b859e93af 0x152a4edc3bf0775 0x9fc175454b89ca) (w 0x22c410149dd84ee 0x185c36185e693bf 0x16724f0c1730012 0x23bc2ce49e388c2))) (q (q (w 0x7fc45b831a93cb 0x17a42f3800893cf 0xa44477859e8bcf 0x75e0f381d68bd3) (w 0x1c52477c4230965 0x1e7a4f4c2b10566 0x12124f5c79b0566 0xf6c1a349ed81ce)) (q (w 0x27c603f800c93df 0x278a4f9c2b90b39 0x25409049e38572 0x27de0c884f093eb) (w 0x13560b884e109a9 0xef24fcc5f70c79 0x25a449549fb8706 0x140c2cf49fd863a))))) (q (q (q (q (w 0x17de2fb864893ff 0x1a9a500c1d1041d 0xacc3a445f78bee 0x280e15887068d4f) (w 0x281607484090911 0xa3a503c0830235 0x282e18c8a0992d2 0x83a506c0e90909)) (q (w 0x83a507c1e903de 0x27e43484a118366 0x242648481fe93f3 0xc6227dc1b709f5) (w 0x19a231dc63b11d2 0x194632886698d86 0x1c1a32cc6c30cb1 0x12744ad48e98142))) (q (q (w 0x284e02389bc92b7 0x1b9a50ac3830911 0x7e411087b3043e 0x286615c880a942f) (w 0xd6a50dc35309ed 0x2876223844106d2 0x287e23383510889 0x1222510c283059d)) (q (w 0x14ec2aa4a23880e 0x130e2618440944b 0x46a347c6bb0d1d 0x23b40d044c98992) (w 0x289e1ab83bc91db 0xd1a514c49f090d 0x127c2414a2b893e 0xbee17d8722945b)))) (q (q (q (w 0x1104517c427068d 0xee2499c3a11266 0xd441db4a31808e 0x130e26184849467) (w 0x197a51ac3690881 0xe6c24248df91be 0x28e60728120946f 0x91251dc07f0909)) (q (w 0x23e42224a3d8302 0x118c233834691f3 0x29060bd82ce947f 0x28aa521c423068d) (w 0x115c2ce4a45893a 0x292612382ee948f 0xa42525c4c70239 0x1ff24fcc4ef13f2))) (q (q (w 0x15f42cd4a4d8bb6 0x29460cf84f8949f 0x15521e9c3d907a5 0x1ab431943d99212) (w 0x1ab60da81a08c67 0x214484c8ed0549 0x32529c0af0236 0xa1c2ca46f58dea)) (q (w 0x5d60ba800c94ab 0xa9252bc4cd0aed 0x1fc49c4a5984b2 0x9641774a5b823a) (w 0x297e18482ec94bb 0x1c324acc95902e5 0x13842694a618322 0x298e04180ba89a7))))))) (q (q (q (q (q (q (w 0x12ea532c36906b1 0xd042574987930e 0xf4425f44ad895a 0x299e34286aa895f) (w 0x15d2534c4070881 0x10042428a6b885a 0x29be1c183b694db 0x1ebc1a787a307a6)) (q (w 0x29c61a487ad09a2 0x12ea539c4a10909 0x28d42234a7588a6 0x17b62f68172946b) (w 0x10d253bc26b0aca 0x165253cc10d12e6 0x29ee2bc84410852 0x122c08688db0975))) (q (q (w 0x288c24180c314fb 0x28dc2444a7f880e 0x2a0604e810c946f 0x1352541c2590af5) (w 0xd9c27e4a8589ea 0xe1c2414a8786e2 0xa3c4bd81109513 0x2a3618283189517)) (q (w 0xbaa4b3c9670631 0x14bc1774a8f81ce 0x2a4e07384891523 0xeb454ac9a1096d) (w 0xdb400b4a97878e 0x10dc4c284be9533 0x9f414382e89537 0x2a7e46d84be953b)))) (q (q (q (w 0x3240864aa1821e 0x1184469859e9547 0x114c4ba48d38a06 0x18a552ca81013a) (w 0xd5c2234017802e 0x28465088212954f 0xc72554c5e30625 0x10c1dd4aab913a)) (q (w 0x299e5338682955b 0x1542557c2590aed 0x472282c505079e 0x2ac6021814d01b2) (w 0x534559c0db0239 0x2ade04d86f6956b 0xeaa55cc1310ded 0x2af625f8abb9342))) (q (q (w 0x1c724b6c96d0ced 0x25ec1474abf8926 0x19cc46784ba9583 0x43423e8434919f) (w 0x193c36486150ce2 0x44223ec6870cfa 0x43230ac43512e6 0xf1c2a84ac3953e)) (q (w 0x25d64ba810c958b 0x146427c4ac7815a 0xf1425f4ac98336 0x2b361e486d29597) (w 0x12ea567c12b0e39 0x118437b4ab99572 0x2b4e2da87b895a3 0x1ee232bc6570671))))) (q (q (q (q (w 0x2a9437b4ad58b6e 0x384567810c95af 0x2b3c25d4ad98186 0x1bda567c48b0946) (w 0x238c31c4adb88ae 0x2b7656987a68c73 0x1bdc05081491535 0x2b8622986f695bf)) (q (w 0x19da571c5db0f51 0x16dc3ce46778d0a 0x15e43b3899495cb 0x2b742448483085a) (w 0x1104040800c95cf 0x2bae2da87a695d3 0x2b744cac9950909 0x1d9c2ba857b085a))) (q (q (w 0x2a32573cae70a56 0x1902576c6870c9a 0x2b843d246418c9e 0x2bb657684ba95df) (w 0x2b5a578cad50f39 0x299c25b4ad78256 0x2b642424af38aa2 0x1aec33e860f159e)) (q (w 0x10dc33886730d92 0x233c21b4673815a 0x1c7437b80a1027a 0x39c242848b0946) (w 0x19ce3cd86730e86 0x10fa567c5dd0f3d 0x10c3a14ad986b6 0xd741db4af58da6)))) (q (q (q (w 0x2be646d810e95ef 0xa7257dc3c70aa9 0x5f40d04afd8342 0x1e9a580c29d15ff) (w 0xe941ce8ad30906 0x2b9e3d68ae7068e 0x1bda581c0ad0219 0x100456e4b058582)) (q (w 0x2b6c2194b07868e 0x195433d86b295b7 0x13aa584c3390b12 0xddc1d54b0b8a06) (w 0x19fc4b88434961b 0x2c46163829c961f 0x32589c083053d 0x1d9c56987a7081a))) (q (q (w 0xd6427b4ae795ce 0x13dc47a84fe962b 0x2c5e14382ea91eb 0x15e458cc5a30881) (w 0x29fa58dc25b0166 0x4ac224879b156e 0x343a184411636 0x1c743b3896313e2)) (q (w 0x28dc1c08483094a 0x1eb41a38ad30f4e 0xdfc57b496395c6 0x28b61c08a2c93e3) (w 0x6e42914a7f8f4e 0x39c56b8742956f 0x30c3d285b70f3a 0xd3c3d68347146e)))))) (q (q (q (q (q (w 0xe8438e8af70f46 0x1e9c1c08483094a 0x1e943d683470b6a 0x15e24b1c7af12c6) (w 0x2b8a56bc58d049e 0x12da4b1c7b912c6 0x1652571c437130a 0x2140e985790302)) (q (w 0x1e9c51b800d01d2 0x1d9c1bf85350b6a 0x2c6e3d6834715ce 0xd3432ac6550671) (w 0x133430f84eb0cf6 0x16140d5857502e6 0x167c2ab857d0b06 0x1af434986ab11b2))) (q (q (w 0x12dc29f86830d0a 0xd361e3850315e6 0x12443d383810905 0x2b64224834d0916) (w 0x1e843d48b1b0f46 0xe2c3d787ab0eca 0x1edc3d987ad068e 0x9f42ca458592c6)) (q (w 0x29fa58dc5750af6 0x1eb41a385850b6a 0x1e8c4e4834c8b0b 0xe8424f8af70f52) (w 0x1e9c1c084830916 0x1d943d085850b6a 0xd1c1c587af0f56 0x258c3db87b30f5a)))) (q (q (q (w 0xb0409d8318869b 0xd361a687b88b0b 0x12ea4b1c8d10b31 0x52c57a4a7f8256) (w 0x268425e4af5826e 0x60453d4b1d875a 0x3a4042807f03a6 0x28dc3b385d9001a)) (q (w 0xe041a68ae70a6a 0x2b4c3d387ad068e 0x1946328833894f7 0x1424033841b07f2) (w 0x13ac0798433086e 0x1b24349860b0ce2 0x1a1c33e86850c9e 0x1e8c25d834f0d06))) (q (q (w 0x29ec3d28af71392 0x1ea43cf83050286 0x127c3dc85e10e3a 0x30c24584a50742) (w 0x1eac3d08a370906 0x14c4266838b0ac2 0x1e9c2ec87b70702 0x1eb41a3834d15a6)) (q (w 0x12fa1a6c7af15ce 0x197c44f438b9346 0x1194574441b8d92 0xb961728ae48ce3) (w 0x2b7a341c5350912 0x48c25e4a7b8892 0x39c242811b0916 0xa3c04a80ad0e86))))) (q (q (q (q (w 0x1e6c53d85af054e 0x16dc280879d04b2 0x19f431e869309d6 0x199436486a90d0a) (w 0xf1c44f865f0cc6 0xddc1c187a3069e 0x91c2ba84cd0d06 0x1e942c585790f72)) (q (w 0x1ea43d9879f0ce2 0x1e9c2ed85d90bba 0x1ebc573876715a6 0x198e1a6858b0af2) (w 0xa3a338ca95113d 0x9643cd8a7b815a 0x2a5612385b70f3a 0x237e44f88df11b1))) (q (q (w 0x2bda56fc46315b1 0xe142984b1f877e 0x2c8e0c4829c9643 0x2c963d78b0b0f65) (w 0x2c9e2cf88c50631 0x18f44f58a950e85 0x1e74354825901ce 0xd3c59285b70d22)) (q (w 0x1ee424288f30f46 0x1ebc2ef85e3093a 0x2a562ba84cd0af2 0x2ca63d183830d05) (w 0x16dc3ce82590ce5 0x2ca4339c7a7069e 0x2a543d489c90f72 0x1edc1a68ae70af2)))) (q (q (q (w 0x2b4c3d387af0cc6 0x2a0c5724b298f4a 0x166c59289eb099a 0x1b2434286b70d26) (w 0x140c1d5865f0cca 0x259a332c7af0f66 0x56c22b82c1136e 0x132c36986f70246)) (q (w 0x1e7c33283bf0796 0x1ee42ef85e30f66 0x2af2332c7af069e 0x4dc292855f077e) (w 0xc4c3a1817b03de 0x1e741748a9301c2 0x19cc2bd85b70a5e 0x198c1a68ae70f5a))) (q (q (w 0x1ebc1a783770f72 0x2b4c3d385e10f3e 0x1ea44e488df0f66 0xddc3d1834f0cca) (w 0x10b4241848511e6 0xd34594857d0b1e 0x1e9c3d786630f6e 0x1ee2332c7a515a6)) (q (w 0x23cc3d487a30ce6 0x10a42138579152a 0x1ebc3d286650892 0x1e9c33187b7069a) (w 0x23cc56c466395a6 0x2b6421389948ccb 0x2b4c3d386630ece 0x1ee2339c579069a)))))))) (q (q (q (q (q (q (q (w 0x2b9c33983830d06 0x19ce2bc8ad30f4e 0x19cc214842d0cc9 0xd3456987a70cc6) (w 0x198e471868c869b 0x364332c30b05d5 0xd3c1e386708ce7 0xddc1c1848b0f46)) (q (w 0x227a338c489090a 0x149c5284683869e 0x340e9825b02f6 0x15ec2ba858b124e) (w 0xb7c0f481d28d1b 0x1d9c2ef868c91bf 0x176c58d468d8f5a 0x265c26887ad0d1a))) (q (q (w 0x29b2346cae7069a 0xe143dc857b05ca 0xd5c21f42e58682 0x26561c18aea91c7) (w 0x14c44cb87b905ca 0xb961a68ae709a2 0x1ec25b8105157d 0x19f40068ad1010a)) (q (w 0xd2444f865f0d92 0x1eb43b387b711ea 0x4163d187b3078e 0x168c2d08ae91629) (w 0x15ec46f8575020a 0x176458d41058ece 0xdfc1cf87a7020a 0xb941a383810736)))) (q (q (q (w 0xddc3d6868d0f52 0xd344cb84d10a62 0x19d456d410595ce 0xb9659286910d52) (w 0xeba1a6c2c112cd 0xac418e439f8692 0xc44d5810e8cbf 0x134e0b884d28d1b)) (q (w 0x67a131c16f04c5 0x5ac0d2419f82d6 0x164e2738592834b 0x98226bc17109ad) (w 0x5b40e9426182de 0x7560b681d483a7 0x16420d1c16b0345 0x5bc12f459189ce))) (q (q (w 0x1a46273893084bf 0x148a2cac4e70b29 0x138c293452389c6 0x1536272854c8a4f) (w 0x2302292c4e30a49 0x5b40eb46c982de 0x1d9e2168a5483af 0x1622287c4db0a1d)) (q (w 0xcc41bd458989be 0x7260b281c886f7 0x144a288c4db0a21 0x59c125451389b6) (w 0xfe619983f88497 0x133a0cac1630329 0x137c53b44cf82d2 0x17be2f780089183))))) (q (q (q (q (w 0x222f8c5f10011 0x185c0b940098bd6 0x185e30c81728bd7 0x5ca30cc61b02e5) (w 0x194c19c41738c3e 0x186e36385c48673 0x18022e2c6c10b89 0x1aa42ff46018d76)) (q (w 0x180e34286028bff 0x182a302c64f0c09 0x1b0c311460b8c9e 0x188e36186248c3f) (w 0x185a2e2c6c30b89 0x1ad400446178d8a 0x186635a86188013 0x19b219cc6a10671))) (q (q (w 0x19ec2f746258cf6 0x193e33d86548bdf 0x18a2304c6430c11 0x190c2f846298c86) (w 0x5ae0b5800c8be3 0x320bcc1790019 0x5b4006417182e2 0x5be0b7800c82db)) (q (w 0x320bbc1770019 0x1d0400646438eee 0x19563c3800c8ca7 0x32336c7930019) (w 0x1c6c006467b8f1e 0x1a863ca800c8d0b 0x32354c78b0019 0x2c0c3400d8da2)))) (q (q (q (w 0x136419a84ce8017 0x133e27084d6830f 0x230226bc4e70ecd 0x4c455244d982ce) (w 0x1eb458381048d6b 0x1154226864e8d77 0x1b063448186889b 0x177c2ed82e50f6d)) (q (w 0x29c41c08531099a 0x101c1c087a50a62 0x4141f98ae715ba 0x5b2172c6bb0682) (w 0x5ba35dc347080a 0x21c0b546c38112 0x149c0e982eb09f2 0x16540be8181050e))) (q (q (w 0x177c2ed86c30aee 0x4143d686bb0682 0xb9457384d1132e 0x1aee14b86c885cb) (w 0xc62362c5b30f71 0x20c48446c785ee 0xbac0f481d48da3 0x1d06043871b85de)) (q (w 0x1d9e18d85f70aa9 0x10d23bbc5ef0c6d 0x1ec23c3c59d12f2 0xb9617286c58d8a) (w 0xa421b897f0761 0x108c535478b812a 0x15dc212857a8f1f 0x1e564d4810e8f27)))))) (q (q (q (q (q (w 0x43c3a148c18762 0x24c618185f291bf 0x26ae44e89b70635 0x103a528c0af02e1) (w 0x23142cf4a558112 0x1e541d648c5863a 0x29ae01883cb0f2b 0xa7a52bc24714ad)) (q (w 0x1e1a538c25b015e 0x22b418c47878142 0x2a56582831c94ef 0x14dc552c1ed0a99) (w 0x1112568c531157f 0x28421a4adb812a 0x1e1e15c878695d3 0x115c04e812d0c29))) (q (q (w 0x185c34c850e960b 0x1ae622b86b89653 0x1104595c07f1379 0x2cbe2d887b8965b) (w 0x2cce1728b318f6a 0x2cae2208b2b0909 0x1bdc3a180311609 0x3944de4b0582ae)) (q (w 0xfcc1bb8482966b 0x2b461c18ad0966f 0x2ce618e85f70aad 0x2a52368c0890da1) (w 0x48c0ae879f113a 0x6c42874a9582b6 0x2cf632686669677 0xc6259fc34108e5)))) (q (q (q (w 0x145c27b4b418292 0x1a225a1c4d106aa 0x134458d46258c4a 0x2d1e2688530968b) (w 0x16642cf82710b11 0x7400885f084e3 0xfe25a4c3af0756 0x2d2e219843700e2)) (q (w 0x1c41fc8b490cdd 0xce2038c433086e 0xfcc335810506be 0x1e843d584331696) (w 0x1004082466b8f6a 0x26f25a6c7ad068e 0x2cec2ce4b4f881a 0x37c4de4b3b8b32))) (q (q (w 0x150c1c0853096a3 0xeac00e837a96a7 0xda42394b55875e 0x15e4223842916af) (w 0x101c5954b598166 0x2d6e2f9869c9657 0x12ea5aec3811699 0x2d8618c8b5f928a)) (q (w 0x1eb45a2833d0209 0x2d265a4865c96c7 0x15325b2cb4f16c5 0x14dc57381ed0676) (w 0x2cc25b3c4d1168e 0xdac27c4b6596ca 0x2c3c25d4b6989fe 0x2d965b286c4961f))))) (q (q (q (q (w 0x2a74082833d0b29 0x2a0c2bc84d30a5e 0x2b1c3cd4b6b84b2 0x1c743a1812b16d6) (w 0x120c06180e101ce 0x2bc43d7834f090a 0x1e944e48b3116ca 0x16543488b00958f)) (q (w 0x135c07082ea95e3 0xcec19e85790966 0x1ec43ce810504b2 0x12d43dc85b30b6e) (w 0x4743c5811a9603 0x5345668abc8f17 0x2ae23c5c78b0246 0x2b421b89710cfe))) (q (q (w 0x1e6c1a7878b0e86 0x2d943d7848b1602 0x12241bb87a51392 0xcec19e84b301c2) (w 0x2cc42d987b1020a 0x16dc3ce84b5158e 0xa1c2ca478b8f72 0x1d0c24d8a7e9573)) (q (w 0x29fe07080e70e3a 0x2b743c58b4f1661 0x2d1c1cd8b208f17 0x2542234ac789a2) (w 0x9e41304acd8692 0x2d9617782ed1603 0x1ee4306867d14fd 0xda42238095021a)))) (q (q (q (w 0x30c5958449020a 0x1d0c070871d0256 0x2dae203848501ce 0x2dac544833b167d) (w 0x101c5958ad50f3a 0x1e2c25a83a91662 0x2dae4a8810c967f 0xbba5b6c565051d)) (q (w 0x2dc62978b6f924e 0x2c6c25980e11446 0x1ec4082833b067a 0x12d43d687b90b66) (w 0xae44694b73880e 0x1e745b98b3096eb 0x2b743c58b3f15aa 0x121c04384108f17))) (q (q (w 0x2b76042829e95ab 0x2cfe3c585df0f51 0x1d025b9c3f30865 0x26ac3cf47418112) (w 0x1c744db85849357 0x1e7c09f89aa8b0b 0x1bda4d5c6d30e3a 0x2dde3cf89b78b0a)) (q (w 0x1eba29dc53b0f61 0x232c29d4b799196 0x229444e87af0aaa 0xefc1f4837106ce) (w 0x73c2a6453b85ca 0x2a5654a8b7696f7 0x1eb45b3847f1689 0x1afc326858496ef))))))) (q (q (q (q (q (q (w 0x1616224859f0dee 0xfa44d585f71149 0x2d3c5a248a5877e 0x2dca4d5c33d0f5a) (w 0x38435b848512ee 0x1bdc16085850b3e 0x267c58645858892 0x14ec07086a3090e)) (q (w 0x161426583bf114a 0x26ac3d7834f0a06 0x16dc3ce87a50f6e 0x2cfc3cf87b305ca) (w 0x16c43da85b30f62 0x1ea43dc85b50f4e 0x12844db453b8f16 0x2dec29845858f3e))) (q (q (w 0x2c6c23f88a58a6e 0x19144548b25099a 0x2ddc3d7834f0b0a 0x1e943db87ad0a76) (w 0x16cc3d885b50f4e 0xcf419d85b70f3a 0x1ee42d887b505ca 0x14ee59f878b0f52)) (q (w 0x26de18481cf05d9 0x1e2c3d485e30a75 0xf0c29e85508a77 0xfcc219844d161b) (w 0x13340c38b1b0d12 0x1ebc1a78503164a 0x1e843d587ad1356 0x1e9c2d987b10f4a)))) (q (q (q (w 0x1ed4172833d0b6a 0x22a44bb87b90b62 0x2a5432489c70c8a 0x1ea459f87b30a76) (w 0x1eba344c7b70f16 0x26bc1f9834f16c6 0x27401883cb160a 0x57c3a186f70da6)) (q (w 0x14ec091868902ae 0x1ed43d88b3f0f66 0xea43d285b10b66 0x1ee43c587a90f6e) (w 0x1ee45958aea82bf 0x57c59882e508ce 0x161229dc78b0f52 0x133459286950c9a))) (q (q (w 0x226c58d834906aa 0xcf43db87ad080e 0x2bac17284670bbe 0x1ea40af8b310a76) (w 0x1ea42f187b90f16 0xe1c243415f8f16 0x1a2612c829c8a77 0x1e2e25284a3068d)) (q (w 0x14c429b83a51549 0x196632c861c9357 0xd3c1c789af96aa 0x10741e38683089e) (w 0x2a560cf84f8883b 0x14c2552c5d90f65 0x11941a34b058a86 0x146c27b446588d6))))) (q (q (q (q (w 0x125c22584b6967f 0x13dc1b48b1496ef 0x109c1d088a096f7 0x2b5656a84829143) (w 0x12125bec2f90631 0xbe418d4b7f81be 0xbb404282609703 0x27454d4b8385d2)) (q (w 0x17c432e4b858262 0x2e2601889ba970f 0x164a5c5c2570549 0xcf45994b8d850e) (w 0x2aae555879e9667 0xda45bd843b0209 0x10fa5c7c8cb09a2 0x2e46203810506d6))) (q (q (w 0x2d7628d8b5d16cd 0x4325c9c40d0af5 0xe841a34b958136 0x2e6612c82ea972f) (w 0x4145cdc5b30f61 0x1e9c0af840708d6 0x14c25cecb310b6a 0x19d447584eb099a)) (q (w 0x2d1c3d7834f0866 0x2b9c5a683f30702 0x2e6c573c7a7020a 0x16d4224850106e6) (w 0x2e7e5ce87a51662 0x2e143a180e70ce1 0x19625c2c4490dee 0xe3c2e68b550a0a)))) (q (q (q (w 0x19fc34184b716ee 0x19d44b88949138e 0x1e745c283f30866 0x1e843d583c70b6e) (w 0x16d43d384490f52 0x2e3c3d7834f0a52 0x1e941d48b31173e 0x94c2bc4659973a)) (q (w 0x19645524b858b1a 0x2ddc038465982be 0x1ee432c8b9a96ef 0xd241a78b788cb3) (w 0x10cc1fa8b4896f3 0x267c4bb866b16aa 0x2b8c579867d0a7a 0x1ec43b287a1096e))) (q (q (w 0x1ebc1a78ae1078e 0x1ee42b0854f16ba 0x1e9c5c887a50a02 0x2b84573453d8f62) (w 0x2e443d285010a3e 0x10745bb451f8f4e 0x1aac4cf89771286 0x17341a785510d46)) (q (w 0x2d741e3853d0f5e 0x2e443d2851f0f66 0x1d943d087ab0a02 0x16cc3d887a70ac2) (w 0x2dc42bd441d8f72 0x101c59689271446 0xfd45c3837a8a3f 0x10cc00e8011066e)))))) (q (q (q (q (q (w 0x25dc44f83af00e2 0x12dc571867d133e 0x38408e401d878e 0x50c09b871d0e86) (w 0x2b8400e453d8246 0x2de42b087650f42 0x16dc3ce851f0f4a 0x1ee42d987b10f4e)) (q (w 0x1ea432c8ad3083a 0x57c5528b3102be 0x14145b387ae803b 0x271c44f89af06ee) (w 0x1ec43d087ab1292 0x19aa282c3c70a9e 0x1584282867515c2 0x2de424c84970b9a))) (q (q (w 0x742458b2b0f4a 0x1ee42d987b10f4e 0x1ea432c8ad3083a 0x57c5528b3102be) (w 0x15d452a8576803b 0x141612c8afc883b 0x760af85db0039 0x57e021814d0239)) (q (w 0x2b444d5834115a9 0x15461ab84f68a3f 0x1b4c06d80430239 0x4f40a387430e3a) (w 0x196637b81230262 0x1aae1db836915ed 0x237a369c42111e5 0x237a37bc0291426)))) (q (q (q (w 0xfcc24480c3166a 0xee41a480290866 0x7b40e9471d876e 0x10b421288f28ecb) (w 0x237e2298ae88f57 0x14f228fc3830a3d 0x299c2aa453d95ea 0x29563c584869427)) (q (w 0xeda369c4270da5 0xdfc5824aa586a6 0x121c04389bc95c3 0x244a573c38311e6) (w 0x30c04384330dee 0xe0c479848707e6 0x234646884ba8def 0x142e285818f09d9))) (q (q (w 0x442489c567051d 0x19643d34ae9815a 0x288c07489bc8cb3 0x16d43d385b70f3a) (w 0x17741538aaa960b 0x384338856d0b5e 0xcf41b883dd0966 0x26ac1d088a1169a)) (q (w 0x1ea43d686f70e3a 0xe0c5b387af0f66 0x2b3a1eec01d0f46 0x2c143d283dd0a7a) (w 0x16d43ce87a70706 0x193448089770b6e 0x1ee43d486870cfa 0xf76598801d0f46))))) (q (q (q (q (w 0xd1a29ec3510209 0x16d432c4671880a 0x743d183dd0976 0x1edc36287b90f52) (w 0x19661cd8a2e87bb 0x1e9c5cd838316cd 0x743d186f795a6 0x12ca38ecb310f72)) (q (w 0x122419d833d16a2 0x101c1c1810511e6 0x16d43d38b9b1557 0x2cc43dc801d0f46) (w 0xedc1a4866a959f 0x160c57983bf079a 0x25dc46188d90b8e 0xe0c281867d0cfe))) (q (q (w 0x2d3c24445838f4e 0x16dc3ce858314fe 0x158400e87a30706 0x2e6c3d387af0f66) (w 0x1c7456787a50b6a 0xf7459887a90f72 0x15f44f5859c87bb 0x19ae37b87b88b07)) (q (w 0x1ec43d38aab15dd 0x743d185b30b6a 0x1ea459883dd0f72 0x102c059844087bb) (w 0x1c762c585748def 0x122229ec53d087d 0x22f23cec40d01d2 0x108408247af86fe)))) (q (q (q (w 0x2b841a983470f67 0x22f63d684d11196 0xeda4f5c5d907b9 0xf544f74a7f86fe) (w 0x14f420589bc93df 0x28ce1ed8a328a7b 0x27c2555c40b0881 0x27ac3db49f18676)) (q (w 0x10845b186c493d7 0x22f45cd46c58b2e 0x2cc4362846f0a2e 0x1ee400e87a307ba) (w 0x1b164f58597159e 0x1ee400e89950f45 0x1e8c36286ab1736 0x1b1656787b9003a))) (q (q (w 0xf6c5cd87b308dd 0xf745988acf0d8a 0x27ac2cb801d0f46 0x14f45cd446f8f72) (w 0x14f63dc801d0f46 0x1eb42688ae1160d 0x265457b4105820a 0x2d345754105820a)) (q (w 0x743d1810507aa 0x15e41528582820b 0x1ee40828b9a8b07 0x134428b8a1a820b) (w 0x1ece12e82ee8d8b 0x743d18995076d 0x1a4414f48bd8f72 0x160a4cac2590af2))))))))) (q (q (q (q (q (q (q (q (w 0x165c4ca81a5124e 0x10cc04a83f315ca 0x1b1445e8349086e 0x1e8c1ed833d0f72) (w 0x17845cd8977003a 0x12ec33e867f1186 0x165c4e487a50f72 0x26f2082c53d020a)) (q (w 0x2bd409b8743122a 0x41409185e10f3e 0xf7459887a908de 0x4164f5801d0f46) (w 0x12fa0d2c39b1485 0xd244ed43dd88a2 0x4142458ae688df 0x2dfa29ec01d0f46))) (q (q (w 0x14f45cd4583881a 0x1ea43dc84910f4e 0x20c4714105820a 0x2a9a29ec357088a) (w 0x23d2362c08700fe 0x12fa3d2c4f706e6 0xd4c59f47a992c6 0x258e1d18346917b)) (q (w 0xf442578a670aad 0xfde1fb8434932b 0x46a4dec92705d5 0x28414849c9815e) (w 0x286e1a8889a93d7 0x16141a488ab1649 0xe0c56883b7099a 0x19ac3d887a715ce)))) (q (q (q (w 0x176c3db85b30b6a 0xb9419d85e30bbe 0x2ccc1e98b2f0f6a 0x1eb400e87a3020a) (w 0x26c545401d8f72 0xf4450984ae820b 0xdcc0df8526895f 0x19ae26888f48b0b)) (q (w 0x1e8e2ca81810a99 0x1f3a3d6c08302d5 0x16d42d987c50706 0x17ac31181c88f63) (w 0x1ee60a486f88f6f 0x1f4c455ca930af5 0xe1c2db85b10f76 0x16d43e28489146e))) (q (q (w 0x1dac04180810fae 0x1f121c3c1190086 0x1f5a47ac7bb0b86 0x16c43eb4a138b66) (w 0x2b3e17687ba9487 0x1f14569c5b50fad 0x2b9e06b876a95cb 0x16d43dd80e70f89)) (q (w 0x71c0ff4aeb8b6e 0x7e41d4804c95df 0x10342444af580a2 0x1f143e787d30706) (w 0x2c162da85b30b62 0x121c24484c7140d 0x2c165758b04960f 0x2bd43e0876b0fae))))) (q (q (q (q (w 0x39407188f495eb 0x2bb624d8aec91eb 0x53437c871f0582 0x1f543dc83870236) (w 0x17643e389830fae 0x2b3a592c42f0bbe 0xbc417b8acf838e 0x19342fd831b03fe)) (q (w 0x1c7c22984bf0d0e 0xf1c08d814d0df2 0x1f4411087b9070e 0x1f043b588f5164a) (w 0x2bd436a80290086 0x15f42bc87d2870f 0x1afc595c59d0b62 0x7fc1788ace965b))) (q (q (w 0x19342fd8317125e 0x1be422b82c1165a 0x1f5408d80830102 0x1f1c2ed81550fae) (w 0x2c943e88221070e 0x2bd436a876b11ea 0x126c4c343878052 0x7443d948f5860a)) (q (w 0x2bac3dd87cf0fa6 0x24be2db85b30b62 0xe1c3cd876b0fae 0x2b3e3ce87c4870f) (w 0x1f5c028892f0099 0x16dc3dd4af58752 0x46c0408673164b 0x1b540a987d715ce)))) (q (q (q (w 0x2b9e1c387bd15ea 0x1f4c1bb8acf0f75 0x16c454b85b70b6a 0xa4573871f0936) (w 0x10bc2ee89830fae 0x178c3e385e10fa2 0xe1e3b583870f7a 0xe1c3e08b050ed5)) (q (w 0xbac3dd43878fae 0x13217cc2f105f2 0x260e0fc8051160a 0x50408d80d70e3d) (w 0xed42444acf8246 0x1f52573c409088e 0x2a342ec8af58582 0x1a1c110864d0fa2))) (q (q (w 0xc1424d84bb130e 0x54c37c871f0f7a 0x2bac08d4b05829a 0x268c25b4b05960a) (w 0x1f4424d8349078e 0x21c2f0871f088e 0x1ee408d87bd01ae 0x10c3e08b050246)) (q (w 0x2c401489830daa 0x1ee63eb83870f86 0x1f4c20485bb0f89 0x268e22089838816) (w 0xe1c3e180b10892 0x13244d147b98f72 0x1f5c57584c98162 0xe1c3e187b90f8e)))))) (q (q (q (q (q (w 0x2bac3eb47b98ed6 0x11241a4838a9347 0xbba1c5c441088e 0x260c1c54aeb83a2) (w 0x10436a83c9159e 0x1dac05880291282 0xe1c3e187b90f36 0x1f0c264876a9307)) (q (w 0x13264c187c7070e 0xd24322899f075d 0x1eec223813f1702 0x35c07180870e3e) (w 0x1f4411483cb0992 0x178c2ef87bd0fae 0x1dac05889830f8e 0x1e6c4a080410daa))) (q (q (w 0xa41c387c30f72 0x13262688536870f 0x2c923dcc9ff0f99 0x1f5c192808105d6) (w 0xe1c4d18121023a 0x20459549418ed6 0x1f0c05d84570106 0xc7c32388c30242)) (q (w 0x1be42ed87d50582 0x1b542ef87d10452 0x1f5c182812302aa 0x54438f89410f7a) (w 0xc7e1c389a3023a 0x48418f80b10ed5 0x1f1218fc3871346 0x1f1c24584911242)))) (q (q (q (w 0x268c0908083063e 0x268c17c4983870e 0x1f0a17cc9410f7a 0x27fe05886f908a6) (w 0x261c110892f0f35 0x20417c89410f7a 0x4844ff87d71306 0xe1c4d1811d0246)) (q (w 0xc62497c31f0f8e 0x1f442ec87d50582 0x12ec343864d125e 0x1be43eb898305f2) (w 0x48c090808113fe 0x1ef41c389a3023a 0x1dac18f87c71282 0x11841608b6085f3))) (q (q (w 0xe1e45b81fe863f 0x24be06680cf0be1 0x250615e82ff0631 0x260e10b821b0bd5) (w 0x129e25484a7068d 0x261e10b821b02e5 0xbba4d1c0e70911 0x1daa4ffc2ed04f2)) (q (w 0xbb2567c7cb0016 0x10842ba4b0581c2 0x177c3e34b2b8852 0x2cbe04e86f8965b) (w 0xbb2598c23b041d 0x13445954b3383a2 0x28440d18212966b 0x2d3617c8744967f))))) (q (q (q (q (w 0x84a515c4271455 0x120a0ebc21103ae 0x26c25a7c487010e 0x8ec10849b1813a) (w 0x2d760cc84f896a3 0x2d8606c81510239 0xba24ecc97713b1 0xe741c24b6384a6)) (q (w 0x2dc629b8b678a66 0xbaa4d0c9a10759 0x6f454c4b7784ba 0x231202dc05b00be) (w 0x13ba02fc2210a06 0x5a0dec59f11ca 0x5e03181c506ea 0x2bcc33f85c711c1))) (q (q (w 0x2afa277c503096e 0xd1a462cb4709a2 0x134459a8b7b06e6 0x2a664938b9291cb) (w 0x16342bb4abf8ed6 0x6641064af384a6 0xc241838ace96f3 0xbb404282e896f7)) (q (w 0x92c2db858896ff 0x18de13586370d66 0x1212359c1410e31 0x12225c0c347084e) (w 0xf6c1db4b8780fe 0x10fc3d6844487b7 0x14040c485e8971f 0x5ba5c8c4f709fe)))) (q (q (q (w 0x18cc1004b9b8102 0x2e0651b8b808c67 0x2e76223844106d2 0xc4a51cc0b11471) (w 0x2e860f78b9f84f2 0x2e5a4b5c96b0639 0xd9c24484870846 0x15d413e825e972f)) (q (w 0x27441dd4ba38af6 0x23e647c83ba93a3 0x28724ccc0b11331 0x101c2bd4ba58812) (w 0x15d413e857a974f 0x76c4f04ba9880e 0x2ea412f857a9757 0x6741514ba9880e))) (q (q (w 0x5b40b58212975b 0x10a42d18594975f 0x25ae158896a8b47 0x67a5d8c0b10f01) (w 0x2ece27b84ff0372 0x1f1a5dac1490e09 0x1d942984a039406 0x2c408d47658a6e)) (q (w 0x2ee61b984fc976f 0x13fa5ddc0b10de9 0xb341964bbd86ae 0x2efe1a484f0859b) (w 0x2e5e1de8b970771 0x2eca5e0c355068d 0xe0c29b4bc386ae 0x17aa5e3c6a9178b))))))) (q (q (q (q (q (q (w 0x15444354bc98c46 0x197a2a8c4e109c6 0x23e4553465f8442 0x7f2435c357144e) (w 0xd5c27e48b7916e 0x19144b2828c91f3 0x2f2e4d58486944f 0x2e025e6c1f50a99)) (q (w 0x2e06223844106aa 0xd542224bcf8812 0x2f4e17889e697a3 0xffe1ff84270881) (w 0x2f5607280830241 0xbaa5ebc0af0ef9 0xf445124bd9864a 0x2f765cd829c97b7))) (q (q (w 0x108c2084bdf8546 0x2f8e0c8885c97c3 0x13e25f2c0830af1 0xd4c5dc45158a2a) (w 0x2f9e2be89669773 0xe76299839d0a6d 0x2fa6019803f0d9d 0x2fa43a6802f0db9)) (q (w 0x2fae1a783ae97d3 0x1f1a5f6c5b50ff5 0x268425f4be397c6 0x10d25f7c3c71343) (w 0xc143964bf1815a 0x1d2409a86d897e7 0xe045144bf58ffa 0x2fde06c811a9453)))) (q (q (q (w 0x26ea5fcc49b0975 0x15142994bfb8136 0x2ffe0568a8a97fb 0x1fda600c3c70759) (w 0x2f341764c038442 0x19825e6c39d0a66 0xd3c34185f58bea 0x1fdc01f8748980b)) (q (w 0x1ba411b8808980f 0x302e07382ee9813 0x5b4606c16b0419 0x3046005876e981f) (w 0x303a609cb7f1819 0x72c6094c0f8016 0x305e3ab8c0f182b 0x30663ab800b0ca5))) (q (q (w 0x306e400800b0ee5 0x30762bb87930d21 0x1dca60fc8d10b39 0x2da41ac4c2181c6) (w 0x309626884fe9847 0x309e401834f0ff1 0xba2614c4d109f1 0x21c2bc4c2b84fe)) (q (w 0x6ec0da820c985b 0x30c6211840e985f 0xbb2619c0850549 0x30aa61ac1cb141e) (w 0xf444194c2b84ee 0x124c39e4c378792 0x38c3c144938922 0x11843824c398fc6))))) (q (q (q (q (w 0xf444694c3b90b2 0x16a42bc4c3d828e 0xde41d645a98882 0x310606b8bb6987f) (w 0x2eda621c40b1439 0x2d44c64bb781c6 0x45e08b82ec988b 0x28fa623c0e705d9)) (q (w 0x1340904a299452 0x216a625cb9b1893 0x124e249872b0936 0x1f32626cb9b05d5) (w 0x5bc1774c4f869e 0x314e05d811a98a3 0x14da5b8c1d116e1 0x138c58a4c5583a2))) (q (q (w 0x315e2708b15867e 0x274a62cc45315c5 0xcf42584c5b940e 0x124c24a4c5d8676) (w 0x122404482ea892b 0x30b45bb4c5f81d2 0x318605b8440985b 0xf961f283e9068d)) (q (w 0xfa611a822f1831 0x7c40bd8181182d 0x7345fe4c1783ea 0x31961e384bc98c7) (w 0x1d8c2da8a450ea1 0x1e743294c678eae 0x31ae281855298d3 0x31b6219897f0755)))) (q (q (q (w 0x31be3a282b10de1 0xd1a638c1490de1 0x3842424c7387d6 0x31de248875098eb) (w 0x31e638c813d0de1 0x31ee1b983691195 0x306463ec1990ec9 0x15d42bd858d124e)) (q (w 0x48c5e94c7f89a2 0x18c0438b770442 0x12432987650e86 0x6cc0cc81b70052) (w 0xe8c1d383b90e92 0x1d745a385dd09f2 0x3064570837f0a3a 0x1d5c2c5858d068e))) (q (q (w 0x224329474389a2 0x1d0c641c5771903 0x1d0e0e3835309a2 0x2d1c329837f0ce1) (w 0xd4c3ab874303da 0x101620286528ce3 0x1d5c338839d068e 0x13e2338c35309a2)) (q (w 0x151c63f8c190a3a 0x16341a3837f168e 0x1d5c33885750b16 0x1d42338c35309a2) (w 0x194c20687438b6a 0x1d5c1a087631636 0x31f427c4c7f89a2 0x7b44938c190a32)))))) (q (q (q (q (q (w 0x13445a38537118a 0x32162da876298fb 0x734643c5271529 0x32143a84c8982f6) (w 0x1e3c20288f3190b 0xd4c3388c7f068e 0x1d42202c4d10eae 0x2da41ac85c31702)) (q (w 0x1d5c60c81d30332 0x19c63a3840509a2 0x2e041c283411635 0x73454a836b06b2) (w 0x214040867102f6 0x1d5c044825504b6 0x249c329840509a2 0x31fe20586528ce3))) (q (q (w 0x2c84645c40d0ca5 0x15ec63f83590676 0x1014268852d0ce2 0x322e64583848ce3) (w 0x2c6a646c94d0401 0x10143ab833d1916 0x323e2688671073a 0x2140408b8106b1)) (q (w 0x1e4c20284010ca6 0x19c41ce8c8f068e 0x19c664284d10eae 0xff42ba858f18f9) (w 0x2c6c26883410f26 0x19c4268875718fe 0x1d8a338c40506b2 0x2c6a63ec7470b6e)))) (q (q (q (w 0x115c3c34c8f881a 0x1d12649c6f11923 0x1bc422b8787053e 0x1a441f980890f5a) (w 0x323c20e857d1636 0xd545b4874f0ca6 0x1d5c3b08671067a 0x1764462467189a2)) (q (w 0x19c4202833b1916 0x10162028c7f06b2 0x249c338c5b70e8d 0x1d8c26884050af6) (w 0x1e1e1a08384880b 0xd1a63fcc830ae9 0x31fa641c5430a2e 0x324c3a74c8b8b1a))) (q (q (w 0xa7c3a286530816 0xa0c58d83f30f5a 0x1d842be858f04fa 0x13fc3ab8c8b18fe) (w 0x2eca63fc40509a2 0x15c42ca85a7053e 0x31fc60c81cd084a 0x13fc3d688cb0372)) (q (w 0x32042bb84d1080a 0x96c5d9442589a2 0x10942bd45718ca6 0x31fc60c81cd0ae2) (w 0x232c26884ff0372 0x305c12f4425880a 0x15c22d3c181033a 0x15dc2d384d1080a))))) (q (q (q (q (w 0x6e4293833d0b2a 0x60420288cb09fe 0x1094299839d0a9a 0x10043a1457189a2) (w 0x146c1a3858b0aea 0x10941ce84051196 0x1d8c2b8875709a2 0x14cc20288cb0ab2)) (q (w 0x1e4a2acc4d1084a 0x2ff46418c1904aa 0x232c27f81b90eae 0x13442128533080a) (w 0x162c33545718ab2 0x146c1a3458b867a 0x2242ba858b1636 0xe7420288cb0eae))) (q (q (w 0x15c42ac84d1084a 0xd1c28d87a28ab3 0x15c42ac85770f26 0x232c2128533073a) (w 0x10163ab84d1080a 0xee2212c3830771 0x1bea2acc3e1008a 0x149a2b8c7f108ae)) (q (w 0x115c350458b86e2 0x114448545a78dea 0x1c5422988648e87 0x23c441e47578e86) (w 0x2bc61989c8907b 0x242e072816a91e3 0x305e3ab883d108d 0x20921bcc3791119)))) (q (q (q (w 0x1102619c70108a6 0x114c4314c7f810e 0x134c2bd4c818e26 0xa7404082629917) (w 0x11843a942638546 0x1bc42ee85e30ec2 0xfb45f44c8f8e92 0x10143af43ed87be)) (q (w 0x324e05086f097d3 0x32560df81b90421 0xe2619d83891145 0x27125cac1251729) (w 0x38c09049c5815e 0xd3c54d4c9782d6 0x122c24284949933 0x1b3c0a587529937))) (q (q (w 0xfc3e04925924a 0x1f0e59787c2993b 0xbde17b8143128d 0x2e324a3c4671455) (w 0x138c55b4a2b885a 0x2cbe05a8bd6956f 0x20f2492c92517e9 0x10c32947438e86)) (q (w 0x2c1e0728b06907b 0x18da5c6c00b02dd 0x139464146378aca 0x2c6e4df8b1a97af) (w 0x316a47ac14311e9 0x9746164bf581ca 0xc7e0a4831e985b 0xd3c1e48033075d)))))))) (q (q (q (q (q (q (q (w 0x320e26b8b7698b7 0x1cf264fc3070b29 0x3042650c8670256 0x16542bb4c118fce) (w 0x26c37d4ca38f26 0x1562653c7bb194b 0x122c24245598706 0x32ae1ac88ca9953)) (q (w 0x1bb2656c383172d 0x303a657c8390792 0x2c82658c2c70586 0xd3c4424cb389ca) (w 0x9e414f4cb59072 0x32e606b89c8996f 0x32ee057825b0549 0x93c12d81771835))) (q (q (w 0xd761c4835c997b 0x149a1c4c13d0e45 0x1d4a65fc4f916d2 0xf1c64c4cc18bc6) (w 0x221428188989987 0x2bc56e89c8998b 0x14465ad851095bb 0x20a25adc16b17bd)) (q (w 0x24a2663c6e10796 0x51c37849298082 0x14cc1ce854c9993 0x33360058bae9997) (w 0x1a82667c22b0462 0x13fa668c8770016 0xf2464c4c239846 0x334e0e88c129933)))) (q (q (q (w 0x3aa468c8d10b3d 0x7341064cd580fe 0xe9e1d3802699af 0x33661848307181d) (w 0x270e0c081d51385 0x134a66dc2591839 0x1a2466ecca30336 0x115c3784cdf84b2)) (q (w 0x338e2548a3e99c3 0x21ea658c4e11961 0x21de43b88750afe 0x1a844ab857f0cd9) (w 0x5c22bfc8770016 0x2e3243bc4e10016 0x2c0b54ce5849a 0x1ba41e5883499cf))) (q (q (w 0x2dfc07582ec99d3 0x33b6203857499d7 0x33be06380c50be1 0x3392678c0e1090d) (w 0x33ce17782ed061e 0xb9e18580dd05cd 0x28ba67ac07f05dd 0x28be220844706d2)) (q (w 0x14ca67bc1ef0419 0x122267ccccb03e2 0x2cc14f4cfb86ee 0x33fe0ce829c99fb) (w 0x3392654c3f31951 0x340614f82a30336 0x1d7a681c50309d9 0x8c45bc4d058b62))))) (q (q (q (q (w 0x34260748c0c9a0f 0x1c2685c34f0e99 0xe0c57b4071869e 0x1d441c18c689a1b) (w 0x1d7c2d985b50eb6 0x13ba634c7630b62 0x31a43a683c7191e 0xc543ac85dd0ec2)) (q (w 0x1c643b187530936 0x31a62f0875d0616 0x10163af84050eb5 0x31a4647c5b10b66) (w 0x7446834c698ec6 0x115c05085e89a1f 0x30bc43b45e98572 0xb2c43b4d119856))) (q (q (w 0x2c5c5574d13858a 0x1c2c00586f4962f 0x21b400586a89a2b 0x34660e58b7e9a2f) (w 0x328a68dc00b02d9 0xb241638d1d90ee 0x20b4005877a9a3f 0x20bc0c887c09a43)) (q (w 0xfdc4c284b89a47 0x20d225cc0a108a6 0x16e43f54d258066 0x26c3814d278b7a) (w 0x6444fc4703815a 0x50409e86ca93f3 0x1d1c04e87de9a53 0x1c0c3e14d2b8df6)))) (q (q (q (w 0x64404d870c8e07 0x1f3c61f87c08f87 0x4b409886e0987f 0x34be005866c9a5b) (w 0xeb2698c1911381 0x220a4a6c1ff129a 0x2e72699c7d50322 0xdcc44d4b9d880e)) (q (w 0xdbc44d437386d6 0x2e6c2bc4d3586ce 0x2e741b98347085a 0x34de2038485146e) (w 0x34e6632803f11b9 0xa4269dc03f0761 0x16dc4334d3d815a 0x35065cd84409a7f))) (q (q (w 0x350e42f85b310cd 0x351642585b510cd 0x24ac276857d14ad 0x230c4a7868f0b36) (w 0xbbc2978a8294af 0x351e074879d081a 0x352666d85a5155d 0x347c6a5c1cf1219)) (q (w 0x34426a6c3210586 0x88418d4cf799ee 0x354609787069a9f 0x15ea6a9c0a112d5) (w 0x1e7420687b30a5e 0x1e0c4938d5581d2 0x16cc425886310be 0x1f8c43385b50b62)))))) (q (q (q (q (q (w 0x156c67c4d579a7e 0x2f9414f4d598a66 0x2e6c5f24d5b84b6 0x357601f882897cb) (w 0x1ff24e0c03f1381 0xbc4dd4d5f9aa2 0x22744034d61843e 0x4bc3ac489d942e)) (q (w 0xa541064a178e1a 0x9642bc4d6385d2 0xac4504865e9acb 0x359e04084409413) (w 0x27145ad4d698112 0x29060c08a40938b 0x193a6b5c5b70fbd 0xb045a04d6d892e))) (q (q (w 0x24c617f89309adf 0x166a626cc4d0235 0x7d460948c7918e 0x7442998ccb1ab2) (w 0x35ce2d888449ae3 0x21226bac01b0391 0x1eb44834d779ae6 0x195a6bcca830d12)) (q (w 0x332a24bc499092e 0x35d41004d7b838e 0x1eb43444d7583fa 0x35e666d8d789afb) (w 0x35b222ec45d1595 0x14645ae4acb8932 0x37412882ea9adb 0x13e464a8cbe84a3)))) (q (q (q (w 0x3606381874e9aff 0xab615b82ad0be5 0x70c15bcbdd1759 0x2f7649e819d197e) (w 0x360e06c81511899 0x174e2cd85d30aa5 0x12f26c2c07f15d5 0x19244e385550b9a)) (q (w 0x28326c3c64b1286 0x317c0b84d89881a 0x3636020811c9b17 0x2d3a6b5cd6b1091) (w 0x34245b74d8f8706 0x308a6c9c1d11b23 0xddc6004d9589a2 0x366607487b29b2f))) (q (q (w 0x20ec4938d550ef9 0x21046b588490b6a 0x21246b988490b66 0x3640a78c4c8efb) (w 0x14bc2444d558616 0x367620685789b37 0x14d26cfc0cf0bcd 0x12122a1c54306fe)) (q (w 0x1e4c2074da18802 0x624495440f8af6 0x369605485e69b47 0x369e30682db0219) (w 0x144a469c3c711a5 0xd8627684f106c2 0x3692289c0cd1b3d 0x61c1b040a38146))))) (q (q (q (q (w 0x1626358858886c3 0x14d2358c91103fd 0x7c429a4d9f839a 0xf9c63941f183ce) (w 0xade0ce82b687cf 0x31ce13c827f0539 0x214a5c9c25b1725 0x2032429c5b30b6a)) (q (w 0x16c442b4da597da 0x92e3bb824a9b53 0x1adc18c85d50b39 0xc341878ace8bab) (w 0x36ae46e84be8eef 0xbac17781e90625 0x2430380d49b5b 0x244648882028c0f))) (q (q (w 0x18243374daf8222 0x35603a83f901aa 0x182619783330871 0x6240fd82110039) (w 0x92a0fdc2150052 0x2c0a125c16700e6 0x29e26d8c0ad1582 0x151c29a447788ee)) (q (w 0x36a62da8da88a8f 0x36ce2d985b11111 0x181a6dac34f13ed 0x2a6a6dbc037007a) (w 0xd2e1a5844f078a 0x1b9a2a3c1cf0a8d 0x1b7661b86dd078e 0x36a442d85bb112d)))) (q (q (q (w 0x36a628e84fc8dcf 0x36e615880a11415 0x12fc24883c9104d 0x8b41074dbb8976) (w 0x1d126dfc1cb1b7b 0x2bd437c4c9d993a 0x286437e4af593d2 0x1c0c64949e993d2)) (q (w 0xfc0884a19885e 0x8426e0c09d1927 0x3aa6e1c233032e 0x90c5c64dc58016) (w 0x26fc43a423f847e 0x37262df885e9b8f 0x20c2697c8751a5d 0x223a6e5c8270b7e))) (q (q (w 0x88457d4dcd8b72 0x373e0b5829c95f7 0x299e57d8a6718c9 0x374637684910dbd) (w 0x224a63bcc770ec5 0x243a6e9c737060a 0x24aa6eacc65128a 0x2faa6ebc2031162)) (q (w 0x1362646c191191a 0x16dc42d407780ee 0x98e0cd82629bb3 0x137e26f84db0b31) (w 0x20ee41d80ad0f89 0x259a23bc47b08ed 0x12ea23dc5d10b92 0x374a23bc47d08ee))))))) (q (q (q (q (q (q (w 0x1dea23ec319121e 0x126c39c4dd381d2 0x37762db87ec9bb7 0x940804ddf9126) (w 0x37662e18dd8804b 0x1e0a459c8b30405 0x277c1494de181ba 0x50c0a586cc93bf)) (q (w 0x267c4bb80709bc7 0x224c2d9888680e3 0x216c2df888c9bcb 0x11442cf45bf90a6) (w 0x94c17548538566 0x224c2da88549bcf 0xc3c1868c189bd3 0x1f0415988369bd7))) (q (q (w 0x37be00586849bdb 0x25626f8c00b0cf5 0x2566426877f1026 0x7ce18881f30201) (w 0x1f62188c12b0e45 0x79c68d4df38b6e 0x1fbc2e0888883cf 0x16e44464d279a4e)) (q (w 0x2e34005840e8b73 0x4ac09a86cc9beb 0x1fae2db87ea9bef 0x37e62e085b30fe5) (w 0x1d8a650cca10ec5 0x1b3a6fdc75b0b66 0x1d1a359cdf70d66 0x25526fbc7dd007e)))) (q (q (q (w 0x16dc31a49559bb2 0x16dc44b4dfd9822 0x16c43f74dff8b7a 0x1b7a700cdff0fe6) (w 0x16d442846df8b6a 0x1b7e36f86ec9c07 0xf660e3853907b1 0x201a702c5b50f89)) (q (w 0x1bf2703c7110292 0x31c2704c1370262 0x114c23b4c71826e 0x1e02705c09d08ef) (w 0x8f468a4e0d8016 0x8f609a81310d96 0x383e098812b0ddd 0x20405c4c7998f2))) (q (q (w 0x37c64388df09c23 0x384e6e083c7153d 0x20da70ac34f10fd 0x383270bc70108c2) (w 0x11843f84e0d909e 0x1bac23086ca9c33 0x12ec25e8e170792 0x1bbc0a386cc8dd7)) (q (w 0x118444c4d299a52 0x386437d4e178e2e 0x1c5c6e087629c33 0x1d1c6e086fa9c37) (w 0x1a1c4808e1b0b6e 0x1c9c24d88389c3b 0x12ec2488cae9c3f 0x124470b4e21897e))))) (q (q (q (q (w 0x114c4244e238dd6 0x388c7104e258e2e 0x212470d88389c43 0x332609a8cc89c37) (w 0x332436781310d95 0x388e14a8cbe9993 0xa7a713c5b11a5d 0x16dc3ee4e298172)) (q (w 0xf1c2f08ddc9c57 0x38aa6eec4bf1c56 0x1faa6eecddd1c3a 0x254c24347eb9bf2) (w 0x11d42db87eb0706 0x1c826eecddd0916 0x377624d8ddd0b6e 0x19c2716c3830ec9))) (q (q (w 0x37766ee8e2f8262 0x1d32715cdc11c55 0x1a1c4808e2b1c3a 0x1faa70ecddd0976) (w 0x25dc21b834913f6 0x44401484bb0cfa 0x12ec3438901013a 0x38bc3388e1d1bba)) (q (w 0x384c2f088928ce3 0x255a6eec1311072 0x37e44468383169e 0x30c0148b969c3b) (w 0x223454081110706 0x12ec3438df91202 0x2746ee8e1d0916 0x19c443d87630262)))) (q (q (q (w 0x387670988548ce3 0x4c441a8e13111d 0x320c5f24e2b88a6 0xa7c71480e91b12) (w 0x384c3f64c8384b2 0x19c44aa4e138fba 0xd3c4d8467188a6 0x38c62688d789c5f)) (q (w 0x320a719c3091a95 0x320e2ee82591a9a 0xc2417580e902e1 0x320c4e18ca310ee) (w 0x10bc33885dd04b2 0x353457e4c8383f2 0x320c2df82591c62 0x320e33881f90bba))) (q (q (w 0x38ba6a6c5b11c55 0x17846a64e2b807e 0x225a6a6c4531bba 0x38a22dccdb30b72) (w 0x339468083071176 0x362a6d9c4e110ee 0x362e1c18db30612 0x21dc0e7816f05d1)) (q (w 0x362c161832118be 0x16e41c1851f09aa 0x19c42178d4d0bc2 0x19c664186e71906) (w 0x4c47058e1d104d 0x16dc7094c8388a6 0x114c0988ddd0bc2 0x36ce708829c9b17)))))) (q (q (q (q (q (w 0x2e1a6eec19b0546 0xb1c14f80b90da2 0x12242b989aa970f 0xefc5374e11890e) (w 0x30c35a8ac30692 0xe0c6ee8b871c22 0x274229842f0262 0x2232561c5e1058e)) (q (w 0x2b0c5c3cdf90fd6 0x255433881f91b16 0x5f413184d49587 0x178428f8d2684c7) (w 0x2b0c131842f1a9a 0x98e4aa8671058e 0x140c19e8b1f0f51 0x15f464f885510b2))) (q (q (w 0x382c2978c8310a2 0x1ecc6a38be51176 0x2e46518cdf00fe 0x1a242f085dd0336) (w 0x10bc0988259120e 0x19c4163817d08a6 0x36cc6804ac384c6 0x5ec28f84d50336)) (q (w 0x10bc2f085b902fe 0x2b0c6a686e7058e 0x2e9a131c2630ce2 0x32fc5a2892d0536) (w 0xa6e20389bf09a2 0x5ba338ccfd1b9d 0x2c7e3388ac384b6 0x1a4419e842915b1)))) (q (q (q (w 0x15e414b8a1c9907 0x2a22641c4071906 0x2a263488341085a 0x2c7e1318b1f0ef9) (w 0x320e164829b1905 0x15e412d82971319 0x35ac2038c831512 0x98c58f82c90bc2)) (q (w 0x2c7e131877c9513 0x2c44641cb9b0545 0x5d264fc2c70336 0x327c50e8cdf8166) (w 0x2a265448b1f080e 0x2c7e0d08c8315f9 0x5da641c7ab0d21 0x21dc641857904b6))) (q (q (w 0xa6c4d58b1f0586 0x17841c188f30bba 0x5c43d2429b880e 0x2a9c1ab88e30166) (w 0x24b45cd8ba6963f 0x2c7c496c4d31636 0x26fc2f0829b0bba 0x1eac2ca429b880e)) (q (w 0x1eac6ad81708f57 0x101c1c188f31356 0xb1c2ee8b1f125a 0x101c4df829b02fa) (w 0x7e454485e10efa 0x30ec6dd429b84c6 0x1bac7108dd110b6 0xb0c5c68d1e8dd7))))) (q (q (q (q (w 0xa6e14d8954925b 0x377a4dfc4f5088d 0x34c42d4a89878e 0x1e942224b1f8fe6) (w 0x3406205898c993f 0x2c460be8cdd1621 0x5c266ec2c31a3d 0x1df42ee8d7919fa)) (q (w 0x347e12c8e3319ba 0x111a693c0b302e1 0x349c52c84f51a02 0x1df42ee8ca309a6) (w 0xa6c12c8d1f1386 0x18d214dc26303f2 0xf2437449c39c4e 0x16dc44c4d01906a))) (q (q (w 0x223a6b5c7f11a9b 0x387a6bcc8930b62 0x362e25d84bf078e 0x20e26d9c03f17dd) (w 0x373e41a8dbb8b62 0x327e1ab8551193d 0x15443d287ad11c5 0x154665f84e906ae)) (q (w 0x327a6eec5b50f01 0xa6c7004c9f89d2 0x384e2d888949bf3 0xf1c6d54e1d9132) (w 0x95c4c64dab807e 0x5ac65f4e1f85d6 0x389e0598d271c43 0xa8a714c5b10c69)))) (q (q (q (w 0x38be14f825702d6 0x387a719c4e309ed 0x1a1c480810f0186 0xfc6bc83c7097e) (w 0x389c71783211b9e 0x37e42f085dd0efa 0x373e09882630536 0x15463be8d270aa1)) (q (w 0x14bc67582e70825 0x2ee41db8a6f052a 0x38bc23988c90642 0x2a9c22284cf0842) (w 0x15443be8357193e 0x98c25a85dd1b9e 0xa562f08df90536 0x95c0bb824d1385))) (q (q (w 0x2cc0bb42e795fa 0x242412b8176876f 0xb9c16189c3076e 0x98c0fc82950efa) (w 0xcb214acdf90536 0x38ba173c30b02b2 0xa54163877d19be 0x1112131cdf904c6)) (q (w 0x384c70b429586ae 0x98c230829b0bba 0x11045ab844684c7 0x1fb461e86d68537) (w 0x23ea1dbc7f10fd2 0x564081441386ae 0x15467118c1c8843 0x5b2464c26318f9)))))))))) (q (q (q (q (q (w 0xba414f88fb80fe 0x341412c8c6905d6 0x98c3b184b51192 0x2bf62d887629387) (w 0x98c5abcc8f0ec5 0x352c2698cda9773 0x2ee42d8875f193f 0xb241638c190612)) (q (w 0x98c3b189c30586 0x16dc38b42639192 0x270e13188c98df6 0x26725dcc2231329) (w 0x37437a499d84c6 0x1c4a66fc25905d6 0xc2c66f8ceb8b62 0x1c3a66fc2631386))) (q (q (w 0x270c7188d058b66 0x98c38b899d0b2e 0x373e131871719d6 0x1d5c27686630975) (w 0x2c446518d1f099a 0x1a24282818902fa 0x126c67584b504b2 0x1c442818cdf0dde)) (q (w 0x7e46e7870d0bc2 0x1c5c4ce85971386 0x327c675466384c6 0xb1c68a83091b9e) (w 0x165c4e186630586 0xb0e1318717133a 0x1c5c1618cdf1c1d 0x5b429b42c384c6)))) (q (q (q (w 0x1d5e49b81fe8cc7 0x212249bc7311bdd 0x26ac56a499d8b62 0x1bc24e1c3410702) (w 0x1f7a131c2630586 0x1ca2161c6fb08a6 0x224a394c6ef08a6 0x2d6a588c6ed1772)) (q (w 0x337e1318bb994e2 0x1fa41e8849b09dd 0x1b5c39087ed0fe2 0x33145884d1f8b6e) (w 0x3802588cd1f1126 0xa5c60e4cdf99be 0x36c6ee4dcf82e2 0xb244ab8dcf0236))) (q (q (w 0x98c0a78cb919be 0x154626885509b9f 0x2c421dbc3b70df5 0x2c4669484b5182e) (w 0x2e1a694c32919bd 0x337c16382c90aa2 0x68447845518bc2 0x17846228b108343)) (q (w 0x373c69485510342 0xb1c164826303f2 0x5dc49641a199be 0x266c2a8c785058e) (w 0x98c0d0895502a6 0x1ba20d0ce0119be 0x7dc1d347859a4a 0xe9e0fc889c83ef))))) (q (q (q (q (w 0x34da08cc1190ca5 0xc34128489d89c6 0x24b61448a1884a3 0x2c5a45dc0811175) (w 0x9746a34a19849a 0x8f611e8e089623 0x144258bc27f196d 0x4cc6b0451189b6)) (q (w 0x337e2688574996f 0x462692c14f1565 0x55c52d411980fe 0x2bb60a18aec94b7) (w 0x2f624e1cb531385 0xca412c829f022a 0xbac12b8b5a97b3 0x5b2694c1a1064a))) (q (q (w 0xd0429d4d37815e 0x10464e984110846 0x34a429dc0e70dcd 0xca413181a117b2) (w 0x272469b8c5097b3 0x2f6437380e70236 0x2ee4694c2630342 0x38c0b64d4784c6)) (q (w 0x33741848c4d121a 0x2f646a38d2904b2 0x21520d0c1a104c6 0x140c4ca426398d6) (w 0x1b5c0a386fa97b3 0x2d456e898c9a53 0x219c2d88862816b 0x351e1a48a6e95bb)))) (q (q (q (w 0x355a6b0c0e10cc9 0x342c3ac4dcf8342 0x1fa41a787dc9a17 0x37e622b87169bdf) (w 0x2a8a6e7c5e31b9d 0x25245f54aa3813a 0x384e2d888669c1f 0x1f7a70fc5bb1095)) (q (w 0xc1c66845718ae2 0xc1c6974e238612 0xc2c5824e278612 0x38be1e58bea960b) (w 0x1f8a304c6091021 0x7d46654d3f9a7e 0x2c0b58c229c63 0x210422b870e9c6b))) (w 0x38e60cb898e9c6f 0x32fa71dc25702dd 0x11443f14e3d833a 0x7df8fbe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(5,1026919682631073939),(6,9799073808),(11,8597119583838905966732),(14,1425454),(18,66498483964537087903039633),(45,7674741838959682371724),(47,299615645461891771489036132384),(56,562165413741641321675455296180960576946210),(59,4316911943906366947368),(81,117570471175457090184601610),(90,968375087236645023),(106,282277532887434866873424109578),(130,16926990841650492131713038),(139,6936818038314403881103),(140,85222285762590),(175,932332544577454225),(181,1368210),(182,1400978),(183,1466514),(184,1859730),(185,14905419600110310195234),(186,1384594),(187,1417362),(188,1482898),(195,194621209395299),(202,10847144912192706764806),(207,100067236446375),(208,106115153797167),(209,126456052383911),(210,1026942225236975816),(222,36573843430029008950460454),(228,10994736881380184383498),(233,102266259734699),(234,128654538801323),(235,1053944579131490446),(243,1026919682966642856),(248,129206173704365),(249,4462605538907061055616509398958228),(251,15906078861),(253,3288653839),(286,6641625096034969722911),(287,8892357563211104788625),(293,282270278373146871828672757766),(296,102816485187731),(303,837769598330101906),(304,1089971177462849682),(305,911196412506542171149054984240),(312,931043344219167655751412547668),(330,1040450275608486038),(333,9150593985088197378198),(342,123617129618052973334986786),(347,127005942538415),(353,963872581348958266),(358,614076597093140548022477062304),(370,1094498417932353582),(371,7121285486749087408273),(379,29319845686888028321480733),(380,12215115830),(381,7084252354570109820987),(392,7084252339176946802719),(399,4464548965583463874585),(412,14794739153262386675778),(421,3579060206902842753046),(422,36574286084320138514137113),(430,70730646931632093518160014),(432,59822521789457141373682874577469112358),(441,1094502817254269129),(444,1053910488633172043),(445,12175328519691929477130),(451,1445681871819456526),(452,7084252339176946802713),(453,532377691032703401500782886926),(462,129207784546474),(463,1504311682318065678),(467,1080969473349263407),(475,614090803521065516708879876152),(489,1026944424327389391),(491,1026937277300465809),(492,71635164107590728847581198),(493,1085481323207401670),(494,12987052816778589241376),(498,1026944424327389329),(499,1085492868750647441),(500,8892141388779454971934),(502,8892344068353730928655),(507,12618090910408166268950),(508,12470512453668838203410),(511,995413729444282515),(514,1040418382992457758),(519,8966135553199758000274),(520,73148646149317541103878290),(521,69823878775441777262977166),(525,15237519564973598654534),(526,9003105606939157643476),(528,66498041368780108440174737),(530,1058466322915647630),(550,122408203798455938494070850),(558,12987052816778052313120),(562,1121521666105204940),(567,113808983597127),(571,29319808824906934472876054),(573,37783396393906147640672288),(574,96722920708922994317451296),(585,119857237205085),(586,123159933321309),(587,123315045737123898500644930),(595,1026944424931295389),(598,123160135155868),(599,34156139337730741036646417),(604,2332717292596215012942302222221337),(609,68010157995616555272192150),(612,1094503917571096746),(615,16242262243),(617,15705358563),(618,16242229475),(619,136355885326525),(620,4316799350066922192914),(623,206716307021912),(631,309521583996816496009782427728),(637,8560329705973257412745),(642,73450729886136926427529384),(645,13208413748962376736809),(646,13577348635934796931113),(647,13282160193960348811304),(648,297137347494716228791800496162),(649,117570471193471488694116358),(650,1121528813870399654),(655,73148867582310617599099087),(657,1080992019110232232),(658,1117020816129196200),(659,1117024664621220008),(669,133053457621147),(670,1040450275608486035),(672,13429788191944845393964),(673,1085496716705767594),(675,1058458625931436205),(676,8892375592454766067885),(677,130307833036972),(678,131957301805228),(680,1094480824739750034),(684,8670983144970063831185),(696,1117010367815032890),(703,9150675030637351862389),(705,1094495670428213395),(706,1117024664621359281),(708,14757953769650516557876),(709,1117024664621293736),(712,136355885498548),(713,134706416484532),(714,136355885252788),(721,16443449524),(723,136349240467543),(724,75264598357019869989716118),(732,1982698),(735,1917146),(738,14352125398379102158906),(745,7627097172625338603273428251639856),(746,8357145076113027251948350610014240),(755,14351864145614343323654),(756,4464580488031405129753),(757,14315123789751604543522),(758,2312442300355490579888528234397714),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,1508763056686546982),(763,3023169),(764,3514655),(765,3547439),(766,750248187656341085507639566350),(767,3481873),(768,3449113),(769,3514649),(770,3547417),(771,1825580289944514897476308764278790),(772,188030850195478),(773,3547421),(774,3383583),(777,869293696008290350),(778,26599578134303431016497166),(779,14499591230488700059682),(780,14647165183078376472610),(781,15053101673180065120314),(782,14315123807345938333762),(783,3186983),(784,133606032556210),(785,3186987),(786,2908499),(788,3350827),(789,10551974489564368805902),(791,3481903),(793,34155991687194967395319822),(794,98967590600828),(795,1819518576525467666),(796,2892087),(797,1400655222267117600),(800,3547447),(801,1196099),(806,3547457),(807,14942313105852063088706),(808,12507342888122402275394),(809,10604396574),(810,15436234854),(811,15052993570294320398402),(812,1026942225639629000),(815,96718234826095207838384153),(817,129207784521874),(818,869297544366366874),(820,3187027),(821,614091710584585833374241325254),(822,16241541234),(824,118209849516210),(825,869297544366383261),(827,3514711),(829,16107323504),(833,100949475365906288218857546),(834,10470178844),(836,1094477526137757862),(838,24181431293125797785845777),(839,3449191),(840,136355885252793),(848,16644194424),(851,7084261359569871495198),(852,15704670314),(853,8486479672687237652682),(854,126456253759655),(856,1292559484488859662),(857,711654512695975969),(858,3579060201952221806617),(860,15532703509395867631641),(861,837771247530205330),(864,222109000089699),(865,1728691),(866,1040449725315375251),(867,11806208973589243494429),(868,837771247731761298),(872,1035943925054292115),(873,1058466323519676623),(878,1080977169931051089),(879,14630912016),(883,1982682),(885,106394622693045905440645152),(890,1196056),(891,1094493471136735379),(897,117659958239255),(909,1053945129088696474),(910,1121529913046376658),(916,963856088674541596),(928,1053958323832209555),(929,123159664599129),(939,14508844018487257410519054),(946,1058470170803519662),(947,34156139261156903793066016),(949,12215009334),(951,12483444794),(953,12886097984),(955,6973711533059362496566),(957,13825622094),(958,1753174),(960,14630928474),(961,15033581664),(962,8929151952371149299727),(963,119861063303371),(965,1026942225773822109),(967,133605831188693),(969,133605831123122),(970,24181431311140196295327758),(972,16309330098),(974,1094495119531794579),(977,9150688574425945243852),(978,74962256293719262833090758),(980,36574286156395326617550880),(981,9150688571675958173876),(982,14161338519),(983,1058459725644046478),(984,932356735510749238),(985,1094477525197996179),(987,2150183023526277184971203076702218),(988,931000429492393648415188647990),(993,8485749997727039873047),(1007,8265105217604838694970),(1013,15704998013),(1053,8043744286519219970071),(1054,932325396946477086),(1065,113643491624268673533354039),(1077,8523422700980246069390),(1083,124806650757288),(1101,1094495120471548102),(1102,1094502817254269082),(1103,12322934001327489499206),(1104,125359158403281),(1105,113813011112078),(1106,8855495625551522644155),(1107,11142049619144025038865),(1108,3383655),(1109,73450914497707145518530719),(1110,2629919),(1111,1445673074652561430),(1112,2548015),(1113,1616818107568144398),(1114,9150621011627119288416),(1115,1445681871819456550),(1116,86441553801713007995387935),(1117,103366643605651),(1118,1121523315976560841),(1119,1292568830941724704),(1120,23879015370781403396653070),(1121,3449209),(1122,8966198612941531087050),(1123,36574286196933771651383344),(1124,1523736),(1125,1094503917638443206),(1126,3383599),(1127,1544788004676763680),(1128,36573843403009611417452576),(1129,299615645461932311582263738393),(1130,36574286124865180886564896),(1131,12986944725439260139551),(1132,13872496542763753201752),(1133,2892063),(1134,1589788262728384526),(1135,12618009843415447429145),(1136,15532703509397612847192),(1137,1040450275608510671),(1138,601709892008019875145216278732),(1139,36574286196931022469922886),(1140,1008859098928046103),(1141,3481959),(1142,8486326530506415726742),(1143,1008927826727501980),(1144,824250002012627091),(1145,1058466873409683663),(1146,4612122915974116933661),(1147,1094495670428688586),(1148,1044962121573064870),(1149,11476885655),(1150,73450766883216111613165715),(1151,1035945575932575886),(1152,3547423),(1153,1058448728514674830),(1154,11142297321521979711530),(1155,1094477526137757846),(1156,1035928531555958934),(1157,120407731724443),(1158,1094478076094898346),(1159,11806425149669892284448),(1160,1292558934397468686),(1161,93696068076206599713513494),(1162,87971601735822),(1163,1094478076094701715),(1164,8670739917045080899614),(1165,123159932829755),(1166,101167352135703),(1167,15705260218),(1168,990912328638914707),(1169,1040440377856114857),(1170,1008911880251637793),(1171,16308986035),(1172,1013406134097330321),(1173,11437526296992653131814),(1174,86867257516055),(1175,123615100291544634567647238),(1176,123617277192009961460531234),(1177,8412710711340798976150),(1178,36574175493949131160223792),(1179,810742502202245148),(1180,1013416029701980302),(1181,7490080713748104462364),(1182,1044962122311065775),(1183,19647258394216945615552526),(1184,11806479223652350337056),(1185,3514721),(1186,2892097),(1187,8412728729038447386839),(1188,3481935),(1189,3514703),(1190,24181431311148993462222862),(1191,3449143),(1192,1292586425543950368),(1193,86322065391674),(1194,1786042),(1195,1196156),(1196,539769061058762446553242501160),(1197,8412728729038447321295),(1198,1040449725382910154),(1199,1445681871819423758),(1200,116561924391058),(1201,1067478470241165512),(1202,3383607),(1203,36574286084320138514333728),(1204,2629943),(1205,19647073926779507122053142),(1206,2810167),(1207,1292563883072208918),(1208,3449175),(1209,2810143),(1210,26599578080260235488083990),(1211,3383639),(1212,3088727),(1213,2547999),(1214,1292563332980850710),(1215,2810191),(1216,1040432131183337622),(1217,117269494144196338226946082),(1218,2892119),(1219,122105197422654854925770786),(1220,986391133402873998),(1221,986407080079573139),(1222,12282151058),(1223,1058448728581857446),(1224,1062978718233223343),(1225,932341340804694166),(1226,34155991763778151360233489),(1227,1094504467595583658),(1228,986406526632845459),(1229,986388934446801043),(1230,14362239062),(1231,3383631),(1232,29319698112943136232964110),(1233,986403780672577695),(1234,1094503917571162290),(1235,1085494517078286505),(1236,2744607),(1237,1080993118353596618),(1238,2941271),(1239,454634856505781752285016908601761049657410),(1240,26599578080260235488075790),(1241,1040432130981970062),(1242,85766269542459),(1243,1058452027854921882),(1244,1053928081825734717),(1245,19647110820264355939139598),(1246,133603280773274),(1247,8523418197380820164758),(1248,23878056036510077672480790),(1249,8929282601847367581901),(1250,102816686727327),(1251,3481969),(1252,824246703410593939),(1253,129206173802669),(1254,11806208971939372072977),(1255,120410080493651),(1256,8634058125027915120782),(1257,1053962723422486682),(1258,8486484158686758821927),(1259,103366643761203),(1260,1544801199621603384),(1261,113812742193233),(1262,102816753819802),(1263,16624574905800796888285198),(1264,2028404384168011861222355525255174),(1265,13872496542762679066649),(1266,1400686012351053880),(1267,19647258394225192691040270),(1268,136352327213111),(1269,11437373169657520111641),(1270,990912328639144095),(1271,1085492868750647503),(1272,8671005660219488985293),(1273,13872496542762075086873),(1274,87421510336535),(1275,13208332681418425950255),(1276,31435871654542306642878486),(1277,1058466322848465038),(1278,299601136617913825975664427040),(1279,102816485294234),(1280,1058448728581857422),(1281,1008906378532102201),(1282,986406529451647123),(1283,950347492976967827),(1284,279794095952431733781381193750),(1285,19647258430258388293386262),(1286,990912328639144083),(1287,103915594293390),(1288,96218677321870),(1289,12214689846),(1290,1058466323049865370),(1291,1035914782559445025),(1292,8966135536155247419546),(1293,8966104026902922125513),(1294,1035946125889749142),(1295,1013428127551529110),(1296,1117027410648703144),(1297,1094495120404332698),(1298,13577366650333239574576),(1299,1445686270402904102),(1300,71032804631087402815512730),(1301,134706416558269),(1302,1058469622188753101),(1303,8412710711340798935190),(1304,936862535503962271),(1305,1085485721589465289),(1306,118211594494102),(1307,120410617782426),(1308,986406526565638286),(1309,990912328638849171),(1310,8855301946026721869968),(1311,1026944424662982860),(1312,136352328261805),(1313,12214755382),(1314,1026944424931451080),(1315,13872496542762007986201),(1316,102815746965555),(1317,1013431422864801934),(1318,136902083346496),(1319,1693488158186733624),(1320,124806851977367),(1321,8486326528306452881555),(1322,8412701696994047139994),(1323,8539496118570289373311757392994342),(1324,1094477526070509718),(1325,1013416029701955726),(1326,1094477526070542490),(1327,869297544030929050),(1328,1035858154019414040),(1329,117661905633431),(1330,119311374598343),(1331,279807093454708262015361998880),(1332,1094495120471548054),(1333,34155069322960886986653713),(1334,1094498968963555482),(1335,1058466322915647686),(1336,1094475876803010707),(1337,1013430326775750810),(1338,12986944727638752886809),(1339,1292568831210225696),(1340,26599578134303431016529942),(1341,11437373169657520209951),(1342,66796730598392923030765590),(1343,1058460275534569670),(1344,10551929440923711389721),(1345,1094498968359362743),(1346,133056142303399),(1347,127007620407462),(1348,1080966171660525647),(1349,16926990841650492131688462),(1350,11806479192865420607517),(1351,986391685037965471),(1352,8670992143371883397274),(1353,71032767710572707816292511),(1354,8560329705972183711912),(1355,34155733486843123370377230),(1356,1094498968963342483),(1357,29319698144468883111936022),(1358,134702725243050),(1359,1292586425275514912),(1360,29319698112917294823981070),(1361,86441406101644783734988825),(1362,1040445877025063113),(1363,1040449725517127830),(1364,1013413832088191132),(1365,1094493471136465043),(1366,936862535235395729),(1367,1099011914909311159),(1368,932347937874485393),(1369,986376289995956366),(1370,986375740105826446),(1371,1080992019110232231),(1372,136355885252797),(1373,1589814654229102662),(1374,29319698112943136233275424),(1375,8966135553747701907510),(1376,1292563883072307222),(1377,16308953267),(1378,13577312604388730871887),(1379,73450951463264434129682638),(1380,1085494518957400233),(1381,122408351372412926619615298),(1382,118211593429015),(1383,819754099772031030),(1384,8855495625552529318092),(1385,12214558774),(1386,8929215044004330766538),(1387,1121529911972389045),(1388,8486475169637500305608),(1389,118761685827607),(1390,16242180192),(1391,69521536631065378811396296),(1392,1085496717980852429),(1393,29319845722928921377816598),(1394,14631223350),(1395,66196621656182437750923407),(1396,10551929453568162258958),(1397,1058448728716075162),(1398,4612122915974116999197),(1399,1360181098931675150),(1400,74962440756647601322213550),(1401,1121529913046163637),(1402,136351656190009),(1403,8486466158589753508040),(1404,1589788262728417294),(1405,111225344855148633803726895),(1406,10604142622),(1407,126455985324199),(1408,1089975025887764626),(1409,10551929453568162258970),(1410,986394433816969373),(1411,1013430326238896275),(1412,2515308503280075497729613917339700),(1413,13208413754460270772294),(1414,13577366650333038239821),(1415,29319845722928921511723030),(1416,8966176086144348250259),(1417,950360688727310483),(1418,1040457423172321486),(1419,103916131229846),(1420,1121531011819782294),(1421,1117026313418997970),(1422,29319845686895725909377038),(1423,981886981669904411),(1424,8707921672962785788108),(1425,101167352135719),(1426,102266796220470),(1427,36573843362462369485094944),(1428,2271889873848535090615370251567138),(1429,133605831155925),(1430,132503365746742),(1431,100615985487958),(1432,1085463728873414798),(1433,1058449279075868826),(1434,1094503917571219669),(1435,120960976576587),(1436,34155991687204313848217632),(1437,931039717331005828323848421448),(1438,2744641),(1439,1035927981598785678),(1440,11806353092076122865689),(1441,8966203116541158547657),(1442,74962366992199753001500882),(1443,1094504467595583690),(1444,6775144348107096136484854834585618),(1445,846853145309220565352855535686),(1446,12214255646),(1447,120960977551507),(1448,1085463728604979342),(1449,1085496717980950733),(1450,827043686533867342118183862342),(1451,15503441950),(1452,5030639288272559713689123910205587),(1453,12349530258),(1454,1044962122311000233),(1455,1445708812874612768),(1456,1013412731167154318),(1457,1094478076094881962),(1458,8929066404872709161106),(1459,8670987648019868508330),(1460,127008761258150),(1461,29319845686869884500394006),(1462,11437508310082001494038),(1463,133603213525146),(1464,8670987648019868377263),(1465,1540347076943732806),(1466,299615645461932312131952443417),(1467,1094478076094660755),(1468,1040428282691272873),(1469,7121294495598012334134),(1470,11806479192865622130720),(1471,103366643761299),(1472,69823878784448976383066262),(1473,8929070911221921120426),(1474,1121529911972421813),(1475,1917114),(1476,195614173317910347790000766993),(1477,842273746773524627),(1478,1026919683100868776),(1479,118761685827751),(1480,571996609764109550677930729494),(1481,1094498968963309715),(1482,10551785325185745502233),(1483,8412701699742960402574),(1484,1094478076094898330),(1485,1466519),(1486,8966144560948835467414),(1487,864795044317855900),(1488,864795044317896860),(1489,8966135548799832473746),(1490,8486488680436113522835),(1491,1094498968963571890),(1492,73450582456316567458594962),(1493,16616688737389691836617105506075492358),(1494,1040432681274695830),(1495,11745247374),(1496,981902926938300506),(1497,1040455772025569454),(1498,981838051121045537),(1499,968376734960574611),(1500,133603012305055),(1501,118208171532312),(1502,1040455773166624934),(1503,1612398074918617126),(1504,8523422700980582056135),(1505,8523413693780991590574),(1506,1058470171944542378),(1507,8338914723445974646890),(1508,11031603344631304355874),(1509,8855495625552529277082),(1510,8855495625550381531290),(1511,69823878784448972624937107),(1512,1040450275608436886),(1513,57124143269719434202447886),(1514,986404327542382734),(1515,8892398125847945208020),(1516,299615645461932316529529192465),(1517,111225787599529899735777297),(1518,9150666051479267631279),(1519,12349530278),(1520,1089992620221554834),(1521,8486511180284925698087),(1522,134156727279763),(1523,74051170959814380025741344),(1524,1058472916629209118),(1525,12322888959833724805134),(1526,119859653353536),(1527,34155733468823776722681870),(1528,12617969311018801094687),(1529,8264843975289668640829),(1530,8634062628074900676755),(1531,842261101920100502),(1532,12987070831177165439005),(1533,160949132097932079029763121166),(1534,1085496717980573866),(1535,26296202859679909463449614),(1536,12322934001327489499150),(1537,7600923311624432263215),(1538,279805884750272098667825020966),(1539,7600923336362504347663),(1540,8929021365024385925136),(1541,986391134678106271),(1542,96768768688274),(1543,8412526042313250930856),(1544,837768498281513018),(1545,846779546095444138),(1546,846779546095444141),(1547,136354475982937),(1548,810742502202261534),(1549,864790096045736000),(1550,1117026313418776754),(1551,36574286124867380446691360),(1552,864793943463911488),(1553,1040455773099507878),(1554,1094503917571063974),(1555,8486466149785069477952),(1556,1094503917638443174),(1557,102816753819818),(1558,1099011912359174291),(1559,101716571013289),(1560,995415378779332754),(1561,963883576465236046),(1562,842269349196808334),(1563,1080977166776803345),(1564,1008893738108059706),(1565,1117012560865607769),(1566,36574175471427282584936465),(1567,827014676003959742973000204302),(1568,968361891486474387),(1569,8966153565948462940307),(1570,118209782210706),(1571,986391685037899935),(1572,7600842272125008134288),(1573,7600864798369817772176),(1574,846779545021571226),(1575,8486321976872633163830),(1576,102815746965650),(1577,7896026206651471315090),(1578,1058470170803527855),(1579,127008962691278),(1580,29319845718421472788291606),(1581,100949106403997718168330257),(1582,121510666248348),(1583,986399381686542483),(1584,7969961829223346978962),(1585,1085496717980590253),(1586,12987016787981905813536),(1587,1013431425616298014),(1588,8265010643666361106462),(1589,13577348635934797389872),(1590,26599578134329822517215302),(1591,819741997962567710),(1592,86867928686625),(1593,103916131229862),(1594,990912328639144093),(1595,981871586695684126),(1596,86871888371745),(1597,1094503917571219657),(1598,12483543070),(1599,972895727415115923),(1600,1089994262777110615),(1601,9150688571675958173881),(1602,14631026718),(1603,614090803558139179633424580776),(1604,5030631863957386563715866889134251),(1605,1094503367748239538),(1606,255041945181199821217651351566),(1607,127004197232670),(1608,4464634531228745654297),(1609,10551893420373096783894),(1610,128104850071694),(1611,842264950210740366),(1612,255044967790932804960025493521),(1613,1008921775722152029),(1614,7600878300365559554063),(1615,614091710215439258525422248109),(1616,1008893188419584033),(1617,1117026313418735794),(1618,837701420219359255),(1619,837769590141607959),(1620,120406858768467),(1621,73450914556265487358607560),(1622,8670996655768945770638),(1623,927820696397815889),(1624,68613661539609205741576364),(1625,8671001163217602461900),(1626,1035941172315086919),(1627,2398328957001978265617),(1628,824246703410618515),(1629,1094475325906346131),(1630,8965982411568625025088),(1631,9150666051479267508390),(1632,106113476067358),(1633,279805582297415733729370046486),(1634,1117019159747502185),(1635,8265069165717538734161),(1636,86871083065377),(1637,1080993118353195178),(1638,8412526041763293757582),(1639,8412584591307564245134),(1640,1116991675178483832),(1641,1058449279075877039),(1642,981871590655615127),(1643,1058442681200779430),(1644,68915893012529460567990440),(1645,9150679559526753444023),(1646,8965986916268032540844),(1647,1099011915513651410),(1648,711635267551420446),(1649,8412728729038313152669),(1650,8412557571359201657000),(1651,1026919682631073959),(1652,8929151952371149840465),(1653,16241369112),(1654,1099011914909573335),(1655,123615100178952994481725446),(1656,990912328102273181),(1657,68915671624569631903293594),(1658,842270998262898835),(1659,68613513974664914764382374),(1660,1080993118353236138),(1661,120410617364555),(1662,968375087236792467),(1663,1040432681274720431),(1664,8929151952371149709393),(1665,13208413754460270772262),(1666,15704498200),(1667,1040437628540108969),(1668,8080516174183870578843),(1669,8486430102296889712670),(1670,71032878391039350506381512),(1671,8671010152272834715817),(1672,8375664084311025746090),(1673,1121521114201645228),(1674,98967590600728),(1675,1053941280395296874),(1676,846779546028318867),(1677,1026919682631098536),(1678,9150679534237381918888),(1679,5030631862444568766948182493765720),(1680,927840490828922958),(1681,8486430115490425069607),(1682,986394431937814670),(1683,124808999657623),(1684,837748702038147105),(1685,963872585442344983),(1686,1008885483583037465),(1687,1089970077414260850),(1688,255032272593907155633241767950),(1689,9150620988537844391975),(1690,1094495120404390089),(1691,100616790859927),(1692,279803768724178316658479456278),(1693,12322780866295170981919),(1694,11437373169657520111647),(1695,15033909344),(1696,118761685926067),(1697,15705309280),(1698,15034171488),(1699,1058466322915647559),(1700,1094498966815842487),(1701,8966176069101918019757),(1702,16643981371),(1703,11806425149670160719904),(1704,1008859097451470879),(1705,26296534901072137126412313),(1706,106115422740637),(1707,1835104),(1708,129207784317098),(1709,1099011912090706067),(1710,8265069139324829949967),(1711,1008911876089978911),(1712,986394433817034909),(1713,56826413437437686773571754),(1714,1099011913835569335),(1715,972895731106341011),(1716,118761685672083),(1717,16644522104),(1718,1085494518957334697),(1719,11806461196059701379097),(1720,1080993118353318063),(1721,133055269281878),(1722,747805852612901954708832616486),(1723,16242098262),(1724,16242311280),(1725,1080993118353195051),(1726,8966067982160903987351),(1727,74962256293718159898493070),(1728,963870386419318807),(1729,1013413282802032797),(1730,8670811985642087702675),(1731,97020909219052508233990176),(1732,1094495670428459155),(1733,106393072887269406496456736),(1734,788217906391629969),(1735,1058466873409659027),(1736,8966104010957386014890),(1737,8966176086144348192943),(1738,8966176092743230144678),(1739,12323339334091253866510),(1740,1094495118525022355),(1741,8670992152169519866010),(1742,1099011914439475347),(1743,1062978718233125037),(1744,1094495670428672154),(1745,11437733493362508881970),(1746,14631305280),(1747,15237276345301798739990),(1748,1121523314097201318),(1749,279803768576604364068803043350),(1750,7084391996402779259034),(1751,14206428078128464511811598),(1752,26296202859679909463449626),(1753,279803768576604378913216659487),(1754,108202661326189092844003375),(1755,14955417426364607916704153666395979791),(1756,26296534923593984359268377),(1757,13825368142),(1758,788225053955334286),(1759,842269349196734606),(1760,86441406191725022686732313),(1761,824254950418817166),(1762,564566551012904980684949651611),(1763,15369650290),(1764,128657893621851),(1765,128657491869774),(1766,133057014005867),(1767,12953509935),(1768,981863890114289680),(1769,986401580642426958),(1770,279803768724178326555694850080),(1771,299601136580997818180438376462),(1772,1785915),(1773,8928926761944420720733),(1774,14630928509),(1775,16107651184),(1776,1008909131405549664),(1777,702640713217089569),(1778,16108044400),(1779,1094478076094881946),(1780,16107913328),(1781,6973711525362110013470),(1782,9150512902143969075257),(1783,8486430117690052501562),(1784,1080962878159519856),(1785,105565599539264),(1786,601707776203323071159241900200),(1787,7600896314764337471503),(1788,68177841823831),(1789,15704768542),(1790,102266662387880),(1791,1982523),(1792,1982650),(1793,126458467950694),(1794,119858982264886),(1795,1080969471202172961),(1796,105559626096671),(1797,3579078225696647274521),(1798,981883686357368922),(1799,15680196381248863199246),(1800,73451099037210425460940954),(1801,15033327712),(1802,8855473044873370263623),(1803,136347764138073),(1804,1116994968679555130),(1805,86446092236737926658383904),(1806,16644980856),(1807,123159932985440),(1808,9150666051479267508370),(1809,9150454359204419666040),(1810,117656066465881),(1811,8929093430319905046642),(1812,98967590600819),(1813,255042247670909137507758366745),(1814,8670987648569691291822),(1815,100949475365900790123339790),(1816,8855504637700055998634),(1817,127008962789574),(1818,571997215260455925765106925736),(1819,1053959968669909081),(1820,8670811988390934077609),(1821,12550856883),(1822,74962256293718160435437736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546780,get4 s2546780 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546780 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38fe18481d11995 0x1c443ae8aa30e6d 0x390e5a7866c9c83 0x1d62470c45111c1) (w 0x1fa438687331546 0x39043f6483f907e 0x2a8c3b048439086 0x211c38a87f10e76)) (q (w 0x219c22888489547 0x39162d888929c83 0x1cb2723c5b11131 0xd2456d4e49824a) (w 0x30442db86129c97 0x28b451f8ad89823 0x49438a4e4d880e 0x98e13188589c9f))) (q (q (w 0x1fc43f68bd90fd1 0x109445183f097b3 0xf1c54d43f18706 0x1f8c66187dc9ca3) (w 0x394e3ef87f09987 0x7272ac25719f9 0xca45ad4dcf9b9e 0x396645d80b89caf)) (q (w 0x396414f82571cad 0x27161948325138a 0x38fc0e88cf90659 0x13544e28e3f8b72) (w 0x346a4e2c5e11b9e 0x334c2dc4e5b8396 0x271472ec3270642 0x1fc5ad49c59b9e)))) (q (q (q (w 0xc2468e4e5f85d6 0x1a240cb8e5f060e 0x337268ec259120e 0x96468e8321193e) (w 0x395472b8e3e993f 0x327c4e284d50bc2 0x327c72e49c59b9e 0x358a4e2cdcf138a)) (q (w 0xc9c1908cb10396 0x17844e28bdd056e 0x327e70089c59b9e 0x2f6268ec9c5170d) (w 0x2f6636b8e191a52 0x8ac0fc824f1821 0x242c08e4c118462 0x239c1f88cb49217))) (q (q (w 0x15f451b8893110a 0x356c041807f0b6e 0x1df422880b917b2 0x178c4aa890b12aa) (w 0xa7c11b832b042a 0x81466584cd0412 0x271464f8c11053a 0x373c11585e11a3a)) (q (w 0x2652102c9c51ad6 0x224c3768e17198a 0x2d46648bd90b6e 0x8541958237040a) (w 0x2d64e28dcf0bc2 0x1222102cac3193d 0x330c4a983830f5a 0x2543f987e91a3e))))) (q (q (q (q (w 0x2d6a11bc4750efa 0xf443d4857d1ab6 0x8dc2db86ed198a 0x25545c38451193e) (w 0xa7c3be8123053a 0x178c05a832d040a 0x17846ef89c50bc2 0x19c44e28d6b138a)) (q (w 0x23644214205840a 0x2404461883f1546 0x326c25d86870cfe 0x356c041807f0afa) (w 0x178c2f08c170172 0x5640a98ac3053e 0xcb40918c9f040a 0x2b0c33889c5016a))) (q (q (w 0x96c67e40b5993e 0x8de2da8716840b 0x28ec14f43f18e0a 0x356c12d840d09ae) (w 0x271464f895516b6 0x27142f18d3f016a 0x1c5a05acdcf056e 0x224c44286ed187a)) (q (w 0x2d415383b70b6e 0x210a1dbc5e1138a 0x24044a18c791b16 0x10b435f86bd0b06) (w 0x15e42be86910b3a 0x1140208955081a 0x134c0e6820f076e 0x154412d8c1d19ba)))) (q (q (q (w 0x178c2f08c17193e 0xc9c15389c51b9e 0x5b466543b7816a 0x327c2a880b48ce3) (w 0x1bdc12d8b588d7b 0x327c35e87a98816 0x262a1dbc5e3076e 0xedc6b546bd8166)) (q (w 0x326c60f43b7938a 0x2f9407f857d18f2 0x305c041807f00f2 0x96c3d488f1054a) (w 0xc8419482a70bc6 0x32c40e684cf03d6 0x38f4193819d041a 0x2d41638dcf076e))) (q (q (w 0x73426785510bc2 0xc9c0ce820d1962 0xb1c6e783b71c7a 0x27146b585e1016a) (w 0x2d62f189c51a7e 0x19ec37a82c100bd 0x1bd207fc6550ee6 0x1d220f5c7730582)) (q (w 0x1b62190ce0918e2 0x52437a4327828e 0x1f640a486fa8653 0x134c50c8ca2876f) (w 0x9644768a588aa3 0x2d425a85e48cab 0x16d42db87e08f53 0x1eac57f82a0907f)))))) (q (q (q (q (q (w 0x5344e442a19906 0x95c05989088f57 0x5c466d8b5a9087 0xe0c4d58b4e91b3) (w 0x95c4768b8a91e3 0x242e020816091db 0x1dca2ddc5bb0ff5 0x1d24095872301ba)) (q (w 0x71c5e9498b9842 0x271617782eb132b 0xbb4175825702d9 0x38c06c86849433) (w 0x22de45b831a9477 0x121c1f9848b161d 0x170c3fd4aa38912 0x2bfe2de88089587))) (q (q (w 0x1e02193c3270df9 0x1df2587c76f0b86 0x2d6622484510882 0x2632188c3110e91) (w 0xbba4c6c0e5165e 0x2f4e0e88b2f84ae 0x5bc5ecc16d05dd 0x5d40bc82ce9823)) (q (w 0x4dc38c4c2196b6 0x1dca188c3110286 0x4dc32943298652 0x262e188898b01ba) (w 0xb3a61ec0af1325 0xa9404581970502 0x2cc12d840b040a 0x21642da88988503)))) (q (q (q (w 0x222c2d98898993f 0x330e1a788349963 0x308266ec2c10e09 0x242c09048439086) (w 0x744628490b8236 0x7442a84c5197a6 0x22022a8c25905de 0x5bc6514cc39986)) (q (w 0x255a67ec17102f2 0xc7c3894d1d8b6a 0xa061408c209a3f 0x34a611a81970419) (w 0x21243b184770e2d 0x16d405a88431a6e 0x195404a825905de 0x11de37389550aa2))) (q (q (w 0x33745f28c3b17cd 0xbc42a886550f02 0x1b9c4aa825905d6 0x11de05a84770ff6) (w 0x1bd22a8c0f902c1 0x11443be86bd08c2 0x22458946bd8892 0x309e61387f69627)) (q (w 0xbac20684d71ac9 0x1a426b1c25911b2 0x96c5388579085a 0x12143688c1094e3) (w 0x16c468f4d8b9c02 0x34dc21b8e1b184e 0x3ec1894d1f812a 0xbbc0f4808b162e))))) (q (q (q (q (w 0x35cc70d40fb84ae 0x19f448089771a3e 0x305c69b84bb0d0e 0xbc412b82ef01f6) (w 0x28644218c110706 0x7470085b90912 0x12d423b8d8b0916 0x16c466140fb816a)) (q (w 0x10cc1a483db196a 0x210c6bb8451119e 0x14c425984e514aa 0x3ec1f9847f0846) (w 0x12d405a8d8b0916 0x1ea42dc8b531c02 0x16e462884d508ee 0x103446c40fb9c02))) (q (q (w 0x29b42698b871636 0xf6e26980fb08ee 0x210e46c8d631b11 0x96c2bc842d15e1) (w 0x11dc07d848519fa 0x32d42db8dee919f 0x30462068cfc94ab 0x10dc21686911239)) (q (w 0x96c52a89770af2 0xa0467e877d0cfa 0x233c24583830976 0x304424284890d7a) (w 0x3ec23b80b51086 0x126c39140fb87b6 0x3a46104281901a 0x380407d80b50dce)))) (q (q (q (w 0x11de217898c87b7 0x1af604280870af5 0x1af4421c0b51841 0x233e07d83db09a6) (w 0x24761ed88d912a9 0x247403f88ed12a9 0xecc1c248ed81f6 0x734107855f0a6a)) (q (w 0x21dc292822f0a8a 0x1a440cb833d0682 0xa7c15285790506 0x21403f80870d7a) (w 0x1ea407d88ed19fa 0x20e21d9c3db119e 0x37dc01f88ed8b6e 0x33f41ed491d98fa))) (q (q (w 0xfe41c98650931b 0x12fc1b18333082e 0x137c2cc84330976 0x183446189710cfa) (w 0x31f448e810f0c1e 0x7423a82a114aa 0xa8450e877d0afa 0x3a4072857916b2)) (q (w 0x194042807f010e 0x158407d80c3131a 0xa861d983db119e 0x151446a83bf0abd) (w 0xcf443b8525045e 0xa9c1418691032e 0xa7c1528b590afa 0x1fc04386bd0af2))))))) (q (q (q (q (q (q (w 0x233c1508cfd010a 0x3ee3d480fb07b6 0x52e0a581490d95 0xc8409189c90651) (w 0x3082150c0fb016a 0xc8409180b514a6 0x12aa1d9c0fb016a 0x50436c43db8f1e)) (q (w 0x47c0208de30e46 0x48c194807f01ae 0x5060228b30823f 0x2d4150811f0641) (w 0x327c07dc3b301f6 0xa8612c8922823f 0x396a194c12f0e01 0xece10882130376))) (q (q (w 0x2e9226fc047175d 0x8844af46518166 0x38cc3d248cf921e 0x2e3c0b88bbc8f4b) (w 0x283229ec3570a7a 0xdf451f491d8812 0x24b64968d8092bf 0x1e3c58d81a51355)) (q (w 0x26360738c4c834b 0x1b32598c13f0d95 0x2aaa5d2c13b028a 0x2cc43774aab8162) (w 0x19c60bb86709663 0x2ef60b58175197d 0x10344904c1182e2 0x19c60b886709987)))) (q (q (q (w 0x226a006c1450019 0x38c33d4bc19782 0x296c05d89389a3f 0xd9e1b3843e9273) (w 0x14c252dc2290dad 0x2cc2272c4e109ca 0x27a43de4b31974a 0x200c69887bc974b)) (q (w 0x1c5a698c749180e 0x4a43664d638136 0xc43764d738266 0x26c1588b889aef) (w 0x1f6437d86d70452 0x576091815d02b6 0x1d4a5c4c35b0889 0x332666487071a5a))) (q (q (w 0x34b642f81371009 0x36063a881370ff5 0x1cd26c5c1310e2d 0x1caa6e7c70f0276) (w 0x1d226f1c7510252 0x49639186fd024a 0x1fea6f7c12f0ddd 0x53452d4bb5976a)) (q (w 0x2e4615c8b9094b7 0x13441d2878f0961 0x1384659478f958e 0xcec19e84aa9967) (w 0x1c1c0a286e09c37 0x5243c1414b8296 0x13441d283da9c67 0x4bc36543db958e))))) (q (q (q (q (w 0x6142708ca2958f 0x1aee04086ba9c7b 0x34e6098809b1a71 0x31126f7c1291bdd) (w 0x138c54a4e3f9972 0x1d4a72ac4e102fe 0xc443fe872d0252 0x1ff46a887528623)) (q (w 0x43272bc3211aa3 0x88418b4e5b92de 0x52c19387fc9cbb 0x13441aa8bb2864f) (w 0x397e57a831c86ab 0x2bc2703c3c71c0d 0x1bd2578caaf04b2 0x1c62730c6850276))) (q (q (w 0x3982731c6f10276 0x37bc7314e65976e 0x131c2564125824a 0x2b7e2118ade9cc7) (w 0x399e5db816d0a69 0xfc734c1c70ead 0x399c63385350196 0x20e439e880d0442)) (q (w 0xb942ef85b51bd2 0xe941cd89551322 0x16fc3c78adf0962 0x319e7318c5d095a) (w 0x3994733c5b51019 0x1cf4094880c9cd7 0x319c73581249cdb 0x1c12633c9551cc6)))) (q (q (q (w 0x33742cd4e638276 0x230c4e38c6b0b8e 0x398c6a786470c92 0xe6c4c882e50442) (w 0x21542588503074a 0x1e3c2ef8adf10a2 0x1cac3fd83050b7e 0x319c42d87e110b2)) (q (w 0x178c2568c5d1bb2 0xac43e842e5895a 0x64436a44b18e22 0x176c172478f8dc6) (w 0x359c63042e5895a 0x2b7e493871a895b 0x24345cc80dd02d9 0xede1db87e298bb))) (q (q (w 0x36a2633c0dd02e1 0x5b41744c6b8332 0x26f64de892701ba 0x52466ecb5f0cbd) (w 0x1fdc41987c10e02 0x250c6324d679052 0x317407a8bd89b53 0x3645b74bd984b2)) (q (w 0x8541788c129cc7 0x15cc2564e6b8632 0x2f343d982ef17b2 0x28fc73189bd01ea) (w 0xb9425485df1966 0x264207ac5bf03a2 0x2b625ecc3a50736 0x12ac659c423084e)))))) (q (q (q (q (q (w 0x386c1ed8bd91cc7 0x39be4aa85bf01ea 0x134472a83550349 0x295e1598a569cab) (w 0xbc401f8d830ec5 0x191c31683170402 0x8840c882b314ae 0x22143eb8899198a)) (q (w 0x16d46f48839101a 0x177c72a8955003a 0x178c17285bf1cde 0x395637b88d89b07) (w 0x360c12c8e3d19c6 0x33f26c1c95505ca 0x17f2737cad90816 0x39c61018dd7048e))) (q (q (w 0x386c65984731cdd 0x360e2df8d8307b6 0x32cc5788d270ca9 0x19562df83db1c36) (w 0x108e211842d1ac9 0x1f42578c5db1b05 0x3752737c87f0322 0x1c5c739c1490562)) (q (w 0x20e440688670fae 0x742ec85b51bd2 0x360c245895517b2 0x16fc1ed8cb30956) (w 0x360c2ee8af11c36 0x39de09886fa9ceb 0x151c6898d27120d 0xe941cd853112aa)))) (q (q (q (w 0x386c6c18cb30956 0x39d42df8af107b6 0xc5c2e782628a8f 0x140c52b86470d4a) (w 0x215442881910442 0x3d42ef83550f4e 0x213c2df82e5094e 0xacc42d8dd90fc2)) (q (w 0x151c42c87c50ff6 0x2ec42398b8881eb 0xfc73842639966 0x64413187511b02) (w 0x2f6429a87a7038e 0x32cc25583a50736 0x386c1ed884b10a2 0x16fc3fd82b301ea))) (q (q (w 0x1f146ec87e1104e 0x13b207ac54710b2 0x71c0c8803f1166 0xe6c5ec85350f4e) (w 0x140c26684ab074a 0x6943a888511966 0x355470d83db10aa 0x216407a85e30bc2)) (q (w 0x209c42785bf05ca 0x151c3e28dd90fc2 0x1c120d2c5db01eb 0x2152131c7fb1ce6) (w 0x1e9c13183558bb2 0x398c3f0848b17b2 0x69470d83db1096 0x1f146ec88270b7e))))) (q (q (q (q (w 0x3d20d2c0f50a8e 0x1e0207ac1a50bba 0x6964278ce30dee 0x17ec0c486271ae9) (w 0x1a1c29f86890c32 0x299c15382bf0576 0xd541108dd518ca 0x1fec32a8705176a)) (q (w 0x1dfc42685290916 0x1e9c413884b10b6 0xb940d284ab17b2 0x37643f080f50846) (w 0x1e9c0d085470b7e 0x69442584ab17b2 0x151c3f080f50846 0x3d66ec82e50b7e))) (q (q (w 0x26ea0d0c96f1925 0x18ca0d2c0310452 0x1b641d383cb0066 0x48c7324263900e) (w 0x1c6409f86ce85cb 0xd56735831c827f 0x353a1edcdc91095 0x35cc09f4473915a)) (q (w 0xa94059816c827f 0x14fe107801c8957 0x151e381892d0e89 0x37d232ac19113bd) (w 0x10e22c6c41d0b1a 0x6444e0477f92e6 0x1f8601881108f4f 0x1f82426c37d12b9)))) (q (q (q (w 0x392c1d7484f9202 0x116c22f86569167 0x25be4a284be925b 0x133a52bc2b70039) (w 0x8b41068c23039a 0x2e26456810e95e3 0x1a8c25e83970aa9 0xeba5dac3cd0cfa)) (q (w 0x123c25e4bd9807e 0x26a46004cb38782 0x35ce064810e99c7 0x4426bac0e119e5) (w 0x52438946b18d62 0x540d48baa9b03 0x8040ff806d003e 0x24042fd8111021e))) (q (q (w 0x7c2f84bab84da 0x8040ff806d002a 0x18344668c93021e 0x1b4450e4015807e) (w 0x360e1538aec80db 0x372606c814d0235 0x14426ecc5d91129 0x175c44b41b18362)) (q (w 0xc745d5831a8a23 0x1a408645d78c9a 0x2252034c097017e 0xbac7004bab8bba) (w 0x37d41858e009beb 0x2024336808100fe 0x4f43894d819b02 0x19b26c0cd810e72)))))))) (q (q (q (q (q (q (q (w 0x1d7c39c811b01ae 0x36043898131027a 0x3f40314d818246 0x386e2f188629beb) (w 0x20c3364e4b9b02 0x1b9c6e484a118ea 0x1ba4097875f1c02 0x1c4c09d8739028a)) (q (w 0x36044318e4b1012 0x392e0e88a109b03 0x4424b7c3c712dd 0xc146a74e639202) (w 0x39ae23f89aa9ccb 0x12ea2e2c5c50c39 0x253c69e4e7188c2 0xda45374e758c1e))) (q (q (w 0x88c453436f86de 0x2fde0a88bf6914f 0x202a73cc0e7090d 0x293622b8453149a) (w 0x39ee6b282830765 0x33d273ec3f70ff5 0x27441de4cf584ae 0x3a404189d293a3)) (q (w 0x3a0607d880a9cff 0x36b2741c1d1167d 0xb2c14f4e85970a 0x3a260ce84fe9d0f) (w 0x3a2e29985451799 0x10da746c0b10ee5 0xefc1d54e8f92da 0x3a4e09787169d23)))) (q (q (q (w 0x2c0274acc2b1705 0x2843de4e978102 0x2bd45d24e998dfa 0x3a6e0978dc0974b) (w 0x12f2427c84f0ccd 0x4bc4b54e9d8916 0x380c4424e9f8136 0x3a864b48d3c9c07)) (q (w 0x1fda1aac1d106a9 0x27421a4ded9bda 0x8a42aa4ea388ae 0x36f60e68dbc9d4b) (w 0x2e52753c12f1501 0xd5400e4ea98196 0x9625480249d57 0x43a254c4910975))) (q (q (w 0x31ec65548bf917e 0xc241158c129d5b 0xfc1c34c138396 0x13f21c3c221121e) (w 0x84c0df8029073e 0x27121cfc19916f2 0xbc40148a0b048e 0x46c626811d012a)) (q (w 0x3ac60d1820c9d5f 0x26ea759c2211d3d 0x2241304eb58a8e 0x3ae61e884bc9d6f) (w 0x12fa134c2690bd9 0x8a45ed4ebb878e 0x6be0d78b2897b7 0xba2594c2471b45))))) (q (q (q (q (w 0x38c0254da383aa 0x303a75ec20f181a 0x1d1275fc30f061a 0x2c2c4014ec18222) (w 0x16ee2dd88089d87 0x195e225844f0cad 0x12fa3dcc7b90fa9 0x26141fb4ec588a6)) (q (w 0x2d521fbc453097e 0x10cc19b83f51692 0x17044cf897700e2 0xd3c25f867d0b86) (w 0x78413989e0866f 0x1a405f81ad001e 0x6b608880c1063a 0x19620f0cba51d69))) (q (q (w 0x9ce1dc83bb06d2 0x33946f8827f053d 0x283a1fac19710e2 0x1914306810f0052) (w 0x4a414f82a7151a 0x30c1708d1f0eba 0x1cdc18488071126 0x35e24f0c3f5061e)) (q (w 0xfd40f489e114ba 0x3a46f443f59432 0x2d21fac3f50cf6 0x95c33d40b58bba) (w 0xc621fac3f5054a 0x2bc33d41ad835a 0xbc453b49e187ea 0xa42558e590222)))) (q (q (q (w 0x25443883b3185e 0x27843ae812f054e 0xa5c16388070e22 0x21c66f883f50532) (w 0x30ac2558d371cb1 0xa5c14c887104fe 0x22bc18c487187ea 0xbc4061812f115f)) (q (w 0x278417482ef0eba 0xfd414b82a7012a 0xb2440388710396 0xc2452042c98e22) (w 0x21c40e582e90592 0x19ea14bc3f5052e 0x2a0a164c3f519ea 0x1a240ce87ad09a6))) (q (q (w 0xa5c6e6830983a2 0xb240e8888707ea 0xb266f187fa852f 0xfd639a81291009) (w 0x21c63f882b30fb1 0x1f4c3af8d8115d1 0x255450a8b86910f 0x290611081fc93c3)) (q (w 0xfe253bc23516f1 0x105621b8439082a 0x279a2fbc5f715f5 0xc6a3abc75705ae) (w 0x1d5c16a82dd1712 0xdc0514757807e 0x3a43a089d293cf 0x2e262ed88949693)))))) (q (q (q (q (q (w 0x228a2fbc5f71a9d 0x175c3434d1f8706 0x35e601f822118ca 0x221a5fdc2b117f5) (w 0xacc45f4dcd808e 0x27f615989fc9bc7 0x4126f8c9430979 0x282272cc2b1025e)) (q (w 0x30c7344eb58142 0x43a734c9c505d2 0x39a406182f108e6 0x3242239c221138a) (w 0x482734c5650ad2 0x140c4fc4ec79176 0x1974011837a9d93 0x5469d83c3070e))) (q (q (w 0xe1e1588290802b 0x19144cf801517b1 0x2ba200ac221063a 0x1c5a1e1c0ad0efe) (w 0x1dfe433873d027a 0x23be24388ef0911 0x2e325eccbeb1071 0x34a41068ecb845e)) (q (w 0x4c4386424d849a 0x3b3e3ac8ecd90ba 0x195a768cceb0e2d 0x39f43fc46578be2) (w 0x8844064e7d9012 0x300c4194ed39126 0x31de63b87529807 0x26a664989a91a75)))) (q (q (q (w 0x20e476ac5b5104d 0x2fce5f987fc9daf 0x331e36e8cc710c1 0x1d8a76cc1d10a65) (w 0x35ce3f9873d1ae6 0x3b6e3f485b71109 0x260248dc91b0fc5 0xf2c1d74edd99aa)) (q (w 0x6c61b181b09dbf 0x2c4c3488e870b19 0x103c3c984e70106 0xd8e12c8aaf1506) (w 0x139e0da89dd1a35 0x114c770c0a1086d 0x3b960cd8b8a9dc7 0xeea773c08502d9))) (q (q (w 0x2dca1ccc3bd0732 0x248c4bb8d650692 0x259c69086450afa 0xbc4187830d1ade) (w 0x52412c80fb18ba 0x1c041608aed0e4e 0x177c414882508a2 0x1fdc41c85d9106e)) (q (w 0x101c63a43bd816a 0xc7c2458491104e 0x2bb43938c5d05e2 0x2d43fb84610582) (w 0x20e441b83bd0e02 0xef62ec85df1052 0x305a491c0fb0e29 0x2dce2ec84491caa))))) (q (q (q (q (w 0xa7c6b2819b1441 0x96403f8087054a 0x31c45f34a2191b2 0x1a245f282a70dfa) (w 0x9640ce8981187a 0xd8a5f3cb9905e2 0x2f9c38d8b1109a2 0x2e640f48259085e)) (q (w 0x2cc223436394ba 0x1c525f3c3570816 0x28845f3877d06c6 0x248c5b985d911b2) (w 0xa921b1c7070bb2 0x248e5f28d5b09ce 0x7a417889670afa 0x23645108a5d1732))) (q (q (w 0x96471e84610582 0x9644914b738292 0x248e5cc8a5d03d2 0x135c2da8d8910b1) (w 0x28845cc8923187b 0x226412c8e3d11b2 0x20125b9c5d916e6 0x36245f64d5b8b66)) (q (w 0x28845cc892309ae 0x38f45b9880d11b2 0x355c1b185d904b2 0x3594043892286c7) (w 0x1cec6c1829e9247 0x96461e8c5d1176 0x112437b8c169443 0x38f446c89231442)))) (q (q (q (w 0x3a0407d889904b2 0xef42ec8d5706c6 0x3b521b1c0b50bbe 0x20e42698aeb1ba6) (w 0xef635682591a92 0x359426887410ef5 0xa6412c8981155e 0x20e42d988308d5b)) (q (w 0x26045a48dca8e83 0x265a46cc77b04b2 0x23640e78d4b03ea 0xef4356828319ce) (w 0xef64168299036a 0x1ab667a81e91175 0x1d3246cccf50ef5 0x22dc69b83298652))) (q (q (w 0x71c184801d0442 0x1fdc41982f111b2 0xef414f8189016a 0x1dea510c36304b2) (w 0xa7c5108b739176 0x259a1dec259077a 0x15f4412812f08ae 0x34dc49180b30e9a)) (q (w 0x2d43fb882d0ef6 0x1c0441b8b7305e2 0x23640f48d210596 0x1a241538b7304fe) (w 0x18821dec3bd14b2 0x7a4273862190ee 0x9fc0da825914ba 0x18340878c84905b))))))) (q (q (q (q (q (q (w 0xc646d248d98c8a 0x169416748d991b2 0x13840b889230506 0x964152829f036a) (w 0xb3e12c829f1a92 0x288648688bb02d9 0x2dce5418d491af9 0xf5c02b84230201)) (q (w 0x38246af405780b2 0x16542ed8c850222 0x17e402b8af7067a 0xa402482030c62) (w 0x754588852f11fe 0xc240c4819b003a 0x2bc69380950d12 0x21dc67a81c700f2))) (q (q (w 0x1fc12c8dad0d5a 0x13840b88923050e 0x15e1678a2116e6 0x23fc57b83e10091) (w 0x1260ea84d10a5e 0xcf402481d10b7d 0x135c2ca85e51b12 0x1ab414380570b4a)) (q (w 0x5c44918cf5015e 0x28845b984e11a4e 0xd8c05a83bd059e 0xa944168b988093) (w 0x342202bc259053e 0xfc239405985c6 0x406074866c80f3 0x12ea167ca27121d)))) (q (q (q (w 0xfc2eb436388a2 0xa7671d829c877b 0xa7a1ebc2b10e1d 0x248c0b844238612) (w 0x368c2118283155e 0x60443685b9121a 0x359420681708847 0x108c14385bf155e)) (q (w 0x38dc21a44238b72 0xb8c38d44739082 0x297407486a8905b 0x20b62df85b9105a) (w 0x3740718edd09a5 0x1aa42dc80e90d7a 0xfcc2394841905a 0x19142be89771aca))) (q (q (w 0x4bc71b831912ce 0x12ac402888b0e1e 0x139c16382cb0eb6 0xc2468b8d37054e) (w 0x15c52e80950396 0x16e4178882d1082 0x2962239c42310da 0x72c68b81971442)) (q (w 0x16e4239890d0846 0x139e51085b88847 0x4a439a80e10b7d 0x12401f82030bfa) (w 0x71c5cc80b5100a 0x139c52c8189054e 0x11cc211801d121a 0x39c2df44238b72))))) (q (q (q (q (w 0x2e64211875b09cf 0xa7a211c5b908e6 0x16e423984231442 0x33d435681d48847) (w 0x2a0c2698171033a 0x36ba239c5b90f5a 0x11cc14f45fd807e 0x22ba239c5b90d12)) (q (w 0xb263a887fb0592 0x16cc3adccf512ad 0x188468d482d8846 0x103420380b88c43) (w 0x2e473d871a8173 0x191430681110052 0x34dc6fd812f0632 0xb1c2df8717101a))) (q (q (w 0xb8c0f4862102fe 0x20b451082f104fe 0x16cc2dc80950532 0x2e623982a70846) (w 0x16fc14cc0e902d5 0x16e405c805714b2 0x101c4df84d28173 0x1f6c30342c7974e)) (q (w 0x6400780ef0eda 0x1a406080bf05ae 0x240430283190222 0x29e421a86790c9a) (w 0x2e1a077c09d025e 0x240408940b98172 0x49c36c44238cf2 0x49e09f87230e92)))) (q (q (q (w 0x8c409fc5b31a2d 0x217a239c1f90c26 0x32842d987350256 0xbac4c680e11bf6) (w 0x178c5c385bf0246 0x217c09e870e8c43 0x16cc3bf482d8e6a 0x178c310830b105a)) (q (w 0x4ec38b4621970e 0x11c5fa8174905b 0x37ea420cab303aa 0xbbc31a88411d26) (w 0x1cf4070830d061e 0x2e1c091880d105a 0x5d2491c6210b7e 0x37ec69684a11b12))) (q (q (w 0xc3c1778d171082 0x48c2dc80e1061a 0x248c2d985bf170e 0x16cc4028dcf0c42) (w 0x255a420c6211246 0x2ff2354c6a90b66 0x35c3d54923839e 0x960ad80248f57)) (q (w 0x6ba4dfc12f17f5 0x4c470541af89b6 0x29e609b8d78944f 0x2bde1f080430771) (w 0x69207dc59701f5 0x2cc03641a58266 0x2dce0e88e8a80db 0x2fee5c3884105d5)))))) (q (q (q (q (q (w 0x38473685b307e9 0x16fc5478dfb17f6 0xfd65c386211082 0x2e1c310c0e90d51) (w 0x1dc2ce48418b7e 0x284c3e74077886a 0xbac26b84849427 0x2e1c2dc857917f7)) (q (w 0x3a8c38b4c3d8b7e 0x9ac007824a98bb 0xae464880c114f6 0x37e438b8019015a) (w 0x18143208b0315d2 0xfcc62e86791202 0x16e42b08899187a 0x21045c382d107ea))) (q (q (w 0x3e41180b91426 0xac461ec5dd1019 0x284c2d9800f0e2e 0x10bc7124c5d8172) (w 0x32442ed88669923 0x317418c8c3c9923 0xbc41fa85b3001e 0x31765c3884105d6)) (q (w 0x1834303801915d1 0xc64505864500e6 0x32440074073815a 0x348601f801c9923) (w 0x349e5c388410e35 0xd1c635c35318d5 0x274c74284a310ee 0x283454c8b85146e)))) (q (q (q (w 0x349c2ee86a9081a 0x3c43d85bf0b72 0x210417782eb03d2 0x193462e400f970e) (w 0x19e46488bf098bb 0x134c2bd83f318ba 0x284c2dc888d001e 0x7e4693400f8172)) (q (w 0xacc2ec888a911b 0x7d42a54c5d8632 0x191462e8de483eb 0x44449f860d0452) (w 0x92c3068b028a97 0xacc5468a0b0c8a 0x2bcc186888b0e6a 0xb442dc856104ca))) (q (q (w 0xbc42d9881b015a 0xb441eb807284cb 0x16fc40d878908ea 0x2b4178854b005a) (w 0x284c42082eb07ea 0x3c2d98b870172 0x222c2ec8de480e7 0xc6418d82b30452)) (q (w 0x1cc581860d0c8a 0x134c1328dad01da 0x20142a5802d0056 0x2e1c42082eb05e2) (w 0xfd405c8a13015a 0x3682015c00f0b66 0x13f41a983470f16 0x5f464a81991b5a))))) (q (q (q (q (w 0x1aa2016cb9706fa 0xa1c2bc8073881a 0xac0168d1704cb 0x152c01480311062) (w 0x2b42df83f50b72 0xbac0f482f110da 0x2e4509884105de 0x2014446801d170e)) (q (w 0x16fa015c00f0b66 0x2e1c42082eb04ca 0x10344e9402d8b72 0x8cc10886a9008a) (w 0x16e40168d1b0332 0xbac0f4886d0b7e 0x745c3884105de 0x16cc01586e5111a))) (q (q (w 0x1cc2bd402b801e 0x16e4015802d89a6 0xb42dc402b8b7e 0x1774445402d8b7e) (w 0x178c42f8bf908a2 0xa4088860d0cfa 0x11cc01681990422 0x199418387351a36)) (q (w 0xbac17781e90056 0x16cc436888d003a 0xfd442080ad001e 0x3e05c8a13170e) (w 0x15e42ee862117f5 0x2e1c2dc85bf080e 0xb6007877d0057 0x222c4f48c1f10bd)))) (q (q (q (w 0x2f042248465147e 0x28dc242848b085a 0x284c1fa802d1082 0x15f45d384d30f32) (w 0x1df42df84070af2 0xb62dc80b9001e 0x22644f48c1f10cd 0x2f042248465147e)) (q (w 0x28dc242848b085a 0x1e6450983f51082 0x15e42be8ba709a6 0x3c3be85bf080e) (w 0xb42d985b90172 0x3e007877d0056 0x134c1a38c6b1a35 0x28dc5c289d3085a))) (q (q (w 0x1e644f6857b0af2 0x2a3c0f481d50b72 0x3c6fd80e705de 0x16e40398b870b7e) (w 0x135c2bc402b8b7e 0x2e1c54785b913da 0xac2df800f1bf6 0x3e2dc85bf00e6)) (q (w 0x1f6a015c64f0c6d 0x1ce40d802d8b82 0x307a015c06b0055 0x115c07741d588a2) (w 0x996671811081df 0x6ba1ebc6a70e89 0x11ce15e83f5842e 0xc6426bc94506c5))))))))) (q (q (q (q (q (q (q (q (w 0x92a2a5c7490ea6 0x29ec17e80190026 0xc645748b031a7a 0x4e32689010c82) (w 0x307a17ec1fb1a79 0x258c1dc46218572 0xddc74846379146 0x2e412c891e8d4f)) (q (w 0x1b966bb87628173 0x17d61a785f517d5 0x1e264ab8bf90d09 0x13aa418c34f1351) (w 0x2af2275c8a914aa 0x3924383484188a6 0x39c43b0485f98f2 0x1534590486d8ea6))) (q (q (w 0x223667c820e9117 0x247e382809b0f89 0x1fc20f9c1f30205 0x2de24a2c6fb0582) (w 0x724b1cb5d037e 0x177419049e99b7e 0xc842ee8d508643 0x2e160e68eb08643)) (q (w 0x2e5e205825d0af5 0x92a1bcc37910b5 0xf5c3b04bfb84ce 0x21c643887ba87af) (w 0x1a2262ec4290b29 0x31ae0cb8e390376 0x1d4a648c09b0341 0x124441c4ce39aba)))) (q (q (q (w 0x1d7401f88329a2f 0x234e15c88d29a4f 0x26d439083050fe5 0x64456989d49a5b) (w 0x345c41349d59c06 0x354611a8eca9a2f 0x10ca6aec25d1b39 0x2f842444d5f869e)) (q (w 0x3943b94be1890e 0x20142d9880c9adf 0x35e62db880c9aef 0x38c0b54d7d8fb2) (w 0x2843864d839206 0x368670a88329b3b 0x1f6262cc0a118b1 0x2c943eb4aff95fe))) (q (q (w 0x12ec70384b6964b 0x10d46ce87cc9b47 0x39ac2ba4dcb9abe 0x114c6d187f68aeb) (w 0x19f44648a750292 0x355c2ba84cd09d6 0x176424585dd0bb6 0xdc45378edb0a02)) (q (w 0xdcc3be836b170e 0x168428d89551c02 0xdc64e7843886d7 0xdce43c85b70fc9) (w 0x23241db81491af1 0x201c1e387f689d7 0x1df4235889a8aeb 0x38041a488cb14aa))))) (q (q (q (q (w 0x1f724e7cb8712aa 0x13ac25e48ed91da 0xf1c1d7899f0cfa 0x12f26bccd3f1126) (w 0xebc4cf867d076e 0x35e42db87ed078e 0x2acc63e4d799a7e 0x373e4aa8123026e)) (q (w 0x7ec18d85cf0aa9 0xddc4d584cd09e2 0x267c45489c7113e 0x1a1c33e86810c9a) (w 0x1f641e38dcf18ca 0x2e1c24587f30fda 0xa2c0864dd38052 0x30c06d831d18fa))) (q (q (w 0x15b4278848903f6 0x227c1bb89ab099a 0x1934480899f1152 0x373c63286870cfa) (w 0x374c2db8893101a 0xa45c389550916 0x3b8c4c28a7483f7 0x2f043be88c909d6)) (q (w 0x12cc6bc81fb1db6 0x16bc2ee85db1a7e 0x25542ec848b1c02 0x273c19f833d0676) (w 0x31620fdc8ed06d6 0x232469f877d1512 0x122c0fd846d08d6 0x23b41b589cf0bb2)))) (q (q (q (w 0xddc01483b083f7 0x31f406d84890242 0x10cc04a809d07e6 0x19f44cf8977086e) (w 0x11ac6d188c90efa 0x11b605a89550892 0x13342b78b2309e1 0x22a444f83771356)) (q (w 0x373c25e867d133e 0x16dc449880d078e 0x17642458e011ba6 0x2a2601480b5170e) (w 0x3b6c2688b9316b5 0x11b42d78d791512 0x122c7008d3f0966 0xcec5c389550bb2))) (q (q (w 0x23b41b589cf067a 0x7ee0fd8b25016a 0x15b450a80df0ce1 0x7ec1b78ad10b5e) (w 0xcf41b585db0966 0x25542ec8e010676 0x2f7c12f40df970e 0x148c55b808502fa)) (q (w 0x100421685af0af2 0x1e2c268834711de 0x7ee1c189ab09c2 0x101c51188fb0881) (w 0xe941d089f10a6a 0xe0c4d584d103f6 0x31e457c84ba83f7 0x30c33880e518fa)))))) (q (q (q (q (q (w 0x9cc35580291446 0x1e2c0fd84491142 0xe0c4d584e109a2 0x25542ec848b1c02) (w 0x7ee69f80df170e 0x19c2f3826f0bd5 0x43401b803d01e6 0xdcc63e8d730192)) (q (w 0x16dc39e87971046 0xac45dc8b2480cf 0xc6403380f39192 0x1a1c32689010c16) (w 0xbdc6328227044a 0x177440681431a5a 0x16dc43d878b0e7a 0x37c4aa848b1c02))) (q (q (w 0x34fc2ec8ddf078e 0x1f62033c1fb11da 0x3ce70085dd01e6 0x9be54685dd0fb1) (w 0x193439087f301e6 0x3ce6ef8c650d0e 0x28c2f7803d0221 0x43a063c0c7018a)) (q (w 0x17ac0638b6b13ce 0x2a6a063c2a902e6 0x1df41618d2b14aa 0x2c9415b8671040a) (w 0x89c112801d018e 0x34b418d8a790632 0x3cc63e85dd0fb2 0x3194343864d1202)))) (q (q (q (w 0xf1c1b98b871c02 0x1db44768d3f1bbe 0x2322063c7210fb6 0x1c8406380f3827a) (w 0x7ec03387e70f16 0x25542ec848b1a7e 0xefc686406781be 0x250c63284bd1072)) (q (w 0x50c69683190c96 0x1aec2ee8a2f101a 0x10042168cdf0af2 0x2e1c2458e010966) (w 0x1e2c39e85d91bbe 0x291403382a71a7e 0x16a2063c87b12aa 0x288c338807f010a))) (q (q (w 0x7ee5a38d0d080e 0x1a1c32686c71879 0x3cc15385b718ca 0xe941d081fb11da) (w 0x34fc03380c70702 0x38043c58a450e7a 0x377c5c389550916 0x31e2db887b0bb2)) (q (w 0x34fc079c5dd09d5 0x1040878c7c83f7 0x25c46442058052 0x2dac01b803d0bde) (w 0x2ad463e4097821e 0x5cc3768205012e 0xbcc17a8229044e 0xc6418e801d05ae))))) (q (q (q (q (w 0x208c1b989551baa 0xf1c15385b70f2e 0x319434389010c9a 0x16dc6ef81fb187a) (w 0x176424584b31a7e 0x31c06f833d0676 0x26c464409791da 0x295444d877c82e7)) (q (w 0x25a102c9550692 0xf3432b40978bb6 0x12ec06680cf0156 0x250c0878111097a) (w 0x33e322864b0c1a 0x7411480450dd9 0x19f2112c90f063a 0x151c5ff8a751b4e))) (q (q (w 0x203405a8b251192 0xdcc08380cf044a 0xa9c2db87971046 0x255a067c77d0052) (w 0x31f406d89e1081a 0x34fc25981fb019e 0xdbc4518a1b0bb6 0xcf406f80970706)) (q (w 0x38042db80c70676 0x377c5c389550916 0x103433840978bb2 0x31e5c3895513c2) (w 0xebc3be846b0409 0x319433e899f17d6 0xa406388ed078e 0x33e2748ddf1c02)))) (q (q (q (w 0x193418e8a5b1565 0x34943ec8c650d0e 0x37c68f87dc81bf 0x273c1bb841a81bf) (w 0x319428d88c50cfa 0x31c06788ed1db6 0x12943c580db01be 0x2e1c4aa848b1c02)) (q (w 0x25c3f385d91bbe 0x33e03382a71a7e 0x37e343864d04dd 0x7ee3f988ed18ca) (w 0x7ec06380e50ce1 0x377c5c389551c02 0x176424580cf0e42 0x19c1538d3f012e))) (q (q (w 0x2322063cd3f01e6 0x237453a40cf8262 0x992079c77d1a56 0x286c476895319f6) (w 0x38044aa840708ea 0x101c517809508d6 0x377c2458e0101e6 0x31c63e80cf0bb2)) (q (w 0x1f9c3c584a51a7e 0x3ce4648955012e 0xf4032860716d5 0x1dbc04a83c7006e) (w 0x101c50d8a2f11da 0x11d42458e0108d6 0x1f6c3b685d91bbe 0x34fc0638c7d019e))))))) (q (q (q (q (q (q (w 0x1f9c3c584a501da 0x6b2076c955012e 0x24043028a810032 0xb0c53a86870c9a) (w 0x3cc076877d1a56 0x1f6c3b683731192 0x34fc63e80cf054e 0x19c06385dd0fb2)) (q (w 0x1092076c0970916 0x319425e87dd077e 0x1fcc322826e81e7 0x31c63e80cf054e) (w 0x3b43908d3f00ce 0x2e7469541fb812e 0x43c08880c3012a 0x33c3f389551c02))) (q (q (w 0x25c69f80c718fa 0x3ca0fdc1fb0c1a 0x1c840fd802901be 0x31c63e80cf01da) (w 0x122c69f8067054e 0x17646ef8b8712aa 0x19e2ed80970fe6 0x6140bf81831bf9)) (q (w 0x1a0c59b8d5e812f 0x31c7568eda818f 0x3aec33e899f12ee 0x25540338e0111da) (w 0x16ac2178449170e 0x34fc27585d91bbe 0x11c2063c5db0bba 0x176c063836f0da6)))) (q (q (q (w 0x31e2178b8712aa 0x1bb2067c1311c55 0x119206fc6d70b6e 0x31c3be88f70702) (w 0x2e1c4aa80671c02 0x5c42bd40c7812e 0x11042428b9b00fe 0x13ac42040ed880e)) (q (w 0x34fc1e380f39192 0x17642ee85db1bbe 0x19c06380ed0efa 0xe0c47683771c02) (w 0x13441028955170e 0x2e1c1c180c71c02 0xddc07941fb92aa 0x25545c3838311da))) (q (q (w 0x146c4e740f39a7e 0x31c076877d14aa 0x896700806712aa 0x377c69f83c701e5) (w 0x8942ec80f38bb6 0x1c745d18347016a 0x3b43be809703f6 0x23b41c08e01018e)) (q (w 0x25540338b870706 0x1ad42ed8d3e83f7 0x30c076877d1192 0x134410280e518fa) (w 0x19c24281fb0d7a 0x31c4aa8b870706 0x177407941fb9c02 0x31c076877d0bb2))))) (q (q (q (q (w 0xd1c11288ed00ce 0xe0470081fb0802 0x25545c38383012e 0x7ee2db873c81e7) (w 0x4f43c442258e42 0x25dc06d867d044a 0xfcc35a843318fa 0x121c2418b4f0186)) (q (w 0x3b43be845301e6 0x38040338955018e 0x9be0b684c8844f 0x176c46482271a7d) (w 0x29bc4f78670844f 0x2d3c200826f040a 0xd2407980970906 0x25545c380c7044e))) (q (q (w 0x26ba033ce0100ce 0x25e1d5838f0662 0x12ec25f83c5092d 0x1bc41608760818f) (w 0x8b41198c1881e7 0x24646c8875e840b 0x1d8c6428dfb0b62 0x89e168820503f2)) (q (w 0x1d4c72b830b18f1 0x494186822684df 0x1b9a113c26f0bc6 0x81407082e904a6) (w 0x37ec48c8cd31666 0x81611382d103f2 0x8140928c791981 0x102c5f38c8a840b)))) (q (q (q (w 0x2b44fc422784b6 0x88c646426f869e 0x91c00742c38066 0xbd61e58ea485e7) (w 0x1d8217bc2210aa9 0xca43fb436b99c2 0xdbe6c3831c8653 0xe962dc8253001d)) (q (w 0x106e12d807f1301 0x3502236c4d10d79 0x11c61fe87931656 0x1bbc38381430df9) (w 0x125e09d872c8287 0xf240188e0f0c21 0x11c59f44e18fc2 0x146e2d8880c89d7))) (q (q (w 0x249c45545239012 0x1dcc2068d7d0adb 0x17be4938aea8b53 0x203450a804f1be6) (w 0x16a62d48773081a 0x16a43b980e91af9 0x182e1838de68b53 0x14da32bc30716c5)) (q (w 0x1e921ecc53107b2 0xd1a27bc4f70b56 0x395a2d5cb3518f6 0x35c50346ab8bbe) (w 0x1b4e1d480488d6b 0x1c7610f802f0bad 0x10ca3c4c5ad0539 0x2e437347e788a2)))))) (q (q (q (q (q (w 0xa940e18ce48173 0x1d82152c4e30546 0x1d92271c715025e 0x49418d484186fe) (w 0x16e40248b8690f7 0x9645c348a38752 0x72455c5b9001e 0x20c02b48dd9422)) (q (w 0x964541840f010e 0xd363a1834c91df 0x1d0e29b8cf502e1 0xb8c244808302d9) (w 0x16e437383830e86 0x5b43a142e38da6 0x1b4c2dc86e70706 0x2cba171c2e31176))) (q (q (w 0x1d0e29b817101d2 0x2b7247dcee509a9 0x387456484a101f6 0x23ec4e188a50626) (w 0x22458b800b1d0e 0x121c50c816d0812 0x73c27280b50912 0x1b9c1c182e30e86)) (q (w 0x5b2171c6d30b72 0xe0c3a182e301d2 0xb8e36985b90dce 0x320c14f44e59c02) (w 0x1b4e033840d0af2 0x139412d800f05c6 0x1d0e171895489cb 0x2f1a272c16d09ca)))) (q (q (q (w 0x2c3c0b8876f0b82 0x96c369800e8b83 0x255417184e50b82 0x13961718e0105c6) (w 0x1b4e041807f1429 0x1b4c171816d0b81 0xb8e45184e50e86 0x4a63b981290d09)) (q (w 0x34b400e82151829 0xc6423e831d05e2 0x17062d8873889cb 0x17023a1c73d04b2) (w 0x1ab445d831315ae 0x1d0c14f86850f5a 0x89439e85dd053a 0x1d0e0a481428d5b))) (q (q (w 0x228e18c8c9b16bd 0x46c17887290106 0x1d0c51d8c4d176e 0x176c2ee872d0e46) (w 0x20c17888a2914b 0xf1c1b748a39176 0x10c00e87270442 0x1ca445181211216)) (q (w 0x28ec39e85d90e6e 0x22940b0872d0e86 0x1ab438f86ef0562 0x228e2ee85db0e46) (w 0xf1c4e280890715 0x10c00e87270442 0x2c4090890b0052 0xac445281611146))))) (q (q (q (q (w 0x1c7c2ec87370dde 0x1c8c3a18a3b0d5a 0x1c842ed85dd0e5a 0x36242e0438b83f6) (w 0x1cf4396848b0926 0x2bac39a46ad8bb6 0xbc46a785b3003a 0x1cf42ec873705d6)) (q (w 0x1702451c5dd0e46 0x1a1c32688a3124e 0x1cf439686ad097a 0xe2c2ee85db0622) (w 0x2cca1c5c1fb0e42 0x1e72356caeb173e 0x16d439c872b1276 0xe2c1e385b30b62))) (q (q (w 0x176439b85db0e5a 0xe2e0fd87210e7a 0x228e39585b50e79 0x7ec390838b01d2) (w 0x16d42d9893a83f7 0x1cd62d987348717 0x14fa0fdc1fb0d09 0x1cb229fc2150442)) (q (w 0x177439185db0e86 0x1a140b088a491f7 0x24dc0da83b30082 0xa9c2ee85db0e62) (w 0x744007416183f6 0x22960fd8c2b04ee 0x3464485c9cb0e69 0x1b9a48cc6850e7a)))) (q (q (q (w 0x24641898c2d18be 0x16942ee88a50d0a 0x242c18945a583f6 0xa40ff81c716fe) (w 0x250c25e83bf0772 0x1c9c322864b119a 0x176c3968dd5121e 0x8840fd82a70e7a)) (q (w 0x169400e85dd0e46 0x1cb43a185d90e6e 0x1a142ee87230bb6 0x1ccc47c87288e87) (w 0x290448284bb0312 0x192c39388cd1286 0x52432f8e730c8a 0xb140e3871f0dde))) (q (q (w 0x7411087431856 0x1cdc2ed872d0b4a 0x16b42ee87230bb2 0x1a122d2c22503f6) (w 0x176c3968493169e 0x1cf22d2c5a50916 0x24da2d6c5a50716 0x22946df83b3036a)) (q (w 0x1b34014803f003a 0x1cc42d68a6b0f2a 0xddc0fd85d90e6e 0x1caa0dac5a50e32) (w 0xf1c1c543b38b6a 0x1cdc2ed872d036a 0x6d62d2873d0bb2 0x24ec0218bdb0d99)))))))) (q (q (q (q (q (q (w 0xddc0148c010e4e 0x38ec147871e8717 0x91c1c58121012a 0x16d439580e71b5a) (w 0x19244b2899f138e 0x1cdc2ed872d0c8a 0x1774391873d0bb2 0xe2e2d281fb054e)) (q (w 0x11f427281610039 0x177439185d90716 0x5860da81fb054e 0x5844ee80e70765) (w 0x5860fd873d036a 0x36b439e825d0b81 0x23ec0b080c313ba 0x89434285dd03f6))) (q (q (w 0x6d60be8a3c82c3 0x7ee39c85b10e79 0xe2e1a480290785 0x2c6a1d9c55d09f1) (w 0x139635e840d14da 0x263a0b0c1611146 0x8a459c455d842a 0x5860b086848b4b)) (q (w 0x7161ba81c50a4d 0x68e0db80fb0345 0x190418e82fd15d1 0x1a1217ec64d1202) (w 0x16d439582250f3a 0x14bc6cc868486eb 0x8942da872b06ea 0x58639e873502c2)))) (q (q (q (w 0xdd620588fd088d 0x17522d6c67917e1 0x170633c89770c9a 0x243a0b0c16103f5) (w 0xd4c52241fb92de 0x1b3671885328bab 0x10f65d9843d1745 0x145667388770a29)) (q (w 0x2a9a1b3c36715b1 0x1c660b8840b0162 0x3102393c1511971 0x54c48a414f829e) (w 0x195c26a47298082 0x280411c8ccf111a 0x17a4432473183a2 0x202a399c7c70e0e))) (q (q (w 0x91c08244e389c6 0x177c44747358572 0xbb408086e68e6f 0x343c713874383a2) (w 0x1b9a446cd7109aa 0x46a451c5b9142a 0x39c05a8c4d1d2e 0x39c62548a58dce)) (q (w 0x229645281530dce 0x228c47cc0890cd9 0x229637380e7114a 0x2eaa47dc1530235) (w 0x360464948fd8572 0x17e404d88a3106a 0x242e04d828f0c7e 0x242a48ac5d9111d))))) (q (q (q (q (w 0x214044871311fa 0x91c05a87d30f6a 0x20d2485c8a50ebe 0xa42dc86e7195a) (w 0x71c23086b11b56 0x2d94431888f112a 0x178c2f085dd1b02 0x26c43a832d042a)) (q (w 0x16e248cc0b50fa6 0x3aa442b8937995a 0x20d437481590e72 0xa401f802f0bf2) (w 0x21d414781050c7e 0x48c05a87d30136 0x1f4c3da891911fa 0x2c04452875f048e))) (q (q (w 0x2d4485826104ee 0x215e2288bf884ef 0x2b0213bc2770e25 0x1c4c04d8b950572) (w 0x91c3e985dd112a 0x30c05a88a50ebe 0x9dc37380e10e72 0xf3c1e6802a84ef)) (q (w 0x12ec25f80bf083e 0x386c15c846113c6 0x177444a82b9020a 0x183446186010cfa) (w 0x207c04d81110c1e 0x1c4c05a87d310e6 0x86403584d88057 0x19040ff80bf051e)))) (q (q (q (w 0x1a1c60f85fb0c0a 0x71c0d38bf90936 0x1ce41778e27112e 0x1b9c33980e7151e) (w 0xae42f1886308c2 0xb4405a87d3112a 0xac3af871304ee 0x1ae44785dd0f6a)) (q (w 0x225a0d3c53b0235 0xf4425788d50b8e 0x69c0a986e90446 0x177444a82b908c2) (w 0x1ac04a85e310c6 0x2d43e9802b0ebe 0x36043da888f0e26 0x32b40a987848057))) (q (q (w 0x16e437380e7023a 0xac3da802910ea 0x1b9c080893680d7 0xfc41a802910ea) (w 0x1ed4015806b0ebe 0x390a015ce010bc2 0x11ec44b406b8706 0xc7c2e58896834f)) (q (w 0xb0423081a7183e 0xac40487130292 0x88e04d8c92834f 0x79413bc5f30c35) (w 0xb8c41a8a670b9e 0x353c15f82bb0fa6 0x223c0f2c90f0cbe 0x12ec343864d0bb2)))))) (q (q (q (q (q (w 0x5243da88730f22 0x14a423a802b1012 0xf3603382d10b72 0x1ed4439879103c9) (w 0x14a401588090292 0xb4432689150b72 0x23c433641e580ce 0x319441a853d09aa)) (q (w 0x79434385d9111e 0xf342248c81108a 0x1c4c0a484b50b72 0x225423a802b1012) (w 0x69c6ec41e5834e 0xf3e2e88896879b 0x17dc2e681df04ed 0xa740c483cf116e))) (q (q (w 0x1e4415382bf0576 0x14a423a814910e6 0x88403382d10b72 0x20d43da802b1012) (w 0xdbc44b427785c6 0x1ed401588090442 0x20240a48277078e 0x245417188350056)) (q (w 0x1ce40618b9484ef 0x39e467884870ebe 0x116c22f85c4853b 0x2bec75d836f072e) (w 0x524439881f078e 0x202411085b90a52 0xa7215fc7b50056 0x250c15f88350706)))) (q (q (q (w 0x1924325860d138e 0xf34447865f0c8a 0xb4413b87d30562 0x79424585b900ce) (w 0x1ed423a81a7112a 0xac40487130292 0x177c43141a78dce 0x2e2213bc1a703cb)) (q (w 0xafe404829d8582 0xa465680e71c01 0x71c45381ff0ebe 0xe0c17b85390a6a) (w 0x192437388cd138e 0x223c15f89cd0c8a 0x69c431887504ee 0x1ba40a287b5043e))) (q (q (w 0xafe01588090e26 0x19743148dff0391 0x8c1c881dd06f6 0x11d40ff83ad00aa) (w 0x1b9c466899f0bfe 0x14a44e686450c92 0x1ed40158809043e 0xafc41a8785053a)) (q (w 0x5143da81a710c6 0xac40487130dd2 0x202414e871280ab 0x7760d388630056) (w 0x64444085d500d5 0x29bc3e980290402 0x21d437382e3084a 0xefc10f81a710c6))))) (q (q (q (w 0x273432288cd00aa 0x2024389814503ba 0x1ae37487b50056 0x1540358ce90e6d) (w 0x2b6a02ac1a710c6 0x21141a480c31452 0x3a6c6498015021e 0x21d440f8791007e)) (q (w 0x183437384750a52 0x9dc447890f0c8a 0x69c4318d810f6a 0x5601588090e26) (w 0x266c3e98eaf1c01 0x1ed4373822101ca 0x19b401588091b02 0x15400a875f02aa))) (q (q (w 0x69c4318277111e 0xa44df875e802b 0xe0c21287d315ee 0x5441a83e105c6) (w 0x9dc44782210dce 0x1c4c0d388630f6a 0x5602a802b1012 0x22540d385db10c5)) (q (w 0x202438980150582 0x10da00ac5b90056 0x2c72015c34f08a2 0x122424283770916) (w 0x19f474e848280ab 0x43c3ca860d06ee 0x35c0550186 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(5,1026919682631073939),(6,657604714795638809),(7,1917106),(9,589388002770738417019819339684221330645021),(10,16241770610),(11,8597119583838905966732),(14,1425454),(18,8301958157414907936913),(21,103367622153040725921095702),(22,12483125315),(36,133603213631566),(42,542281211494560396289652293646),(43,1094477526070411414),(44,8080525187430506422427),(45,7674741838959682371724),(47,299615645461891771489036132384),(51,2039994),(52,708186330525489717430808944659),(53,542281209391555010140188172302),(54,8486470661088258408595),(56,562165413741641321675455296180960576946210),(57,15704997955),(59,511841506800300719987525046715560516452374),(60,463043376061025054576750100511),(75,55497419007054343473973257905663180870),(81,117570471175457090184601610),(90,1581239),(92,15705260215),(99,8276094665860160089353458796740640),(103,255044967790932804961032200217),(106,282277532887434866873424109578),(111,12483428368),(118,1094495670428696791),(119,3772827794972758805009603550765081),(121,1116979573369020446),(122,1094496220117393614),(125,126456119107681),(127,594280739175817689505548591136),(128,1089991518897528946),(130,16926990841650492131713038),(139,6936818038314403881103),(140,85222285762590),(143,1117019166056308833),(146,105563720744993),(147,864778000343892001),(148,864776900160266271),(159,1053941280395296893),(160,1085481321395208337),(161,1008911880116510744),(165,123154966519841),(167,968380033428332691),(174,4564002723181297032928555589623839),(175,932332544577454225),(176,1277980),(181,1368210),(182,1400978),(183,1466514),(184,1859730),(185,102258272624663),(186,1384594),(187,1417362),(188,1482898),(195,194621209395299),(202,10847144912192706764806),(207,100067236446375),(208,195611453197918226425913270294),(209,1035919732711039073),(210,34155069282441684479819793),(214,239478555724302879372056982676053456799775627191435274),(215,277330306866150144393750085666),(216,297137347494756763937762803746),(218,1080969475833340048),(222,36573843430029008950460454),(226,136355549880457),(228,10994736881380184383498),(233,102266259734699),(234,36574286124867380379582496),(235,1053944579131490446),(240,41210408780411560557331122427602919438),(242,133057081131104),(243,1026919682966642856),(245,105562915151929),(248,129206173704365),(249,544751652587908354480348020884),(250,130307833036989),(251,15906078861),(253,279803768576604373966018437152),(258,6899870500373311791134),(273,86441110935733452277014553),(274,12483526684),(275,8966171580347039801491),(283,745496),(286,6641625096034969722911),(287,8892357563211104788625),(293,282270278373146871828672757766),(294,596756014607177867081553363110),(296,102816485187731),(303,837769598330101906),(304,1089971177462849682),(305,594269252609454745176567570470),(306,279803768244540444497489870862),(308,2312442301262406305528384630046738),(311,257522661221303457866307723295),(312,931043344219167655751412547668),(313,8412710712440176369806),(320,864776896872423488),(330,1040450275608486038),(331,1080966727188471920),(332,120409073967259),(333,9150593985088197378198),(336,8966158060200966676649),(338,8597025012095827361942),(342,123617129618052973334986786),(347,127005942538415),(353,279805581928444819058503049233),(355,73450877604221746274427030),(356,4422040710329475402731867395538966),(358,614076597093140548022477062304),(359,279794095989347741577211330592),(369,1695927),(370,7932942212247069401121),(371,7121285486749087408273),(377,1916979),(378,13577312604387052888081),(380,12215115830),(381,7084252354570109820987),(382,130869429999517199419834399),(388,73449143452635238231269527),(392,1008911880251736097),(399,4464548965583463874585),(400,136904231338017),(403,123158188392481),(404,927847086958428193),(411,1271282688770091462077457424766480533688680471),(412,14794739153262386675778),(421,3579060206902842753046),(422,554661819595834264948295598105),(426,96722736381154319414001696),(430,70730646931632093518160014),(432,59822521789457141373682874577469112358),(433,12987052816778924843040),(435,8486475169637500330190),(437,1116979574979878942),(440,103371238160766872184209430),(441,1523813),(442,8966158069546546806931),(444,1053962167894270027),(445,12175328519691929477130),(451,11437274089914821189654),(452,7084252339176946802713),(453,60149335686491133622616095),(460,113813212414094),(462,129207784546474),(463,100953829121806994521063503),(466,15705006261),(467,1080969473349263407),(473,1085494518957351078),(475,1008911882129981473),(478,71946493708433412669367604883407241247),(481,26297162157928485549760526),(489,1026944424327389391),(491,9150449851754554531870),(492,581900130225930512271197724686),(493,128657894621280),(494,12987052816778589241376),(498,1026944424327389329),(499,1085492868750647441),(500,8892141388779454971934),(502,8892344068353730928655),(504,1785880),(506,2271889873847502041422045460684834),(507,284755528844462396549617623062),(508,12470512453668838203410),(511,995413729444282515),(514,1040418382992457758),(519,8966135553199758000274),(520,73148646149317541103878290),(521,69823878775441777262977166),(522,846853145309220564801958363154),(525,8966158051953823932563),(526,9003105606939157643476),(528,66498041368780108440174737),(529,1544751716363321358),(530,1058466322915647630),(542,4929197530297747504654026863206546),(550,122408203798455938494070850),(558,12987052816778052313120),(562,1121521666105204940),(566,1094503917570711699),(567,113808983597127),(568,133605831139541),(569,20106845326120700079711506580979965986),(571,986406528176349339),(573,37783396393906147640672288),(574,96722920708922994317451296),(585,119857237205085),(586,123159933321309),(587,8264843959344669401113),(595,1026944424931295389),(596,12987070831177367224352),(597,968374537145376934),(598,7969961829223347151006),(600,1080963973643771961),(604,2332717292596215012942302222221337),(609,68010157995616555272192150),(612,1094503917571096746),(615,16242262243),(617,15705358563),(618,16242229475),(619,11843354684208932642848),(623,113811198828690),(624,255044967754003262176997064721),(625,1116998271308333089),(626,1117026313419055251),(627,128655411110043),(629,8486434619096563007647),(631,309521583996816496009782427728),(635,1080990919330308294),(637,8560329705973257412745),(642,73450729886136926427529384),(645,13208413748962376736809),(646,13577348635934796931113),(647,13282160193960348811304),(648,1089933789302071357),(649,117570471193471488694116358),(650,75264524642111064458494120),(653,12885844032),(655,73148867582310617599099087),(657,16241918016),(658,1117020816129196200),(659,1117024664621220008),(670,127008090284239),(671,765690009562390577),(672,13429788191944845393964),(673,1085496716705767594),(675,117659959279639),(676,8892375592454766067885),(677,37222278495847171376844260680000602142),(678,131957301805228),(680,8265136746105329164432),(684,8670983144970063831185),(686,1058448728514674737),(694,8966176086145891786911),(696,1117010367815032890),(698,8855365002463449587776),(703,9150675030637351862389),(705,1094495670428213395),(706,1117024664621359281),(708,14757953769650516557876),(709,1117024664621293736),(710,5050921699085469258634026959601832),(712,136355885498548),(713,134706416484532),(714,136355885252788),(721,16443449524),(722,34155991687204313848086545),(723,136349240467543),(724,8966176086144683466816),(725,8966176092744169758924),(726,15938383244286520385567),(732,1982698),(733,133055538266176),(735,1917146),(736,849264650346164774728439889952),(745,7627097172625338603273428251639856),(747,71946493676246668789299004826024402958),(755,14351864145614343323654),(756,4464580488031405129753),(757,14315123789751604543522),(758,2312442300355490579888528234397714),(759,1094503914618085530),(760,15089733908562725388294),(761,15089887040847405711394),(762,31435871731116696058249230),(763,279807093454649707523289243680),(764,3514655),(765,3547439),(766,23878019120503932116525078),(768,3449113),(769,3514649),(770,3547417),(771,1825580289944514897476308764278790),(772,188030850195478),(773,1094480824873951386),(774,3383583),(777,869293696008290350),(778,26599578134303431016497166),(779,14499591230488700059682),(780,14647165183078376472610),(782,14315123807345938333762),(783,3186983),(784,299616551934913580619228512281),(785,3186987),(786,2908499),(789,10551974489564368805902),(791,3481903),(793,34155991687194967395319822),(794,98967590600828),(795,8744783628215493673102),(796,2892087),(797,1400655222267117600),(800,3547447),(801,1196099),(806,3547457),(807,14942313105852063088706),(808,8486488680436113793171),(809,10604396574),(810,31131869222130632009891854),(811,1094480824873951402),(812,1026942225639629000),(815,96718234826095207838384153),(817,129207784521874),(818,869297544366366874),(820,3187027),(821,614091710584585833374241325254),(822,16241541234),(824,16108052626),(827,3514711),(829,16107323504),(833,100949475365906288218857546),(834,10470178844),(836,1094477526137757862),(838,24181431293125797785845777),(839,3449191),(840,136355885252793),(848,16644194424),(851,1504317188130594886),(852,1917074),(853,132504037343265),(854,71031476294353117611524250),(856,14508844018487257410486286),(857,711654512695975969),(858,950347492976992403),(860,15532703509395867631641),(861,102266997989527),(862,133605830647955),(864,222109000089699),(865,1728691),(866,1040449725315375251),(867,11806208973589243494429),(868,837771247731761298),(870,1080993118353334442),(872,1035943925054292115),(873,1058466322848080019),(878,1080977169931051089),(879,14630912016),(882,711647914283884559),(883,1982682),(885,106394622693045905440645152),(890,1196056),(891,1094493471136735379),(897,117659958239255),(908,8966158076145764524191),(909,1053945129088696474),(910,8782530966338704681682979587874833),(915,1013410532143898771),(916,869290946021449873),(920,71032878431560200871075982),(921,74961665777164343940145190),(922,54103894787536067051593742),(928,15705161806),(929,8929282580954498850930),(939,23878683279857277890461727),(941,842273747041968252),(946,1058470170803519662),(947,34156139261156903793066016),(949,12215009334),(951,12483444794),(953,12886097984),(955,6973711533059362496566),(957,13825622094),(958,1753174),(959,123155772309537),(960,14630928474),(961,15033581664),(963,119861063303371),(964,1121524412870746278),(965,1026942225773822109),(967,8486322008206566809616),(969,133605831123122),(970,24181431311140196295327758),(972,16309330098),(974,1094495119531794579),(977,9150688574425945243852),(978,9150666051479267909830),(979,255039526407083772286255489046),(980,136355549470817),(981,824246153520504977),(982,14161338519),(983,1058459725644046478),(984,932356735510749238),(985,1094477525197996179),(987,2150183023526277184971203076702218),(988,931005871429744064899861381174),(993,8485749997727039873047),(1007,8265105217604838694970),(1008,10551893412126692392977),(1011,12618117935304398225478),(1013,15704998013),(1046,68174083268637),(1048,255041945144283810672975011862),(1053,8043744286519219970071),(1054,932325396946477086),(1055,14631256189),(1056,8670987641972487307438),(1057,16644497554),(1062,8523382168583667310797),(1063,12359674331350228451345),(1065,113643491624268673533354039),(1067,106390084357094681826557981),(1071,1008893188418838559),(1077,8523422700980246069390),(1078,871584749322576784880501506073),(1080,9150449853955188408377),(1083,124806650757288),(1085,96721149830549145838387248),(1091,86447125146319662665621518),(1093,72544220164525770350887084),(1094,73148867582292473509437554),(1101,1094495120471548102),(1102,1094502817254269082),(1103,12322934001327489499206),(1104,125359158403281),(1105,133055001518234),(1108,3383655),(1109,1917111),(1110,2629919),(1111,19647258430245742634549270),(1112,2548015),(1113,100953275899579284265820174),(1114,9150621011627119288416),(1115,19647258394225192691089440),(1116,86441553801713007995387935),(1117,103366643605651),(1118,1121523315976560841),(1119,19647110820264355939172366),(1120,23879015370781403396653070),(1121,3449209),(1122,8966198612941531087050),(1123,36574286196933771651383344),(1124,1523736),(1125,1094503917638443206),(1126,3383599),(1127,34154552733070276633559054),(1128,36573843403009611417452576),(1129,299615645461932311582196629529),(1131,12986944725439260139551),(1132,539799891397208676114737872910),(1133,2892063),(1134,93469830922286),(1135,12618009843415447429145),(1136,127243907148985244444270679),(1137,1040450275608510671),(1138,601709892008019875145216278732),(1139,36574286196931022469922886),(1140,1008859098928046103),(1141,3481959),(1142,13825949774),(1143,8966135553199758074039),(1145,1058466873409683663),(1146,4612122915974116933661),(1147,1094495670428688586),(1148,133055068397682),(1149,869282149592907921),(1151,1035945575932575886),(1152,3547423),(1153,1058448728514674830),(1154,11142297321521979711530),(1155,1094477526137757846),(1156,1035928531555958934),(1158,1094478076094898346),(1159,11806425149669892284448),(1160,1292558934397468686),(1161,93696068076206599713513494),(1163,1094478076094701715),(1165,123159933567072),(1166,990912328974688403),(1167,981884780364947479),(1168,990912328638914707),(1169,1085496717980688557),(1170,1008911880251637793),(1171,16308986035),(1172,1013406134097330321),(1173,11437526296992653131814),(1174,123314123386405014953541657),(1175,123615100291544634567647238),(1176,123617277192009961460531234),(1177,8412710711340798976150),(1178,36574175493949131160223792),(1180,8301998709604642709646),(1182,1044962122311065775),(1183,19647258394216945615552526),(1184,11806479223652350337056),(1185,3514721),(1186,1116994966531817529),(1187,8412728729038447386839),(1188,3481935),(1189,3514703),(1190,24181431311148993462222862),(1191,3449143),(1192,1292586425543950368),(1193,86322065391674),(1194,1786042),(1195,1196156),(1196,539769061058762446553242501160),(1197,8412728729038447321295),(1198,1040449725382910154),(1199,68917073739274662092333259),(1200,116561924391058),(1201,1040455770481967273),(1202,3383607),(1203,36574286084320138514333728),(1204,2629943),(1205,19647073926779507122053142),(1206,2810167),(1208,3449175),(1209,2810143),(1210,26599578080260235488083990),(1211,3383639),(1212,3088727),(1213,2547999),(1214,1292563332980850710),(1215,2810191),(1216,1040432131183337622),(1217,117269494144196338226946082),(1218,2892119),(1219,122105197422654854925770786),(1220,986391133402873998),(1221,7084391984306607366177),(1222,986391685037818015),(1224,1062978718233223343),(1225,932341340804694166),(1226,57128054056024804384047118),(1227,1094504467595583658),(1228,986406526632845459),(1230,14362239062),(1231,3383631),(1232,29319698112943136232964110),(1233,986403780672577695),(1234,1094503917571162290),(1235,1085494517078286505),(1236,23879015370789649801011222),(1237,1080993118353596618),(1238,2941271),(1240,26599578080260235488075790),(1241,1040432130981970062),(1242,85766269542459),(1243,1058452027854921882),(1244,1053928081825734717),(1245,19647110820264355939139598),(1246,133603280773277),(1247,2398324453952106733582),(1248,23878056036510077672480790),(1250,463043377573595008880301309966),(1251,3481969),(1252,824246703410593939),(1254,11806208971939372072977),(1256,1053962173465280654),(1257,1053962723422486682),(1258,1035947773276839975),(1259,103366643761203),(1260,1544801199621603384),(1261,113812742193233),(1262,102816753819802),(1263,16624574905800796888285198),(1265,13872496542762679066649),(1266,1400686012351053880),(1268,842268247806033966),(1269,11437373169657520111641),(1270,990912328639144095),(1273,13872496542762075086873),(1274,87421510336535),(1275,13208332681418425950255),(1276,31435871654542306642878486),(1277,1058466322848465038),(1278,36572404367797585294180384),(1279,102816485294234),(1280,1058448728581857422),(1281,1008906378532102201),(1282,986406529451647123),(1284,279794095952431733781381193750),(1285,19647258430258388293386262),(1286,990912328639144083),(1287,103915594293390),(1289,15704965174),(1290,1058466323049865370),(1291,1035914782559445025),(1292,103366643867802),(1294,1035946125889749142),(1295,1013428127551529110),(1296,1094478076094898327),(1297,1094495120404332698),(1298,13577366650333239574576),(1299,436899197472727065),(1301,134706416558269),(1302,1058469622188753101),(1303,8412710711340798935190),(1304,936862535503962271),(1305,1085485721589465289),(1306,118211594494102),(1307,120410617782426),(1308,986406526565638286),(1311,1026944424662982860),(1312,11142342363015744405542),(1313,12214755382),(1314,1026944424931451080),(1315,13872496542762007986201),(1316,102815746965555),(1317,1013431422864801934),(1318,864740062561566745),(1319,1693488158186733624),(1320,124806851977367),(1321,8486326528306452881555),(1322,1035941176475836487),(1323,127005942538286),(1324,1094477526070509718),(1326,1094477526070542490),(1327,869297544030929050),(1328,1035858154019414040),(1329,117661905633431),(1330,119311374598343),(1332,1094495120471548054),(1334,1094498968963555482),(1335,1058466322915647686),(1336,74962366929137810325889171),(1337,1013430326775750810),(1338,12986944727638752886809),(1339,1085494515534741673),(1341,11437373169657520209951),(1342,66796730598392923030765590),(1343,1058460275534569670),(1344,10551929440923711389721),(1346,133056142303399),(1347,127007620407462),(1349,16926990841650492131688462),(1350,11806479192865420607517),(1351,986391685037965471),(1352,8670992143371883397274),(1353,71032767710572707816292511),(1354,8560329705972183711912),(1355,34155733486843123370377230),(1356,1094498968963342483),(1357,29319698144468883111936022),(1358,134702725243050),(1359,1292586425275514912),(1360,29319698112917294823981070),(1361,542278793642921171429886263318),(1362,1040445877025063113),(1363,1040449725517127830),(1364,1013413832088191132),(1365,1094493471136538771),(1366,936862535235395729),(1367,1099011914909311159),(1368,932347937874485393),(1369,986376289995956366),(1372,136355885252797),(1373,1589814654229102662),(1374,29319698112943136233275424),(1375,8966135553747701907510),(1377,119859652853819),(1378,13577312604388730871887),(1379,648554082684100624),(1380,1085494518957400233),(1381,122408351372412926619615298),(1382,118211593429015),(1383,819754099772031030),(1384,8855495625552529318092),(1385,12214558774),(1386,8929215044004330766538),(1391,1094503364862263450),(1392,1085496717980852429),(1393,29319845722928921377816598),(1394,14631223350),(1395,66196621656182437750923407),(1396,10551929453568162258958),(1397,1058448728716075162),(1398,4612122915974116999197),(1399,1360181098931675150),(1400,599232802376341099175820443793),(1401,1121529913046163637),(1402,136351656190009),(1406,10604142622),(1407,133053793386560),(1409,10551929453568162258970),(1410,986394433816969373),(1411,1013430326238896275),(1412,2515308503280075497729613917339700),(1413,13208413754460270772294),(1414,13577366650333038239821),(1415,14631256210),(1416,8966176086144348250259),(1417,116010826260627),(1418,1040457423172321486),(1419,103916131229846),(1420,1121531011819782294),(1421,1117026313418997970),(1423,981886981669904411),(1424,8707921672962785788108),(1426,12483739702),(1427,36573843362462369485094944),(1428,11437787561850562945079),(1429,133605831155925),(1430,132503365746742),(1432,85771571175457),(1433,1058449279075868826),(1436,34155991687204313848217632),(1437,931039717331005828323848421448),(1438,2744641),(1440,11806353092076122865689),(1441,8966203116541158547657),(1442,74962366992199753001500882),(1443,1094504467595583690),(1444,8634062628076712738963),(1445,846853145309220565352855535686),(1446,12214255646),(1447,120960977551507),(1448,1085463728604979342),(1449,1085496717980950733),(1450,827043686533867342118183862342),(1451,15503441950),(1452,945838393240854617),(1454,1044962122311000233),(1456,1013412731167154318),(1458,8929066404872709161106),(1459,8670987648019868508330),(1460,127008761258150),(1461,29319845686869884500394006),(1462,11437508310082001494038),(1463,133603213525146),(1464,8670987648019868377263),(1465,8670987630975357657242),(1466,299615645461932312131952443417),(1467,1094478076094660755),(1468,1040428282691272873),(1469,7121294495598012334134),(1470,11806479192865622130720),(1471,103366643761299),(1472,69823878784448976383066262),(1473,8929070911221921120426),(1474,71032878224385271357874344),(1475,1917114),(1477,842273746773524627),(1478,1026919683100868776),(1479,118761685827751),(1480,571996609764109550677863374870),(1481,1094498968963309715),(1483,1094498968694907027),(1484,1094478076094898330),(1485,1466519),(1486,8966144560948835467414),(1488,864795044317896860),(1489,8966135548799832473746),(1490,136352328237113),(1491,1094498968963571890),(1492,73450582456316567458594962),(1494,1040432681274695830),(1495,11745247374),(1496,981902926938300506),(1497,1040455772025569454),(1498,15200626076826045120544),(1499,968376734960574611),(1501,118208171532312),(1502,1117024664487215250),(1503,1612398074918617126),(1504,601708682971479263127449272524),(1505,8523413693780991590574),(1506,1058470171944542378),(1508,11031603344631304355874),(1509,8855495625552529277082),(1510,8855495625550381531290),(1511,69823878784448972624937107),(1512,1040450275608436886),(1513,8670811988390866796691),(1514,986404327542382734),(1515,8892398125847945208020),(1516,100952906554882888905129998),(1518,9150666051479267631279),(1519,12349530278),(1520,8929210537655118545042),(1521,8486511180284925698087),(1522,134156727279763),(1524,1058472916629209118),(1525,12322888959833724805134),(1526,119859653353536),(1527,34155733468823776722681870),(1529,8265006121920630620221),(1530,8634062628074900676755),(1531,1013412731167154326),(1532,12987070831177165439005),(1533,282270278373169389826809610246),(1534,1085496717980573866),(1535,26296202859679909463449614),(1536,12322934001327489499150),(1537,8855365002462174257199),(1538,279805884750272098667825020966),(1539,7600923336362504347663),(1540,8929021365024385925136),(1541,986391134678106271),(1542,96768768688274),(1543,8412526042313250930856),(1544,136355549864082),(1545,106115422871725),(1547,136354475982937),(1549,864790096045736000),(1550,1117026313418776754),(1551,36574286124867380446691360),(1552,136352328245394),(1553,1040455773099507878),(1554,1094503917571063974),(1555,8486466157489234174016),(1556,1094503917638443174),(1559,101716571013289),(1560,995415378779332754),(1561,963883576465236046),(1562,842269349196808334),(1563,1080977166776803345),(1564,1008893738108059706),(1565,1117012560865607769),(1566,16711123008),(1567,827014676003959742973000204302),(1568,968361891486474387),(1569,8966153565948462940307),(1570,118209782210706),(1571,986391685037899935),(1572,7600842272125008134288),(1574,846779545021571226),(1575,8486321976872633163830),(1576,1058448729051619482),(1577,7896026206651471315090),(1578,1058470170803527855),(1579,127008962691278),(1581,100949106403997718168330257),(1582,136355885293748),(1583,986399381686542483),(1584,7969961829223346978962),(1585,1085496717980590253),(1586,12987016787981905813536),(1587,124807120396443),(1588,8265010643666361106462),(1589,8966176068551893704873),(1590,26599578134329822517215302),(1591,819741997962567710),(1592,86867928686625),(1593,103916131229862),(1594,990912328639144093),(1595,1008926173902381086),(1596,86871888371745),(1598,12483543070),(1599,972895727415115923),(1602,14631026718),(1603,614090803558139179633424580776),(1604,5030631863957386563715866889134251),(1606,255041945181199821217651351566),(1607,127004197232670),(1608,195611453197918226425913270297),(1609,10551893420373096783894),(1610,128104850071694),(1611,842264950210740366),(1612,255044967790932804960025493521),(1613,1008921775722152029),(1614,7600878300365559554063),(1615,16644784248),(1616,1008893188419584033),(1617,1117026313418735794),(1618,837701420219359255),(1619,837769590141607959),(1620,120406858768467),(1621,73450914556265487358607560),(1622,8670996655768945770638),(1623,927820696397815889),(1624,16644915320),(1625,12986944727088460570656),(1626,1035941172315086919),(1627,2398328957001978265617),(1629,1094475325906346131),(1630,8965982411568625025088),(1631,9150666051479267508390),(1633,1094495670428229779),(1634,1117019159747502185),(1635,1080987069696835665),(1636,123155906691105),(1637,1080993118353195178),(1638,8412526041763293757582),(1640,1116991675178483832),(1641,1058449279075877039),(1642,981871590655615127),(1643,1058442681200779430),(1644,68915893012529460567990440),(1645,9150679559526753444023),(1646,2292152473388800892537029227970585),(1647,1099011915513651410),(1649,8265069173412978876431),(1650,8412557571359201657000),(1651,1026919682631073959),(1652,8929151952371149840465),(1653,16241369112),(1654,1099011914909573335),(1655,123615100178952994481725446),(1656,990912328102273181),(1657,68915671624569631903293594),(1659,68613513974664914764382374),(1660,1080993118353236138),(1662,16644989074),(1663,1040432681274720431),(1664,8929151952371149709393),(1665,13208413754460270772262),(1666,15704498200),(1667,1040437628540108969),(1668,8080516174183870578843),(1669,8486430102296889712670),(1671,8671010152272834715817),(1672,8375664084311025746090),(1673,1121521114201645228),(1674,98967590600728),(1675,981897974974750798),(1677,1026919682631098536),(1678,1196123),(1680,95662813470735),(1681,8486430115490425069607),(1682,986394431937814670),(1683,8855364983772758269967),(1684,1085468127255675049),(1685,963872585442344983),(1686,102265050898493),(1687,1089970077414260850),(1688,38219483530618670629929661365341126678),(1689,9150620988537844391975),(1690,1094495120404390089),(1691,100616790859927),(1692,279803768724178321057532600345),(1693,12322780866295170981919),(1694,11437373169657520111647),(1695,15033909344),(1697,15705309280),(1698,15034171488),(1699,1058466322915647559),(1700,1094498966815842487),(1701,8966176069101918019757),(1702,16643981371),(1703,11806425149670160719904),(1704,8892357563211104788655),(1705,26296534901072137126412313),(1706,106115422740637),(1707,1835104),(1708,129207784317098),(1709,128655746375744),(1710,1099011914439549075),(1711,12618036865563303231567),(1712,986394433817034909),(1713,68173412163607),(1714,1099011913835569335),(1715,4868332964280764831693917704011823),(1716,118761685672083),(1717,16644522104),(1718,1085494518957334697),(1719,986393882181984320),(1720,1080993118353318063),(1722,68916852234211894783967389),(1723,15705047104),(1725,1080993118353195051),(1726,12886425664),(1727,74962256293718159898493070),(1728,16241279009),(1729,8670811983991746551950),(1730,8670811985642087702675),(1732,1094495670428459155),(1733,68176230752287),(1734,788217906391629969),(1735,1058466873409659027),(1737,8966176086144348192943),(1738,8966176092743230144678),(1739,12323339334091253866510),(1741,8670992152169519866010),(1742,1035883995227152407),(1743,1062978718233125037),(1744,8855473096552094556231),(1746,14631305280),(1748,15827815375333176762400),(1749,279803768576604364068803043350),(1750,7084391996402779259034),(1751,14206428078128464511811598),(1752,26296202859679909463449626),(1753,279803768576604378913216659487),(1754,108202661326189092844003375),(1755,14955417426364607916704153666395979791),(1756,26296534923593984359268377),(1757,13825368142),(1758,1058442131310518414),(1760,86441406191725022686732313),(1761,824254950418817166),(1762,564566551012904980684949651611),(1763,15369650290),(1764,842260552030011537),(1765,103371643899028217363316815),(1766,5801368372192018433410412634103822),(1768,981863890114289680),(1771,299601136580997818180438376462),(1773,8928926761944420720733),(1774,14630928509),(1775,16107651184),(1776,1008909131405549664),(1777,299601136580988802734108131342),(1778,16108044400),(1780,16107913328),(1781,6973711525362110013470),(1782,9150512907648506642489),(1783,85766269313055),(1784,1932097572630560800),(1786,547232368480420023590592848008),(1787,7600896314764337471503),(1789,15704768542),(1790,102266662387880),(1791,1982523),(1792,1982650),(1793,15436824678),(1794,119858982264886),(1798,981883686357368922),(1800,73451099037210425460940954),(1801,15033327712),(1803,136347764138073),(1804,1116994968679555130),(1806,16644980856),(1807,123159932985440),(1808,9150666051479267508370),(1809,9150454359204419666040),(1810,117656066465881),(1812,98967590600819),(1813,255042247670909137507758366745),(1814,8670987648569691291822),(1815,100949475365900790123339790),(1817,1008886585242165273),(1818,571997215260455925765106925736),(1821,12550856883),(1823,968374535937319069),(1824,1008923972597653593),(1826,16107069552),(1827,16643981427),(1829,1058448728514699406),(1830,4929207435027467398317500863725768),(1831,1116958680500396061),(1832,279803768576640410460558196758),(1833,9150593984536695742522),(1835,123158188507169),(1836,2398324455051618361358),(1837,16926990787607296603275286),(1838,11806425149670160793647),(1839,11807033199941621514272),(1840,85771705393185),(1841,1950076232918024206),(1842,96718677764131256539545629),(1843,12885647424),(1844,4464630027627306311705),(1847,8855473083357954695207),(1849,279803768724178326555627741209),(1850,10588822942266880737311),(1851,837722860897443871),(1854,846824134927031085112714854422),(1855,8634062628076712550547),(1857,8671005645374336917646),(1860,1040455772025577647),(1862,968379483672469568),(1863,1400667868462891030),(1865,68174083268639),(1866,8929070911222122463402),(1868,864791189852258327),(1871,2398324453952576544793),(1872,11843201539279130247199),(1875,10551929459065653248025),(1877,96722736381093845670412320),(1880,8486322025807343861928),(1881,34154552728566677006180377),(1882,279800745413397015364444094489),(1883,1089987120515678387),(1884,12987016787981905428497),(1885,12987016787981637378080),(1886,62266579585166722964086928),(1887,68915745429563624255717533),(1888,86444911428887246354432014),(1889,886434588447054839993682411584),(1890,12986944724889504055321),(1891,6936818032266620067982),(1892,299615645461810701747874029590),(1894,1035951066442899487),(1895,1035951070201561121),(1896,1982488),(1897,1080969472007086127),(1898,119860592877646),(1899,14631419982),(1900,1062978719843836079),(1901,15436562534),(1903,12322933991431280402446),(1904,12617969311017995788313),(1905,12618009843414642122777),(1907,12013887643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546780 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69e35185110aa9 0x223a0eec31b1011 0x2e6c6c242778476 0xa7600a85b90cda) (w 0x1fba15fc2b90521 0xdbe14e82f79bfe 0x77610a823903b9 0x521c8c4571dc1)) (q (w 0x10c41d741dd83ba 0xc6c0d384bc875f 0x3520d3c6450cfa 0x8cc69740d58032) (w 0x1fba1e6c015045a 0x360400a835516fa 0x6745c543cf8566 0x116e0ce80fa8863))) (q (q (w 0x373222fc88d0029 0x3802257c0150052 0x117e2dc85e108be 0x16e41718eb71429) (w 0x23e402a44d98dce 0x9e426c8835078e 0x744684802915d6 0x36047008cd31402)) (q (w 0x144600a85b90dce 0x14ee49582b30c75 0x62422d82470fa6 0x3424178820d15d6) (w 0x1b9c6c08cd303a2 0x225470080150b72 0x2024288888f0bb2 0xf1c13b445b88be)))) (q (q (q (w 0x9de1d480151a02 0x225c32585cd1be1 0x3024447831b0ece 0x360400a80510476) (w 0x117e178845b042a 0x7bc0be83070489 0x267c6cb89908a23 0xa43b381a70a72)) (q (w 0x34bc1188e4b1012 0x360400a854f0a22 0x7bc17882150b72 0x69e22d827708be) (w 0xc3444b8ddb0979 0x8d43258d2f1286 0x9dc0d3888f03ba 0x7bc1788d81002a))) (q (q (w 0x9e426c41a788b6 0x69c41a810115d6 0x69e00a85b90dce 0x540d381011665) (w 0x69e70086e70b72 0x12fa0eec029127d 0x25c433e843708de 0x79213bc60f0c1a)) (q (w 0x6cc27e41e5834e 0x16cc4444279837e 0x116e44b8015111a 0x7441e6810113fd) (w 0xe7c1224101802a 0x19144cf810119d2 0xbc40f7831b0dce 0x20d42dc81d10e86))))) (q (q (q (q (w 0x223c10a8d81002a 0x79417b845b1012 0x11a42c284fc8203 0xd5c43582950412) (w 0x21d417b829d0202 0x211400a81a710c6 0x2a14106410183ca 0x38042228d7103a2)) (q (w 0x69c43184c106de 0x7940808845002a 0x247433641018b72 0x211408086e71c02) (w 0xbd42e38a468203 0x20d449486e90e26 0x5401484af110e 0xacc14e81a710c6))) (q (q (w 0x24a43af41e58fa6 0x283c0c482451a7a 0x79450089031c96 0x18344b288c3138e) (w 0xacc32286470c92 0x1f4c2ed8895079e 0x223c08081a710c6 0x22344048897053a)) (q (w 0x3442080ce01002a 0x33dc5d641e583de 0x74414e8101033a 0x1d0c00a8e011ae2) (w 0x218c2ef80151c02 0x308a080c5b9034e 0x177c6b84295808e 0x218c00a85b91c02)))) (q (q (q (w 0x5608084d5034e 0x83467f81e505d1 0x9642914101833a 0x1fc3b941a7816a) (w 0x2d40d3898115d6 0x79605a8772834f 0x8b402586d31585 0x39f40698422853b)) (q (w 0x15e457f40d38ff6 0x20c14e8c1b0506 0x83461781e5015e 0x69c3ec819d1366) (w 0x7964c08cff016a 0x12ac50a8d9b1845 0x1dcc03f8083033a 0xa7605a898103ca))) (q (q (w 0xbd605a8a4d0ff1 0xa7417a89a501a5 0x12ac04a81a70fb2 0x34dc3a48083033a) (w 0x26040f287730dfa 0x16ea069c029016a 0x346c1418cdf053a 0x20c06982110376)) (q (w 0x20040f281cd0ee6 0x33fc4c080b5033a 0xadc0e18cbc81a7 0x34c0ce8c29016a) (w 0x2d43cf81a715fe 0x3a0d3c5b901a7 0x34c0d3877304b6 0x2cc3b940d3816a)))))) (q (q (q (q (q (w 0x28b41f841a7816a 0x1c2c51f8a7f0876 0x341438b41c38e02 0x1c041e981c3039b) (w 0xfc20e1c4630e16 0x1c2c2338ed11c9a 0x2d120e1c1c30752 0x1c2c675866b0876)) (q (w 0x70c231846708d2 0x70e0e687170bbe 0x3b420f2c5b10e2d 0xa0e37a81c31556) (w 0x364a14eca490525 0xc6c387801d042a 0x183432285b31a9e 0x128404a8125021a))) (q (q (w 0x177c38881c314d2 0x232414186f10dfa 0xbd6768871707e2 0x1bd217bc4a107e1) (w 0x2bac73f436f8dee 0x741b78c61095a 0x2541bb87011352 0x2914511834906a2)) (q (w 0x1c1444d840714d2 0x1c2c37781250196 0x30c46482830de2 0xbd476882f70386) (w 0xc1417b86ee8197 0x32e37e87170196 0x32c76880ed07e1 0x22cc3f040cb8386)))) (q (q (q (w 0x178c06541c38062 0xbd661280148507 0xbde246848f0c39 0x1bd2182cabb096d) (w 0x36c0af436f9882 0xc540a182370e0a 0x52e0a5870718e2 0x16c400a856d1191)) (q (w 0x1bd40418bf50e2e 0x8dc38280db0236 0x31c418a81430246 0x520a1c14b0e0e) (w 0x16ac076414b974e 0x48c11e82cc82bf 0x35844644237816a 0x10a4630423d84fa))) (q (q (w 0x16442ca84070b06 0xdbc05a85dd047a 0x9f60a186fd0246 0x128c2ee823d0b29) (w 0x8f60a186fd04fa 0x101c2bc82531191 0x1b2213ec23d1da2 0x2da166c58318ea)) (q (w 0xb342528a2f17ca 0x3b4438584070af2 0x177411b8241065a 0xdbc37880b504fa) (w 0x1c1c0a186fd0246 0xc2c4644237847a 0x8de0a186fd046e 0x332411ec9990de9))))) (q (q (q (q (w 0x31e211bc123046e 0x1c1c0918237047a 0x21842818732846f 0x8f64328be310ba) (w 0x9f638880a10fa1 0x2f82166c8e90f8d 0x8021b7c0e718be 0x253c0c58d3d0356)) (q (w 0x6ae308862f0c1e 0xe7e2a3809b0505 0x521dcc3df0771 0x14842af43cd8af6) (w 0x13342b583cc879f 0xc471743d387e6 0xb0e1e582c287bf 0x393c39d44239072))) (q (q (w 0x11160748c9e8877 0x116e37389a5001d 0x1d8222fce231749 0x118e01480470222) (w 0x19144b2845f0521 0x84c10a81890636 0x388c40582f1041e 0x62414e445f8faa)) (q (w 0x24fc4a78215041a 0x1a843b0860f088a 0x117c014804708c6 0x388c40582f10faa) (w 0x1a8214ec2ed05c6 0xa7614e845f888a 0x1ecc0be84d905dd 0x211a231c6a1088a)))) (q (q (q (w 0x10ec553829d015a 0x7bc18787611d62 0x22466887d51326 0xbbc4ff82571736) (w 0x1a84231844516fe 0x7445b78e1c84af 0x16e221dc45f053b 0x32c2222c00f124e)) (q (w 0x1ecc00a443b8876 0x118e621801488bf 0x15dc3c98ab916ed 0x21f2237c25d0d7a) (w 0x1d041a78cb50b66 0x12be0a186fc894b 0x1bc225bcac70d9d 0x4ce25b81450266))) (q (q (w 0x5940b3816313bd 0x12de761880682cf 0x13063f68b0b0fd1 0x13f65a2858f19bd) (w 0x52288c22f19ad 0x101c00a4521932e 0x93e1278014880f 0x52129c2530029)) (q (w 0x15dc00a425584aa 0x15ae2bc80148a47 0x164a268c4d10029 0x249c00a456d8ac2) (w 0x133e2b084ce8aef 0x522b7c56f0029 0x158413045738ae6 0xff61fe801484c3))))))) (q (q (q (q (q (q (w 0x52200c4010029 0x102c00a440d881a 0x96612c80148817 0x5212ec25d0029) (w 0x245c00a425b84b6 0x15ee51180148af3 0x5226ac56109a9 0x2c6c00a458594da)) (q (w 0x164652c80148b1f 0x522c9cb450029 0x232c00a45bb9686 0x17563c980148b8b) (w 0x522ffcb470029 0x158456a461b9136 0x107620e80148c53 0x5231dc6f70029))) (q (q (w 0x1e7400a45058a0a 0x19ae33580148cdb 0x147a339cb2b0029 0x160c00a451f8ac2) (w 0x1b265d480148b07 0x52367c8c50029 0x2afc00a46e995e6 0x1c3e2b08a2a8def)) (q (w 0x52389c8e50029 0x307400a473396ee 0x1ce666d80148e6f 0x5239dcca30029) (w 0x33b400a47439956 0x15fe2b0857e8ebf 0x523b3caaf0029 0x1a2400a4785921a)))) (q (q (q (w 0x1e466b280148d13 0x523c9cba30029 0x352c00a479d920e 0x1ece53480148f3f) (w 0x523dac89d0029 0x2e7400a47d39a6a 0x20066a480148fdf 0x52404cb110029)) (q (w 0x2f9400a481f9532 0x103e2078014906b 0x52264c4c90029 0x337c00a48459b12) (w 0x218e2b08e00908f 0x52435ce4d0029 0x29c400a48739c22 0x21f65c9801490eb))) (q (q (w 0x52440ccfd0029 0x3d400a46bd8d7a 0x221e4de801481eb 0x52444c8f70029) (w 0x2b7c00a488d9782 0x22566618014911f 0x104244bca5d0029 0x158474a44118ac2)) (q (w 0x22762b08b829137 0x2bc22c6c58d0029 0x269400a48a58ac2 0xc261848014914f) (w 0x52459cc290029 0x12400a48c59732 0x15e02b80148093 0x2d92465ca210029))))) (q (q (q (q (w 0xb1c00a48d58ac2 0x1b9e2b086e6858f 0x522dcc5610b71 0x15845f047998f32) (w 0xa86150801491cb 0x52076c0ed0029 0x2e5c00a4227844e 0x23c66ae801491d3)) (q (w 0x5247bcc6b0029 0x195c00a460b8c16 0x11b623680148caf 0x521bac3750029) (w 0x1c6400a45ab8b56 0x16a62d480148e33 0x5221ec43d0029 0x11c400a45ef8bde))) (q (q (w 0x106e20d801488e3 0x228a47cc5611d6d 0x23bc00a48a38ac2 0x1396272801491df) (w 0x136247eccbb0029 0x365400a44d98ac2 0x57e0af8014920f 0x521b7c56106dd)) (q (w 0x13f400a446f88de 0x5c411c8d70802b 0x13f60e880e3181a 0x21dc68784d50bdd) (w 0x74427e89ff1826 0x242e70b88668ac3 0x2436399816d05d9 0x39c26f8b7109cd)))) (q (q (q (w 0x274a273c0e302e2 0x23542f74915880e 0xffc259491783a2 0x247407c8a370986) (w 0x3dc142809287ff 0x102c220808b0856 0x2c45db825d0e66 0x24e622876a8117)) (q (w 0x24c2228bd305f1 0x2241ff409389ce 0x17bc5758b330dce 0x139c0588bb7088a) (w 0x16fc2dc891481ef 0xa2407b84df122e 0x2f3a049c4e70126 0x25f408940f781ca))) (q (q (w 0x15540d88552850b 0xffe1e38abc8363 0x2e92215c5e30f79 0x4c45a6415782ae) (w 0x37042298a9e8987 0x1cce042856a89cf 0xbe43a2812f0855 0x130c3e3442b8df2)) (q (w 0x6b2215c6f90856 0x397a0d6c7bd174a 0xf2c1148c3f167a 0x10ac3e587d10cd6) (w 0x267c0e144c38f82 0x128407a41c38c1a 0x19ae2508ae481eb 0x16d43d88cf10f89)))))) (q (q (q (q (q (w 0xeb42a3884e922f 0x33c463a8377080e 0x1f141a484c2875b 0xeb43e68edf08ce) (w 0x3d4281899f0386 0x397c0f08b390c8a 0x2c94521842b174a 0x1ef411485db0faa)) (q (w 0x1d1401883a90bc6 0x177c3e883cb05f2 0x70e1c08cf08063 0x1f5a0f0c4d11ae1) (w 0x19ac01887c1122e 0x25e43dc4031964a 0x11243898ba51b96 0x1f043be83e50996))) (q (q (w 0x1ec41f984070802 0x1f146788c750702 0x56c33585b51426 0x1f5c3e880310daa) (w 0x2c942f185df0bb6 0x18ca018c7cb1486 0x56e10e8507031a 0x3ac20c6c149095d)) (q (w 0x1d4a10ec17b0396 0x1dca114c85f18f2 0x52424b43ad9882 0x119c1c487fc88cf) (w 0x140c2f44389895e 0x1c420c8d5e88cf 0x1fba038c977078e 0x1b240a586bd0102)))) (q (q (q (w 0x101c234858e892f 0x1bdc24b44c38ce6 0x75c3cd45078f96 0xb1c4608029193a) (w 0xd1c1be83810f82 0x15ac1a483690852 0x2143a284470f66 0x1dac42280e500fe)) (q (w 0x222424283770186 0x75e20387cb0856 0x2c94163c66d02e1 0x1f2c0eb85070cb2) (w 0x16ac27787cc86d3 0x122c3eb85b30f9e 0x1f044a387c7078e 0x1f2c0eb833b0892))) (q (q (w 0x1f441b4846b0faa 0x642f081ac86d3 0x25437c810d0222 0x12041cd87ef08ca) (w 0x19343df87690f92 0x12ec34386051202 0x10ac3e589470f8e 0x1d140eb848b0892)) (q (w 0x2c94163836905f2 0x2c476041ad8a0e 0x12043f78171012a 0x12ec34389010a0e) (w 0x10ac3e589470f8e 0xa40eb848b0892 0x5c40728744858f 0xb1c2bd80c3021e))))) (q (q (q (q (w 0x228428382730052 0x1f1c25d86871202 0x112421587cb128e 0x6b60d681d70916) (w 0x238c26986d30ed5 0x6b43d98507080e 0x1ecc03f876a83af 0x17bc5924273835a)) (q (w 0x2c43a289a90f36 0x9cc2bd837702e2 0x186c1a485070856 0x1f040d687b3012a) (w 0x1c0c0d6ca1303ae 0x9ce34d8b3a83af 0x982163cc951999 0xbac081827b00f6))) (q (q (w 0x9ee31c83628207 0x20a21b4c1711845 0x5c45b8439b9866 0xb146898e348853) (w 0x35fa235cc570596 0x82c7634295852a 0xc62240c0e316fe 0x38c4ff44ef8566)) (q (w 0x392c6ac8baf10ee 0x11c2dc81d11402 0x47427e85b88a0f 0x120405d432b8656) (w 0x13f605a8211192e 0x124c70684b91a29 0x2dec09181530dba 0x4741ed830b060e)))) (q (q (q (w 0x2ec0718e7f09fa 0x84464b81991272 0x280428380b50efa 0xa52195c32b0bc2) (w 0x17746878199099e 0x303c43b8b14852b 0xc1c2f08507052a 0x21dc6b8813e852b)) (q (w 0xc1c14a82310c26 0x1584267413f8bc2 0x2d444d832c852b 0x308c1058209022e) (w 0x141c195813f052a 0x4fe2678c22822f 0x15b42d7429583a2 0x29941ac85e5067a))) (q (q (w 0x46c0df827902a2 0x1ab45cd88771aa2 0x38c6888aeb13fe 0x315c61184cf02e2) (w 0xa5408b820d0a0e 0x334c2dc42798a0e 0x3af435642958412 0x315c14a8ebf0b72)) (q (w 0x9e40cc820b0412 0x82608b85070082 0x16e437380e70d59 0xa560718bae84f3) (w 0x1c2a13cc30d04f1 0x15fc6688ccd069a 0x392c2dc432b9836 0x9e41898b610656)))))))) (q (q (q (q (q (q (q (w 0xbc414a811d0246 0x240c240816a84f3 0x45c10482790b72 0x339c14a89fe822f) (w 0x16e40e889031c96 0x74104850718ae 0x9e6072876e8413 0xa5669682fb1019)) (q (w 0x72217dc4d709dd 0x128463a432b83be 0x371c0448960865b 0xd141a1833f0f32) (w 0x60c0bf81851c52 0x60e04a892882ff 0x22620c2c5db01e5 0x34b43ec433f9c82))) (q (q (w 0x374425e4295852a 0xb8c05b43438dc2 0x39dc3a343458106 0x5b40b8853687b7) (w 0x16e420344818706 0x135e33e8eb88973 0x30c227ec5df0ce1 0xb8c531450788fe)) (q (w 0x15b668e8bb08ac3 0x16fa2bfc19112d5 0x15b225cc5610972 0x20c2b084b90706) (w 0x14dc0074345868a 0x20c0b681711736 0xe043144345868a 0xe945c344b98682)))) (q (q (q (w 0xd1e0bf8346874b 0x28fa2b0c17f1265 0x5fc2c9456d82fe 0x2e0bf800a8b27) (w 0x1e2a232c17f08c9 0x5fc5c6460582fe 0x18a60bf8b808c27 0x256a1f2c17f07c9)) (q (w 0x5fc672463382fe 0x19660bf8cf28c73 0x28ba335c17f19b1 0x5fc3f7467382fe) (w 0x1af60bf8dc48d37 0x104a364c17f1a35 0x5fc435441382fe 0x1b760bf895e8dab))) (q (q (w 0x223211fc17f047d 0x5fc52246e182fe 0x129e0bf84a68def 0x33321f3c17f07cd) (w 0x5fc2c6470b82fe 0x1c4e0bf8d748b1b 0x79a3a3c17f1d7d 0x5fc67341e782fe)) (q (w 0x9360bf824c8f17 0x354231bc17f0c6d 0x5fc656479982fe 0x16ae0bf85aa8f37) (w 0x1cc228ac17f0a29 0x5fc0af473182fe 0x560bf801482bf 0x125a07bc17f01ed))))) (q (q (q (q (w 0x5fc4a3449782fe 0x5fe0bf82c68f63 0x1d8215fc0a1057d 0x24c418c42c78bb2) (w 0x1f2e2d988228f73 0x1f6640880ad0c11 0x20823f7c4530dfd 0x119429e48458bb2)) (q (w 0x208c2da881288cb 0xd1c216815e909f 0x13442dd8b530ebe 0x208a216c84f02bf) (w 0x2ca429145bb8b62 0x1674280857d1166 0x25dc32086b710a6 0xacc22884330cf2))) (q (q (w 0x177c3fa8821102a 0xccc19785e10bb2 0x20443e5881b09a2 0x16ec3e5881b085a) (w 0x208423086fe885b 0x1d7e2ef88150bb2 0xc1411f83c90db5 0x203c17789ff0abe)) (q (w 0x1f4c2c7852f0a56 0x128c3da857b142a 0x31d4070848b0c0a 0x8fe2038331065e) (w 0x1f6a182c1490dfd 0x16d4409823f0b6e 0x1d7c4118aed0e4a 0x20542f087f50bb2)))) (q (q (q (w 0x15dc24b423f8bbe 0x16d4409852b8296 0x8fe411823f09a6 0x1f6c18b855d0f41) (w 0x16dc2e581890322 0x206c19a832f09e2 0x23ac35b859d0b66 0x19e433a89770c9a)) (q (w 0x8fc40884510866 0x205441182b30b62 0x17642ef87f51042 0xa24199832f0bc2) (w 0x204a11fc42d1032 0x240c3cd87db1172 0xf0c08680290186 0x10b60568333065e))) (q (q (w 0x15763ed85b71045 0x15862b0809516d5 0x293a3afc0671041 0xcbc4fb47b58a02) (w 0x275c49547d3866a 0x4dc2ed881490a7 0x203a42fc7f50e96 0xcbc69d87d90a7a)) (q (w 0x20644bb899f0662 0x1e6a435c8a90fa6 0x203c2da881301ce 0x176c40a889f1046) (w 0x17ec4a582010052 0x6443e986950d26 0x20743d08331065e 0x207c321488d847e)))))) (q (q (q (q (q (w 0x134441185b51026 0x2532446c88d1032 0x71c407803f078e 0x20741988bcd0f36) (w 0x112443586449137 0x38439288f51cca 0x8842ed88151136 0x1344411823f103a)) (q (w 0x13c1ab88108e4b 0x1c9401483c31766 0xa24199832f10be 0x206c268874b0fea) (w 0x204c2dd87a10f96 0x16ec44688230b6a 0x1fd411087cb1036 0xf0e11f881d0f42))) (q (q (w 0xaa415781db0f6d 0x241442f831d0636 0x1f4c34a864d0bf6 0x205c44683c31032) (w 0x88416880050eea 0x206c11f881d0fea 0xf0e2dd87a10f96 0x241417881c710a5)) (q (w 0x19342fd86411cba 0xcbc0c88b0b0d2a 0x8fc40e8221066a 0x9d446347258566) (w 0x62c45985eb0a02 0x20743ba88170312 0x6dc030418b847e 0x1b6c4598a950366)))) (q (q (q (w 0x154c1df80530a02 0x18f401489c70aaa 0x88414488530402 0x48c268823f103a) (w 0x1c9440c85210a72 0x143413441b38f42 0x23344a786a3051a 0x188c0c581b30c5a)) (q (w 0x76c29081c90a72 0x143ba8817038e 0x207411082d1000e 0x1c9440c82b3047e) (w 0x1617887a11036 0x1674003c0bd0dfd 0xa3412385230afa 0x253c46184d10522))) (q (q (w 0x14042e98822817b 0x1a8c05e81891166 0x207431688cd1186 0x1c147418b847e) (w 0x167c2be8523048e 0x1344461894f0b36 0x14c03086da800f 0x1c3528557077e)) (q (w 0x32fc28081c5037e 0x7fc0c480291166 0x884002818b03fa 0x1344159823f103a) (w 0x1e8441087251032 0x1a002c1231036 0x2f40c488b30a02 0x88400283170c8e))))) (q (q (q (q (w 0x2064159823f103a 0x206c3d088210e4a 0x154c2e38822800b 0x208411f881d0b36) (w 0x5ec6bd8a40800f 0x14044598a950312 0x233446189c7000e 0xc7432286470c92)) (q (w 0x1c9440c84d1000a 0xa241e188210566 0x8fc40e87f50442 0x16ec3d087cb1036) (w 0xe0c3368642800b 0x16c42da881b1026 0x2052003c8230b66 0x177441040538bc6))) (q (q (w 0xcbc1e38c6d08a2 0x1bfa05ec3330662 0x2f4029418b8722 0x2074003880f1022) (w 0x164a029c005047e 0x206c40c84d108e2 0x198434785b30fa6 0x101c2f18815113e)) (q (w 0x213c2ee88230b62 0x8fc40e8331065e 0x14003880f00a6 0x1f6a002c55d0f42) (w 0xcbc0c540078b7a 0x11a429e40539022 0xccc19787e6817b 0x6ce2688bc28317)))) (q (q (q (w 0x17bc321807f18fd 0x190a0dfc0050aba 0x1ce03984d311d2 0x2a742d141bf837e) (w 0x190c2bb80870ad6 0x71600281d10bde 0x15ac2be88e70ebd 0x206419a832f010a)) (q (w 0x714224823f103a 0x285420581bf00e6 0x1f6c2e188130816 0x190c0df8073038a) (w 0x2163e5881a80e7 0x213c00280470f36 0x2c2c4d68052837f 0xcd419780671042))) (q (q (w 0x6fc073823f103a 0x14e0398819109e 0x208c21685b31035 0x1d2c00285dd10be) (w 0x2c2c27888210312 0x19e433a890111d6 0x2044029874b0fb2 0x206419a832f00e6)) (q (w 0x3152029c23f103a 0x1ce2dc86e70706 0x14c26a8007000a 0x18240c1874a800f) (w 0xd52029c0050fb2 0x101c196864d024a 0xacc58588130d2a 0x208c3fa88210b6a))))))) (q (q (q (q (q (q (w 0xcd419785e30bb6 0x14049823f103a 0x130c20384ac8307 0x60c26985bf001e) (w 0x1404988190512 0x13546b885b88307 0x60e002823f0306 0x217c132828b06a9)) (q (w 0x240c2ee80290fea 0x199c326874b000a 0x8fc40e8331113e 0x20840428189065e) (w 0x19843478b0b09e2 0x24c0c18815113e 0x1419a8331065e 0x203c11f881d1032))) (q (q (w 0x1b6a0c1c55d000e 0xeac40a83cb00a6 0xcbc4a58677113e 0x203c11f881d0662) (w 0x17ba029c183000e 0x1f643a5864301c6 0xa41d8866112e2 0x203c00283311206)) (q (w 0x6240c1855d000e 0xcd4029869309e2 0x16c440d8819065e 0x2852003c8230b66) (w 0x1572029c46d081a 0x214002823f03c2 0x229a002c0070b76 0x1e4c983451736)))) (q (q (q (w 0x60e26881e1092d 0x1efc268887d0c85 0x20720dfc085000a 0x96400741c58bbe) (w 0x143df802d047f 0x176c410402d9036 0xbc410a887a8517 0x1e1460687131816)) (q (w 0x74412c88f71012 0x1a5432685b70fb6 0x176c41088231616 0xcbc2ef881d010a) (w 0x1efc05a87f5066a 0x2160df8819000a 0x1d2c0aa8a530c85 0x203c1e58d3b0db6))) (q (q (w 0x252c35182e30aae 0x2c2c28186931152 0x206419a8331065e 0x1efc05a87f50442) (w 0x21414587a1000a 0x31b2042c1c5037e 0xcc419783c70fde 0x1efc02488110666)) (q (w 0x7160428815000a 0xf1c63684510ebd 0xa2e1998331065e 0x71414582e3101d) (w 0x21440a80050f7e 0x190a0e2c81d1022 0x71400287bf0ca2 0x15820dfc1bf0752))))) (q (q (q (q (w 0x12ea145c48b077e 0x18ec30684490cfa 0x10940148643021e 0x11dc3a581370516) (w 0x23cc50a848b0186 0x143df80b50fea 0x7142038085102a 0x190a199c1bf101e)) (q (w 0x6fc4078333044e 0x6fe00287bf038a 0x89c05983750ca1 0x19420e2c0050f7e) (w 0x21f40e284d105c6 0x71600287bf0c86 0x2d42ec88951841 0x89e0df80050f7e))) (q (q (w 0x1efc05a83050fe9 0x26141b14305800a 0xc1442283338316 0x21440a82270916) (w 0x89e0e28811037e 0x367a0dfc5d9037d 0x34a443b43058a8a 0x208a182c3050a6e)) (q (w 0x1efc05a87f50b82 0x62c1998451000a 0x1407d87be866b 0x4dc19a82a7056e) (w 0x89c3a581c51022 0x2d43fa8085102a 0x190a19ac0050f7e 0xb469d880f1b1e)))) (q (q (q (w 0x19d44a483350f42 0xcbc199818b0916 0x4dc0e288110662 0x2d43fa82270e96) (w 0x21440a80050f7e 0x140df8820800b 0xb611a8210800b 0x213a042cd110e71)) (q (w 0xa45594005800a 0x6fe0a68d8c8317 0x3142002c5bb0009 0x4bc0f241c58532) (w 0x177c27b8b8e844f 0xeea14cc4d105ea 0xe143d185330416 0xcec19e86cf083a))) (q (q (w 0x177c2ed85270b16 0x2ecc17a85c50372 0x1cea0dcc29909a2 0x5ac0e9825b0302) (w 0x13443d28b8f11de 0x177c17a81b9033a 0x96c0b542998bb6 0x1e8c20e416b8baa)) (q (w 0xe142d58bd70a7a 0xa6429084c9073a 0x17140dc816b0bb6 0xe120b5c4d105ea) (w 0xe74264834706a6 0x38820dcc16b09a2 0x177c268854d02f6 0x176c268839d0a42)))))) (q (q (q (q (q (w 0x83c0bd8c868533 0xed42ef854d19f2 0x148414c825b070a 0xcf40b5839d0992) (w 0x176c26881b90baa 0xd4c1bf83468373 0x1cec2058178841f 0x176c2c986c306b2)) (q (w 0x13441078b210676 0x2d72107c5ff02d6 0x32240e986c902fe 0x13f42ed825b04aa) (w 0x2c842ef83b50aee 0x83c19e83410baa 0x6e40b584d10bfe 0x83e2ef86ce82ff))) (q (q (w 0x6e40bf852d0682 0xd64205816c84ab 0x6e40b585db0b26 0xcec107425b84aa) (w 0x83e0dc817f0a5a 0x67c0be85db0b29 0xd1c105884111de 0x18dc2688357083a)) (q (w 0x14b40b5820f04b6 0x67e12a81b902fe 0xa660be851d0b29 0x13e414c858d197d) (w 0x2b841ab819f083a 0x954107834704b6 0x5ac0dc817f03da 0x344087416b89a2)))) (q (q (q (w 0x6640164037806e 0x34646d84a8805b 0x359a0bfc7ab0ee5 0x34744a9419f9a2e) (w 0x20920dcc0dd05a2 0x6ba0f6c7011d4e 0x83e2cf859d0b02 0x166a12ac2c10e2d)) (q (w 0x96e461894f16da 0x255a14cc4a10995 0x4c443342f58b62 0x3a44ab432f8bc6) (w 0x16c443186e70663 0x102405986288667 0x16c4373895700da 0x2ce0fc833305c6))) (q (q (w 0x255a19ac3e50995 0xccc059801d17a6 0x2ce2d888630b72 0x20447c86731239) (w 0x218c17789ff11aa 0x16e437383810166 0xd062f1880c8667 0x1b9c43183310665)) (q (w 0x281417a43318b62 0xbd637388630662 0x219a198c3fb068d 0xdd640683338bc6) (w 0xbd43738a0502d9 0x88c38b438190c6 0x22121c2c8391202 0xed60c4819109fe))))) (q (q (q (q (w 0xd241da8d631b5d 0x1f5c1c286670762 0x14bc1bb81c70166 0xbd40e8801d007e) (w 0xe041c1883910c6 0x362c2d885b90dce 0x4bc1a043858b62 0x26a41a483b48683)) (q (w 0x7941cf83411b5e 0x2cc3eb838510ce 0x41c2978377038e 0xbd40e8801d007e) (w 0xe041c1883910c6 0x2ce2d885b90dce 0x255c20480f71439 0x1b9c2dc83810706))) (q (q (w 0x3de2d880b30ec6 0x3dc17ac0b112ad 0x2ce2d880b30ec6 0x348207bc8d30df5) (w 0xa43bd8653175e 0x30d44ff870a8703 0x15ea1c2c1d11c96 0x53471f43b58706)) (q (w 0x1104213829a8787 0xcc619886728537 0x2fea1e5c17b1709 0x2ba41498d3d0032) (w 0x1448086411606 0x1b6409687488813 0x2fca096c1330dfa 0x4ce1788867110e)))) (q (q (q (w 0x16d41f88a2710cd 0x27544f587d6883b 0x2c22216c5b507e2 0x11a6002848f091a) (w 0x2bc06b87ab1891 0x11c6268873a81af 0x1cf409e813b06e9 0x36417a811a88ef)) (q (w 0xdd2246c9550246 0xdd63b18131025e 0x203223bc477091a 0xbc42f08215062e) (w 0x7441748893041a 0x624123801d198a 0xafc147842d0b3e 0x25dc32686410d6e))) (q (q (w 0x115c1c880a10cf2 0x16fc23b8849196a 0xae4144885b12aa 0x1ad44ab43179132) (w 0x1d8c25080db090a 0x524097873d10ce 0xe42216c1230276 0xddc65a83b112fe)) (q (w 0x20c41c8489114e 0x226405d8b9b0da6 0x19c4318b870236 0x34946aa80db0052) (w 0x1d8a05dc8490512 0x203409180bb065e 0x4f419940bb885a 0x10b440680bb0e7a))))))))) (q (q (q (q (q (q (q (q (w 0x1cf406d8a728177 0x101c2f1880d0276 0x53c4ab432f86ea 0x4f40a4873d101a) (w 0x2cc1ba832f10ce 0x2ac418b40bb8176 0x51439e86df0bb6 0x5ac2f1880d0276)) (q (w 0x2ec2df89550dce 0x1cf46aa880c828b 0x514433813d0292 0x10720a2c0bb12aa) (w 0x21240a287630682 0x2ee05d885b08ee 0x101c0768a2d0ad9 0x53e2228b86828b))) (q (q (w 0x148a18bc16b0b7d 0x3c26888b30f6a 0xa3c14882470312 0x2f42197c94f1186) (w 0x1102199c3470b56 0xcce2d5833307fa 0xd0634d8ee70295 0xd044aa88e902d9)) (q (w 0xcce2688333073a 0xd06123857d0a45 0x2c0c01480c30709 0x25ec08643fd95d2) (w 0x9d40d7441d851e 0xc3c0e7889c835f 0x10b60748dde84eb 0xf32246c4d1001d)))) (q (q (q (w 0x12246ef85771522 0x377c222842d081a 0xe2c537442d9c8a 0x100c1a3438b8f36) (w 0x100e30284850972 0xcca222c19d11f9 0x10b46f4448f8162 0x12b60c882be885b)) (q (w 0x12e627788ad15d1 0x1132261c4c51be9 0x14004444d800a 0x131600285f08013) (w 0x193a19cc0050671 0x1430e44f1800a 0x13fe00285e689ef 0x33ba286c005125d))) (q (q (w 0x145654527800a 0x28e00280a28a67 0x181a289c0050a25 0x141254537800a) (w 0x15160028db68497 0x24b22a9c0050bad 0x1419b4555800a 0x4e0028012866f)) (q (w 0x31a1dec0050779 0x1438e40c7800a 0xbde00282f68abb 0x225a002c00500e1) (w 0x10b433d40718372 0x5fe05a817e8ac3 0x139a1cfc107073d 0x60413a44e78262))))) (q (q (q (q (w 0x15ee6c1838484eb 0x45a067c453019d 0x14942a441178126 0x152603385e48a4b) (w 0xf5e1eb854b0ec1 0xe2c57483bf12a1 0x5c46c786628717 0x101c242454b969e)) (q (w 0x162e01989a08b03 0x163610f803303fd 0x17640bd81f10a49 0xf542a1895d03a6) (w 0x22fa0e9c37f0676 0x3ea0f8c9c50186 0x1234442437f89d2 0x3b4c2ec889906fe))) (q (q (w 0x964153880103e2 0x12401f80b5101a 0x71c3ad437f8fe6 0x1a2404a81891b5e) (w 0x12401f837f0f3a 0x9540f8437f8fe6 0x177c2ed8ed31132 0x203412c837f10ce)) (q (w 0x1fcc024803f016a 0x2d4749880c83e3 0xdfe0f8801c84ab 0x1fca1eac0e312ad) (w 0xa446c423f847e 0x7bc02c80c3141e 0xba4575808505e2 0x41c0f8801d03a2)))) (q (q (q (w 0xa9c3f98259016a 0xf5402b4085847e 0x2143b18a5103e3 0x225a042c7f30e72) (w 0x3484024423f87aa 0x1d8c08780291402 0xc64322860d047e 0x225c17881ef0186)) (q (w 0x2d440681cf0f3e 0xdfe168837e847f 0xf5612c88cb053d 0x96414f83090eb5) (w 0x8fc007430986fe 0x21416282cb0c6a 0x9641688309054e 0x2140f88762810b))) (q (q (w 0x7c4057895683e3 0x15a042c0850ec6 0x1d8c12c82ef1a6e 0x1cf20f8c08504aa) (w 0x1d8c0f880d9105a 0x2d4406808504aa 0x21247128c98810b 0x212438b80a103e3)) (q (w 0x12fc033833e847f 0x95625a899f0cfa 0x235c6b885d9067d 0x19f426a85b9003a) (w 0x267c12a80570aba 0x2fac04a80c30cce 0x1d8c37284e10d1a 0x14425a879710f2)))))) (q (q (q (q (q (w 0x21241a784e90792 0x8fc3eb80b5101a 0x19f4762871680a3 0xde2184c849133e) (w 0xa41bb898918aa 0x316c5f583ab003a 0xf2404284d50612 0x1f5c424834f09d2)) (q (w 0x255a11fc051047e 0xa44aa812101ca 0x25411f825517d6 0x7c402888490792) (w 0xacc489859c80a3 0x1fc42b888e683e3 0x15f427284cd0192 0x10d465484ba847f))) (q (q (w 0x191432589771286 0xc261c1854a84ab 0x20321bcc4d10f25 0x1aa09bc763026e) (w 0x114c4d8406b878e 0x36841c8437f869e 0x26c20e43ab8e22 0x28c17b43c98572)) (q (w 0x17e44a1803708ba 0xbde248879710f2 0x1fc470c86210df5 0x12464c38a56891b) (w 0x13da270c5530d0d 0x16c41ba445988b2 0x32142bb8d608a4b 0x4c42928c7918fa)))) (q (q (q (w 0x150e0c8828c8a4b 0x2d46aa8171092d 0x48c4cc86851332 0x16d46aa872a8abb) (w 0x4f42ae847712aa 0xfc223bc0b30a4a 0x8de25a8477046e 0x1e0a23bc2830e0d)) (q (w 0xc2c66944b59882 0x8dc2f18d568a4b 0x15764588290846f 0x1cea2b8c40b0e65) (w 0x1c8a2cac17102de 0x4e659886d90272 0x79a2d1c2371cad 0x6ee10882130376))) (q (q (w 0x3a3209bc13710cd 0xa0c53981610276 0x79e11b81230236 0x35bc342813b0195) (w 0x266411b81e701b6 0x16f413c41e78246 0x3982108c1e7080e 0x8dc3b981231332)) (q (w 0x7ca2ddc1231332 0x16ec0bc84a10122 0x8dc0f383fb0422 0xe220f3c1231332) (w 0xd1421f41f3846e 0x72108ca1f06a2 0x11400e41418282 0xd462ed8e56868b))))) (q (q (q (q (w 0x51211dc23b0039 0x218c4aa8b870942 0xfee11b8e57024a 0x79e1fd81e712a9) (w 0xf0c2db80bb0855 0x12bc1938389076e 0x79e11b83fb03ce 0xede22085b10815)) (q (w 0x16c2618207009d 0x129c07e821106da 0x20c21f82ef0996 0x3746b482eb076e) (w 0x48c141837503ce 0x8dc092812d0b46 0xf8422d836680b7 0xedc041832d00b6))) (q (q (w 0x4b41ba81e71ad2 0x168c1418237024a 0x194c097877280b7 0x1ec059856a840f) (w 0x15b462e802500fa 0x81c06e825100b6 0x49409682830bb6 0x962d181e7046e)) (q (w 0x2cc5d880f50b01 0x2fdc06c82f50b6a 0x2edc11b877305ca 0x16e0f380250246) (w 0x2fdc558800d1775 0x945db805b0ee6 0xb9411b812303ce 0x945db82370ee6)))) (q (q (q (w 0x7cc006c12303ce 0x12d40a483ac80b7 0x94006805b095e 0x3772006c123046e) (w 0x2e6c6054025976e 0x5b417a802500b7 0x966e4814d176e 0x5c44318497161d)) (q (w 0x941e1814d1882 0x2432d837a804b 0x1ee320828e8013 0xd941c983390b11) (w 0x27cc2cf808f011a 0x30425f84bb17f2 0x180c4a186b7017e 0x91c147863f12ca))) (q (q (w 0x118415c800f0b72 0x236117801c80fb 0x72047cc130039 0x30d400e40bf8396) (w 0xa4c12383d28183 0x7207ac1911b6a 0xcdc54d41cb9926 0xb5c07880d483cf)) (q (w 0x105c4808a810222 0x16741a68c1f0d7e 0x3bc1f988470afa 0x75206ac09d0582) (w 0xb0423d831f0b96 0x756197867e81e3 0x7203dc07b0cf1 0x22b41fe41f387fa))))))) (q (q (q (q (q (q (w 0x72103c01d06aa 0xff40e54211870a 0x25c40f884348397 0x720f8c8c3129e) (w 0xfcc30a41e183c2 0x2d2c33484f6846f 0xcde0a48e6685cb 0x8ae05a822b0795)) (q (w 0x87219ccc550039 0x58c101421d845e 0x19fc1b1416582ca 0x8b611683ca845f) (w 0x20da0ebc0ad03ad 0x2ba21a6cc6506c6 0x131434543559cea 0x1aec39b4365830e))) (q (q (w 0x2da41ac84d10666 0x13440ce82b71d12 0x2b4199877c856f 0x13445ee4367812a) (w 0xdd61c886fc86db 0xdee1e084990979 0x17cc063c555018d 0x9ca15dc37b0576)) (q (w 0x11741b185c90a66 0x80a139c6870d7e 0x187c27f8195003e 0x86c4c180ab014a) (w 0xef44a08c93021e 0x9cc32685fb1202 0xa2415b801d1bee 0x1db43f284e9020e)))) (q (q (q (w 0x2963f9854f0fe2 0x75c23d832f045d 0x1fcc05287bb10e2 0x25540af877d1ca6) (w 0x2963f187f110c6 0x154c1bb86671801 0x41c6fb822107b2 0x8be1e3876d0fca)) (q (w 0x1df41b381d507b9 0xdb40c187bb10e2 0x1fb41e3822f003a 0x25543f887e3014a) (w 0x164a052c86309a2 0x144c2c280ab046e 0xd8a055c4d10186 0x19f42788b3b083e))) (q (q (w 0x18341e283c11186 0x2ac0878aa10c1e 0x12444c186170d32 0xfc27482a7057a) (w 0x60e10b821b08a2 0xd7c461850f04e1 0x17ac1a386470b0e 0xc644b386970d5e)) (q (w 0x30c16b80ab0b0a 0x16dc3cb84d109d2 0x167c0d783188157 0xf1446186450b3a) (w 0x43c550860f0c1a 0x86c10b81830156 0xdcc2db87570f2e 0xadc00e803f08a2))))) (q (q (q (q (w 0x153c05284e91a9a 0x57c3be84d116a6 0x2c0a055c86312aa 0x191c30784ef05ae) (w 0x2c940c1c2b3065e 0x1df405581d71a9a 0x294431895502be 0x52a052cd3f0bca)) (q (w 0x2ae26883331736 0x1df422880d50e01 0x20dc4aa84750156 0x29643180a51052) (w 0x5b2055c0ad03e1 0xe0c43184c900a6 0x14e6be8955014a 0x141c2c940a58bbe))) (q (q (w 0x356268849d1356 0x294268887d0ce1 0xde2052c86312aa 0x13442c2840108da) (w 0x6be197864682bf 0x11242d641f189de 0xa540ae84cb05fa 0x69436b83e503e2)) (q (w 0x1fc43f687bb10e2 0xacc0f8415d8fba 0x6966a68295164a 0x35340d281830061) (w 0xfcc20680d502ba 0x75c0af85df0b26 0x29426884970efa 0x296029895510c6)))) (q (q (q (w 0xc2437b86331549 0x255402980a50706 0x41c72b80539afa 0x12842c184fc814b) (w 0x41c02980a5024a 0x2242029c86312aa 0x2b12052c363069a 0x44206ac4db09ba)) (q (w 0x1a6c3be40a98152 0x60e362817082bb 0x127424f87b10dc1 0x75e0298b86834b) (w 0x14f40d286dd1111 0x7c6061879a834b 0x8be07d85df10cd 0x160c4ab42379132))) (q (q (w 0x8dc39e85e50942 0x3244aa886303ae 0x2b40ae40c98fe6 0x2c941598a0b012a) (w 0xb6c16b80c91132 0x218c06189550fe6 0x22bc169841c8193 0x8de32884fc82bb)) (q (w 0x2c2c266887d12ad 0x2404540871684e3 0x1df41a782710d2a 0x8bc44985e5046e) (w 0x221444c8b8711da 0x32443181d705c6 0x122c076422f92aa 0x3b675d8c650892)))))) (q (q (q (q (q (w 0x8de1b1848b0611 0x1f5c1598d6302b9 0x32411787f31132 0x1dba0aec83f0193) (w 0x3c4464422f8ca2 0x1df43f88d3f1ca6 0x1b02138c2e3045e 0x10dc2608b0d089a)) (q (w 0x18444b8868f138e 0x1fa428187e50c1e 0x151411f856a84e7 0x93c1c08065081a) (w 0x37c6e18dbd1bfa 0x9cc08887e10052 0x41c23a85df1bbe 0x16cc3f487f10eda))) (q (q (w 0x8bc3be8a550fba 0xdc211fc7eb05c6 0x20c4307837712e2 0x1fa411f801d1926) (w 0x8bc3be8a550fba 0x2211fc2e30186 0x2fac1d8838d0042 0x9c4695823e8013)) (q (w 0x861718107045e 0x22ba117c0fb0fe1 0x128404a8295128a 0x34fc0a28a2d0ce6) (w 0x843f58407045e 0x75c43180c902ba 0x1fc407d8d3e845f 0x177c1398dde847f)))) (q (q (q (w 0x29543ee85b3021a 0x1df411f8d2b05c6 0x75c3f88021045e 0x41c0ae88630192) (w 0xc7a010c0c90b6e 0x1f8c464848d0b96 0x8be24587bb0fe2 0x191445485df0981)) (q (w 0xa5430d84ef0692 0x133411784a10f62 0x3240eb84970b02 0x1eec3f8886302ba) (w 0xbea117c0c30042 0x8fe23d8c1f0b96 0x1df43f887e31ca6 0xfcc07788c884e3))) (q (q (w 0x3be23a84a1090a 0x64c20a85270cdd 0x25943cd8d3d14aa 0x4c32280290cf2) (w 0x1c8427784b9018a 0x9c43f580ef052a 0x30c117877d015a 0x218c0ae84750192)) (q (w 0x75c3f487f10eda 0x4e01088710f76 0x63c2f680651101 0x396c20e82ff0606) (w 0x1db43f280c9115e 0x4c43887bb0fd2 0x32940eb802110c6 0x3242db80210f76))))) (q (q (q (q (w 0x93c0cb86128027 0x2a8a010c29f0546 0x35f2032c10d0186 0x234c46440138026) (w 0x101c51a86d4818b 0xa6435384828193 0x10dc21c844907e6 0x25c420a40ef8942)) (q (w 0x1434004866f0cc2 0xd3c084810b019a 0x2322004c00d0efa 0x2382009c013025e) (w 0x114435186a5000a 0x4e0098d7c800b 0x4a01ec03d0151 0x139433840a980ce))) (q (q (w 0x3362f08b8709a2 0x4262ee895510c6 0x398a032c8db00c9 0x12ec20986870052) (w 0x60c2c0848b084e 0x2a9c04a853d0892 0x1144032415d880e 0x1ae2032c383046e)) (q (w 0x1854545860f0ace 0x60e15c80ad15d2 0x33643185dd0199 0xa1408982d91221) (w 0x57c5a983468227 0x2b4032418f89a2 0x377c0628d6a83af 0xed441c80c59db6)))) (q (q (q (w 0x20e2117c0670212 0x1941bb8cb507fe 0x19c19f8d6b1546 0x224c06181090efa) (w 0x30c117877d015a 0x16dc2de814f12aa 0x8be05a8d57164a 0x23b4537828b11e5)) (q (w 0x19f458580ed0692 0x434307860d0d1e 0x3b6c6ef8d6b02e6 0x2d424b8407099a) (w 0x23b20b9c0670212 0x3b6c6b5802b00ca 0x25c4084877d00ce 0x1df40568b030c1e))) (q (q (w 0x2c946ab895502e6 0x53c05a85bd045e 0x5a60b4836482e7 0x23fa117c191177d) (w 0x9c6022824f8706 0x35aa139c1091d99 0x64c2fa428580ce 0x23b43cb8009078e)) (q (w 0x170c2de800d0efa 0x2c7a004c10b0b6e 0x331400480450f36 0x14a413986cb1bbe) (w 0x42405a842b029e 0x4d406185b700ce 0x3b3a004c1730262 0x41c004801d0caa)))))))) (q (q (q (q (q (q (q (w 0x343be80ad0212 0x5cc08580b50856 0x266ab82dd05b6 0x2d542cf82ad0cb9) (w 0xe5c4a486b703c6 0x19d44bb855715c6 0x10dc00283c7158a 0x3b6c2288a5511da)) (q (w 0x1e5c662827106e6 0x1b2c1428ddf10b6 0x2b429481350262 0x2d4215800d0efa) (w 0x1669f810900ce 0xfc380824f12a9 0x9cc0c881130052 0x1df405681090262))) (q (q (w 0x2405a842b001a 0x170c2db8005003a 0x42e0a781730b7a 0x44c014824f19c5) (w 0x74085891b17c6 0x170c2db8009000a 0x1df421580ad0b7a 0x2d40a78173001a)) (q (w 0xe2a002c109020e 0x12004c3f30916 0x2d465340058bc2 0x99c125410b800a) (w 0x64401d82930522 0x2d6453e40198032 0x22243b780c300fe 0x1943be83b5080e)))) (q (q (q (w 0x42c43189550706 0x1403387f10fc6 0x42c07b87dc8217 0x1fa403387f10fda) (w 0x143dd87e30212 0x44207bcb87016a 0x2404320810d0032 0x1f8c1ed80f68033)) (q (w 0x178c2f08005020e 0x103426a8764800b 0x28543cd883d008a 0x340c42a40458706) (w 0x46a07bc85110b2 0x3b12083c0e50da6 0x41c338410993b6 0x31f44aa8b870bc2))) (q (q (w 0xe84444410b800a 0x25a089c84d06fa 0xf1c632834f01aa 0x19c204bc44f0896) (w 0x26643b740d59332 0x1d3446986f0826b 0x1d7429484050eb2 0x19c3b04173800a)) (q (w 0x218c085875302e6 0x12b20b9c5e1000a 0x23b20c9c6790c82 0x177469f810b018a) (w 0x2e6c3d688a6818b 0x123c23689070236 0x31426885dd177a 0x3160b988630216))))) (q (q (q (q (w 0x42e256896d0721 0x2c945c385e10189 0x2d459240c5816a 0x2b441d18a3082e7) (w 0x78e1c18e2d0a62 0x79a125c2ab0be5 0x1463e41e7869e 0x35ac5ba88c8849f)) (q (w 0xf4406f42679db6 0x93c0a98ddf04ce 0x2840ea4267818a 0xae461b877d097e) (w 0x37c0f1849708c2 0x54c4aa8d6b1192 0x2d41338be909a2 0x17740028863018a))) (q (q (w 0x1c02002cb871a7e 0x12062c8df1b96 0x140c38840058bc2 0x65c00e41d5895a) (w 0x7460e8801c832f 0x72026c1f90099 0x8d400e41e3841a 0x8d611c801c841b)) (q (w 0x72109c2130039 0x8c400e419d833a 0x106020801c8463 0x13a105c20b0039) (w 0x11c00e404f83f2 0x6660cc801c808f 0x72119c2330039 0x7e43684239941e)))) (q (q (q (w 0x9c60fc8a9484cf 0x72139c1f90a09 0x2ebc00e4285934e 0xa660fc8bb28517) (w 0x72151cb790039 0x303400e42ad87d2 0xb5e5b8801c856f 0x7216dcc630039)) (q (w 0x26cc00e42dd9206 0xbfe335801c85fb 0x72184c93d0039 0x35b400e434d9a22) (w 0xd96684801c86bf 0x721b3cbdd0039 0x7e4716436d8ab2 0xde6694801c86e3))) (q (q (w 0x223a1bec1f90e35 0x363400e438583f2 0xe360fc89088717 0x72036c1f900d9) (w 0x2ccc00e43938e16 0xe86575801c872f 0x721d1cb730039 0x1d1c00e43ad914a)) (q (w 0xa5e14b801c8763 0x721dbced90039 0x3ac400e43bd99a6 0xf460fc8b488787) (w 0x721e9ca770039 0x33fc00e405980b2 0x936126801c87b3 0x721edc1f91785)))))) (q (q (q (q (q (w 0x1e6400e4205840a 0xf962bd801c87bb 0x10f21f4c9630039 0x1ca400e43fb83f2) (w 0xffe275801c87fb 0x72202cb510039 0x106c00e440b8bde 0x10566b8801c8827)) (q (w 0x7220bc7310039 0x10c400e441b8d5a 0xa7614e801c883b 0x72080c1010039) (w 0x95c00e44318876 0x10d6288801c84af 0x7210ec21d0039 0x137c00e44298852))) (q (q (w 0x24e049801c8877 0x6ca08bc1170039 0x1cc00e41b383f2 0x1e003801c80e7) (w 0x72182c3050039 0xb400e41c5838a 0x10f6741801c805b 0x35a1e5c3cb0039)) (q (w 0x111400e40d783f2 0x6fe0df801c887f 0x720e9c1f903a5 0x341c00e41bb8376) (w 0x8ae115801c83f3 0x72220c5250039 0x8b400e40218042 0x8b6006877c803b)))) (q (q (q (w 0x23221fec3fd0ce1 0x35ac6ef844588ce 0x23240a380de889b 0x64422641479a7e) (w 0x93c002822d07fa 0x178476d8005028e 0x314a002c14f0bba 0x120a3c00d0246)) (q (w 0x178c0b98955019a 0x140098c7c800b 0x50e0a48142819b 0x21fc0ea896d0755) (w 0x7564a1823682e7 0x35f2127c0050bc9 0x75424a43ab800a 0x26d436382fb0c96))) (q (q (w 0x1e6a0eac2b30e7a 0x10ea1fec04701b6 0x396023879b01ca 0x8fa13cc2790769) (w 0x9e41dac77d0fbe 0x255443182b30fe6 0x28cc198888884f3 0x74e1c182f503a6)) (q (w 0x11432689cd01bd 0x75411b80db0d0e 0x9e42db81d30efa 0x4c431895501ca) (w 0xacc12780cd000a 0x2c444040138756 0x2bb411240458d36 0x11408a80db16b2))))) (q (q (q (q (w 0x25544318135080e 0xacc1da40458fe6 0xa4456689f681cb 0x4560c889651152) (w 0x3343f9804501c9 0x2872022c3ab0566 0x255443182f5080e 0x5340fb855e81cb)) (q (w 0x6f4030805d0a02 0x10420281890346 0x79c06f83bf0476 0x1df419f8051196a) (w 0x3b6c476886301ca 0x37a02ec5b70f2e 0x13bc4e68295004a 0x101c26681150c8a))) (q (q (w 0xacc1448005092e 0xb92072c95510c6 0x259c322841f12ee 0x4d615984ef05f6) (w 0xb540a6818b1bad 0xf1409a829505a6 0x32d40f380df0782 0x3943be833f00a2)) (q (w 0x16dc3cb805d0322 0x3b6c4aa8475008a 0x4c431837311da 0xacc12780cd000a) (w 0xfe2009cd3f0756 0x61c05384190c4a 0x36d421b84330b3a 0x259447586770d6e)))) (q (q (q (w 0xeaa022c63d0c7e 0x35ac69f80130286 0x1462ef875c8027 0x276202ecc2706e9) (w 0x340a053c39108ae 0x6c03787ed02d2 0x80414882d90022 0x23340c8890513fa)) (q (w 0xc7432288a912ca 0xefc2d240118566 0x11c1b6842501be 0x29a037c3ab12aa) (w 0x131c0a240a7869e 0x23b4053877d01aa 0x377c28188c900de 0xeac159895510c6))) (q (q (w 0x884008406f8bbe 0x177c1d588631bbe 0x4c2948edb00de 0xdb45984011819a) (w 0x29c476406f87fa 0xacc28188c900de 0x3b6c4aa83ab1bbe 0x334008822d0026)) (q (w 0x1112037c0130bbe 0x8b476d8ddf0322 0x4c2ef806f0022 0x26ac2a540119ad6) (w 0x19c00840138706 0x121c01480088023 0x30c1c1879b142a 0x1ebc1a340099606))))))) (q (q (q (q (w 0x336021832680df 0x36c24286b509f9 0x2ab206ac1510942 0x123c1fd40db87c6) (w 0x132206fc4d10666 0x48410580e596ce 0x1c00a8c230f5a 0x123c23684e50016)) (q (w 0x134416d835f1102 0x3044272816a800f 0x1e26880070bca 0x11446ef81fb11d9) (w 0x561598d3f0efa 0xeac00a837112a9 0xa2400380df09a2 0x44029886317d2))) (q (q (w 0x11c200acd6b000a 0x1034138817d04be 0x57c0c785930a2e 0x14c5f4800709a2) (w 0x218c00a8955000a 0x220200ac2890022 0x5ac0af8593081a 0xa24008801500a7)) (q (w 0xd042ce401590c6 0x19fc32088c3051a 0x140445940df8d0e 0x63469f41358312) (w 0x14c00283ab002a 0x19c008828910c6 0x5629c81b08023 0x2e1a029c0a50ef9)))) (q (q (w 0xe6423240118022 0x1c641ed406786ae 0xe6401489be814b 0x11941ab87170ec6) (w 0xd1a0a1c289014a 0xd2406d414586a6 0x4600882f881b7 0x22520afc35d13a1)) (q (w 0x148a0c3c40d10ea 0x15220c5c17102de 0x250c076418f800a 0x140548c7c8347) (w 0xb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1523870),(3,74962071826258730031136814),(4,5801351044659167882822575827714079),(5,98967590600851),(6,1761313),(7,1917106),(8,12483739807),(9,1080993118353580239),(10,61149295034321960945753504327458455586),(11,8597119583838905966732),(12,8782565639842110285384908540207126),(14,8671005642624953622574),(16,6789226072424991047726),(18,118208171581585),(21,103367622153040725921095702),(22,1085494515131858990),(24,123707273224246),(27,10551947481160811274251),(30,10551893424771143294983),(32,87420906364974),(34,28409287425890310251487321304264585782441577734191),(35,113810124955694),(36,102816619053134),(38,113259362508847),(39,113260302032943),(40,123705662242846),(41,871584749913124859494865272864),(42,542281211494560396289652293646),(43,842273745968218226),(44,8080525187430506258478),(45,986391134141145239),(46,6937153601552074832615097466617911),(47,299615645461891771489036132384),(50,4766908537161725260207902129643542),(51,1121523315238363278),(52,708186330525489717430808944659),(53,542281209981927381692559122446),(54,8486470661088258187311),(55,8670924591577368240270),(56,842273747042017394),(57,1017927327789506606),(59,511841506800300719987525046715560516452374),(60,463043376061025054576750100511),(61,1544765462205054998),(62,4746383458970722347661785047441430),(66,102816619135090),(69,7932942212246935855218),(70,132503030833198),(71,106115422855214),(73,118210050646062),(75,4103816289599820338179000673535831432927764512),(81,14351814606019314769930),(82,69823399115041719041540143),(83,299612925378793142670347132953),(85,1042382087327481035551121268767),(89,1761395),(90,1581239),(92,15705260215),(93,68173412179993),(94,1121523315909517519),(95,102815948431406),(96,842268248410013742),(98,6937153599133337321810194516820023),(99,8276094665860160089348510792810521),(100,581901340000777810079151997042),(101,123709488103448),(102,8265073695708532564001),(103,31133418915283602346598425),(104,10588994101595125514272),(105,127005874454574),(106,1058469622188335261),(107,7600882804521855770671),(109,1085481320321261639),(111,874053976508912225204654497830),(114,71032915316054894205812850),(118,871575984278145038657843224608),(119,56831271701751985495269591423446990870),(120,309521583406453126157295681561),(121,1116979573369020446),(122,7261870192064704909931283600498710),(123,886440030384621486984829550630),(125,126456119107681),(127,594280739175817689505548591136),(128,69823841746828046554710062),(129,544750443698991235197847158899),(130,16926990841650492131713038),(131,8670956116772075593875),(132,871572356873622988256996229145),(133,36573806464473370882072601),(137,8523382168583600185458),(138,1022603459960624828984276213807),(139,74961924054136761634152494),(140,85222285762590),(143,1117019166056308833),(146,105563720744993),(147,864778000343892001),(148,864776900160266271),(150,105563720646689),(153,8265006138962322653245),(154,1058472913676345383),(155,1008911880251473953),(156,864776900026048537),(159,8634116675671562698867),(160,1085481321059459118),(161,41376907137800733459183478207995576367),(162,1040448076048335047),(163,819742553691799585),(165,1017933926738837618),(167,234),(171,9150598470542459920441),(173,4169428075403597389838),(174,4685798709417993086737063210123295),(175,8634112174271495790734),(176,1277980),(178,166029410197518),(179,247723820377620494),(180,4206335084793312657414),(181,1058472921126355058),(182,1400978),(183,1466514),(184,1859730),(185,4868347819558616503353922579521583),(186,1384594),(187,1417362),(188,1482898),(191,824246153520488512),(193,2454456314850465771467085281697806),(194,1013396781939499038),(195,9150571449494317195378),(197,16375758962),(198,1008911876157349921),(199,16107962554),(201,103669853607938883508887577),(202,10847144912192706764806),(203,100616656707630),(204,127004935774254),(206,127005875298350),(207,39881383673102818053794562020083351599),(208,195611453197918226425913270294),(209,1062218750328093600992308355104),(210,8523409192380924551282),(211,118209782145088),(213,86743637538542289527496718),(214,986406528108871734),(215,97024819964834275916177430),(216,61146921975065661993044060364001869858),(217,71032915266509249379713071),(218,1080969475833340048),(220,12550643867),(221,833264898251276334),(223,716158662750642222),(225,8670960626971792859293),(226,8670956105778502885422),(228,10994736881380184383498),(229,5801351034983334026245465115451414),(230,1916952),(232,129205167022126),(235,4766908537161725260207903673155615),(238,43221496398194943306489878),(240,8855495628299160141870),(241,96768433111086),(242,942104),(245,105562915151929),(246,86446092236693942233718810),(248,1058466322848006171),(249,708172733762614003680923615263),(250,130307833036989),(252,1040437628204556334),(253,279803768576604373966018437152),(258,6899793932026177134622),(259,4766829272729370187430001906024479),(260,69823362131476081516896302),(261,94019452526638),(262,132503030800430),(263,511804786755282129721090455014657052999714),(264,1058448727105191982),(265,93469629595694),(270,8892366574258851520558),(273,86441110935733452277014553),(275,63226280943647),(276,123155906789409),(277,1058472369222688814),(278,704545),(279,13208765029733311635503),(280,106114751733806),(281,97318121644078),(282,132504104607790),(283,871580820129416288927610495008),(284,103915459821614),(285,132503030603822),(286,614090803521236674385374011439),(287,2535600811265664009480567834206240),(293,1012665177384107977171185975321),(294,72844680538322124657705006),(296,102816485187731),(297,102816485367922),(298,794823699591872109683300106262),(299,9150517408498549981230),(300,102816619585650),(301,127243907144476693860114454),(302,102816350888050),(304,819754100241612915),(305,594269252609454745176567570470),(306,279803768244540444497489870862),(307,1035943925054070831),(308,2312442301262406305528384630046738),(311,257522661221303457866307723295),(313,69520134538887692943245359),(314,8670811987840976789619),(315,710640149700285549333606301718),(317,11474419802734741610528),(318,1080963973643952151),(320,864776896872423488),(321,15101255704),(322,1085494517078237230),(325,9799057454),(331,1080966727187955758),(332,1040455772025569327),(333,9150593988386933588118),(334,9150643509287042613294),(336,8523287577596651708530),(337,1040428282355720238),(338,8597025012095827361942),(342,8892141388778313203742),(347,96768432947246),(349,3925101312742167678799194081404364583195639833),(351,11437526309087280939033),(353,34155954825249060334985233),(355,132501755330590),(356,4422040710329475402731867395538966),(358,1008906378532282391),(359,279794095989347741577211330592),(363,8670987648019868377134),(365,1085496717980573742),(366,1058448727910498350),(369,1695927),(371,7121285486749087408273),(377,1916979),(379,71282305685716634040921000708099268631),(380,12215115830),(382,1040432130646196270),(383,7121294495597609680942),(386,72846451511323793389076526),(388,1044962122311065646),(392,1008911880251736097),(395,127008694288498),(399,4464548965583463874585),(400,136904231338017),(403,123158188392481),(404,927847086958428193),(405,10994750418568285085706),(406,1013430326775996573),(407,127247965455200005283831830),(409,1058472920454709362),(410,8302025743848803926161),(411,864744460876259353),(412,1058470170803527726),(415,1117015867252506713),(417,106393737249296278226206736),(418,113809185431598),(421,3579060206902842753046),(422,8375664084310824402990),(424,136902083854369),(426,26296202859673312393682958),(432,59822521789457141373682874577469112358),(433,12987052816778924843040),(434,8080516174183534911534),(435,9150666051479267631150),(436,1040449175492542610),(437,1116979574979878942),(439,66196584740194986375766131),(444,1085468126920122414),(445,12987070831176561827872),(446,1053945129088532527),(447,255044967754003262176997089294),(448,113260302057487),(450,1053945127477592111),(451,11437274089914821189654),(452,123158188490785),(453,720663361889640494),(454,1035928531555762223),(456,12618117929805699014681),(457,810742502202130478),(459,1058449279075696686),(461,1008923978100318286),(462,129207784546474),(463,1013409975407730711),(464,1058448728715903022),(465,8670987630975223283758),(466,1917109),(467,1080969473349263407),(470,571992983282032842037309366318),(471,100948589850123809736286222),(472,6973711529760827613230),(473,1085494518957351078),(475,1062978719843835950),(476,1085491219147604110),(478,1058449279075876910),(481,8486322025807008301102),(484,36572035410388216220696601),(485,8671005642625155178542),(486,124258908258418),(487,8892393607402762928297),(488,8634062628076712517679),(489,1085494515199189038),(490,846779546632380530),(491,41210611604507597074156980532410581022),(492,1040432681274720302),(493,8523413693780991590447),(494,1085466478256726062),(495,100949475365900790123454481),(498,1058448727440736302),(499,132505379938449),(500,1040455770146414638),(502,8892344068353730928655),(504,1785880),(506,2271889873847502041422045460684834),(507,284755528844462396549617623062),(511,8486434619096227373102),(512,120410819158130),(513,581898015048859899945064489075),(515,120410953375858),(516,71946777681972486200700469567958466566),(517,1058448727104962606),(519,8338910223695174844530),(520,70730241085243671794827379),(521,8523220006007638736942),(522,1080993118353317934),(523,8671005648673207074862),(525,71031476294351467270324270),(526,8523238035799512604718),(528,66498041368780108440174737),(529,510068777055412806015280078865),(532,8670951612624504242222),(533,12214255649),(534,16107331696),(536,136351992184878),(538,1085496714423746606),(542,8671005645374336647214),(543,8523220008206661992494),(544,8670839012187721408558),(556,117270269065098162682298440),(558,12987052816778052313120),(559,842266599142613106),(561,8486470661086043594866),(562,1121523315238363340),(563,36574175471421784959795225),(564,2515308503280075556285756197109812),(565,75264155630656302309892268),(566,1058472916428152946),(567,1117016964952383602),(569,20106845326120700079711506580979965986),(571,14429192216),(573,37783396393906147640672288),(574,96722920708922994317451296),(576,129207314800786),(583,8671010164365583343730),(585,119857237205085),(586,123159933321309),(594,1053968770467029063),(596,12987070831177367224352),(597,968374537145376934),(598,93696215596118192817561625),(599,123158187483160),(600,1080963973643771961),(603,886437612163876186140134916160),(604,299607786041985620508739362830),(610,1841990940500246534),(615,15705333875),(616,129208120270962),(617,15705358563),(618,15436898419),(619,15200626076827051622417),(620,932344090925940851),(624,7159938197743712403565036066562062),(625,1116998271308333089),(626,1117016967099867250),(627,29319661219454987001913369),(631,11806461178467179749408),(637,8560329705973257412745),(638,15772426386),(645,13208413748962376736809),(650,9187564043223227007144),(653,12885844032),(655,72544220164526320643596403),(656,1062978720179241074),(657,134155586650226),(661,1017933926738870386),(667,222846737750257574251306500102),(669,36572404390318332344320032),(670,127008090284239),(671,765690009562390577),(672,13429788191944845393964),(673,11437445227251558137903),(675,117659959279639),(678,131957301805228),(680,8265136746105329164432),(682,15052993577442018426905),(686,1364621477110136854),(688,1966192),(695,134705409581170),(696,1098996516981465202),(697,124808731189362),(698,8855365002463449587776),(699,12550824050),(700,846779544954364018),(703,255035295166715121084143968278),(704,990912328974418034),(705,990912325082046578),(706,1017933926604423282),(709,240186966941230172021448769553),(710,11142189240628413808657),(711,1117016966630621298),(712,842273746773524594),(714,136351522635890),(723,136349240467543),(724,8670956108524597166144),(725,1058472920589369458),(732,1917043),(735,1917146),(746,124259109585010),(756,4464580488031405129753),(757,14315123789751604543522),(758,2312442300355490579888528234397714),(761,15089887040847405711394),(763,279807093454649707523289243680),(764,3514655),(765,3547439),(766,23878019120503932116525078),(768,3449113),(773,869297544567668850),(774,3383583),(777,98968060395688),(778,26599578134303431016497166),(780,14647165183078376472610),(783,3186983),(785,3186987),(788,8523382168583801094294),(789,10551974489564368805902),(791,3481903),(796,842273747646120104),(800,3547447),(806,3547457),(809,10604396574),(811,869297544567799922),(812,6899906535768945041562),(815,96718234826095207838384153),(818,869297544366366874),(822,986399381619105906),(824,16108052626),(827,3514711),(833,100949475365906288218857546),(836,842274297670320242),(839,3449191),(840,136355885252793),(845,986406526230118514),(848,16644194424),(852,1917074),(853,132504037343265),(856,14508844018487257410486286),(857,711654512695975969),(862,65893098771575330949005467),(866,1040449725315375251),(868,98967590625448),(870,1080993118353334442),(873,1058466322848080019),(879,14630912016),(883,1785971),(884,1121520564580032626),(885,106394622693045905440645152),(890,1196056),(897,117659958239255),(903,134705007009907),(905,8080516178031825715357),(915,1013410532143898771),(922,54103894787536067051593742),(924,9150602976892477169778),(925,1117016964482875506),(928,15705161806),(929,71032952232058840738758770),(947,1099002566443196530),(949,12215009334),(953,12886097984),(955,6973711533059362496566),(958,1753174),(959,123155772309537),(960,14630928474),(962,846779546565165170),(963,119861063303371),(964,1121524412870746278),(965,98967590600871),(967,8486322008206566809616),(968,1098993770350174322),(970,24181431311140196295327758),(973,1058466322848104590),(979,255039526407083772286255489046),(980,136355549470817),(981,824246153520504977),(985,986407080079573106),(988,8296297847301297351307029624668192),(993,8485749997727039873047),(1024,1017916332539568242),(1039,1017933924859535474),(1050,134150553231474),(1053,8043744286519219970071),(1057,16644497554),(1067,106390084357094681826557981),(1073,1523827),(1078,871584749322576784880501506073),(1081,72544220132991775053922418),(1083,124806650757288),(1088,16644194418),(1093,72544220164525770350887084),(1099,842273747041992818),(1102,6936818044912748806259),(1105,115462613713011),(1107,1058472920119394418),(1108,3383655),(1109,1917111),(1113,1058473471284396146),(1114,9150621011627119288416),(1115,19647258394225192691089440),(1117,103366643605651),(1118,1121523315976560841),(1119,19647110820264355939172366),(1121,3449209),(1122,846779546565034098),(1126,3383599),(1127,34154552733070276633559054),(1128,36573843403009611417452576),(1129,299615645461932311582196629529),(1130,6899902032168378056819),(1134,93469830922286),(1135,12618009843415447429145),(1138,8080637785666051260531),(1140,1017931725836279922),(1143,8338910223695779127410),(1144,1098998718152204402),(1145,1058466873409683663),(1148,950359589014364275),(1149,869282149592907921),(1152,3547423),(1155,8671010163818981802098),(1157,136354475245657),(1158,103366643630194),(1159,11806425149669892284448),(1162,8634062633025789968498),(1167,981884780364947479),(1168,990912328638914707),(1169,1085496717980688557),(1170,1008911880251637793),(1176,123617277192009961460531234),(1178,36574175493949131160223792),(1183,19647258394216945615552526),(1185,3514721),(1188,3481935),(1189,3514703),(1191,3449143),(1194,1786042),(1195,1196156),(1196,539769061058762446553242501160),(1202,3383607),(1203,36574286084320138514333728),(1204,2629943),(1205,19647073926779507122053142),(1206,2810167),(1208,3449175),(1209,2810143),(1210,26599578080260235488083990),(1211,3383639),(1220,986391133402873998),(1221,7084391984306607366177),(1222,986391685037818015),(1226,57128054056024804384047118),(1230,14362239062),(1231,3383631),(1233,986403780672577695),(1240,26599578080260235488075790),(1243,1058452027854921882),(1244,1053928081825734717),(1245,19647110820264355939139598),(1247,2398324453952106733582),(1248,23878056036510077672480790),(1251,3481969),(1252,824246703410593939),(1257,1053962723422486682),(1258,1035947773276839975),(1262,102816753819802),(1265,13872496542762679066649),(1266,1400686012351053880),(1268,842268247806033966),(1270,990912328639144095),(1274,87421510336535),(1275,13208332681418425950255),(1276,31435871654542306642878486),(1277,1058466322848465038),(1279,102816485294234),(1281,1008906378532102201),(1282,986406529451647123),(1284,279794095952431733781381193750),(1286,990912328639144083),(1289,15704965174),(1291,1035914782559445025),(1292,103366643867802),(1294,1035946125889749142),(1298,13577366650333239574576),(1299,436899197472727065),(1307,120410617782426),(1308,986406526565638286),(1312,11142342363015744405542),(1313,12214755382),(1317,1013431422864801934),(1320,124806851977367),(1323,127005942538286),(1327,869297544030929050),(1328,1035858154019414040),(1335,1058466322915647686),(1338,12986944727638752886809),(1341,11437373169657520209951),(1347,127007620407462),(1350,11806479192865420607517),(1351,986391685037965471),(1353,71032767710572707816292511),(1355,34155733486843123370377230),(1357,29319698144468883111936022),(1361,542278793642921171429886263318),(1364,1013413832088191132),(1369,986376289995956366),(1372,136355885252797),(1374,29319698112943136233275424),(1380,1085494518957400233),(1383,819754099772031030),(1385,12214558774),(1392,1085496717980852429),(1393,29319845722928921377816598),(1394,14631223350),(1395,66196621656182437750923407),(1396,10551929453568162258958),(1398,4612122915974116999197),(1399,1360181098931675150),(1402,136351656190009),(1406,10604142622),(1409,10551929453568162258970),(1410,986394433816969373),(1411,1013430326238896275),(1413,13208413754460270772294),(1417,116010826260627),(1419,103916131229846),(1420,1121531011819782294),(1427,36573843362462369485094944),(1430,132503365746742),(1432,85771571175457),(1440,11806353092076122865689),(1451,15503441950),(1471,103366643761299),(1477,842273746773524627),(1480,571996609764109550677863374870),(1485,1466519),(1488,864795044317896860),(1490,136352328237113),(1498,15200626076826045120544),(1499,968376734960574611),(1506,1058470171944542378),(1508,11031603344631304355874),(1509,8855495625552529277082),(1510,8855495625550381531290),(1514,986404327542382734),(1516,100952906554882888905129998),(1519,12349530278),(1521,8486511180284925698087),(1524,1058472916629209118),(1526,119859653353536),(1527,34155733468823776722681870),(1530,8634062628074900676755),(1534,1085496717980573866),(1535,26296202859679909463449614),(1536,12322934001327489499150),(1537,8855365002462174257199),(1538,279805884750272098667825020966),(1539,7600923336362504347663),(1541,986391134678106271),(1544,136355549864082),(1547,136354475982937),(1549,864790096045736000),(1551,36574286124867380446691360),(1555,8486466157489234174016),(1564,1008893738108059706),(1565,1117012560865607769),(1566,16711123008),(1570,118209782210706),(1571,986391685037899935),(1574,846779545021571226),(1575,8486321976872633163830),(1577,7896026206651471315090),(1581,100949106403997718168330257),(1583,986399381686542483),(1586,12987016787981905813536),(1587,124807120396443),(1588,8265010643666361106462),(1591,819741997962567710),(1593,103916131229862),(1595,1008926173902381086),(1602,14631026718),(1606,255041945181199821217651351566),(1607,127004197232670),(1608,195611453197918226425913270297),(1609,10551893420373096783894),(1613,1008921775722152029),(1614,7600878300365559554063),(1615,16644784248),(1616,1008893188419584033),(1623,927820696397815889),(1624,16644915320),(1625,12986944727088460570656),(1626,1035941172315086919),(1627,2398328957001978265617),(1634,1117019159747502185),(1635,1080987069696835665),(1636,123155906691105),(1637,1080993118353195178),(1640,1116991675178483832),(1642,981871590655615127),(1646,2292152473388800892537029227970585),(1649,8265069173412978876431),(1656,990912328102273181),(1669,8486430102296889712670),(1681,8486430115490425069607),(1683,8855364983772758269967),(1688,38219483530618670629929661365341126678),(1689,9150620988537844391975),(1691,100616790859927),(1692,279803768724178321057532600345),(1694,11437373169657520111647),(1697,15705309280),(1698,15034171488),(1699,1058466322915647559),(1703,11806425149670160719904),(1705,26296534901072137126412313),(1706,106115422740637),(1707,1835104),(1708,129207784317098),(1709,128655746375744),(1712,986394433817034909),(1713,68173412163607),(1715,4868332964280764831693917704011823),(1723,15705047104),(1735,1058466873409659027),(1742,1035883995227152407),(1746,14631305280),(1748,15827815375333176762400),(1749,279803768576604364068803043350),(1750,7084391996402779259034),(1751,14206428078128464511811598),(1752,26296202859679909463449626),(1753,279803768576604378913216659487),(1756,26296534923593984359268377),(1757,13825368142),(1760,86441406191725022686732313),(1776,1008909131405549664),(1777,299601136580988802734108131342),(1778,16108044400),(1780,16107913328),(1781,6973711525362110013470),(1782,9150512907648506642489),(1783,85766269313055),(1789,15704768542),(1793,15436824678),(1794,119858982264886),(1801,15033327712),(1807,123159932985440),(1810,117656066465881),(1813,255042247670909137507758366745),(1817,1008886585242165273),(1821,12550856883),(1824,1008923972597653593),(1826,16107069552),(1827,16643981427),(1832,279803768576640410460558196758),(1835,123158188507169),(1836,2398324455051618361358),(1837,16926990787607296603275286),(1838,11806425149670160793647),(1839,11807033199941621514272),(1842,96718677764131256539545629),(1844,4464630027627306311705),(1847,8855473083357954695207),(1849,279803768724178326555627741209),(1862,968379483672469568),(1863,1400667868462891030),(1868,864791189852258327),(1871,2398324453952576544793),(1872,11843201539279130247199),(1877,96722736381093845670412320),(1881,34154552728566677006180377),(1882,279800745413397015364444094489),(1884,12987016787981905428497),(1885,12987016787981637378080),(1890,12986944724889504055321),(1892,299615645461810701747874029590),(1895,1035951070201561121),(1897,1080969472007086127),(1898,119860592877646),(1899,14631419982),(1905,12618009843414642122777),(1907,12013887643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546780 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c00881871101 0x63c2ed8005800a 0x134559401192aa 0x38cc0bf40a982a2) (w 0xc9c25783890f56 0x2cc409c86fc82a3 0x31e1bd80c68273 0x23920bfce33095d)) (q (w 0x20320c3c48904ce 0x63e40587fd10ae 0x442ec800512a9 0x1052008c2d1000b) (w 0xce20dec00509aa 0x141c1866d02e2 0x141c1833909aa 0x756205800483a7))) (q (q (w 0x6f40ea80e90ce1 0x4ac10241bd800a 0x2c14002412b8d66 0x4ae095800483cf) (w 0x27fc17788f913a5 0x94c00241f7800a 0x93e1838004844b 0x12129c30d0009)) (q (w 0x74400241cf839e 0x97e2bb800483a3 0x12074c0e90009 0x39c00240e181c2) (w 0x99e170800481cf 0x1206cc0d90009 0xc2c00240e381c6 0x37606e800484e3)))) (q (q (q (w 0x1213cc2e90009 0xbac002429585da 0xb4e177800485a3 0x120e4c0110391) (w 0x2fc002425984b2 0x97612e8004817f 0x1216ac2df0009 0x2a4c00242d9861e)) (q (w 0xb862c8800485bf 0x12139c2730009 0x26dc00242e58cda 0xbae506800485d3) (w 0x12176c45f0009 0x2f3400242ef96fe 0xbee374800485eb 0x12183cc470009))) (q (q (w 0x3134002430b9716 0xc3e0088c38861b 0x12193ca5f0009 0xb7400242d785ae) (w 0x306060800485bb 0x12198cbb70009 0x1ce4002434193ba 0xd4e31c8004868f)) (q (w 0x121abc6590009 0x1d9c002435d9176 0xdb63c2800486bf 0x121b8c6890009) (w 0x317c00242ff85fe 0xdd63c8800486e7 0x121bdcc690009 0xd3400243999002))))) (q (q (q (q (w 0x9461288004869b 0x121d5c81f0009 0x4429b436586ca 0xf064f48004876b) (w 0x121e2cde10009 0xb9c00243f99bd6 0xfee4c5800485cf 0x121feca190009)) (q (w 0x36b4002440598ce 0x10366aa80048817 0x121bec37d0009 0x33c40024385870a) (w 0x107e44b80048833 0x12212c89d0009 0xe840024397872e 0x10ce4f680048743))) (q (q (w 0x121d1c3a30009 0x2634002443b8e26 0xec61d88004888b 0x12226c6650009) (w 0xa5c002445b8eee 0xede1db8004852f 0x121dec3bd0009 0xf44002445f918a)) (q (w 0x11c6755800487a3 0x12047c08f0009 0x4403b44839c76 0x12264d1800480ef) (w 0x12024c0490009 0x934002405980b2 0x15e02b8004849b 0x17b2246c8d50009)))) (q (q (q (w 0xce400244918022 0x125e49180048673 0x1224cca8f0009 0x814002407980f2) (w 0xa861508004840b 0x1224fc8e90009 0xf9400244a791e2 0x12d6305800487cb)) (q (w 0x1225ec6570009 0x105400242a5854a 0x105e20b8004882b 0x1225fcd610009) (w 0x1e24002441b8836 0x130e47780048983 0x1220ec41d0009 0x11bc002429d853a))) (q (q (w 0x406080800488df 0x12263c9ff0009 0x10c4002436f86de 0x95e12b80048863) (w 0x12264cc0b0009 0x4419541038206 0x87610e80048657 0x12214c4290009)) (q (w 0xcb400244cb921a 0x22e0458004865b 0x12049c0930009 0x8240024117822e) (w 0x70e0e180048413 0x12039c0730009 0x71400241e183c2 0x6e60dc8004838b)))))) (q (q (q (q (q (w 0x12038c0710009 0x262400244dd940a 0x10f621e800489bf 0x1022108c2110009) (w 0x4cc00244098022 0x7ce0f980048267 0x1213ac2750009 0xf540024085810a)) (q (w 0x13ae2bc800487ab 0x120e5c1cb0009 0x1104002405b80b6 0x1610380048883) (w 0x62103c01104d1 0x23741c940118022 0x30626380c10033 0x134c134c3ab02d9))) (q (q (w 0x6f60de814e8757 0x65e165819717bd 0x16e2165c1d1001d 0x13de12f84f183a2) (w 0x156c02c42cb8596 0x13541db827905a6 0x3f407c806289ff 0x106a07ec5e10626)) (q (w 0x3f41f384a30bc2 0x2c17581e3036e 0x131c025808907ba 0x3f61088397091a) (w 0x13fc07e855b06c9 0x6f410e84d5076e 0x1d2207ec1d30596 0x240418d87bd1606)))) (q (q (q (w 0x5e418941b78c9a 0x3a402c823507cf 0x16613c82d301c2 0x89412e83dd056d) (w 0x6f410e80fd00b2 0xa46f140598596 0x641568c1b159e 0x661068235042a)) (q (w 0x184a07ec0590b71 0x3c112825d02ea 0x6f410e805901fa 0xe840e2824c80b3) (w 0xf9c13c40fd83a2 0x3a41b2808d06a6 0x7441bc843b01fa 0x6f407ec8ab016a))) (q (q (w 0x6f6373805980b2 0x71602c81d10b7d 0x876176816f05a5 0x16411ac6710b7d) (w 0x7160de81c505da 0x744156cee7001d 0x97c13c4353838a 0x183424984d686f3)) (q (w 0xd1408784050dbe 0x105c6f48c850052 0x179406185bf082a 0x3a1eec059038a) (w 0x9c4114426784ce 0xf74373837907f6 0xd4e0e2805906a6 0x118c249867d00a5))))) (q (q (q (q (w 0xadc220860d00fe 0x21dc0148231021e 0x30c25e822b082e 0x32142f282d703a2) (w 0x6f41a981c500b2 0xfc2029c0590b7e 0x14c03fcc850262 0x3352029cd5700b2)) (q (w 0x2c642b841c5880a 0x74410e8671010e 0x1b7c2498eb88457 0x25621a9c345080a) (w 0x112c5da831b0606 0xd4c13b853f089e 0xabc15486450cfa 0x1fec58180050c1a))) (q (q (w 0x7443e2885b1076 0xfc2157c77d0186 0x8ac3be82af144e 0x8740e28de9190a) (w 0x177402c81d1082a 0x1642df8053037a 0xabe04d83f08457 0x714181c4630ce1)) (q (w 0xbb43384353882a 0x8ac373835303a2 0x25c75d435380b2 0x11e43414097904e) (w 0x25c2da883918ca 0x252433e8de91c06 0x7cc308860d138e 0x16457283530efa)))) (q (q (q (w 0x84204bc5290456 0x43408880c30052 0x321404b85be821b 0x3514029832100b2) (w 0x358c086405380b2 0xacc23886450c1a 0x247c0864097901a 0xacc23886450c1a)) (q (w 0x8ae3e285e10ff6 0x16d43eb85e1012d 0x95c02c80530456 0x176402c8c8503a2) (w 0x504492409780a6 0x74402980970bc2 0x50626a82d6812f 0xbdc05184590975))) (q (q (w 0x43401b845d1966 0x1914325860d1286 0x226440682b308e2 0x1e5c42d88791072) (w 0x118c3c040378fae 0x1df4306810d012a 0xacc23880050c8a 0x16d43e288590ff6)) (q (w 0x17840a08c85006e 0x351402c8053012e 0x1602980590bb2 0xc4416b840503a9) (w 0x25c0a085e1000a 0x5ba002c05300b2 0x16fa01bc27905de 0x95a002c059000a))))))) (q (q (q (q (q (q (w 0x14e0e882d701f6 0x135402980591c3d 0xc12029c00500b2 0xdd413f86910f0e) (w 0x220466a8087053e 0xdb403883a90bca 0x14c0248259083e 0x1405a805903a2)) (q (w 0x14e00280590172 0x2f7a043c5d90829 0x2fc10586c9058a 0xa429f4097832e) (w 0x1fec051c10f0636 0x193448085b50ea2 0xbc424a8c650d0e 0xdb403880850186))) (q (q (w 0x12405a81d10742 0x16fc2ec829704b2 0x1402981bd00b2 0x212c2da808480a7) (w 0x140de805900a6 0x1600280b51cae 0x46c2f080f90835 0x23e4040854d1242)) (q (w 0xedc1cb848d098e 0x7441d183a1073a 0x1426a85b901ce 0x97c00740538dce) (w 0x14c07381d500b3 0x11c21e40f9800a 0x7540718429000a 0x14e07c8053000a)))) (q (q (q (w 0x16fa086cee7081d 0x355a029c0f900a6 0x3e602980fd0f52 0xc3c07ec4830741) (w 0x1407c811f0172 0x1764665405380a6 0x7440ea84d50746 0x53c00280e700a6)) (q (w 0x11c108815e8173 0x5040ea40f98126 0x2e400285bf01f2 0x38c2ec8234823f) (w 0x2e40028053023e 0x14e12f840e800b 0x1ca05ccd370241 0x23e4196407389aa))) (q (q (w 0x109416983a31552 0x1427881f7098e 0x1212039c07309aa 0x87208fc49d0802) (w 0x57e0e981418756 0x1ce03981d50281 0x26c20a0cab90a45 0x177c20a41bd88ae)) (q (w 0x178c00241f789aa 0x8d62ef80048457 0x37b213fc0730dcd 0x190469e8409007a) (w 0xb540a0403d815a 0x16fc13f81d48283 0x35641b2407380e6 0x13c42dc827f89aa))))) (q (q (q (q (w 0x7dc00242ef80e6 0xbbe17786e685ef 0x30c08780290879 0x8c435e430580e6) (w 0x6d41894231897a 0xd140f781b90462 0x13b40c482dd03c6 0x1a3c7018de90a06)) (q (w 0xbbc03983050c1e 0x13340e8825703a6 0x32140e88037082a 0xde00285df03a6) (w 0x6d601b82ad00e5 0x3a4133816f04f1 0x16fc01b81b500e6 0x8cc3094037806e))) (q (q (w 0x309c25b401d803a 0x6dc34a831b1016 0x3a4338416f8efa 0x118a0dbc073036b) (w 0xb5c0e882b7038a 0x71423180ea83a7 0xbbc03982d7080a 0xc4a075c1b7006e)) (q (w 0xadc1e180dd02fa 0x7160e883cb077a 0x36c436f83df1bd9 0x9e41238225003a) (w 0x1914701816f05e2 0x7cc308860d1292 0x8542b0877d03a2 0x8ac0e28ae5190a)))) (q (q (q (w 0x6dc16b84cd01d6 0xdc17780730186 0xab400ec0050bbe 0xf240e6403780e6) (w 0x9e41238cb11426 0x7401b80c304ce 0x7600e8dfb00e6 0x9fc1cb85df0d99)) (q (w 0xde0e8800509aa 0x492039c2f703a9 0x8d420a85e3080a 0x76039801d000a) (w 0x16e2075c2330259 0x11bc440416f803a 0x5bc00e84d3036f 0x16e200ec0050bb6))) (q (q (w 0x1aa201bc6e7006e 0x28437a416f97ea 0x91c03d8390838b 0x3c65884a5039a) (w 0x13940b78157038a 0x57c0ea84d305f2 0x24c3be800501ce 0xf9203dc037003a)) (q (w 0x4341ff4157808e 0x3e4071815709a6 0x1ec01b801d0126 0xb5c071817081f3) (w 0x1ec01b801d03aa 0x1ec2df401d81f2 0x174405401d803a 0x1761d0800e806f)))))) (q (q (q (q (q (w 0x7600285db0039 0x141d481f70091 0x7ac45f407b803a 0x854094808719a2) (w 0x5dc0bc81750ee6 0xd94329838102e2 0x7405a80e101d2 0x1cc061807b03a2)) (q (w 0x193448080a2810f 0x1fec42c8b0b0d2a 0x321470185b5069e 0xbc402480b50efa) (w 0xb22051c08506da 0x16d43fd88590582 0xa0c1a68021012a 0x21405181d303de))) (q (q (w 0xdb42ed812505e2 0xb5c26684d5080a 0x1405a8297010e 0x30c03d81d1003a) (w 0x8600285df00e6 0x8601088ab0039 0x1ce1d882d90489 0x5b4090820b0615)) (q (w 0xb4c010801d1a6e 0x1b9a03dc01d0906 0x38c421408781ce 0x176c010801d00f6) (w 0x94c3c54005800a 0x13dc02e401d85b2 0x1234047800a8043 0x1ee00281f9098e)))) (q (q (q (w 0x131c26c40a38042 0x1f5c1aa876281f3 0x111c3be8ba50b62 0x7bc0f1818909ea) (w 0xe5c10880290016 0x123404084c711f2 0x17401080a3082a 0x8cc151410d800a)) (q (w 0x3e4025810d0253 0x8402e80050422 0xb6409340f98b72 0x304246800b068a) (w 0x3e40518295098e 0x9d4092410d8042 0x49e20a84c710ee 0x35dc16c8def0409))) (q (q (w 0x304246800b0096 0x4340938295098e 0x43607c80a30042 0x434075c0eb0545) (w 0x8400280a301f2 0x284c08281cc8147 0x7841238ba51bf6 0x304193802900ba)) (q (w 0x3e60518021000a 0x184c1f4856f0315 0x17411282ed01f2 0x3e600280210146) (w 0x4160fc832305fd 0x49416c80eb0c25 0x89414a80f9020a 0x1402e80210146))))) (q (q (q (q (w 0x17675083188043 0x1df428d84b907ad 0x111c1888c9b1486 0x10d416d85df09ea) (w 0x204178861304ea 0x123403d80290112 0x8441d08397098e 0x1401083d3053a)) (q (w 0x77460d402189e2 0x94c05682150426 0xb641d8801d07f2 0xd5200ec2f108b6) (w 0x842dc40a38566 0x3ae0fa855e8043 0x87401081d100b1 0x74415680218042))) (q (q (w 0xd8c09984ee80b3 0x1834322867d031e 0x350a07ccc9f1606 0x4940b085e30256) (w 0x3a40b88338821b 0x49e01086e70706 0x4ae0748c110009 0xa2a099c6e70042)) (q (w 0x3a41b2823b0096 0x49c02c81330042 0x5dc00c41278dce 0x30c074836502f2) (w 0x49e09385b88033 0x9e2099c3fb0789 0x12f404781050c26 0x16fa047c00503f2)))) (q (q (q (w 0x140f080210256 0x356415b4105824e 0x4ae002846d09a2 0x12541eb80f915c9) (w 0x374178877d02c2 0x6444083790d8a 0x177c04780c304ae 0x1640938005020a)) (q (w 0xd942df40198042 0x8402c81270256 0x12c1d2839281bb 0xf4c06e823b011a) (w 0x49c00281050256 0x6600c802100b2 0x4ac00c81330219 0x49c04781050bbe))) (q (q (w 0x40200cc02100b2 0xd9c26781d10906 0x20d2010c0050032 0xd640b6833d1572) (w 0x117c1a086c90542 0x1241d4837105c2 0x67412c84ab017e 0x8426888aa80b3)) (q (w 0x86002801906ce 0xa94639835d02f1 0x133c56484f90d92 0x840ce81d1017e) (w 0xeca06ec0050032 0x93404683d9069a 0x840ce80dd03c6 0x5b2010c0050032)))))))) (q (q (q (q (q (q (q (w 0xd1c08080590826 0x64010825914ae 0x2ffc3b14019800a 0x16bc15385b10fae) (w 0xeb425984f3084e 0x10540948613003a 0x1df426c89d30096 0x121451b86290e1e)) (q (w 0x20412388f90052 0xb4c14a80c10bb6 0x6403d84c7091a 0x7637384f1000a) (w 0x10940bb85dd0625 0x6437380e101d2 0x5e2010c01d09e2 0x7401086e701d2))) (q (q (w 0x642ee8350803b 0x7840a7401d803a 0x642ec8005003a 0xe5c1ab8ba0803b) (w 0xc22010c0b50742 0x78c01084cf0982 0x6ec04b841f032e 0x640ce8bdf058a)) (q (w 0x6e4010c01d000a 0x46420e86528097 0x30c0258125117e 0xa9c06980b50042) (w 0x25c0f182150052 0x645ef82c50376 0x66002801d033a 0x76165807b011d)))) (q (q (q (w 0x5ec0df80730529 0x11c11c82948043 0x16629d851a8097 0x7bc12381e30312) (w 0x10941d082f905e2 0xb2c0498209053a 0x16e40028019003a 0xe845988d7680e7)) (q (w 0x48c1c5811b1736 0x24c104802100e6 0x6400282cb003a 0x741768c10803b) (w 0xe9200ec0050596 0x740c0811703c2 0x5da00ec019000a 0x3042010c01901c6))) (q (q (w 0x64002801d01c6 0x20e2039c5dd003b 0x1b9c2d8886700aa 0x23e40148041198e) (w 0x12c1d082110bb6 0x24c1048181017e 0x10602083c08097 0x8400e804b0b71)) (q (w 0x1400c80930412 0xa5416c8138803b 0x840398041003a 0x24c0028209017e) (w 0xb54007401d8032 0x1400e81e10996 0x16fa025c01d043a 0x12c00e80e703c2))))) (q (q (q (q (w 0x178400ec0050032 0xbc412380588097 0x60421283a105f2 0x2fc04681e30312) (w 0x10c42dc80930412 0xb64598851a80ab 0x17640258055052a 0x82405f80210082)) (q (w 0x7400c8093000a 0x2a1c07584ea8083 0x11c1ac816d0676 0xb428c820d050a) (w 0x24c05f86c90332 0x1042ec85e1000e 0xb600e8019000a 0xb42ca80e305d9))) (q (q (w 0x7402085d90032 0x17642f08007074a 0x64002801d0082 0x3f4023813e800f) (w 0x82405f802105fa 0x1c0ce80190126 0xea41b4401d800a 0x67400e8049087e)) (q (w 0x1400c8093000e 0x135400986e6800b 0x36cc41c40078b72 0x16c4722886708a2) (w 0xddc0598e47133a 0x762d88ca08033 0x7400c8bcb0dcd 0x1455484d506f6)))) (q (q (q (w 0x760e780070033 0x1f5c44284230dd9 0x2cc4ce85b11c8a 0xb44226801c8043) (w 0x32d200ec5b904c2 0x151c11e8ae30b62 0x28741df877d182e 0x23e42f1848b00c2)) (q (w 0x11341ae81030382 0x13c138815905ce 0x840e7800b0482 0x840e780188043) (w 0x660028007003a 0x1d8c44280cf1071 0x1df411e85b103ca 0x109c19e835b0886))) (q (q (w 0x1b9c1758a370966 0xb4447c835d0042 0x1400380190bc6 0x1e2ee85b9003a) (w 0x16e400384d505e9 0x1f5c2a18884800f 0x20e4159826e8033 0x1d8c442880d198a)) (q (w 0x26742d88e450fae 0x7600980b31c8e 0x7e011801f0f29 0x1354373801d0b71) (w 0x860038005003b 0x8e0ef8bc90655 0x221441c80ad0f4d 0x4c3eb8ed30ec6)))))) (q (q (q (q (q (w 0x1b9c059899d0b62 0x1c00285b909aa 0x1062ed8136805b 0x1c010802d0b62) (w 0xfb41f18342800f 0x1e6c010c3bb077e 0x2f62016c029000a 0x18440e38949178a)) (q (w 0x2b40c88ae91b5e 0x20340518e46808f 0x12e2d880b3133a 0xa401f879b1071) (w 0x16e437380050096 0x12e2f085d90b62 0x16c444280050322 0x1c2d88a430ec6))) (q (q (w 0x16c405d81e4800f 0x1e003804f8856 0x2b40e385fd1071 0x2cc4ce84c70026) (w 0x12c2d885b90dce 0x1c2d888850322 0x16c43b1800509aa 0x1aaa003c5b10fae)) (q (w 0x3012025c0070bc2 0x331441c83770322 0x355c28f8bcb110a 0x178c37385b11c8a) (w 0x7202ac4d50bba 0x3402a85b10082 0x12c003842b045a 0x10e2003c5b9000a)))) (q (q (q (w 0xa4023401d81ea 0x32d453789fb077e 0xa4c2b484390692 0x2c0c307894f12e2) (w 0x1d8c3eb80ad0322 0x16c4059899d110a 0x30c26a80050dce 0xfd2003c5b9000e)) (q (w 0x22442ce859b08aa 0x26ec48785650492 0x183c46180ad17fe 0x106574860d0c8a) (w 0x36ac132838f0aa9 0x139c37e40479a72 0x40e4404b8aea 0x17ac30f8623032a))) (q (q (w 0x1ac40d482bd03b6 0x64e089bb127e 0x7a02ac5b11879 0x1a7c0118541072a) (w 0xaa40ed86190362 0x3b4c4878d4f03fe 0x18bc32288791072 0x6ac2d88e45138e)) (q (w 0x2ba40b386110c1a 0x1df200fc315015a 0x15400f80238166 0x1429484e90b2e) (w 0x384c19f8eba803f 0x19f440685e31072 0x2ba430685b11c8a 0x1c00f80b30efa))))) (q (q (q (q (w 0x2124159804080ab 0x16c40598e470f2e 0x13a4002801f00aa 0x7e0038b57000e) (w 0x391c0f284570305 0x7c2f0851a8083 0x115412483f480ab 0x2ac5ff89bb04b6)) (q (w 0x59c3078e470566 0x2cc3be80ad15d2 0x17642a784e9000a 0x2d5c00f800700aa) (w 0xfc6dd401f800e 0x279200fc005003e 0x15615f84570572 0x16e4003801f16ad))) (q (q (w 0x76c00a8534803f 0x7fc15982a9038e 0x20347698d4f121e 0x177402040598f2e) (w 0x271c317864500b2 0x1457486110c1a 0x1b9c1c18e4509d2 0x2cc2d888490b72)) (q (w 0x1e6c07489568083 0x1b9c2dc80410052 0x106003801f0b62 0x1df443381d71c8d) (w 0x1b9c05985df0bb2 0x7e00f80410b62 0x16e2020c0650d41 0xd24010401f803e)))) (q (q (q (w 0x1c00f8b568043 0x122c20c871e800f 0x3004632849b06ee 0x290a00fc6870cce) (w 0x2d428d4007800e 0x1e2030c00700b3 0x142d888390906 0x2bf400380611c8a)) (q (w 0x86c15d87b880c3 0x19f4039c0c7042e 0x176403040798c8a 0x1664239859c80f7) (w 0x185430785631186 0x23601f834b0222 0x234047c09d03c9 0x1df42a7805909d2))) (q (q (w 0x16c472088670f2e 0x23672380050166 0x21e4046808f0001 0xa242d88e470f2e) (w 0x164294803f09d2 0x16e400280b30efa 0x177c003806100f6 0xaa000cdbb00c2)) (q (w 0x792015cc9312e6 0x2214059899d06fe 0x177c4338005007e 0x16c400080611072) (w 0x6d43cd400195fa 0x1c171800080c3 0x89c02c804f0003 0x90c2af40018002))))))) (q (q (q (q (q (q (w 0x60008afc800f 0x472027c16d0919 0x114c54d4059809a 0x309c37e8e990aea) (w 0x348a03dc42f0ffa 0x2363258be31b52 0x23e264899505a1 0x8846a7808d116d)) (q (w 0x9541fb885a811b 0x38941e380a10cbe 0x16c441c88670e2e 0x13c216842f0a36) (w 0x8c00082f9000a 0x13c05881208047 0x24e0008005009a 0x1f5c71280a11ca1))) (q (q (w 0x79441c8867196a 0x25e722877d0b62 0x27600080870045 0x7a4057846b053d) (w 0x120c1fe895705a6 0x27400085b10166 0xddc7128abc8147 0x21240c383c7069e)) (q (w 0x2cc41c8867110a 0x28c2d886e71c8a 0x4043809d000a 0x224014808e813b) (w 0x203476980610147 0x16c437385b91146 0x2740278001000a 0x1c4473286ee80c3)))) (q (q (q (w 0x2ae23e82b10e2e 0x186000808700c1 0x18603082e30139 0x355c2298a971acd) (w 0x122421983770916 0x13c2168083095e 0x474014822d000a 0x1b9c00081230236)) (q (w 0x408e80cd00c2 0xe2204ec0610246 0x54404e40ad81b2 0x1860308001015a) (w 0x13c7468ae71471 0x27601186e70002 0x13241d385fb15dd 0x22401480430d0e))) (q (q (w 0x16e4451879b046e 0x8c0278001000a 0x184405809d0efa 0x1e6a044c6e70ffa) (w 0x142dc88a30146 0x13c21682210002 0x8c04486e7000a 0x2e2011c001010e)) (q (w 0x120c04784c90052 0x16c47698001000a 0x1b9c28d8023000a 0xbc40e383068047) (w 0x19342fd8d4f03fe 0x404380228113 0x359c54b8e128047 0x122421983770916))))) (q (q (q (q (w 0x140278083182e 0x474014800d00c2 0x8c09180ad0236 0x18672286e70002) (w 0x48c4e4817f0ee5 0x2740668060813b 0x48c00080ad023a 0x1862ec80238046)) (q (w 0x27669183870e01 0x259410b86b7041d 0xd2c12a828f1cbe 0x20e43cb80a11cd2) (w 0x391c0f2880d0fae 0x153c051cba50b62 0x8c0598c170efa 0x1b9c274800500c2))) (q (q (w 0x28c65a810a8163 0xbe42d88e4703ca 0x1df4058854f0dce 0x18401180b3182e) (w 0x18670980050002 0x20e43768caf0b15 0x2c5c20540a3867e 0x120c1fe80af01ae)) (q (w 0x42ec80051086 0x18603080b18046 0xdcc02185510235 0x1e6c36983831b1e) (w 0x184000804f0dce 0xb8c03040438b72 0xd3c00e40438086 0x40438042803b)))) (q (q (q (w 0x145c00386c88087 0x14b4201825107d6 0x13241c48489039e 0x13c02c8b9b0106) (w 0x3401180050162 0x402181230236 0xfac1e740078dce 0x90c24484030a5a)) (q (w 0xe2412886c90dce 0x2e6c169816d0106 0x1c26a849700b2 0x46c0068023000a) (w 0x1e00080430246 0x1c37383d10821 0x2b40028043001a 0x472003c0430002))) (q (q (w 0x8e0568123019a 0x1e0008043000e 0x404981530661 0x18a021c0b5009e) (w 0xd641f7801709f6 0x9c2598241067a 0x28dc21982df0016 0xc340418081049e)) (q (w 0x103417481530236 0x5e05188668017 0x2f5424483770b62 0x10c373800b009a) (w 0x1400080b5009e 0x1c2f080070bba 0x1c05a80968017 0x1c021800b0bc2)))))) (q (q (q (q (q (w 0x2e00080870b72 0xdba013c38309b9 0x1b9c1c18107064a 0x2c05a80b3009e) (w 0x21c2dc8001000e 0x16c43bf400b8002 0x2c0038001081a 0x1340aa811a800f)) (q (w 0x10e5ea80830017 0x10b428d8221011d 0x4745cd80290bbe 0x1c02781550236) (w 0x292a02cc001000a 0x10c2198059009a 0x40038005009e 0x34dc00581208087))) (q (q (w 0x14021848305a6 0x2e37380070002 0x10e241816d05a5 0x1c0008383160d) (w 0x2e00586e7009e 0x2bc0e78b171551 0xff402182d30e4e 0x1c000800b0906)) (q (w 0x178c003400b8b72 0x58409d81e48087 0x2c00380d50a36 0xdf437380430002) (w 0x48c08d80051736 0x21c00080430016 0x127c05b40018002 0x442003c4d10666)))) (q (q (q (w 0x19e4480803d193a 0xa640c48349086e 0x142688be9120e 0x682005c77d0002) (w 0x1fdc401809b0322 0x3aca01ec7490f7a 0x1a82021c2231a46 0x1bf2026c5a701fe)) (q (w 0xfc04e403d807a 0x19144dd8965193a 0x15a027c90f0442 0x324c08780950186) (w 0xfc0008049000a 0x1660008049000a 0x202c60381bd0ff1 0x1863a486fd184e))) (q (q (w 0x12e3fe804b0fed 0x7b40348aed0769 0x1c041cd8839144e 0x338c30686010ef2) (w 0x191c01a803b007e 0x88448789bb0c8a 0x1e2031c5470efa 0x1f4457489bb0c1a)) (q (w 0x1c44437878d1126 0x18c69388611066 0x1482031c5470efa 0x76c13689c7002a) (w 0x24fc3088163038e 0xfc64989c10d62 0x1411084e90002 0x1c0415887c0802b))))) (q (q (q (q (w 0x1a400a84b080d3 0x2fa4002804b00c6 0x400385470efa 0x562cb85d91cae) (w 0x202c0e5832f0c1d 0x45f487bd0fee 0x5460b800a8097 0x400385471cae)) (q (w 0x224419787d08017 0x324c4dd860f0442 0x560008005007e 0x1f0441b81af121d) (w 0x1402580151066 0xcd200ac00117d2 0x12840e185850b56 0x48c092812d01c2))) (q (q (w 0x12e000816b09a2 0x2e9402585df0029 0x1df42a3800b0bb6 0x1f5a005c001000e) (w 0x1f0c4ea8be3003e 0x243c326803f119e 0x1c0402187c0802b 0x243c322860d002a)) (q (w 0x3b46424015809e 0x250c00a874d0ea6 0x2c01e890f0c96 0x42b08e57000a) (w 0x36940708580802b 0x1bf469c848b0502 0x1d243fe87bd0fee 0x7e0008561000a)))) (q (q (q (w 0x27545f1867d01d9 0x1464989c10c1a 0x1ac50140438002 0xac45694063880e) (w 0x10c03183f1123e 0x1401f82210002 0x7c63780690ac2 0x5672b800b002a)) (q (w 0x19f40ec85f3018d 0x6443068d311b5e 0x18ac15a82ab0136 0x20346038803007a) (w 0x1ff43de87f70dfa 0x395c3a487710ffe 0x21a40398884803f 0x6845f181910e1a))) (q (q (w 0x19f4322803f1376 0x1f5a031cc930c1a 0x1f243e386f900e6 0x191433e816500c6) (w 0x324c308860d0c5e 0x1bba031c03f1376 0x1a6c22480e115da 0x1c1c38b83f10f66)) (q (w 0x1ce04a80010136 0x1f5c0d685b5123d 0x14031800100e6 0x1a744f1836080e7) (w 0xc6449885cb0d16 0x86c34a86bf0c8a 0xa4474f801112ca 0x348c41788390136))))))))) (q (q (q (q (q (q (q (q (w 0x1de441487010f82 0x14a400080731056 0x1e2039c54f000a 0x2064b5829112ca) (w 0x91c08a84cd0295 0x2594642828d080e 0x1d5439f800100f2 0x21e00281910ec6)) (q (w 0x80406380390989 0x191432588cd1286 0x26404f8087063a 0x1d643b181910102) (w 0x1bc43a687530e8a 0x14039873f0eaa 0xe42ec8af48073 0x2c00f8e57002a))) (q (q (w 0x174453a4015800a 0x20e4008805d0d0e 0x1c043e08d23105e 0x1400080631052) (w 0x1d8c0c880808073 0x1d343a987450eb2 0xe439f87550de2 0x743864039800a)) (q (w 0x25c44a780050562 0x33c3e6401d8d1e 0x183c00e87c70df2 0x1a463780051926) (w 0x543be85470072 0x2c0028e57003e 0x124400181c8802b 0x253c30c82930c4e)))) (q (q (q (w 0x34c43078daf03b2 0xe7c15582230322 0x301c401803d056a 0x1ffc3de87f70dfa) (w 0x1400087490ee2 0xc4546871e8007 0x177c737401f8fae 0x1834322801f0342)) (q (w 0x381200fcc93009e 0x1c0c018c7d7035a 0x4002801f073e 0x3a7c2ef8c02803f) (w 0x7c38087c11a46 0x2c00a8003000a 0x884028401f8a52 0x321201cc00512d6))) (q (q (w 0xe404a85470192 0x1bc43a287590322 0xc0028001003e 0x7e294800b002a) (w 0xc00f85db15e9 0xe00a85290016 0x1bf44018193006d 0x3b242ef8172803f)) (q (w 0x7c50b834f13f2 0x151c2ed8ba509c6 0x34116842b0652 0x1400580150006) (w 0x1b345fe85148007 0x5b40cd82871572 0x1754589837107aa 0x1344453835f0732))))) (q (q (q (q (w 0x1dca005c00104b2 0x1241bf87f900da 0x301c40180050002 0x143a487fd0dfa) (w 0x5672b80030016 0x1cb4377872f00f1 0xc74178845f0372 0x18343228a8d0632)) (q (w 0x164308862f02ca 0x140008049007e 0x80c0e38070806f 0x5f40bd81890626) (w 0x4139837107aa 0xa9c01b403d800a 0x164308862f007a 0x40248085007e))) (q (q (w 0x192a01bc00b000a 0x144878c850346 0x3ec3b0404f8002 0x124027875d0bb2) (w 0x13e3a9800b0002 0x7ec07882c70eb9 0x14000804908a6 0x144027874e80a3)) (q (w 0x1d4c3788001010a 0x1c40e388b6809f 0xbc43ae83130442 0x17640be817b0312) (w 0x3cc139837107aa 0x5401b804f054e 0x2c00280011cae 0x69c06440158006)))) (q (q (q (w 0x176c03040378002 0x2142da87fb006e 0x2c0028001002a 0x243c2b040378006) (w 0x18bc322803d054e 0xfc02c86110c1a 0xf60008049000a 0x13e002806d0ca5)) (q (w 0x176c3b0836b00bd 0x1d64002804f0e9e 0x6142ef875d0016 0x177c0058037007a) (w 0x50201bc003002a 0x117c08f84870a5e 0x1c46d281b90942 0x409285db0006))) (q (q (w 0x3ba01ec037002a 0x25c44a58057012a 0x18b431881b907e2 0x4bc388822103fe) (w 0x48c0028049007e 0x403881c7045a 0x173c3268e5c809f 0x140c2cf89350d7e)) (q (w 0x1d74079836b0442 0xf450b834f009e 0x8b409285db09c6 0x2c00a85df006e) (w 0x140018049010a 0x566bb80038002 0x396201bc2f31411 0x284c00781cd048e)))))) (q (q (q (q (q (w 0xc0028741007e 0xc6fd4015802a 0xe00188ab002a 0x42ec848f0ce1) (w 0x39c746869a802b 0x40018da5007b 0x13441a48298809f 0x3a64002807b1536)) (q (w 0x1bf4027877d08a6 0x1ff400085d90aea 0xcdc2d487fa80a3 0x48c1c480d9023a) (w 0x1ff4001800100a2 0x3641c240518dfa 0x16600080050712 0x167a028c0511aed))) (q (q (w 0x190435b8291026a 0xd24771867912ee 0x17622984d11722 0x2e94405801f1aee) (w 0x13c3be8e9900a2 0x1bf400280010ffa 0x1462ed804f8f7a 0x98c0aa83310ee5)) (q (w 0x5ac40181910a06 0x201c0008005007a 0x134427284fc807b 0xf43be801f02d6) (w 0x1fdc0018001000a 0x144405804f0f7a 0x7e6bb804f0bbe 0x39c2648d3700ad)))) (q (q (q (w 0x369401ec00104b2 0x16a00fc01f0006 0x39c045869b02da 0xfc44b58ae4809f) (w 0x3404a805193aa 0xa44ca40578442 0x1409082d105a6 0x35147398ae480b7)) (q (w 0x17e06c849507e2 0x400180150605 0x158400f800500ae 0x4001804f002a) (w 0x134413482f4802b 0x173471240578002 0x2346a785f704aa 0x7c0c6877d000a))) (q (q (w 0xbc426481c701ce 0x2902030c0030932 0x1f1c5f182b10aba 0x13240e380610e0e) (w 0x18600f8003000a 0x114c5048c4f1535 0x191c0554063878e 0x1b2c167814d003a)) (q (w 0x1be438682c30322 0x763be800500c6 0x254000825f00c1 0x18e158808080c3) (w 0x1e347378893028e 0x1f44430871110de 0x1404a8061085a 0x18600180e7003e))))) (q (q (q (q (w 0xf1c00e83af1d75 0x22434386670efa 0x7600281230442 0x743838eb50f8d) (w 0x14110805b048e 0x48c26f80290efa 0x224a00ec0e70236 0x1e3413e8e6f00c6)) (q (w 0x1f44430871110de 0x18408d8123003a 0x39c3be801f000a 0x95432f401d8006) (w 0xe6c41980a10292 0x7441487010f82 0x7c00280e700ae 0x7600180150efa))) (q (q (w 0x1b2419d851d0e85 0x134417d81cf1116 0x14202bc4d101ca 0x7c0c680050442) (w 0x32346ce40519a8a 0xa416683c715ca 0x88402880950242 0x37a400f8003000a)) (q (w 0x20a41cd819e80a3 0x14402f8de880b7 0x1df400e805700b6 0x7c0018001002a) (w 0x245200ac5e5000a 0xc00ec5bf01ce 0x1f5a028c001002a 0xac44e387cf144a)))) (q (q (q (w 0x114c76281fb0d02 0x1d040e683c70442 0xc02c8de51a86 0x1df4002801f002a) (w 0x220200ac5d900a2 0x1252028c001091e 0x1b7c25d8025804a 0x25ac31f821f1286)) (q (w 0x11a202bc00d0522 0xc7c593826b0a12 0xb4202dc9670a76 0x81a02fca1d0ae6) (w 0x190445480190a16 0x12ec18086870cfa 0x17c06c849302c2 0x340008005099a))) (q (q (w 0xbc43cb887905f2 0x12ec01286ea8033 0x26402d801901be 0x216c4858057012a) (w 0x4006889910f2 0x144ea8e0305f2 0x172c60f401987e2 0x216461d847b063e)) (q (w 0x341f880190b6a 0x3514000804f00a2 0x400e8001009e 0x545d2801f0006) (w 0x426881b6801b 0x76747828e8033 0x9638b823f0e29 0x18fc1f986770189))))))) (q (q (q (q (q (q (w 0x91c2c2828f0b1e 0xbc418384990a5e 0x28412a8aa31682 0x112012c0e7004a) (w 0x219442e84ad069e 0x400287071052 0x1140c68024808b 0x1df45d2801f0002)) (q (w 0x3400c8529182e 0x9623a8003002a 0x1f1c3ea80f10fad 0x7c012842b0df2) (w 0x540068c170efa 0x32d41a78ed4804b 0xa4431f8677086e 0x275470183f10142))) (q (q (w 0x305c3be8ba5000a 0x9400a800d0032 0x5a012c00305f2 0xddc222873d029a) (w 0x21e455182f100fa 0x91c07880a11b72 0x3c6a18cb1039a 0x1df40738005182e)) (q (w 0x9402c8015003e 0xc17c8003001a 0x23a006c0250b7e 0xa44123878f0066) (w 0x39c002828f013a 0x1c3416186ca802b 0x5e13e80a10e02 0x27541f882211aa5)))) (q (q (q (w 0x176c00640259bd2 0x397c4b4801480a3 0x2e9400f83a7002e 0x129a00ac0050006) (w 0x111402680179572 0x47c002801502aa 0x4027877d01ce 0xc00680510032)) (q (w 0x1360aa8c52802b 0x5600685df0029 0x3dc27685b51989 0x26404f801b02d2) (w 0x380c4b581fd119e 0x191446688a913aa 0x14a42b08221121e 0x177c000800502d6))) (q (q (w 0x2e94006801f0196 0x1200dc01500a2 0x6c3be85df004a 0x7c000801502d6) (w 0x5c0a34015801a 0x40738445023e 0x140c05340178246 0x380c2da882710b2)) (q (w 0xfc411680bb1bd2 0x177c006401b974a 0x5400b816b0036 0x14400680030002) (w 0x163200ac00305f2 0x18f40e386ed0c5e 0x26e414783070b66 0x7346dc80a105e2))))) (q (q (q (q (w 0x51c00f82f30e82 0x2a43be8051174a 0x541e880e7009a 0x284c00680050006) (w 0x25401b4017802a 0x32c0d685610d36 0x3400f8001002e 0x1400a83d1028e)) (q (w 0x342ef800301ce 0x3400a85be801b 0x140368c44801b 0x130c528838c802b) (w 0x964005803d002a 0xc4558001000a 0x9dc0044003801a 0x289c22987fb0b52))) (q (q (w 0x1d2437e87bd0ffa 0xea402485470efa 0x119a004c0010006 0x201c401880b0322) (w 0x16fa005c6fd0f7a 0xf6c3a487fd02ba 0x400183a90092 0x344088400d800a)) (q (w 0x1ff43fd880d0136 0x563a486fd0f7a 0x1c1400bc4e10951 0x26fc38387090de6) (w 0x44c05e80050286 0x19c014800108ca 0x1f5a00dc53d0892 0x1f243e287c7002e)))) (q (q (q (w 0x124002801b0ed2 0x119408980bd0752 0x112403380290002 0x33743a940178a7a) (w 0x5c378874518ee 0xa422480150442 0x19c29e85610226 0x12400280bd08ca)) (q (w 0x5600080030752 0x3792009c4d10025 0x7340028017806e 0x284c00080130037) (w 0x400983a90092 0x12400a85471aee 0x400180130752 0xa42ea806e803f))) (q (q (w 0x88450489bf048e 0xac465b8de90dbe 0x961f88001000a 0x1be43e28a270f8d) (w 0x5ac45e8009004a 0x151c3be8be909a2 0xea40248015003e 0x7c2df80010006)) (q (w 0xb9433840098bb2 0xc00ac0010706 0x412f814a803f 0x35dc00d8a12804b) (w 0x7c26980250a8e 0x400183a90092 0x3694012c5d90012 0x8844ea8e9e806f)))))) (q (q (q (q (q (w 0xf6572800507e2 0x13600083a90092 0x14648f82af15a5 0x158400180250099) (w 0x946428009006e 0x1d142bf87588013 0x37a4110803d0de2 0x22012c0050a8e)) (q (w 0x69418b40098bb2 0x12400281b3001a 0x3600180010752 0x201458185a903e1) (w 0x16d42d9860f0ff6 0xea402487bd065e 0x2e94006877d0002 0x26c40680091016))) (q (q (w 0xc1d480490f7a 0x363a486fd0002 0x1fec01bc5a90f35 0x35dc72d85b50186) (w 0x26c00688030322 0x1d2437e87bd101a 0x1240048ba5000a 0x3600080030752)) (q (w 0x41c182e51101 0x1360018009029e 0x15e000816b0bc9 0x97c14c85d50289) (w 0x41d48049000a 0xc268805715c2 0x2402685bf0002 0x40138880809b)))) (q (q (q (w 0x8bc01640578006 0x17e424f8111099a 0x1a5431f80c31102 0x441488e5b0d0e) (w 0x1240028e0313aa 0x1465b80010752 0x15c01e856115ca 0x24026800d174a)) (q (w 0x400183a90092 0xe7c14d88f2805b 0xea402481ad080e 0x240168051012a) (w 0x400183a90092 0x134c29585be805b 0x124026802d007b 0xb600080030752))) (q (q (w 0x230c4b8845700ed 0x183c0d58d33042e 0x2ba45ff83551376 0xd2460b897480a3) (w 0x1e6c4fd83b90186 0x298202bc3830efa 0x15c014835500a2 0x1df45d28005003e)) (q (w 0x400183a90092 0x1241c182e50ed6 0x7e00080030752 0x10e44fb807502d1) (w 0x19e434a83bb0692 0xf8c014803b006a 0x1b7c02880111cb6 0x1241f88e0313aa))))) (q (q (q (q (w 0x1465b80010752 0x1f145138b2c806b 0x7c01280350df2 0x151c3be804d0a52) (w 0x1240048ba5005a 0x3400080030752 0x350c4a18108803f 0x742ef863f0692)) (q (w 0x115c123802914f6 0x32c40e6800f00a2 0xea402480050036 0x151c00f8a130002) (w 0x345d2802d0efa 0xea40248009009a 0x21b200dc0010006 0x18fc230894308f6))) (q (q (w 0x1d8401c82910ea6 0x9c329401d8ec6 0x742a38dfb190a 0x1bc43a287590322) (w 0x2e94006804d0036 0xea402480050012 0x356a004c0010006 0x2472b880d0096)) (q (w 0x342ef800a801b 0xea4024822d000a 0x395c2ed80010006 0x160c440400b8012) (w 0x4bc1f880010942 0x2472b85db024a 0x351c642400d8016 0x18fc33b83911bf6)))) (q (q (q (w 0x1d8c6478a17095a 0xf84005800d0de2 0x10ac09685db09c6 0x14004822d1cae) (w 0x400183a90092 0x36940098d5a8013 0x1684459400b901a 0x25ac12381890a46)) (q (w 0x134400282211412 0x37a41f880a10002 0x43be85d90026 0x140508016801b) (w 0x1764005800d039a 0xbe400280a50efa 0xc1d480490012 0x640a7400b8002))) (q (q (w 0xda005c00b001b 0x20345f6800101ce 0x27d40718670802f 0xac4467896b0052) (w 0x37a41f889d50442 0x12417c800b000a 0x2400a80010752 0x176400b80158006)) (q (w 0xe1200dc0090006 0x6c000800501ce 0x6e00d85bf0012 0x2440680171ab5) (w 0x5600a80178006 0x76000808b1101 0x2400e80e31101 0x120200ec0010036)))))))) (q (q (q (q (q (w 0x7e000838305ca 0x19dc36f80db0721 0x12b44b5863f043e 0xfc44ea8c9f0142) (w 0x743be801f1c06 0x2c00d8009000a 0x400183a90092 0x2417c8015002e)) (q (w 0x400183a90092 0x176c006400b829e 0xc004800b0046 0x2c2ed8022801b) (w 0x37a200ac0030012 0x27542ef85e90a06 0x7c64f8e0307e2 0x124215822d000a))) (q (q (w 0x2c01180010752 0x5400680030012 0xfc0354003829e 0x1d64417885d0013) (w 0x36ac432400b800a 0x1c42006c8371122 0x5638087071b56 0xd2402e8ce31361)) (q (w 0x2fa40028b910572 0x1f1a00bc00109a2 0x5c3e087d11b56 0x151c60b800d002a) (w 0x178400385e30efa 0x400285dd17d2 0x1c02003c003016a 0xa004c4770012)))) (q (q (q (w 0x864125400d8bba 0x3244023816702b6 0x141e3803f0086 0x140c45a88370136) (w 0x4434a84ed09b6 0x140c880010136 0x2c29584cd0012 0x1400380b5080e)) (q (w 0x400185e10ac2 0xae40d04009801a 0x26c4ea8ed7193e 0x3400483f1000a) (w 0x2600180b5000e 0x1d643b088d30ea5 0x1c00486f10e9a 0x3400185e10ac2))) (q (q (w 0xc05a80010062 0x1f341bf87c68013 0x2e64e87c10df2 0x19f41b185c913c5) (w 0x221442e88831186 0x3704715860f0c1a 0x17243438362802b 0x20a441c80550022)) (q (w 0x54691882f106e 0x1c1a00ac0050002 0x1c0438a870d0056 0xc05a8005002a) (w 0x1d4c0c98ee2802b 0x1bc468587590ec2 0x1d1200ac005002a 0x3460b80150016))))) (q (q (q (q (w 0x14004877d0a8e 0x178c0038003016a 0x178c00140078006 0x3c39a81cc8013) (w 0x284c002803f1962 0xc05a800d000e 0x1c6fd80070e82 0x4c2378052800f)) (q (w 0x2d400281b309a2 0x2e00085dd0bc2 0x3e0038003029e 0x19c2009c0110d7d) (w 0x4c2cf4015804e 0x140c15c84610136 0x547018c9f07e2 0x3c00680051aae))) (q (q (w 0xc00385e10ac2 0x2d4000803d0002 0x2f8a009c00f0006 0x10200acd3300ca) (w 0x5e000838305ca 0xae402b802906a9 0x5c383823d10ca 0x3c0038005002a)) (q (w 0xc05a85470efa 0x846f44015801a 0x140c21b8029005e 0x17a433c868706aa) (w 0xfc44ea80110572 0x1400a8e03193e 0x1df400780070002 0x305c00180b50a8e)))) (q (q (q (w 0x178c0a7800d0026 0xb94329400f8006 0x3c6fd8c850706 0x1f1a007c0070002) (w 0x178c3be854700ca 0x284c2da87c5035a 0x1f543a280070002 0x2d400787d7001a)) (q (w 0x118446840078006 0x12546a285030572 0x37a47018c9f07e2 0x4206804f0bc2) (w 0x1c00680190006 0x4740a986e2801f 0x21fc5f780290066 0x25b446f4011905e))) (q (w 0x163c12383f30526 0x4e05085850e76 0x4c297825f0991 0x64400080e7096a) (w 0xddc00180050022 0x1c07380a11546 0xc3be80190bc2 0x46006800f182e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,192),(2,46),(3,1294368),(4,225),(5,129208120107201),(6,249),(7,1058469072163233824),(8,581899526390628847574399057945),(12,16644923623),(15,15772377295),(34,337598327834219586641249746684916030439479),(63,119857371422753),(90,1581239),(103,31133418915283602346598425),(112,14698127515),(115,14698143899),(163,819742553691799585),(167,234),(176,1277980),(230,1916952),(243,120409476645021),(274,12148170866),(276,123155906789409),(278,704545),(286,614090803521236674385374011439),(302,12013690994),(312,12953559197),(317,11474419802734741610528),(367,8670992152169519923359),(380,12215115830),(486,124258908258418),(504,1785880),(518,12953313437),(528,66498041368780108440174737),(567,136354609651826),(586,123159933321309),(598,93696215596118192817561625),(607,120409476710557),(616,129208120270962),(706,1017933926604423282),(711,1117016966630621298),(824,16108052626),(958,1753174),(1067,106390084357094681826557981),(1081,72544220132991775053922418),(1149,869282149592907921),(1211,3383639),(1231,3383631),(1547,136354475982937),(1581,100949106403997718168330257),(1602,14631026718),(1615,16644784248),(1636,123155906691105),(1697,15705309280),(1698,15034171488),(1789,15704768542),(1793,15436824678),(1895,1035951070201561121),(1899,14631419982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546780 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x10dc365809511f5 0x19f44cf897718b6 0x1c34377834f10ae 0x4438087170e2a) (w 0x1df400c840d000a 0x340078c170006 0x112008c00701ce 0x4438388650572)) (q (w 0x305c3be80190a52 0x7c23a800d001e 0x351413d84ac8023 0x380c64f83f1092a) (w 0x64007877d0022 0xc003840d000a 0xc2f1814f001a 0xc05a800705f2))) (q (q (w 0x163c23f8420800f 0x21cc29785850122 0x79c070822504ba 0x3613885e1097e) (w 0x32141f880cf1dad 0x64767823d001a 0x2d41168001000a 0x8a466485dd0bc2)) (q (w 0x732007c003000e 0x466fd8d430262 0x8f2007c007001e 0x14005800d00fe) (w 0x178405a822d0002 0xc2ee82291992 0x1c008800f000e 0xf32005c0030bc6)))) (q (q (w 0x46c12e808305be 0x3609180e7028e 0x13442ee846f0ce1 0x3e00180010bc2) (w 0x58411e813d07e1 0x8b400285dd0bc2 0x1c005800d081a 0x3c0008003016a)) (w 0x14f0012 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h61 h67 h69 h76 h95 h97 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2546780 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4072,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1154 u31 31) u55 55),Z2096,Z3434⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1328 82),Z2311,Z3761⟩,⟨Z719,Z1514,Z2647,(R Z3928 u76 76)⟩,⟨(R u82 Z910 82),Z1886,Z2969,Z3998⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4099,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1191,(R u98 Z2145 98),Z3496⟩,⟨Z522,(R Z1391 u123 123),Z2359,Z3823⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 Z1645 128),Z2692,Z3945⟩,⟨(R Z966 u67 67),(R u98 Z1942 98),(R u128 Z3108 128),Z4020⟩⟩,⟨⟨⟨Z334,Z4119,Z334,Z334⟩,Z1225,(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨Z590,Z1413,(R u128 Z2473 128),Z3865⟩,⟨Z792,(R u98 Z1739 98),Z2778,Z3962⟩,⟨(R u82 Z1010 82),Z2013,(R u63 (R u61 Z3139 61) 63),Z4038⟩⟩,⟨⟨⟨Z404,Z4137,Z404,Z404⟩,Z1285,Z2242,Z3683⟩,⟨Z654,Z1479,(R u98 (R u82 Z2577 82) 98),Z3909⟩,⟨(R Z829 u76 76),(R u34 Z1802 34),Z2912,Z3979⟩,⟨(R u18 Z1087 18),Z2046,(R u128 (R u127 Z3299 127) 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4076,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1161,Z2103,Z3449⟩,⟨⟨(R u65 Z452 65),Z4159,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1341,(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z725,Z1528,Z2655,(R Z3932 u76 76)⟩,⟨Z917,(R (R Z1903 u69 69) u97 97),Z2990,Z4007⟩⟩,⟨⟨⟨Z300,Z4105,Z300,Z300⟩,Z1202,(R u98 Z2157 98),Z3525⟩,⟨Z529,Z1395,Z2370,Z3830⟩,⟨Z780,(R u128 Z1651 128),Z2700,Z3950⟩,⟨(R u18 Z972 18),Z1958,Z3113,Z4025⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z4123 u126 126),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1239,Z2223,Z3617⟩,⟨Z621,Z1427,(R u128 Z2480 128),Z3881⟩,⟨Z796,Z1746,Z2795,Z3966⟩,⟨Z1048,Z2020,(R u61 Z3183 61),Z4042⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4141,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1293 18),Z2255,Z3697⟩,⟨Z663,(R (R Z1495 u95 95) u125 125),Z2594,Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R u61 Z2931 61),Z3983⟩,⟨(R u82 Z1107 82),Z2055,Z3318,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4081,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2114 u97 97),Z3464⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4163,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R (R Z1366 u31 31) u59 59),Z2332,Z3789⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1548 u126 126),Z2671,(R Z3936 u76 76)⟩,⟨Z935,(R u34 Z1912 34),(R Z3013 u126 126),Z4011⟩⟩,⟨⟨⟨Z309,Z4109,Z309,Z309⟩,Z1213,Z2179,Z3542⟩,⟨Z551,Z1400,(R Z2380 u126 126),Z3847⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3954⟩,⟨(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3125 61) 63),Z4029⟩⟩,⟨⟨⟨Z353,Z4127,Z353,Z353⟩,Z1267,Z2229,Z3632⟩,⟨Z633,Z1447,Z2525,Z3899⟩,⟨Z807,Z1777,(R (R Z2880 u55 55) u64 64),Z3971⟩,⟨Z1064,Z2031,(R u61 Z3187 61),Z4046⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),(R Z2271 u76 76),Z3716⟩,⟨Z681,Z1500,(R (R Z2620 u55 55) u59 59),(R Z3919 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z2948,Z3987⟩,⟨(R u82 Z1115 82),Z2063,Z3327,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4091,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1186,(R u34 Z2125 34),Z3489⟩,⟨⟨Z515,(R Z4167 u126 126),Z515,Z515⟩,Z1375,Z2343,Z3794⟩,⟨Z761,(R (R Z1629 u31 31) u64 64),Z2680,Z3940⟩,⟨Z950,(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64),(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z316,(R Z4113 u126 126),Z316,Z316⟩,Z1217,(R (R Z2196 u47 47) u59 59),Z3572⟩,⟨(R (R Z560 u67 67) u76 76),Z1404,(R Z2457 u47 47),Z3860⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),Z2753,Z3958⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),(R u63 (R u61 Z3135 61) 63),(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z388,Z4131,Z388,Z388⟩,Z1274,Z2235,Z3661⟩,⟨Z647,(R u61 Z1465 61),(R u34 (R u18 Z2551 18) 34),Z3903⟩,⟨Z817,(R (R Z1794 u67 67) u97 97),(R u128 Z2896 128),Z3975⟩,⟨(R u18 Z1077 18),Z2042,(R u128 (R u127 Z3295 127) 128),Z4050⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4151 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1319 82),(R u61 Z2284 61),Z3724⟩,⟨Z713,Z1504,(R (R Z2642 u119 119) u123 123),(R Z3923 u76 76)⟩,⟨(R u82 Z903 82),Z1866,(R (R Z2961 u123 123) u125 125),Z3993⟩,⟨Z1129,Z2089,Z3337,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4073,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1155 u31 31) u55 55),Z2097,Z3437⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3762⟩,⟨Z720,Z1515,Z2652,(R Z3929 u76 76)⟩,⟨(R u82 Z912 82),Z1892,Z2977,Z4000⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4101 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1192,(R u98 Z2148 98),Z3498⟩,⟨Z524,(R (R Z1392 u95 95) u123 123),Z2362,Z3826⟩,⟨Z777,(R u128 Z1647 128),Z2696,Z3946⟩,⟨(R Z967 u67 67),(R u98 Z1943 98),(R u128 Z3109 128),Z4022⟩⟩,⟨⟨⟨Z335,Z4120,Z335,Z335⟩,Z1227,(R Z2220 u123 123),Z3613⟩,⟨Z618,Z1421,Z2474,Z3866⟩,⟨Z793,(R u98 Z1740 98),Z2782,Z3963⟩,⟨(R u82 Z1011 82),Z2014,(R u63 (R u61 Z3140 61) 63),Z4039⟩⟩,⟨⟨⟨Z405,Z4138,Z405,Z405⟩,Z1286,Z2250,Z3684⟩,⟨Z656,Z1481,(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),(R u61 Z2918 61),(R Z3980 u126 126)⟩,⟨(R u18 Z1089 18),Z2047,(R u128 (R u127 Z3300 127) 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4077,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,Z2106,Z3458⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,Z1349,Z2329,Z3774⟩,⟨Z726,Z1529,Z2656,(R Z3933 u76 76)⟩,⟨Z922,Z1905,Z2994,Z4008⟩⟩,⟨⟨⟨Z302,Z4106,Z302,Z302⟩,Z1210,(R u98 Z2158 98),Z3536⟩,⟨Z530,Z1397,(R Z2376 u126 126),Z3831⟩,⟨Z781,(R u128 Z1652 128),Z2732,Z3951⟩,⟨(R u18 Z981 18),(R (R Z1979 u47 47) u55 55),(R u128 Z3114 128),Z4026⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4124,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1260,Z2224,Z3618⟩,⟨Z622,Z1429,(R Z2483 u111 111),(R Z3895 u76 76)⟩,⟨Z797,Z1751,(R Z2804 u126 126),Z3967⟩,⟨Z1051,Z2021,(R u61 Z3184 61),Z4043⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4142,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1297 18),Z2257,Z3703⟩,⟨(R Z666 u69 69),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z2932,Z3984⟩,⟨(R u82 Z1108 82),Z2056,Z3321,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4083,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2115 u97 97),Z3465⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z4164 u126 126),(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,(R (R Z1367 u31 31) u59 59),Z2333,Z3791⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1552 u126 126),Z2673,(R Z3937 u76 76)⟩,⟨Z937,(R u34 Z1916 34),(R Z3016 u126 126),Z4012⟩⟩,⟨⟨⟨Z310,Z4110,Z310,Z310⟩,Z1214,(R (R Z2191 u47 47) u59 59),Z3543⟩,⟨Z554,Z1401,(R Z2381 u126 126),Z3848⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3955⟩,⟨(R u82 Z997 82),Z1988,(R u63 (R u61 Z3126 61) 63),Z4030⟩⟩,⟨⟨⟨Z362,Z4128,Z362,Z362⟩,Z1268,Z2230,Z3637⟩,⟨Z634,(R u61 Z1454 61),(R Z2537 u97 97),Z3900⟩,⟨Z811,Z1778,(R (R Z2881 u55 55) u64 64),Z3972⟩,⟨(R Z1070 u69 69),Z2039,Z3195,Z4047⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4147,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1305 18),(R Z2275 u76 76),Z3719⟩,⟨Z694,Z1501,Z2624,(R Z3920 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2958,Z3988⟩,⟨(R u82 Z1119 82),Z2064,Z3328,(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4093,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1187,(R u34 Z2126 34),Z3491⟩,⟨Z518,Z1381,Z2345,Z3799⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),Z2681,Z3942⟩,⟨Z952,(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨Z317,Z4114,Z317,Z317⟩,Z1218,Z2198,Z3575⟩,⟨(R (R Z562 u67 67) u76 76),Z1406,(R (R Z2458 u47 47) u64 64),Z3861⟩,⟨Z789,(R u98 Z1735 98),Z2755,Z3959⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),(R u63 (R u61 Z3136 61) 63),Z4034⟩⟩,⟨⟨⟨Z401,(R Z4132 u126 126),Z401,Z401⟩,Z1277,Z2236,Z3665⟩,⟨Z648,(R u61 Z1466 61),(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨Z818,(R (R Z1795 u67 67) u97 97),(R u128 Z2900 128),Z3976⟩,⟨(R u18 Z1081 18),Z2043,(R u128 (R u127 Z3296 127) 128),Z4051⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4152 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1322 82),(R u61 Z2286 61),Z3756⟩,⟨Z716,Z1510,(R Z2643 u119 119),(R Z3924 u76 76)⟩,⟨(R u82 Z906 82),Z1877,(R (R Z2964 u123 123) u125 125),Z3994⟩,⟨Z1135,Z2091,Z3339,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4074,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1156,Z2100,Z3439⟩,⟨⟨(R u65 Z449 65),(R Z4157 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨Z722,Z1516,Z2653,(R Z3930 u76 76)⟩,⟨(R u82 Z914 82),(R (R Z1900 u69 69) u97 97),Z2978,Z4004⟩⟩,⟨⟨⟨Z288,Z4103,Z288,Z288⟩,Z1197,(R u98 Z2151 98),Z3517⟩,⟨Z525,(R (R Z1393 u95 95) u123 123),Z2364,Z3828⟩,⟨Z778,(R u128 Z1648 128),Z2697,Z3947⟩,⟨(R Z969 u67 67),(R u98 Z1948 98),(R u128 Z3110 128),Z4023⟩⟩,⟨⟨⟨Z336,Z4121,Z336,Z336⟩,Z1234,(R (R Z2221 u111 111) u123 123),Z3614⟩,⟨Z619,Z1424,(R u128 Z2475 128),Z3868⟩,⟨Z794,(R u98 Z1742 98),Z2783,Z3964⟩,⟨(R u82 Z1012 82),Z2016,(R u61 Z3149 61),Z4040⟩⟩,⟨⟨⟨Z406,Z4139,Z406,Z406⟩,Z1288,Z2252,Z3686⟩,⟨Z657,Z1490,(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),(R u61 Z2919 61),Z3981⟩,⟨(R u18 Z1094 18),Z2052,(R u128 (R Z3316 u126 126) 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z4078 u126 126),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R (R Z1177 u95 95) u119 119),Z2109,Z3460⟩,⟨⟨Z471,(R Z4161 u126 126),Z471,Z471⟩,(R (R Z1363 u31 31) u59 59),Z2330,Z3784⟩,⟨(R (R Z747 u31 31) u47 47),Z1532,Z2665,(R Z3934 u76 76)⟩,⟨Z924,(R u34 Z1906 34),Z2995,Z4009⟩⟩,⟨⟨⟨Z305,Z4107,Z305,Z305⟩,Z1211,(R u98 Z2160 98),Z3539⟩,⟨Z531,Z1398,(R Z2378 u126 126),Z3832⟩,⟨Z782,(R Z1653 u95 95),Z2736,Z3952⟩,⟨(R u18 Z982 18),(R (R Z1982 u47 47) u55 55),(R u128 Z3115 128),Z4027⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4125,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1262,Z2226,Z3619⟩,⟨Z630,(R Z1444 u76 76),Z2488,Z3896⟩,⟨Z805,Z1752,(R Z2805 u126 126),Z3969⟩,⟨Z1053,Z2025,(R u61 Z3185 61),Z4044⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),Z2266,Z3704⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),(R Z3917 u126 126)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),Z2946,Z3985⟩,⟨(R u82 Z1109 82),Z2057,Z3324,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4085,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u34 Z2119 34),Z3467⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,Z1369,Z2339,Z3792⟩,⟨Z751,Z1606,Z2678,(R Z3938 u76 76)⟩,⟨Z941,(R u34 Z1917 34),(R Z3017 u126 126),Z4014⟩⟩,⟨⟨⟨Z314,Z4111,Z314,Z314⟩,Z1215,(R (R Z2193 u47 47) u59 59),Z3559⟩,⟨Z557,Z1402,Z2435,Z3854⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3956⟩,⟨(R u82 Z998 82),Z1997,(R u63 (R u61 Z3127 61) 63),Z4031⟩⟩,⟨⟨⟨Z377,Z4129,Z377,Z377⟩,Z1271,Z2231,Z3639⟩,⟨Z643,(R u61 Z1456 61),(R Z2538 u97 97),Z3901⟩,⟨Z812,Z1780,(R (R Z2883 u55 55) u64 64),Z3973⟩,⟨(R Z1072 u69 69),Z2040,Z3196,Z4048⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4148,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1306 18),Z2276,Z3721⟩,⟨Z707,Z1502,Z2636,(R Z3921 u76 76)⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z3989⟩,⟨(R u82 Z1120 82),Z2068,Z3333,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4095,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1189,(R u34 Z2128 34),Z3493⟩,⟨Z519,(R (R Z1389 u95 95) u123 123),Z2356,Z3800⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2682,Z3943⟩,⟨Z961,(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨Z318,Z4115,Z318,Z318⟩,Z1222,Z2211,Z3577⟩,⟨Z572,Z1407,(R (R Z2459 u47 47) u64 64),Z3863⟩,⟨Z790,(R u98 Z1736 98),Z2767,(R Z3960 u126 126)⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),(R u63 (R u61 Z3137 61) 63),Z4035⟩⟩,⟨⟨⟨Z402,Z4135,Z402,Z402⟩,Z1280,Z2240,Z3670⟩,⟨Z650,(R u61 Z1467 61),(R u34 (R u18 Z2560 18) 34),Z3906⟩,⟨Z819,(R (R Z1796 u67 67) u97 97),(R u128 Z2903 128),Z3977⟩,⟨(R u18 Z1082 18),Z2044,(R u128 (R u127 Z3297 127) 128),Z4053⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1323 82),(R u61 Z2295 61),Z3758⟩,⟨Z717,Z1512,(R (R Z2645 u119 119) u123 123),(R Z3925 u76 76)⟩,⟨(R u82 Z907 82),Z1880,Z2965,Z3996⟩,⟨(R (R Z1151 u31 31) u55 55),Z2093,Z3341,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4075,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1158,Z2102,Z3445⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3764⟩,⟨Z724,Z1527,Z2654,(R Z3931 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1901 u69 69) u97 97),Z2981,Z4006⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4104,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1200,(R u98 Z2154 98),Z3521⟩,⟨Z528,Z1394,Z2368,Z3829⟩,⟨Z779,(R u128 Z1650 128),Z2699,Z3949⟩,⟨Z970,(R u98 Z1950 98),Z3112,Z4024⟩⟩,⟨⟨⟨Z346,Z4122,Z346,Z346⟩,Z1235,(R (R Z2222 u111 111) u123 123),Z3616⟩,⟨Z620,Z1425,(R u128 Z2477 128),Z3872⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,Z3965⟩,⟨Z1023,Z2019,(R u61 Z3182 61),Z4041⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4140 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1290 18),Z2254,Z3688⟩,⟨Z660,(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z2922,Z3982⟩,⟨(R u82 Z1103 82),Z2053,Z3317,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4079,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2112 u97 97),Z3463⟩,⟨⟨Z472,Z4162,Z472,Z472⟩,(R (R Z1364 u31 31) u59 59),Z2331,Z3787⟩,⟨(R (R Z748 u31 31) u47 47),Z1534,Z2670,(R Z3935 u76 76)⟩,⟨Z926,(R u34 Z1910 34),Z3001,Z4010⟩⟩,⟨⟨⟨Z308,Z4108,Z308,Z308⟩,Z1212,Z2170,Z3540⟩,⟨Z550,Z1399,(R Z2379 u126 126),Z3842⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),Z2745,Z3953⟩,⟨(R u18 Z983 18),(R (R Z1983 u47 47) u55 55),(R Z3121 u123 123),Z4028⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4126,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1265,Z2228,Z3620⟩,⟨Z632,(R Z1446 u76 76),Z2513,Z3897⟩,⟨Z806,Z1763,Z2859,Z3970⟩,⟨Z1058,Z2028,(R u61 Z3186 61),Z4045⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1302 18),Z2270,Z3706⟩,⟨Z677,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),(R Z3918 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),Z2947,Z3986⟩,⟨(R u82 Z1113 82),Z2058,Z3325,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4087,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1184,(R u34 Z2122 34),Z3488⟩,⟨⟨Z513,(R Z4166 u126 126),Z513,Z513⟩,Z1370,Z2341,Z3793⟩,⟨Z752,(R (R Z1628 u31 31) u64 64),Z2679,(R (R Z3939 u76 76) u126 126)⟩,⟨Z948,(R u34 Z1922 34),Z3071,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z315,Z4112,Z315,Z315⟩,Z1216,(R (R Z2195 u47 47) u59 59),Z3560⟩,⟨(R (R Z559 u67 67) u76 76),Z1403,(R (R Z2456 u47 47) u64 64),Z3858⟩,⟨Z787,(R u34 Z1723 34),(R (R Z2752 u119 119) u125 125),Z3957⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R u63 (R u61 Z3128 61) 63),Z4032⟩⟩,⟨⟨⟨Z383,Z4130,Z383,Z383⟩,Z1273,Z2233,Z3641⟩,⟨Z645,(R u61 Z1457 61),(R Z2539 u97 97),Z3902⟩,⟨Z813,Z1789,(R (R Z2884 u55 55) u64 64),Z3974⟩,⟨(R Z1074 u69 69),Z2041,Z3197,(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4150,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),(R u61 Z2282 61),Z3722⟩,⟨Z709,Z1503,(R (R Z2641 u119 119) u123 123),(R Z3922 u76 76)⟩,⟨(R u82 Z902 82),Z1852,(R (R Z2960 u123 123) u125 125),Z3991⟩,⟨(R u82 Z1121 82),Z2076,Z3335,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4097,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1190,(R u34 Z2134 34),Z3495⟩,⟨Z520,(R (R Z1390 u95 95) u123 123),Z2357,Z3813⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1632 u64 64),Z2690,Z3944⟩,⟨(R Z964 u67 67),(R u98 Z1938 98),(R (R Z3096 u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨Z320,Z4118,Z320,Z320⟩,Z1224,(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨Z588,Z1411,(R (R Z2460 u47 47) u64 64),Z3864⟩,⟨Z791,(R u98 Z1737 98),Z2768,Z3961⟩,⟨(R u82 Z1009 82),Z2011,(R u63 (R u61 Z3138 61) 63),Z4036⟩⟩,⟨⟨⟨Z403,Z4136,Z403,Z403⟩,Z1282,Z2241,Z3680⟩,⟨Z651,Z1478,(R u34 (R u18 Z2561 18) 34),Z3908⟩,⟨Z823,Z1799,(R Z2908 u119 119),Z3978⟩,⟨(R u18 Z1083 18),Z2045,(R u128 (R u127 Z3298 127) 128),Z4054⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1325 82),Z2307,Z3760⟩,⟨Z718,Z1513,(R (R Z2646 u119 119) u123 123),(R Z3926 u76 76)⟩,⟨(R u82 Z909 82),Z1881,Z2966,Z3997⟩,⟨(R (R Z1153 u31 31) u55 55),Z2094,Z3395,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
