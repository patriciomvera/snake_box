import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 548871) (lf 97318524477583) (lf 990912328639266970) (lf 3408225)) (node (lf 7748434236364146507923) (lf 94300641436780481642561560) (lf 1908903) (lf 10940022812)) (node (lf 120407194820747) (lf 175926223011896) (lf 68727597867123) (lf 11677491246)) (node (lf 1417379) (lf 13557612686) (lf 3309861) (lf 1597560))) (node (node (lf 4764917767) (lf 1080969475564863656) (lf 68725718556701) (lf 3162479)) (node (lf 30238650327059) (lf 102816351084699) (lf 7181459499) (lf 10603487262)) (node (lf 121506840682651) (lf 1859779) (lf 1693419988130136120) (lf 704566)) (node (lf 783718705347707014) (lf 119860928987282) (lf 3408183) (lf 131956025983066))) (node (node (lf 11476787339) (lf 7852171315) (lf 139103322218653) (lf 3449251)) (node (lf 10330573028832560988180) (lf 68723839311925) (lf 139104396091627) (lf 10604183582)) (node (lf 88521357582479) (lf 1630343) (lf 1139544861982818492) (lf 15369453626)) (node (lf 58827831861259) (lf 14564368533) (lf 3440961) (lf 1876082))) (node (node (lf 1812111379) (lf 31339772796951) (lf 123709823844512) (lf 10200989720)) (node (lf 32437673615371) (lf 106115557073053) (lf 1974385) (lf 14631067738)) (node (lf 864779649745649816) (lf 8634058123378647646346) (lf 3277077) (lf 12885884992)) (node (lf 11879686315) (lf 123709622493337) (lf 3342667) (lf 11879686315)))) (node (node (node (lf 1335431) (lf 96768768688270) (lf 120410617757850) (lf 3539297)) (node (lf 10182981059645284720658) (lf 101716906541208) (lf 15235342503) (lf 105563585773596)) (node (lf 6862900449933387776138) (lf 106115490054320) (lf 68727597867061) (lf 123156980039726)) (node (lf 1876137) (lf 7584096333) (lf 3260711) (lf 15033172054))) (node (node (lf 13355835527) (lf 63225878454323) (lf 123709890977997) (lf 3359091)) (node (lf 47830836371463) (lf 103366643761306) (lf 130307900137643) (lf 102265185058846)) (node (lf 8117288054694580748428) (lf 1679561) (lf 1711436585663037532) (lf 1876022)) (node (lf 7046897705) (lf 5704933397) (lf 3211577) (lf 15033213024))) (node (node (lf 13624500363) (lf 7852236853) (lf 9298167940976811344028) (lf 3219847)) (node (lf 972865490711134356) (lf 68723570745373) (lf 139104127639725) (lf 442403)) (node (lf 87971601760398) (lf 127557845983430) (lf 3227907) (lf 12483231802)) (node (lf 129205167038635) (lf 48934106587159) (lf 3178821) (lf 131957099724906))) (node (node (lf 5570256915) (lf 1396146674501730326) (lf 827491) (lf 13087473688)) (node (lf 85231410240267290920763402) (lf 139100905906333) (lf 132507057856689) (lf 15704809578)) (node (lf 1335331) (lf 761933) (lf 3490073) (lf 14630469699)) (node (lf 12685025453) (lf 119311240331416) (lf 3408215) (lf 12685025453)))) (node (node (node (lf 1597579) (lf 132503030849709) (lf 68725987057755) (lf 3309923)) (node (lf 99516339626131) (lf 33539064422427) (lf 66528037642281) (lf 119857237147676)) (node (lf 8043618171440365453450) (lf 1597507) (lf 139104664330421) (lf 131953073193006)) (node (lf 1026919682631073954) (lf 1728595) (lf 3326251) (lf 16107044950))) (node (node (lf 204807) (lf 92484965266054652776169490) (lf 121510733455517) (lf 3539315)) (node (lf 87421443301511) (lf 35738222026797) (lf 129758144315562) (lf 10603905054)) (node (lf 1302559) (lf 1876173) (lf 139104664527069) (lf 983094)) (node (lf 12416589993) (lf 6241820693) (lf 3391803) (lf 15033319520))) (node (node (lf 11745222795) (lf 16443154611) (lf 1843297) (lf 3441021)) (node (lf 1269787) (lf 139101174472891) (lf 9298240007368016167116) (lf 12885426211)) (node (lf 123705863954589) (lf 12175328511995280900106) (lf 3350935) (lf 12885606464)) (node (lf 129205167022219) (lf 1540278906820018198) (lf 3293509) (lf 16107061360))) (node (node (lf 12013707411) (lf 66524279136309) (lf 1876195) (lf 15369175064)) (node (lf 120407194837147) (lf 9298010295745849426076) (lf 16175136944) (lf 1335410)) (node (lf 811043) (lf 15906480331) (lf 3522845) (lf 1876163)) (node (lf 15906349229) (lf 1558296054712647754) (lf 3359067) (lf 15906349229)))) (node (node (node (lf 1105927) (lf 132504104607917) (lf 53332555767837) (lf 3309929)) (node (lf 1237015) (lf 1414163272302936090) (lf 1925227) (lf 131951865233436)) (node (lf 1279072873654468628) (lf 811075) (lf 1135041811574325428) (lf 12482723894)) (node (lf 10846892702916925472774) (lf 102157552558725185994768402) (lf 3162419) (lf 123159932829786))) (node (node (lf 5033517067) (lf 98968060313746) (lf 139103322218709) (lf 3252619)) (node (lf 86871620378758) (lf 68723570860085) (lf 68727060930667) (lf 15369224222)) (node (lf 19193389082) (lf 179225160597510) (lf 139104597410012) (lf 13087752250)) (node (lf 1400875) (lf 16443416787) (lf 3522875) (lf 15705350250))) (node (node (lf 11745353871) (lf 12685058197) (lf 15101296856) (lf 85772107743256)) (node (lf 32437539397643) (lf 139100906021037) (lf 925803) (lf 1597603)) (node (lf 106113677893785) (lf 15772377291) (lf 3547567) (lf 15369502784)) (node (lf 8633913990596238000266) (lf 53332287348761) (lf 3260743) (lf 16912449650))) (node (node (lf 14161207443) (lf 66524279136297) (lf 1908963) (lf 10201530392)) (node (lf 120409073885339) (lf 175926223011896) (lf 1666395641519816754) (lf 16912769148)) (node (lf 1859747) (lf 15906480269) (lf 3490079) (lf 16107724912)) (node (lf 3154468903) (lf 121510733439179) (lf 3539291) (lf 3154468903))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218744414351) (lf 120960977617050) (lf 3440993)) (node (lf 1220629) (lf 106115288703129) (lf 15637995687) (lf 95667980976156)) (node (lf 120409073901723) (lf 106115557171361) (lf 66528306159701) (lf 13087653934)) (node (lf 1482915) (lf 1654926) (lf 3326245) (lf 16912449603))) (node (node (lf 4765048839) (lf 1466419) (lf 68725718491165) (lf 3211631)) (node (lf 47830836371475) (lf 846779546229620890) (lf 7181262891) (lf 10940039198)) (node (lf 121508719763613) (lf 1459221260487196738) (lf 1693419987324829752) (lf 14630469686)) (node (lf 1384489) (lf 1744981) (lf 3424567) (lf 14630666330))) (node (node (lf 13624270987) (lf 4094107701) (lf 139103053717661) (lf 3506553)) (node (lf 119307817394327) (lf 68723839311917) (lf 132507057873101) (lf 138549069316126)) (node (lf 720663361889681550) (lf 14564270279) (lf 3162371) (lf 128655343566906)) (node (lf 90068884478223274941366282) (lf 16443482325) (lf 3506497) (lf 983141))) (node (node (lf 3422724115) (lf 31339772698647) (lf 1859683) (lf 102264782405656)) (node (lf 50029859659787) (lf 139101174472877) (lf 7584194665) (lf 15033172003)) (node (lf 1008894837821505688) (lf 630859) (lf 3326229) (lf 138551351017536)) (node (lf 12684992683) (lf 123709622395033) (lf 3293521) (lf 12684992683)))) (node (node (node (lf 1597575) (lf 96768768655502) (lf 1810525) (lf 3162467)) (node (lf 10182981059645553156114) (lf 105565532782744) (lf 1630375) (lf 10469531676)) (node (lf 8043492070650799079562) (lf 106115490054304) (lf 112434528969722038816768052) (lf 11677769774)) (node (lf 1482925) (lf 794701) (lf 3309863) (lf 827478))) (node (node (lf 11208417415) (lf 32439284424723) (lf 139103322218715) (lf 3391859)) (node (lf 47832447049751) (lf 102816283967642) (lf 129758144512202) (lf 105563719991326)) (node (lf 8117414157133615939732) (lf 1745097) (lf 1711436585663037500) (lf 15704342582)) (node (lf 860201) (lf 6241853525) (lf 3277113) (lf 15369764960))) (node (node (lf 112161729912970) (lf 12416622771) (lf 9298167940976811278492) (lf 3375485)) (node (lf 972878684850667668) (lf 106115557187765) (lf 139104396091597) (lf 1335350)) (node (lf 87421510402190) (lf 1663051) (lf 3260675) (lf 138550948364346)) (node (lf 102816082649227) (lf 1540279456911474758) (lf 3195205) (lf 15704408170))) (node (node (lf 5570453523) (lf 1396146124410372118) (lf 860261) (lf 10201251864)) (node (lf 87421711769747) (lf 7084401006900703232156) (lf 16175169768) (lf 16107044899)) (node (lf 319523) (lf 893005) (lf 3244315) (lf 14631329882)) (node (lf 11879686285) (lf 123159866572952) (lf 3424599) (lf 11879686285)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 53332555816989) (lf 3342691)) (node (lf 99516339658901) (lf 32439015923739) (lf 1621357445551783976) (lf 123155772080156)) (node (lf 1286173) (lf 581699) (lf 138554908639444) (lf 11677876270)) (node (lf 1368103) (lf 63227757764691) (lf 3359023) (lf 933974))) (node (node (lf 335897) (lf 92487031319405306755432466) (lf 139103053766861) (lf 3178869)) (node (lf 711652314142883974) (lf 35738222026781) (lf 1062978719843958954) (lf 119857371365406)) (node (lf 157232243359766) (lf 1876181) (lf 139104664527037) (lf 16912449590)) (node (lf 15637815465) (lf 7852433429) (lf 3440955) (lf 15033368672))) (node (node (lf 96217938911367) (lf 12685090997) (lf 6510321753) (lf 3506557)) (node (lf 32437673631771) (lf 103916399665309) (lf 8855504637150434525356) (lf 12886237248)) (node (lf 106113677910169) (lf 14698520779) (lf 3449251) (lf 119859653066816)) (node (lf 6862972516324592599178) (lf 1777753) (lf 3342661) (lf 16107110512))) (node (node (lf 14161191059) (lf 35737953558569) (lf 1908965) (lf 128653061865496)) (node (lf 102814874558611) (lf 9298023808193998979228) (lf 132506990739632) (lf 983075)) (node (lf 1368227) (lf 13758980237) (lf 3359007) (lf 15704342595)) (node (lf 15906218125) (lf 1558296054712647706) (lf 3391835) (lf 15906218125)))) (node (node (node (lf 319495) (lf 132504104607913) (lf 68725987057741) (lf 3342697)) (node (lf 30238650343447) (lf 1414162721943142426) (lf 7315742819) (lf 10469916700)) (node (lf 10478164998020038606868) (lf 1630403) (lf 66528305946681) (lf 12885426230)) (node (lf 10846928731713944436742) (lf 102158438020455122562727954) (lf 3277107) (lf 14630559834))) (node (node (lf 1197998185629564939) (lf 1482805) (lf 123709890928797) (lf 3375481)) (node (lf 86871553228934) (lf 33539064438813) (lf 68727060930637) (lf 128653464518686)) (node (lf 19193389078) (lf 1646791) (lf 139104597409980) (lf 12482953274)) (node (lf 32438747504683) (lf 14295916693) (lf 3350935) (lf 16107044965))) (node (node (lf 783713206178758790) (lf 16443220149) (lf 123709823844512) (lf 86871619387416)) (node (lf 50031738724379) (lf 139100906021021) (lf 925743) (lf 704547)) (node (lf 123705863938201) (lf 14698504331) (lf 3383707) (lf 128655746220096)) (node (lf 4094009387) (lf 66526426882073) (lf 3342663) (lf 16912449656))) (node (node (lf 12013756563) (lf 66524279136281) (lf 15638225095) (lf 138548666662936)) (node (lf 102815008776339) (lf 175926223011896) (lf 1666395641519685682) (lf 11677384750)) (node (lf 368681) (lf 1062970472097464460) (lf 3522847) (lf 933955)) (node (lf 166029410254886) (lf 121510733373595) (lf 3244381) (lf 166029410254886))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 120960977551514) (lf 3490145)) (node (lf 15944596496403) (lf 106115288604825) (lf 1859783) (lf 10469425180)) (node (lf 120409073868947) (lf 106115557105825) (lf 68727329415253) (lf 11677646894)) (node (lf 1417385) (lf 1622158) (lf 3162407) (lf 16913031292))) (node (node (lf 10134610055) (lf 32439284441139) (lf 105181121517887267174711324) (lf 3244399)) (node (lf 47832446984211) (lf 103366643826858) (lf 130307900334283) (lf 95668115193886)) (node (lf 121508719730837) (lf 1679555) (lf 2072701) (lf 15033172022)) (node (lf 3825541159) (lf 6241820755) (lf 3506487) (lf 14630715482))) (node (node (lf 11476885643) (lf 3825639445) (lf 139103053652125) (lf 3539321)) (node (lf 119309428072601) (lf 68723839311901) (lf 132507057873069) (lf 11677319203)) (node (lf 87971601793174) (lf 15638012103) (lf 3187075) (lf 131953878499386)) (node (lf 102816082665643) (lf 14832803989) (lf 3522881) (lf 1876088))) (node (node (lf 1812127763) (lf 1396146674501828646) (lf 13060772240729089523746) (lf 105563317338136)) (node (lf 50031738740763) (lf 139101174472861) (lf 925805) (lf 15033720928)) (node (lf 1008911880453079196) (lf 6241755211) (lf 3375385) (lf 704579)) (node (lf 11611234445) (lf 123159866671304) (lf 3162451) (lf 11611234445)))) (node (node (node (lf 1204363) (lf 96218677297294) (lf 53332555817045) (lf 3195235)) (node (lf 86321931657363) (lf 1531963) (lf 127558517047462) (lf 13087506460)) (node (lf 8043618172539944263826) (lf 106115489988768) (lf 112434676543674628493180980) (lf 15369355310)) (node (lf 1876141) (lf 925793) (lf 3326247) (lf 1876054))) (node (node (lf 13355901063) (lf 63225878470707) (lf 123709890977949) (lf 3424627)) (node (lf 47832446984199) (lf 1548349) (lf 129758144512170) (lf 10603749406)) (node (lf 8117414155484147122316) (lf 1876169) (lf 1711436585662906428) (lf 16107044918)) (node (lf 11879653543) (lf 7852466261) (lf 3326265) (lf 128657893703776))) (node (node (lf 96217938911371) (lf 12685058227) (lf 9298154428528259072156) (lf 3391869)) (node (lf 972878685320454294) (lf 106115557187757) (lf 139104396091565) (lf 12482723875)) (node (lf 88521357631641) (lf 58829979623499) (lf 3293443) (lf 12885450816)) (node (lf 129205167055019) (lf 1540279456911474710) (lf 3227973) (lf 15704457322))) (node (node (lf 10134659219) (lf 1515577) (lf 893029) (lf 119856968712216)) (node (lf 87421711769739) (lf 9298023808194401697948) (lf 132506990739632) (lf 16107462768)) (node (lf 352291) (lf 7315628109) (lf 3391773) (lf 15033172035)) (node (lf 15906250925) (lf 1794139) (lf 3490135) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 132503030849705) (lf 68725718605853) (lf 3178857)) (node (lf 117108525703317) (lf 1414163272303001642) (lf 16175145161) (lf 15369207836)) (node (lf 51129237069845) (lf 614467) (lf 138554908639412) (lf 11677925422)) (node (lf 30239724216359) (lf 63228026200147) (lf 3440943) (lf 983126))) (node (node (lf 2885902347) (lf 102816485367955) (lf 121510733389981) (lf 3309941)) (node (lf 86871620378770) (lf 68723839311931) (lf 129207784521898) (lf 123155906297886)) (node (lf 157232243359766) (lf 1026937276964864194) (lf 139104664395965) (lf 105565599039546)) (node (lf 15637881001) (lf 14564368595) (lf 3473723) (lf 138553498501216))) (node (node (lf 10671480967) (lf 12416622741) (lf 193520556802136) (lf 3539325)) (node (lf 50029859676187) (lf 139100906021045) (lf 9298226494919463764140) (lf 1597475)) (node (lf 123705863954585) (lf 15772262603) (lf 3482023) (lf 123158187999296)) (node (lf 8633913991695816810658) (lf 53332287348821) (lf 3162439) (lf 138554572243056))) (node (node (lf 10403111059) (lf 35737953558553) (lf 1941733) (lf 131951596797976)) (node (lf 120407060603027) (lf 1581121) (lf 64329148424243) (lf 1335416)) (node (lf 1400995) (lf 15906611405) (lf 3408159) (lf 15705071722)) (node (lf 8707709976289488486540) (lf 1558296054712582170) (lf 3440987) (lf 8707709976289488486540)))) (node (node (node (lf 581639) (lf 864788446912544936) (lf 53332555702301) (lf 3309933)) (node (lf 47830836387863) (lf 103916399648939) (lf 7315742763) (lf 10469965852)) (node (lf 1279072875734867994) (lf 1663171) (lf 1693419988130267224) (lf 548918)) (node (lf 11745435815) (lf 120410819158163) (lf 3326259) (lf 15369715802))) (node (node (lf 10403029131) (lf 3825639475) (lf 139103322218701) (lf 3408249)) (node (lf 1253401) (lf 68723570860077) (lf 68726792233005) (lf 131951999451166)) (node (lf 157232243359766) (lf 13490512007) (lf 139104597278908) (lf 119859250413626)) (node (lf 32438747488267) (lf 14832836821) (lf 3375425) (lf 16108003440))) (node (node (lf 1204243) (lf 9002857885867424759956) (lf 15101296800) (lf 10939990040)) (node (lf 32437673615379) (lf 106115557138589) (lf 876591) (lf 1335382)) (node (lf 123708011454621) (lf 15772246155) (lf 3391755) (lf 131954281152576)) (node (lf 7315234859) (lf 66526963769429) (lf 3162443) (lf 7315234859))) (node (node (lf 14161240211) (lf 66524816023577) (lf 15638225063) (lf 86871887822876)) (node (lf 120407194820755) (lf 21475369020) (lf 1666395090623021106) (lf 102266258800686)) (node (lf 10773348927599370633250) (lf 13624729743) (lf 3178789) (lf 1597554)) (node (lf 97318524510375) (lf 120410684874907) (lf 3318163) (lf 97318524510375))))) (node (node (node (node (lf 1204359) (lf 792729753094504590) (lf 990912328639266970) (lf 3514795)) (node (lf 46731190542357) (lf 105565532881048) (lf 1859751) (lf 102265050841116)) (node (lf 120409073868939) (lf 106115288670369) (lf 68727329415221) (lf 119858445107246)) (node (lf 1482921) (lf 13557612686) (lf 3211559) (lf 14630469718))) (node (node (lf 11208351879) (lf 63225610018867) (lf 123709890978005) (lf 3285391)) (node (lf 30238650327047) (lf 103366643826842) (lf 130307900334251) (lf 10603642910)) (node (lf 6936696433977169445004) (lf 1745091) (lf 68727329235005) (lf 827446)) (node (lf 7046766631) (lf 7852433491) (lf 3522871) (lf 138553095848026))) (node (node (lf 13624369291) (lf 7852204085) (lf 8265136760400524181660) (lf 3187075)) (node (lf 828750302635278484) (lf 68723570810909) (lf 139104127639757) (lf 11678277678)) (node (lf 87971601793166) (lf 15638143177) (lf 3195139) (lf 12483182650)) (node (lf 129204361732267) (lf 9003002018649834406036) (lf 3547567) (lf 16913309820))) (node (node (lf 3422740499) (lf 1396146674501828630) (lf 1053967672365564066) (lf 10201096216)) (node (lf 50031738707979) (lf 139100905971869) (lf 925801) (lf 15704342563)) (node (lf 1008911880453062808) (lf 7315497035) (lf 3424537) (lf 1597526)) (node (lf 15906218155) (lf 123159866671256) (lf 3359063) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 106114751783085) (lf 53332555817037) (lf 3228003)) (node (lf 99516071190675) (lf 33539064487979) (lf 1908841) (lf 10469687324)) (node (lf 8043618172539944263818) (lf 106115221553312) (lf 112434676557187076642734132) (lf 128654538260526)) (node (lf 1876149) (lf 184725470445644) (lf 3309867) (lf 15704342614))) (node (node (lf 13356032135) (lf 63225610002451) (lf 139103053766869) (lf 3506547)) (node (lf 87421443301523) (lf 35738222026805) (lf 1062978719843958954) (lf 13087522846)) (node (lf 8117414157133615890572) (lf 1745101) (lf 1711436585126035516) (lf 933942)) (node (lf 12416524455) (lf 7852499029) (lf 3359035) (lf 131956428636256))) (node (node (lf 10671480971) (lf 12148170901) (lf 9298167940976408625308) (lf 3416479)) (node (lf 972878685320454292) (lf 106115557187741) (lf 132507057627309) (lf 12483584058)) (node (lf 106113677910173) (lf 58829979607051) (lf 3326211) (lf 13087801408)) (node (lf 129204361715851) (lf 1540279456911376406) (lf 3260741) (lf 138554169589866))) (node (node (lf 10403094675) (lf 35737953558581) (lf 958565) (lf 123155503644696)) (node (lf 102815008792731) (lf 9298023808194401632412) (lf 16175169712) (lf 933923)) (node (lf 417827) (lf 14832738507) (lf 3490077) (lf 15033983072)) (node (lf 12684992653) (lf 51133398212635) (lf 3539287) (lf 12684992653)))) (node (node (node (lf 873787397950750854) (lf 132504104607919) (lf 68725987057749) (lf 3211625)) (node (lf 954862087519248530) (lf 1414163272303001626) (lf 16175145129) (lf 128653330300956)) (node (lf 51131384569877) (lf 680003) (lf 134705476960436) (lf 138550143057966)) (node (lf 30239724199943) (lf 63228026216531) (lf 3457327) (lf 16912449622))) (node (node (lf 5033385995) (lf 102266662445218) (lf 139103053766813) (lf 3342709)) (node (lf 83573018345606) (lf 33539064504349) (lf 1941613) (lf 10604027934)) (node (lf 157232243359766) (lf 1630279) (lf 139104127525053) (lf 12482797626)) (node (lf 1044936280432255142) (lf 14832804051) (lf 3506491) (lf 15704342629))) (node (node (lf 11745222791) (lf 16443187381) (lf 123709890961569) (lf 3383707)) (node (lf 32437539397651) (lf 103916399599773) (lf 9298240007367613317292) (lf 1335363)) (node (lf 123708011454623) (lf 129207314784459) (lf 3514795) (lf 12885729344)) (node (lf 8633859947400709554314) (lf 66526963769431) (lf 3211591) (lf 983154))) (node (node (lf 12013723795) (lf 66524816023607) (lf 2007269) (lf 10201481240)) (node (lf 102814874558603) (lf 175926223011896) (lf 1666395641519816786) (lf 16912449571)) (node (lf 1466531) (lf 14832738445) (lf 3440927) (lf 16107044931)) (node (lf 1433647) (lf 1558295504352788506) (lf 3490139) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 1080961229026328744) (lf 68725987057693) (lf 3342701)) (node (lf 47832447000599) (lf 103916399583387) (lf 7181459531) (lf 138548935098396)) (node (lf 103914654638235) (lf 1728707) (lf 1693419988130267192) (lf 1597494)) (node (lf 11745419399) (lf 116562394103954) (lf 3359031) (lf 128657491050586))) (node (node (lf 10403045515) (lf 3557187605) (lf 123709890863261) (lf 3424633)) (node (lf 48932092846103) (lf 68723570860061) (lf 110016382146554406048989228) (lf 10604134430)) (node (lf 88521357615247) (lf 13490512007) (lf 139104060407996) (lf 123157785346106)) (node (lf 58827831894059) (lf 16443449557) (lf 3408193) (lf 933989))) (node (node (lf 1543675923) (lf 31339772796967) (lf 15101264032) (lf 95667712540696)) (node (lf 50029859659795) (lf 139101174472885) (lf 201218144944174) (lf 14630469667)) (node (lf 123708011454617) (lf 129207314768011) (lf 3178773) (lf 12885835840)) (node (lf 7315365933) (lf 66526963769369) (lf 3293515) (lf 7315365933))) (node (node (lf 14161436819) (lf 94298575369917379513745432) (lf 1908935) (lf 10469269532)) (node (lf 102815008776331) (lf 21475369016) (lf 2007157) (lf 105564793733166)) (node (lf 1384611) (lf 1654982) (lf 3195173) (lf 983107)) (node (lf 97318524510351) (lf 120960977617098) (lf 3375457) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16f43eec6570ae5 0x16523f0c1370fbf 0x1041c145958c82 0x1f9632b85bc8fc7) (w 0x19d23f3c7df05f9 0x1fa63e987af07be 0x16a3f5c0e5026d 0x15642e247ed8082)) (q (w 0x170a3f7c2ff0b8b 0x1fc62bc82ff0aae 0x17043f9c6410c7d 0xbfc3fbc51f0feb) (w 0x1fee072873e8ff3 0x18ea2c9c6570b25 0x180a3fec13b0fba 0x200631f87ff8c82))) (q (q (w 0x4ec401c7dd0bfd 0x201e32b863a900b 0x16ba404c6570bfd 0x170417f45af8cae) (w 0x148431f85531017 0x203e32085c0901b 0xffa403c8070b3d 0xc84255481186b2)) (q (w 0xcdc1bf4813863a 0x205e1c687c8902b 0x15ea40cc03f0705 0x734106457b8ab2) (w 0x1e8420986989037 0x207e0758146903b 0x1a62410c0ab0fd5 0xcdc1c248238566)))) (q (q (q (w 0x1a940e686a8904b 0x20a61c68744904f 0x1d72415c0b10291 0x39409c482d871a) (w 0x16663238598905f 0xbe2418c27704c9 0x26c09d4833856a 0x78c0f3853a906b)) (q (w 0x20e62d785bc906f 0x52241dc2fb052a 0x15dc09d483d82ae 0x5640ad8754907f) (w 0x1d5421587629083 0x130427548438ea6 0x1a441ac8696908b 0x21260af845c908f))) (q (q (w 0x1f7c09d484b8856 0xa0c0c847df85fa 0x213e1f1845e909b 0x21462b086270b9d) (w 0x214e326864f0c01 0x51a42ac2db054d 0x1b7400b485780b2 0x16437d48598ece)) (q (w 0x21762ad864a90b7 0x170c302c6070c09 0x218610d830e90bf 0x15ca2a9c5530b45) (w 0x193c2df457390ba 0x219617e88638c9a 0x17fc433c6570be1 0x21ae2ab85b690d3))))) (q (q (q (q (w 0x15d42d8c64f0b61 0x21ae43585f690db 0x1b863b586e1002d 0x5a437c8670c95) (w 0x5a438c6f90f0a 0x5a369c74f0da6 0x5a372c6e50ede 0x222367c7390d9e)) (q (w 0x1172428c32310a2 0xf8c1f08335087a 0x10e419a487388be 0x7b41864875887a) (w 0x213243bc2e30a7e 0xd4c202484d850a 0x16438348798866 0x21f6215845c90f7))) (q (q (w 0x4322aac5550b2d 0x422086c10f001a 0xffa087c011002a 0x167a2cbc31d063e) (w 0x1fd4290487f8cae 0x220e43f85bc9103 0x155c2d2488584d2 0x22262bc8269110f)) (q (w 0x222e23a84770a71 0x15dc446c6410bd5 0x179a448c3cf111f 0x225631d88938cae) (w 0x2ea44bc5530aed 0x1b2c00b489980ea 0x83c18646cb8e3e 0x1c8413b87949137)))) (q (q (q (w 0x10cc19a489d8ea2 0x1c841eb8730913f 0x224c2ff48a18e4a 0x2296327864c9147) (w 0x179a2abc5570af1 0x9dc3d945e78fca 0x15fa453c7250eaa 0x22a60be85a90c92)) (q (w 0x1c1416582130321 0x7a439d878d0dba 0x22b602781469157 0x1be442648af81fe) (w 0x22c616682d10f8e 0x4d2459c0590411 0x1b740c848b59122 0x172419146dd8f1a))) (q (q (w 0x5d40bb82a4916f 0x11d423b853a9173 0x213645c884d1177 0x1be63e386f90321) (w 0x22e61418285109a 0x124a45ec4db0fa9 0x15442c148bf89b6 0x1e4201455182fa)) (q (w 0x230602681468b07 0x3ec461c0af0289 0x231e16882a6918b 0x1b92464c85f05f9) (w 0x812465c7090396 0x1340a548cd839a 0xc02468c0ff119f 0x1640a548d3910a)))))) (q (q (q (q (q (w 0x235e10b830891ab 0xa5c46cc5b10b41 0x3f400b48db84d6 0x237e32785f291bb) (w 0x238e1f988e18bd2 0x4ca472c8970265 0x190441f48e78af6 0x16542d1483f8b46)) (q (w 0x168e10c830c8b2b 0x9641e28125012d 0xdfc021805a824b 0xdbc19a43c5870a) (w 0x23a622e837f063a 0x492475c8910275 0x136435d412580da 0x1a7a477c6bd11db))) (q (q (w 0x1d1a478c2b50566 0x1c5a479c69b0566 0x81247ac683058a 0x23de10884ef03ce) (w 0x5a3f8c7f10275 0x1e62363c6c70e06 0x82247cc69301aa 0x23f602888fb8396)) (q (w 0x1c4247fc34709e1 0x1c3a480c7c909ba 0x240648084db09b2 0x240e38283d70e29) (w 0x1c24482c4dd0f59 0x1ed420a8798920f 0x12541a449098d26 0x78c0f884b09217)))) (q (q (q (w 0xa240d8830c921b 0xe12487c257050e 0x123c27849118682 0xa2c0c382869227) (w 0x6140c58288850f 0x24562de82fe8517 0x190431649178ab6 0x1eba48cc5b30c5b)) (q (w 0x13b43d7491b89e2 0x195e32b8628923b 0x6d4278491f8b7a 0xc6c18e837e9243) (w 0x249643182fa9247 0x193c2d049278a5a 0x24ae11182a49253 0x113a42ec85d0c51))) (q (q (w 0xc9c2cb840901e2 0xc9e18e831f064a 0x1352496c38d0f21 0xb41c2492f88ea) (w 0x92c12982a69263 0x24d62de82fa9267 0x99249bc839052d 0x78c0eb45958b2a)) (q (w 0x150a49cc2a70556 0xc2be893b8c8e 0x123c28f493d82fa 0x25062818520927f) (w 0x1b024a1c3df0a41 0x193c31549458a02 0x1e5c28087948c57 0x18a427c49478f26))))) (q (q (q (q (w 0x252611186298ab6 0x12dc275494b8b7a 0x253e2ab8132929b 0xb2c04bc3c1012d) (w 0x254618580c7019a 0xb144a9c5bd05f9 0x1f3413b875a92ab 0x25164a286c292af)) (q (w 0x150e2a285430005 0x1f5a2a2c35b0705 0x9a4135827b045a 0x256e10b892c92b3) (w 0x156e2ad859f04cd 0xe124aec21709e1 0x160c0a5495f805e 0x140427d458381fa))) (q (q (w 0xa5446c826a92c3 0x9a4403852292c7 0x259e41c82fc92cb 0xbf24b4c1e103b1) (w 0x2194296496b856a 0x25b64af820c90cb 0x25be10689690415 0x167a4b8c3b7089d)) (q (w 0x5d41064917922e 0x19e24b7c96f02e6 0xa624b9c27504ee 0x6fc38a49759072) (w 0x9dc37f41bf8e92 0x40c20149778df6 0x15662ac85b892f3 0x250a2dcc5010a59)))) (q (q (q (w 0x1641c1494384f6 0x25f62d7864a92f7 0x12d24bfc0550291 0x19ba4c0c045008e) (w 0x1ecc453827b02a6 0x26161ac83869307 0x148a4c3c27705fd 0x130425649899002)) (q (w 0x64c0dc820c9317 0x14fc1e18446931b 0xab429e498f8a76 0x130429c499189fe) (w 0x265613b86aa9327 0x51a4cbc22d09f9 0x227a4ccc0450082 0x266e1ff889f885e))) (q (q (w 0x99a4cec3bf0a2d 0x2394133499f9106 0x268e13d809b1343 0x14f24d2c2510a79) (w 0x100a4d3c40b09fe 0x236414a49a9820a 0x14fc12d853891b3 0x78c0f482089357)) (q (w 0x26be0d68208935b 0x26c64b780450419 0x19aa4d9c22d052d 0x26d644e827b02a6) (w 0x13aa4dbc3b9073d 0x203c17d49b9892a 0x26ee1c687d0901f 0x10224dec3c30a7d))))))) (q (q (q (q (q (q (w 0x17924dfc31d063e 0xe642f2c5c90c8e 0x191c2ee49c18646 0x270e0ab81448bbb) (w 0x23763d2878111b9 0x271602a80590d8d 0x51401f887b01fa 0x154415487b8292)) (q (w 0x271e24785229057 0x24e24e4c48f0919 0x14f249cc2ab02ea 0xd140db49cb85a2) (w 0x273613d8760836f 0xcd24e7c3fd0295 0xafc34449d18852 0x27561de833493a7))) (q (q (w 0x8824ebc42907fd 0x54422e49d98316 0x27761a1833493b7 0x100a494c9290be5) (w 0x109c4e849df86de 0x27861ed852093a3 0x73c10649e38a02 0x279e02c838693cb)) (q (w 0x1976334865d002d 0x19a618782530619 0x27a60c3818b043e 0xc8c001893b0b91) (w 0x21c04280311277 0x8ac49e40318182 0x96c28c4085844a 0x5fc00b40878a6a)))) (q (q (q (w 0xc2c0d8828882ff 0x55c22e422b861a 0xcbc1f4845e8a33 0x1d441e45358652) (w 0xab429f49eb828e 0x27be1df853893db 0x1a3a4f8c559052d 0x11524f9c78701b6)) (q (w 0xcbc22548c99192 0x24dc17e44498892 0x24de0aa88c48897 0x14f24fac35906fd) (w 0x200c22a49f78856 0x277e4ef840893f3 0x15d24fdc09d026d 0x21b409c49fd8c9e))) (q (q (w 0x99a500c29713ff 0xe5c11683f31252 0x27ec43682989253 0x20fc1334a0381a6) (w 0x281616282fa907f 0xbea503c2510a2d 0xdd426a48819102 0x282608182a689ab)) (q (w 0xc2a505c21b09d9 0x27f42f94a0d82b2 0xf8c1f0833493fb 0x284613e82fe941f) (w 0x13c427581ed09a9 0x94412d82a49427 0x285e0698136942b 0x27ec04e83d91121))))) (q (q (q (q (w 0x286620883f49123 0xf124d7c9af0419 0x206250dc385004e 0x21a422a4a1d808e) (w 0x18ba50fc3f310d3 0x28862fb84f70c0e 0xd442a785bb0bc1 0x3c40a34a238006)) (q (w 0x1bfc4bb82fa944b 0x221e44385ec944f 0x225c1334a2984ce 0x17ac3ff8454912f) (w 0xf34447813a8fff 0x28b605588b49457 0xc2a2e9c5d30645 0x180422a4a2f85ca))) (q (q (w 0x1a0a326c64d0c9e 0x1044209871705b6 0x28ce1678a0c9463 0x283251ac40b08a9) (w 0x20242cf4a3785ca 0x2026027814a8b3f 0x4ea51cc8630a5d 0x21ca2bcc6070af2)) (q (w 0xe343884a3b82be 0x17b630385ec947b 0x281251fc15508bd 0x169a520c6090b8a) (w 0xa41bf45a78b8e 0xafc14b40298706 0x29160af830a9487 0x4da31fc80f0c7d)))) (q (q (q (w 0x17ae2f586410aee 0x1bf2407c3d308b1 0xe343844a478552 0x2ac09b47118e22) (w 0x182c32385c89493 0x17f431a45c98646 0x292e191850d0ba2 0x180c526c88d0799)) (q (w 0x17362e68322949f 0x197a434c86907e1 0x1bec4bb827b02be 0x275e1ab89d694a3) (w 0xc8a529c0e507e9 0x55c22f45d18ba2 0x295e13e82fa94ab 0xc8a52cc2fd0dfd))) (q (q (w 0xe6e1cd85e58bca 0x17da52dc48f09d5 0x41c20445f78c0e 0x17c63f285f094bb) (w 0x11523f2c0ab04cd 0x2ac37d4a419482 0x2986156830894bf 0xfca531c3d308bd)) (q (w 0xef422f4a6581a2 0x109c4084a6788ba 0x29ae16782a694d3 0x6d41844a6d81de) (w 0x29c61aa833494df 0x4e2539c48f0a39 0xfcc2f9864f0aea 0x4e253ac0d50be7)))))) (q (q (q (q (q (w 0x9d417f4a7781aa 0x6860b981a094f3 0x145a289c4770a25 0x5e4233451788ee) (w 0x8e60bb823888cf 0x7520e9c17503a5 0x5d40ec41d582ea 0x75e0ba81d683b3)) (q (w 0xe821cfc31f073d 0x11dc28a43a1863e 0x8de0bb82368a2b 0x134a1b0c31d06c1) (w 0x11d426b44d388ea 0x134623a84d089af 0x26da4e2c04f1389 0x11dc4ce431f863e))) (q (q (w 0x25a60ba8968933b 0x21a4dbc477140d 0x5b40e140878786 0x70e235849282db) (w 0xd42249c46f0a19 0x11bc2874351862a 0x142e237850a8a1b 0x8c2119c16f0465)) (q (w 0x11b425f423182de 0xe6618b8398897f 0x6620cdc16b0335 0xc4c19c419982d6) (w 0x11960b884648673 0x242a287c46b117d 0x1344f248bf8676 0x22c645888b89217)))) (q (q (q (w 0x237245cc9b50f29 0x13c2a248dd8dea 0x26d618a8a228a8b 0xa503c32911d1) (w 0x153c001454d8a9a 0x151e2a380028a9f 0xa2a4c5490005 0x157401d40038a96)) (q (w 0x152e2be817c8077 0x5f22aec57f02f9 0x172c191417d8b02 0xc8e2e783228afb) (w 0x137a2bfc62509bd 0x188426f45818c46 0x15b6327856c89bf 0x159a01dc64f0075))) (q (q (w 0x181c2b445678c82 0x15be303856e8ad3 0x182a2b8c5c70ae1 0x191c2ea45c78c8e) (w 0x161632385848b97 0x183226fc64709bd 0x19242a345cf8c92 0x1576324855c8a8f)) (q (w 0x183a2bec6490af9 0x18e42a445d58c72 0x173631c85cc8a93 0x16222ecc6270bb1) (w 0x189c00145898c4e 0xc8e31383228007 0x178a2efc5fd0bbd 0x17f42a645e38bfa))))) (q (q (q (q (w 0x17462fe85d08a9b 0x16322b1c5bb0ac5 0x16ec2c8458d8b76 0x16762dd859c8b23) (w 0x153a2d6c5bb0b59 0x5cc00b454f8b76 0x60e0c1801682e7 0x5a0bcc179002d)) (q (w 0x5d400b416982d2 0x5de0bb801682eb 0x5a0c0c181002d 0x1a8c00b45bb8dae) (w 0x181e37880168bfb 0x5a305c6ed002d 0x1bd400b460d8d02 0x5e37480168c1f))) (q (q (w 0x642004c0090321 0x4c0c8400f801e 0x64636c81908027 0x1196234831908c9) (w 0x26da233c47108cd 0x11dc04346218772 0x5e61908178810f 0x16ea0b4c6d502d1)) (q (w 0x1dc40c845bb8622 0x17f635785fc8323 0x182a303c77d0c0d 0x1a34306460b8ef2) (w 0x183e3c0860e8c1b 0x213200bc775002d 0xcc4503462385a2 0x189e2e282fc8c4b)))) (q (q (q (w 0x290a31cc5b1052d 0x240bb464181b6 0x10fc22e4647801e 0x193e15982fa8c93) (w 0x20fa340c37509dd 0x1140eb46a38136 0x3403e89388dab 0x148444a83cc8daf)) (q (w 0x1bec52880ab0db3 0x18e631c85748dd3 0x20fa376c0d51491 0x4e435246f18156) (w 0xdfc02183608deb 0x7b44974771870a 0xa9a426c4eb09e2 0xb0c2a84a0781de))) (q (q (w 0x271448886c68587 0x14bc43783f49447 0xafc20a80db1487 0x295e15a8a5694f7) (w 0x75a53ec54f0c25 0x15cc09c4a7f8082 0x1f7409c45738a5e 0x1fd42914a818b7a)) (q (w 0x13ac2478a8385fe 0x4c00486c6950b 0xa0c10c8a87801e 0x1c34185830d050a) (w 0x44600381109513 0x197c34180d513f5 0x2932545c15f02ba 0x14fa526c57707b6)))))))) (q (q (q (q (q (q (q (w 0x9b45304a8d85a2 0x2a3e05587f094c3 0x14a2548c2ad0619 0x171417d4a93896e) (w 0x2a5e43783f2952b 0x2741f988e10799 0x147a54cc39707b6 0xf6c3744a9b89c6)) (q (w 0x55c0af86a50cbe 0x2814431852c8dd3 0xe5c37486ff11ea 0x102c533870514a2) (w 0x109c383843b0d06 0x109e21c87170a02 0xc2a21cc09f0db1 0x109c38a46d984da))) (q (q (w 0x1c4c381870d066a 0x27ec4fe83f2884f 0x57c352865f01aa 0x2a5c29646e982ae) (w 0xfca431c2bf01b6 0x14b432088f589ea 0x2a7626284ee952f 0xbfa54fc42708b1)) (q (w 0x2741e685e78bce 0x197c35283db04fa 0x5740ad81510dfe 0x2a8e1dc853c9543) (w 0x2192552c22d1341 0x21962808415058a 0x135a553c2db0a79 0x12ac25a8aa983ce)))) (q (q (q (w 0x2ab643286fe9557 0x2a2c526c09d1499 0x197c0ab86a5072e 0x2abe3828a8b82be) (w 0x5ca558c09f0799 0x109c22e4ab3804e 0x10e613d8438956b 0x2ade1e6809f0df5)) (q (w 0xab417d85bd1126 0x1bfc38b827d0a7a 0x2a843418aaf155a 0x1c1432f8397156a) (w 0x2a7c1e983e1077e 0x109c381870d066a 0x28aa550c7130e2a 0xf32557c3db013a))) (q (q (w 0x26442904ab5813a 0x224c2e2863b05f6 0x174430e49918bde 0x29f42324ab9897e) (w 0x287401486c694fb 0x13d429043fd87fa 0x1bec5288abb84ce 0x154c44687f3079a)) (q (w 0x1a9404e89fb0aee 0x16f45084abd82ae 0x288a560c7dd157f 0x2b044fd86a501fa) (w 0x11c22e8abd0dfe 0xffc201865f01a2 0xf4c1da83e10e0a 0xcd45508707153e))))) (q (q (q (q (w 0x1c5421387030e1a 0x24c40a444278e26 0x2a7e06981389447 0xc2a431c41510c5) (w 0x138c136852b055a 0x18ec325851d0a42 0x40407e86c69543 0x2af615a88808d8f)) (q (w 0x2b0610c82cd0619 0x2b0e2a785db0671 0x2922555c3591555 0x13142764ac581a2) (w 0x105406d8a96958f 0x35420a83f2952f 0x2b2e12d853e9593 0xfc212dc25b0a2d))) (q (q (w 0x96c29f4a219442 0x1c34543425b8a72 0x102c518853e950f 0x2b360d481c29463) (w 0x111622184450669 0x96c4f7c3bd13dd 0x12e625c8528959f 0x14a429681df097d)) (q (w 0x14a4247894c95a3 0x119427c494d8a3a 0x2b561418a8695a7 0x124a56bc34509d5) (w 0x2b6628e8523048e 0x296615682e514b1 0x2b3628e8acd0a41 0x18ec30bc57d0c2e)))) (q (q (q (w 0x17342fd842495b7 0x13ec13086fa884b 0x13dc035839884c3 0x9841e6439989f2) (w 0x1736326852c84c3 0x17ee2e8861d15a1 0x12e21ccc5e50731 0xd7c20244b98a02)) (q (w 0x162c0cc45e5820e 0x2b761fd82a695a3 0x4ea56fc2d10551 0x293c22a4ae18156) (w 0x2b9615988c895c7 0x289a573c41f08a9 0x8e2513c2ad05a2 0x2bae1548ae9849a))) (q (q (w 0xd1c4224aed8556 0x2bc607b82a895df 0x2bce202807d073d 0xcbc214835713ae) (w 0x2bd60ae845c93af 0x13aa57bc09d079d 0x1fc36b4a939526 0x12ac0e484d695f3)) (q (w 0x4940674afb896a 0xaa2092c30b019a 0x213257ec2cd0392 0x253257fc329092a) (w 0x96a4a6c8a50fe6 0x10c419a4b018996 0xdd45544431886a 0x13aa554c4ab096a)))))) (q (q (q (q (q (w 0x130c2554b03894a 0x2c1e26184ea960b 0x14f2579caf307fd 0x1ec11c4b0985aa) (w 0x1162585c2a50552 0xba429f4b0d8856 0x123c4224b0f8992 0x2c4e0f0821c9623)) (q (w 0x2c56195832f084d 0x232258bc40b08b1 0x2c3c3414b19856a 0x4da587c40b0826) (w 0xdc41ff4b1b8136 0x40c1544b1d86ea 0x10443258a92963f 0x2c86266853a9527))) (q (q (w 0x2052591c35506fd 0xafc54b4b258696 0xf2c59283f0952f 0x2bca593c89310ce) (w 0x2aa65558aa9065e 0x1bd2594c3b51021 0xd4c5794b2b938a 0xdc0328ac2965b)) (q (w 0xf2c1f883f30042 0x1b1c37a4ac3879a 0xf2c1c8840901a2 0x1bd61bf8029066e) (w 0x79c0e94b2f86b2 0x2cce3ee88349663 0x177645b85dd06a1 0x9042864b3586c6)))) (q (q (q (w 0x14ea59bc4f709fa 0xee44084b398992 0xf6455843b98786 0x2cee1978b2c9563) (w 0x1012554c3591551 0x8419c4b3d8862 0x96a59fc3cd0796 0x2b0a5a0c335098e)) (q (w 0x29cc5494ac3872e 0x18044a686029527 0x17ea5a1c455129b 0x12d22fdc52906d6) (w 0x2d1e1ae8b458fc6 0x130457789ef07c9 0x2a4e31d8a929693 0xdfa594c3bd1651))) (q (q (w 0x2ca41f28b4b8676 0xd545824b4d86b2 0xff603e83fc960b 0x2d3e1ac8811080a) (w 0x2a1a400c80108a9 0x111a543c2e305be 0x14044a64b518656 0x2d4e16882a4929b)) (q (w 0x1c1a5aac0d10271 0x224c4338ac3165e 0x1c0430485ff0af6 0x13d41334b2f8d8a) (w 0x27c13d8ab116af 0x17fc44986090b4e 0x1c14597871296b3 0x2c9a597c7091206))))) (q (q (q (q (w 0x2cbc22a4b5b872e 0x2b0a597c7091206 0x1152561c8671126 0x1c4c4808717129a) (w 0x34c0688a46929b 0x1a0c35280ab026e 0x2a1c5448a0d02a6 0xd6c266821b03ae)) (q (w 0x1bd637a84eb09e2 0x197c13083970e0e 0x250c247826d12ee 0x18242bd851d0a42) (w 0x180c3f986571126 0x24ea130c5ff0df6 0x84052834d069e 0xe5c1e583cd07e2))) (q (q (w 0x227c543853c869b 0x1c343818495092e 0x1bec13689770dea 0x1bd410d8ad492ef) (w 0x13c426682ff0dfe 0x128427e46f589d6 0x148c24786f4948f 0xd3438386fb12ee)) (q (w 0x13fc2818b590cbe 0x219c3f986fb04c2 0x180c2e2857b1126 0x1c0438586090bfe) (w 0x1154480870f0d8a 0x1c543898b2f129a 0x98638489030e0a 0x142a1a6c4791089)))) (q (q (q (w 0x2752285c5d10c6a 0x10dc29e46c586de 0x9241d6850a8deb 0x142e1ae8382875b) (w 0xeb629783ad0a51 0xcd24a6c37109d5 0x25de2608aef13de 0x2756194832f07c9)) (q (w 0x2a1e1c38047028d 0x86427781f10619 0x25364a6884c9513 0x4f2505c4971415) (w 0x9640674ad593fa 0x115456185fe819f 0x2d662cd8230965f 0x185a5aec5d10c69))) (q (q (w 0x1384380870b0ffa 0x1ff62058b4e8c2f 0x1c2413084110e0e 0xe1a5afc7171202) (w 0x1ff41304b618682 0x140452f86168ffb 0x98420d84170e2a 0x2d7c38b87050e12)) (q (w 0x185e38489030e26 0x1bf252fc515078d 0x197c36b827d157a 0x53c0a689c50dfe) (w 0x26411181450296 0x224c32b83cd09f6 0x1c2c38a850115b6 0x1c1451e84e10e02))))))) (q (q (q (q (q (q (w 0x10141ac84030722 0x1a94383840b01e2 0x107c34187130c2e 0x98420884170836) (w 0x98422987090e2e 0xd740e946178e12 0x28c436bc4ab095a 0x2cfa518c4c1161e)) (q (w 0x14f255ec8b70b96 0x2962587c4ff14b2 0x13fc27b86310b8a 0x13044c984630a7e) (w 0x1a0c20587111462 0xe5c38482610826 0x185c38387130e0a 0x28c61978b008e23))) (q (q (w 0x224c2e28b0f15b5 0x1dc419b83cb0bde 0x102c380870b1462 0x1c5427084130d06) (w 0x984207840d1202 0x1c4c38383970e22 0x114c38486170e0a 0x1ff4388c2610e12)) (q (w 0x296615982fc8ffb 0x2cac09c80fd0d49 0xa5c37e4b0181a2 0x13d429e82ad144e) (w 0x13641b48adb09fe 0x15d43ee85b10b7a 0x1ff438787010e16 0x34438987050726)))) (q (q (q (w 0x98420583910806 0x2c3e38a86170e22 0x2c0435289110d8d 0x1c1437d8b0f1492) (w 0x102c1c8840301a2 0x2af2363c71104c2 0x534341841d0832 0x2ac32f86a5028a)) (q (w 0x2c041e68ab10132 0x1c0438587dd1126 0x2cae0d681a0961f 0xcd424a848d09e2) (w 0x1a944e28055073a 0x1c0c580840315c2 0xdfc1a983850e1a 0x291c14a4b018df6))) (q (q (w 0xab451386fd045a 0x18545664a278df6 0xce429e85cb09fe 0xf341e58a27015a) (w 0x15dc2d8862b111a 0x16f431d8b010aea 0x1bec51e84e1161e 0x102c38483850e2a)) (q (w 0x1c1430b871104c2 0x1ff4387870308ce 0x14f2388c6c70e26 0xe8c56d84ff144e) (w 0xda438a8a31066a 0x1564315890109b2 0x17bc2f488930b8a 0x1c4419b833b0796))))) (q (q (q (q (w 0x102c380870b0e1a 0x1c0c382861704c2 0x1b1c38987fd0e1e 0x134a130c7091206) (w 0xff41ff4617865e 0xe121fec35310f2 0x126c295433d867a 0x1b1e1cb83cc8937)) (q (w 0x2202385c3970795 0xe5c515470f8a02 0x20323fec09d0e23 0x1c5413e89038a02) (w 0x57437f845907a6 0x1c4c22e815b0cbe 0x10e2513c71704c2 0x1bec3898501072e))) (q (q (w 0x1c541e987170e0e 0x10b43828a0f0cbe 0x984513843f08be 0xf4251ec7030e1a) (w 0x237c44683f1164a 0xe5c09d85750aee 0x1a943838705013a 0x5440ad865f0e26)) (q (w 0x289c205842d147a 0x24dc29a4a2784c2 0x2b2437e86a5138a 0x17a42ac88df152e) (w 0x2c9c385864b0bde 0xcdc1c18705072e 0xf4c226862506de 0x98458a845f08ba)))) (q (q (q (w 0x1a0c38b8707082a 0x21ac14c4625944e 0x1ba455687148d4b 0x1c1c20a8625072e) (w 0x98438286830e2e 0xd644804625944e 0x109c1a186e986fe 0x9844eb89008dfb)) (q (w 0x1bf631282610dfa 0xd1c1a189f51099 0x10a45964717884e 0x2c5437e8717138b) (w 0x1ba237ec62504c2 0x116421484270676 0x1ba613086250dfa 0x2bfc38bc3591695))) (q (q (w 0x116421484270dd2 0x1c4c13086250dfa 0x10a62148af28c4b 0x2ada374c8751681) (w 0x2a2c37f827d1322 0x1c541e9862508ba 0x1c141cb83e30cbe 0x223455b46fd84c2)) (q (w 0x1bf420583f10bea 0x197c1bf83970696 0x1ba41f183430e0a 0x1894381870d162a) (w 0x1bf638983d304c2 0x2402513c3430ee1 0x28c237ec7070dfa 0x1c0c386842710ea)))))) (q (q (q (q (q (w 0x1dc251ec2610c4a 0x291e194834315de 0x1bf631286fd147a 0x17e42e28a5105fd) (w 0xcec1bf834b07e2 0x1c141cb8a8b0dfe 0x102c22f87070e2a 0x1bf422c871310ea)) (q (w 0x189413087030e1a 0x10ac5a789008dfb 0x1bfe13086250dfa 0x119c386ca1b0919) (w 0x109c1a18347169e 0x1bf4215845907fa 0x1c5613087030c4a 0x55c10e81ad0919))) (q (q (w 0xd1c1a188ff0e2a 0xff412d8427099a 0x117422c84670dfe 0x189437e842b169e) (w 0x9861308703162a 0xff619a837509d5 0x1732213c09f1251 0x62c10f45cd883e)) (q (w 0x36c1f94625830e 0x1bfe1c687248dfb 0x2c62381c38d0e59 0x104c57247158822) (w 0x286e20f8a409253 0x28f6162841f1191 0x216a520c6ff0e59 0x9f43984a5189b6)))) (q (q (q (w 0x2ab60e682aa9517 0x14ba55bc2c50e65 0x28e44b54acd857e 0x2b6e0e882aa9473) (w 0x1984572c3d90e41 0x1441c14b01815e 0x2c563f38138961f 0x37606e80e10a9d)) (q (w 0xbec58cc2470a59 0x25d44b54b258582 0xab417e4b27856a 0x10fc21d8334965b) (w 0xaaa5a0c4590877 0x2d7e1548b4f849a 0x1ca4009800f0d95 0x10f455b868496c7))) (q (q (w 0x29441c24ab7887e 0x2d9e28084f696cb 0x1cb25b4c0f90551 0xd6439584d9109a) (w 0x1494208872306fe 0x2dae1a183470652 0xe1423382010919 0x1cac47f84dd0df6)) (q (w 0xd0c1a3871f108a 0x2dac399870316db 0x9c1008b2a8e07 0x123439684f11657) (w 0x1c7c395846709b2 0x21141c4872c96d7 0x14042818733157a 0x175c2e784651442))))) (q (q (q (q (w 0xfc42fa888d167e 0x12645a68723072e 0x1cc4390834b16d6 0x1c741c2837f0e5e) (w 0xd0c1a383d30e4e 0x12321c4c70308a2 0x13ac59585cf894a 0x1cba381c37f09e2)) (q (w 0x1cb452886a70ffa 0xdfc1ac87230e06 0x1cb45b68afe8e07 0xe14381872b09b2) (w 0x1c941f186610e42 0xf4c1a383430712 0x1c0e5b583848713 0x14f40b282df16c5))) (q (q (w 0x1ccc06389ef099a 0x1474291850104da 0x1d409c85770fe6 0x1dc420180d101ea) (w 0xef41e083bf076a 0xf4c1f283eb13aa 0x10c365885b0d4e 0x125c398848f06fe)) (q (w 0xe2426c872d0e06 0x137437d838500ae 0x23a2510c72f0e56 0x219438d4a5194ce) (w 0x57c39987230d0a 0xfa4518835302b6 0xe24394871f066a 0x1cbc39884d90e5a)))) (q (q (q (w 0x85c1024abd88ae 0x41407a81d902c2 0xf841da87710806 0x294422b8abd065e) (w 0xe24394848111ee 0x1bec02b86cb10b6 0xe141bf804309ba 0x1cac26c872d0e06)) (q (w 0x10445a140439442 0x104c50f47038a02 0x28860048b6291ef 0x192a528c3d30e05) (w 0x1a9a55ec52916b6 0x105434281510ffa 0x11743308721157a 0x14045288725141e))) (q (q (w 0x130419a8733077a 0x1ca438f84b70986 0x1cbc021838907a6 0x1a144ed86a69687) (w 0x104420a80e30e4a 0x15341f883f70816 0x19c25586110696 0x13ec010846308ca)) (q (w 0xe5c38583cd09ee 0x2d3624c86c90e3a 0x2dae3308a110e35 0x219c32b8b4d0e41) (w 0x140428e863b1126 0x123c397804307a6 0x2d0e3988b4309d6 0x25dc51888751691))))))))) (q (q (q (q (q (q (q (q (w 0x1ca438f8b430e66 0x8125a1c0430712 0x27d43914b498902 0x12c25a1c0431686) (w 0x283c37f4b4d83fe 0x1c841cb8aaf0cc2 0x1c8c5b286a70e62 0x1cbc59183351652)) (q (w 0xe240218b430e5a 0x29ca021c71f0e52 0x7341544b438a02 0x14045618a9296cb) (w 0x1ccc39884110e42 0x1cbc364871d1326 0x2db60b280c69587 0x52a5b7c2110411))) (q (q (w 0xe1a5b8c0fd015e 0x12241064b7380a2 0x2dde0e78b75896a 0x10c5bcc48b0419) (w 0x2c3e0288b0f0092 0x13dc5bdc5010e61 0x1c2c1cb85e90c56 0xcd43998b290e46)) (q (w 0x118c26184c10e5e 0x1ca438f8b470962 0x1cac1ae83370712 0x136c39680430e42) (w 0xf4c58786fb09ba 0x1374395835d0fc6 0x1c6a587cb0f0df6 0x574398866114ae)))) (q (q (q (w 0x295e1de845d07c2 0xfcc1f880e71669 0xe8c52b87250822 0x17141cb87270e3a) (w 0x17bc2ac8a970d0a 0x1c2c2f488df114a 0x39e021833707a6 0x2c14261847b09d5)) (q (w 0x2df624284aa966b 0x238e385839711c5 0x2af40ad84150d09 0x2aa4280845d0e46) (w 0x1cc41f283e90e5e 0xdd42638733090a 0xd541978b7d096e 0xf4c1c48b350e42))) (q (q (w 0xd2c5be4abd8086 0x2a8259ac41107e2 0x175438d857f02ba 0x13dc290846504fa) (w 0x283c39886610a02 0x12640fb8b350e4a 0x17a431588df072e 0x1c8c38588930c76)) (q (w 0x10c19b83d31652 0x2af419a89ef0e66 0x15fe38f87290712 0xf4c3988b4309d5) (w 0x15fc37d84db0e5a 0x1c8c38588930c76 0x10c19b83d31652 0x2af419a89ef0e66))))) (q (q (q (q (w 0x1a1438f87290712 0xe5c4f787331592 0x1c8c38585e911be 0xe2455e83351652) (w 0x1cbc1e9871f0e52 0x8322bfc043066e 0x167411845d58952 0x119411e861314ae)) (q (w 0x13ec27b85210e4a 0x174398850114a2 0x126458783410d96 0x18ec31585ef0b8a) (w 0xe5c56486851126 0x1c8438585e911be 0x10c19b872f07a6 0x2af419a8b290e46))) (q (q (w 0x8c638f87290712 0x7cc0f88b550259 0x2b24342823109ae 0xe5c1e083bd0a4a) (w 0x17a446f85ef0af6 0xcd459487230e16 0x1c7c3948389157a 0x10c19b872f07a6)) (q (w 0x1faa0f9c7210afe 0xd9401c89b50152 0x39447183f70532 0xe5c36482db0e32) (w 0x237c2f785590af6 0xab4399870b0bd2 0x283c4fd86608463 0x35447184130e4a)))) (q (q (q (w 0x1b2c02e82310d0a 0x7cc399853d0682 0x1c8438585ef0af6 0x2c3c021833707a6) (w 0x1c8c1df83bd0932 0xe2455e83351652 0x7ce397871f0e52 0x1ccc4f785d50705)) (q (w 0x8340e6871901ce 0x1c8424c80590916 0x2ca439181f30d4e 0x1ca41c48abd066a) (w 0x39e021872f0e3e 0x1174507815716d5 0xef456187310e4a 0x1c2c2f785c5077e))) (q (q (w 0x1c8c0f986a70e42 0xf4c1c483351652 0x1cb402183370e5e 0x2af407386fb09b6) (w 0x1982073c71f0e52 0x1c7c507872115ee 0x10c19b83d30e52 0x8c6208845483e7)) (q (w 0x27ea11ec4290669 0x3f435381f3111e 0xed4330840301a2 0x1c7c19a8a0f077a) (w 0x1b2c39083890e52 0x10a658780430682 0x10a419783530479 0x8f61c487290e3e)))))) (q (q (q (q (q (w 0x2132214c49d0a55 0x13a4103449d88fe 0x94c06342078906 0x85410b8b6302ca) (w 0x13340ec820709e2 0x198424e89ef0a7a 0x3d444c86a71122 0xcdc20180d101fa)) (q (w 0x136439684dd0df6 0x1cac1a086cb0e42 0x8f43928b0f01ce 0xefc1e0804306fa) (w 0xe241a98335076a 0xed44d4871f0e52 0x1ca438f8353066a 0x10c1a086cb0712))) (q (q (w 0x1f41ff4207961e 0x1b2c103807d880a 0x81e58780430682 0x8f410383bd07c9) (w 0x2adc4a942078712 0x35409c871b0fba 0x10fc2778685042e 0xdbc4bd86a707ca)) (q (w 0x1c7c1de833506ea 0x137437d83890e52 0x39c39584d90e5a 0x13aa11ec2070e46) (w 0x10542b943c188fe 0x12dc2658733058a 0x1c6c34280d50782 0x5540af815b0d4e)))) (q (q (q (w 0xcbc4ea83e908ba 0x1cac26c872d0712 0x81c391804301ce 0x171450843c1847a) (w 0x7cc50785ef0cc2 0x25ec35387290e3e 0x1bec1038b0f06c2 0x7ce073872b09ba)) (q (w 0x16f4449870b0e5d 0x1c8419b83d305fa 0xf9610387230086 0x85c1ffc47f09e1) (w 0x13641ff872c893b 0xffe02180e70e56 0xffc108853d125d 0xe2419a83bf047a))) (q (q (w 0x1364396871f0e52 0x39c39584dd0df6 0x1ccc381872e87ff 0x1c9415683ff0a82) (w 0x1c8c1e981f307ca 0xcd41df823d040e 0x1c6c38f87290712 0x1bec26c872d093a)) (q (w 0x10c073872b09ba 0x23aa021c7310782 0x5440a340e7813a 0xef41da840283e7) (w 0x8f602c8384840f 0xe2607f80fb0d95 0xed61f3832b07d5 0x28821e0cb5d15b1))))) (q (q (q (q (w 0xa1418743e58e52 0xfae141830a87cf 0xdbc4ee43ff85ba 0xc2a24ec383070a) (w 0xb405b457385ba 0x16760ab86fe8aff 0xa922eac19d0409 0x12a37fc2a900f6)) (q (w 0x4a6094812b03de 0x7be141828507c9 0x1c0e43c833b0669 0x16da426c21709dd) (w 0xe3435a4879929e 0x227c20148918d7a 0x23ae162867c91c7 0x8e24a7c22d09f1))) (q (q (w 0x940bb49dd84a2 0x8442774a2180ee 0x295e4ba82fc94a3 0x7a4550c24d05e5) (w 0x221644282fe956f 0x221255ec07702ed 0x9d4469488584ea 0x1fcc28f48d38566)) (q (w 0x2b660e58aec9587 0x2bde0ba81730419 0x2c3e18d831d13cd 0x2a1a59ac21702cd) (w 0x2cc42554a87809e 0x10dc3474b31896a 0x2d761c884fc9687 0x9925b1c22d09f5)))) (q (q (q (w 0x11a449e4b6b845a 0x13ac3de4b7d8632 0x16f443f826496ff 0x3f403c814a9703) (w 0xe7c1db84049707 0x3405b4a5d94ba 0xedc1cf4b85800a 0x10bc55188e2970f)) (q (w 0x2442217c9bf0656 0x14043d348e380aa 0x2e2619d88749547 0x12d25c5c0ed028d) (w 0x1fc25c6c4ad06e2 0x2ac3ef4b8f8136 0x2e4e05583cc9723 0x1a625cac0ef0289))) (q (q (w 0x2e5e3a286bd01a6 0x1d725ccc4c50959 0xe343aa4b9b89b6 0x243034b9d8eba) (w 0x225cfc7c1001e 0x7625d0c213041e 0x1b3a5d1c20503c6 0x1b3e3a0800f0012)) (q (w 0x2e9605880530291 0x8125d3c0fd1185 0x3c004817502e6 0xfc5594ba98322) (w 0x287a559c209040a 0x4c3674bab872e 0x2eb637f8ab28d9f 0xaa25d4c0131751))))))) (q (q (q (q (q (q (w 0x2ebe0e28bad975a 0x1ae4004800f0bf9 0x145a5d8c6b90026 0x14fc29d8bb38786) (w 0x2ede00986d2976b 0x1d640e281cb0012 0x240078bb69773 0x3ec0a54bb78eb2)) (q (w 0x14c0c14bbb815e 0x14044314bbd809a 0x2006400852090c7 0xa925dfc07f0811) (w 0x6bc1024bc184a6 0xb645854bc38362 0x26f64de8516978b 0x25ba5e3c83703ce))) (q (q (w 0x1ef25e4c20d038e 0x26b41544bcb871a 0x92c5e04bcd838a 0x14564de85149783) (w 0x26f620884130d3d 0x1cfc07f80fb0dc9 0x2f460aa8148979f 0x2f4e39f84130d0d)) (q (w 0x52a5eac4c109d9 0x14044004bd780a6 0x1a4420f87a697b3 0xe343e949bd937a) (w 0x51c02082a897b7 0x28841534bdd81fe 0x1ffc3634a21828e 0x2f7e2c286148fff)))) (q (q (q (w 0x31a510cbdd1441 0x25e05880cd012e 0x734066c37509a5 0x95c5e0853d0a76) (w 0xb2c11a82a297bb 0x7fc10782130026 0x4ac1bb804a8547 0x73425a4377824e)) (q (w 0x2f8e015881a97c3 0x20c12e4be58292 0xb2c5e18ba897cf 0xcac2264be9859a) (w 0x26f4484432b8652 0xcae195845c889b 0x33629d80cd0a79 0x2f74185490984ae))) (q (q (w 0x67c1054bdd8596 0x2e065c082f897d7 0x2fb6012802b0415 0x2fbe10a82111761) (w 0x7620e3c1c71731 0x2f0c5ccc20b0082 0x2fc60d881af030a 0xc225b4c2db16d1)) (q (w 0x2b2c4c94bf385a2 0x1b544994acb8982 0x2fde2b6811c97eb 0x130429d4bf98b7e) (w 0x2ff607c840297f7 0x1af25ffc4110d65 0xf6c21c4c0189b6 0xcd2601c65b0873))))) (q (q (q (q (w 0xbba602c4c3092a 0x198a176c2ed0316 0x1982177c74907b6 0x13ba603c73107b6) (w 0xf6c3374c0983e2 0xf643d94c0b87ae 0x19aa606cc0b0cf2 0x1e54607c78907be)) (q (w 0x21742954c11981a 0x1eb41ec867290bb 0x19dc1ec87b09827 0x83c1718308982b) (w 0x30660208204982f 0x306e17082dd1761 0x117a60ccc190415 0x8645d84c1d941e))) (q (q (w 0xd841c14c1f8436 0x23ea611c3291843 0x8d415348fb809a 0x5ca613c0fb184b) (w 0x72c55e4c29961e 0x1132615c2a70552 0x1782616c40b0806 0x10b422e45918b22)) (q (w 0x88c27f825c8bc3 0xa5c2968c2f8106 0x15b42d888a50236 0xf40254c31857e) (w 0xcd201ec12b025e 0x2c4365404b8a22 0xc842334c33815e 0x135623a84d488cf)))) (q (q (q (w 0x303a1ffc15907fd 0xc743624c0b9816 0x191e00986468d8b 0x30120b8c17116f9) (w 0xc542ee4b7d88ea 0x12761de849c8bbb 0x10ba381c31b0e05 0x62c5ee442f8666)) (q (w 0x25e0c3809697bb 0x2d605a80070171 0x2b6205cc1910c8d 0x1c04b4647801a) (w 0x2b660f384d2812f 0x301602383fb06c1 0x422367c7410d9d 0x249a607c005000e))) (q (q (w 0x10ac03e4c35858a 0x30e60158148986f 0xb7404880eb06ed 0x36c5d54091801a) (w 0x1408843778826 0x30ee1ac83828223 0x81460c81e703b1 0x11cc23a84ec987b)) (q (w 0x310661e84ee987f 0x2aca621c0490705 0x16a413f4c45808a 0x14042e6427f8aba) (w 0x28ba623c2bf0b53 0x53c2b94a2f829e 0x312e02a833c9893 0x313602b80510bf9)))))) (q (q (q (q (q (w 0x16e2627c0571261 0x2e3426b4c51857e 0x4c57b44d7895a 0x6445d0800f18a7) (w 0x183a5d0c20f0426 0x1f14004800f0026 0x1e64363878898ab 0x1e5a62cc7b118af)) (q (w 0xa262dc7930a02 0x1334277402986b2 0x317e03a810a98bb 0x21be564886f0a59) (w 0x318610584830709 0x318e16682cb1751 0xa9a632c4a906fd 0x1b541534c6780ea))) (q (q (w 0x31ae2158a8c98d3 0x13ba636c4c11519 0x133429f4c6f8982 0x31ce1cb84f698e3) (w 0x2c8626685151641 0x1f143e085010f8d 0x21c42808b9e8f8f 0x2400780130c1e)) (q (w 0x4c0bc47c78f8e 0x31d62388009001e 0x1f4263bc01302e5 0x1e9263cc7d50a02) (w 0x1e8a63dc69d082a 0x42a63ec69b082a 0x31fe37f82a9008e 0xe0a640cc070e41)))) (q (q (q (w 0x2efc1534c8383fe 0x15c5b04bbf820a 0x32160e68bac96c3 0xc8418e832515f5) (w 0xe06244838095f7 0x1012643c05712d9 0xdc08e4c8981f2 0x24260c589089917)) (q (w 0x145a646c3db0d8d 0x185e0668bb50c2e 0x31fa4e4c3371391 0x1d41554c8f87f6) (w 0x135c0f684ac9923 0x32564498c8c9927 0x214e22a88530b71 0x2aca64bc2130ba9))) (q (q (w 0x49422d4c99820a 0x73464b412582be 0x32760af830e9937 0x27c4b24c9f850a) (w 0x99a4b2c27b07b6 0x217427c4ca1845a 0x2f045e18c7490bb 0x329616a82a69947)) (q (w 0x5a630c05918c1 0x1ee4009800f0012 0x32a60e286fe994f 0x32ae009800902e9) (w 0x20bc656c0d30d21 0x11d42754caf8272 0x18b42bb4cb188e6 0x32b60728cac9967))))) (q (q (q (q (w 0x81265ac2d10a75 0x1c8265bc1930372 0x19aa65cc66b0d46 0x1b9265dc0ab0136) (w 0x32f600780130012 0x1401381d90411 0x36c072867c804f 0x330606a8686997f)) (q (w 0x32ec330809d0e41 0x32f63d58cbc9987 0x284a5cfc013173d 0x2ac1344b039606) (w 0x331e0698b1a998b 0x5b2664c09f1109 0x332e14a8297006a 0x1eb4666c4d90f5d))) (q (q (w 0x33464fe8ac8999f 0x9a2669c3bf0a25 0x16c42a9829903f2 0x2d8a66ac5750aee) (w 0x21142894b63872e 0x2c1423d8b2299af 0x335c26089b9066a 0x1d9c5074cd98a26)) (q (w 0x336e3c6868f087e 0x21be162841510dd 0x295611e834314a9 0x2a92352c6a507e9) (w 0x1e42552c7211986 0x51a66ec78f09b2 0x25ac3a84cdf82ae 0xdfc1a1845f02ba)))) (q (q (q (w 0x1ac43ee882e99c3 0x33840a887870b7a 0xdfc1a1845f085a 0x34c661813299c3) (w 0x1d440ab815f0d62 0x19542e2857b12d6 0x338434782bf0a5e 0x11642058ad7096e)) (q (w 0xdfc19a834308be 0x20ba099c78d0ece 0xe343c44ce18af6 0x339620b85d099c7) (w 0xb0a673c3590f0d 0x3b442c42c18582 0x28840a242c3828e 0x106c20b85d29443))) (q (q (w 0x339620d8ce4882f 0x662674c89d05fd 0x2dac00f8ccb02f6 0x16bc43f8ca1045a) (w 0x33b600f819899d7 0x1542677cce30f21 0x2162678c27904e2 0x5445104cf381e6)) (q (w 0x3ac4614cf581de 0x1fcc54d852a9187 0x20443c34a9b914a 0xa6a67bc40b0822) (w 0xb5436e4cf98372 0x316c4a74cfb85b2 0x2494295494f8f26 0x33f609c86b0924b)))))))) (q (q (q (q (q (q (q (w 0x152c2c2c5850331 0x2162680c01f19ff 0x5643474d03833e 0x341e02882089a0b) (w 0x2162684c35900f9 0x246414a4d0b80a2 0x195c1cc491989f2 0x16f41ee84110836)) (q (w 0xe6617d870f124e 0x343610a82110db9 0xd643c380e51431 0x17144194d0f8696) (w 0x344e1aa84b09a23 0x13145284d158986 0x345e2d38b6a94a3 0x15342c5858f19d5))) (q (q (w 0xd5c2584ceb806a 0x2d7420443578986 0x39425a878708c6 0x195c14b8d0f01a2) (w 0x2c5a5aec5af10ce 0x1c3c4938d0f87a6 0x34663c9852518b6 0x346e2db8557105d)) (q (w 0x347e0728d1d852e 0x264690c0d111a9 0x21fc2d78ca1052e 0x30ea49ac935045a) (w 0x7c6754d2380b2 0x2dac14b829500ca 0x16f443f85af1942 0x33ae44e822d05f6)))) (q (q (q (w 0xad439086db0eca 0x2f7c0e14d258ea2 0x16fc4194bdf8332 0x7dc69287929a4f) (w 0xa54250894e9a4b 0x9dc69385b10c56 0x34943c98795045a 0x1d4415a85250e42)) (q (w 0x349e02288589a4b 0x50e05780eb0285 0x1cea694c19304d5 0x2fb46934d259a4a) (w 0x12d2693c0750412 0xa1436e4d2b839e 0xffc186830f05c2 0x10b457a4d2d82b2))) (q (q (w 0x1b7257ac0d30d1e 0x95401e41af835e 0x30722b9c5730a6a 0x15ec09c4c1d82be) (w 0xd8c1ca85dc9a5f 0x28641f980390946 0x15d42d888df0536 0x8b43c58411105e)) (q (w 0x34721cac0e50e42 0x1cec0728721045a 0x1b741ff8aa49a3b 0xc2c109820f04da) (w 0xafc347815d061a 0xe543c48d1d055a 0x2d321cac73b01ca 0x251c42e8387096e))))) (q (q (q (q (w 0x2aa41ac8463090a 0x85c3c884d90f1e 0x25625a6c7930a4a 0x16c42a98295196e) (w 0x330c41a85750aee 0x17c42849598cd6 0x4dc282850706d6 0x155c296852f0236)) (q (w 0x34bc2db86550ade 0x1a3c069841f052e 0x1e2c3b280bd1a5a 0x17e390822d12b2) (w 0x17c3c48af51401 0x1cec390822d169a 0x17e3c983950f0e 0x32e21b5c95b0f11))) (q (q (w 0x8b41848d2d04da 0x141639d87210f26 0x5741ff86d91549 0x83c1b586dd15ea) (w 0xafc34785050426 0xe543c3805f055a 0x1b7202fc7930e76 0x34b41ff8213041e)) (q (w 0x141619789c4872b 0x258a02fc05f0d61 0x82410581b90326 0x17e02f8d248a0f) (w 0x242a2b7c8790531 0xafc46d88590326 0x1a3c0688099015e 0xffc42b882b0292)))) (q (q (q (w 0x2da428c05902a6 0x55c4f5883d11c6 0x1e3c390885119c6 0x17c3c8805909b2) (w 0x84c10786dd042e 0x1c843c9822d1a4a 0x10543c348518e76 0x256602c820a90f3)) (q (w 0x154c22a80bf16d5 0xa542db85b30c0a 0x82c28381b90326 0x107c15f80590412) (w 0x54c3c4868f0cd6 0x2fe1168157029e 0x16410589ad035d 0x2fc186830f0cd2))) (q (q (w 0x3494390873b0f26 0x13c202fc85100be 0x34c22540bf892a 0x83c12586dc835f) (w 0x112e186830b0426 0x141e126824b11ad 0x214617382e90db9 0x2f524adc2fd0ea1)) (q (w 0x67461e4963892e 0xacc58a49c58982 0x15b4069811c9403 0x34c5004af58b7e) (w 0x14ce29984ee9403 0x34c17bc7e105ed 0x104c37e47e18566 0x2fde5fb8574969b)))))) (q (q (q (q (q (w 0x1b6c3b284d919d5 0x32e63c987210ea2 0x13fc3c784a109f1 0x214436e853d1596) (w 0x32e43c88211042a 0x16f42d78657052a 0x8b43a881f705fa 0x1432428c7210f26)) (q (w 0x14f43cb450d874e 0x69c6804cb9855a 0x227428f88311942 0x8b436d878b0f2a) (w 0xabc15887210f26 0x32e4675c4ff0ea2 0x16f42e0887f0fe6 0x21443a881f719d2))) (q (q (w 0x22745b548518f2e 0xa540dc82050326 0x1e4c116887f0b5e 0x1d4439d89530e42) (w 0x1fcc675853c92a7 0x7dc2de85c110fe 0xab439d805f0f2e 0x32e467487509973)) (q (w 0x17c39d885112a6 0x254e26686dc90a3 0x1e4c11681af0d61 0x1a3c3a882b30e42) (w 0xa520d7c73b10a2 0x9344d24851996e 0x32de1168792934b 0x1e1a65cc7210e76)))) (q (q (q (w 0x33ae35884371a3e 0x33ac3478af512b5 0x2a024adc40b0d62 0x10dc3c38ce901ca) (w 0x1d444ad82b30d1e 0x1cec65c81af0d62 0x215a0d7c05f0f2e 0x24d43c9495b81a2)) (q (w 0x50c5d282c2926b 0x50e0d7814d00b2 0x834161c0d119f1 0x2640c9805911aa) (w 0x1e4c1168ca116d6 0xbfc2de887f0b5e 0x2afa57ac66b04ea 0x50c57a4cb990fe))) (q (q (w 0x1cec3908751035e 0x52469381468287 0x227449a4af580b2 0xacc0d787510e42) (w 0x1d4439d81430d1e 0x6be4288b6a8287 0x11543048d170f25 0x24d624084f090a3)) (q (w 0x33a627784c1187a 0x26ca675c1b91165 0x15ca67cc5bd0b5e 0x2a921cac39502ba) (w 0x95c3c9830b02be 0x15ce16f853d05be 0x9ec185815f0cd5 0x34c2b94d0184da))))) (q (q (q (q (w 0xdac68083950d1e 0x84c36e82df0d62 0xe563908795041e 0x29122b9caa50f25) (w 0x27cc2b98a458506 0x34041ca84410856 0x1e5439086b106d6 0x83c10986dd05be)) (q (w 0x117452a8874872b 0x1e341ca836b02ae 0x17c3cb873b0ece 0x95c29e436b8286) (w 0x6d45ea8bf0872b 0xb7c1ca830894ab 0x14cc4e28538872b 0xe5467782e30dba))) (q (q (w 0x17c3cb814306d6 0x33bc52a89528a67 0x17c3cb83950a7e 0xdac29981430612) (w 0x1cec0698572872b 0x19ac13d82e50d1e 0xb7c17186dd193e 0xe541b5805f0f2e)) (q (w 0x1ac439087950286 0x1e5468085728a67 0x1a3c069815f0e42 0xdac299830d02ba) (w 0x1cec35883950286 0xe560a183950a32 0x1e5c29b84ef19dd 0x14661ca836b00be)))) (q (q (q (w 0x1fac6638b430f0d 0x304422a86090af6 0x102c390866b1986 0x317449645338f12) (w 0x14cc14182850dba 0x1e5c39d85190612 0xe541b5814300be 0x6744ac45198f12)) (q (w 0x14ce16f82e30dba 0x13b461e819310a1 0x123c677873b17aa 0x115430187f30a46) (w 0xc340a988b91822 0x1e2428c86b10a66 0x50c02f87970e42 0xe54205836b0f2a))) (q (q (w 0x1ac45fb8b1a8a33 0x14ce335840b0e42 0x327c299815715e9 0xab416f82e30dba) (w 0x27cc347836b0286 0x1464220873b0856 0x14ce1ca805f0f2e 0x55c0af85730d61)) (q (w 0x27cc299830d1a02 0xe5428c84410856 0x1e5c390873b06d6 0x17e3ca814300be) (w 0x17220a1c2e30db9 0x249c1ee84650836 0x1e4c62d870f0732 0xdae3cb878b0eca))))))) (q (q (q (q (q (q (w 0xe561ac8b451661 0x1e2438284dd06d5 0x227439d8797056a 0xdae3a8805f0f2a) (w 0x1d443ca889d1a31 0xdd419a43998f2e 0xdaa28cc4ef11fe 0x1e5c3a882b50732)) (q (w 0x2364132436b8e76 0x24fa1ccc721196e 0x185428745338fe6 0x11943f985c70a3e) (w 0x8b414a89190b66 0xe640ca89470f26 0x1c1426e873b0e42 0x2ae21ccc79500be))) (q (q (w 0x16e429583dd0836 0x2d7431d864b0a42 0x6ec4a38793045a 0x1e2c3b283990372) (w 0x1e5c3c4873b0e42 0x1c1426e878f09b6 0x7ea1ccc79500be 0x8b414a85b50aaa)) (q (w 0x1c1439d87210f26 0x15e42db453980be 0x14e412f8263052a 0x1c8435883990e76) (w 0x192c20d852c84bf 0x8b442e8657097e 0x11943c98c5b129e 0x6ec67886130c3e)))) (q (q (q (w 0x1b6c3c5839904be 0x1e24358873b0e42 0x1c1426e84db0f2e 0x20fa12fc79500be) (w 0x19ac661827b196e 0x98e3ca872102b2 0x147a1ccc59503f5 0x106e32b863b0a1e)) (q (w 0x184c30d8465129e 0x137436d878b0aa2 0x316c3cb82b9057a 0x14e40ca83988a73) (w 0x1c8439d8793045a 0x97c3ca805f0e0a 0x1a3c13182ad0db2 0x1ac43cb825f057e))) (q (q (w 0x29f2131c73b06d6 0x4f44a780a1014e 0x16942d085570c56 0x24f209ec6db0eca) (w 0x2dac05080a704f2 0xa3c3c9813d04d6 0x98c0fc81bd0522 0x1d9412f82bd0572)) (q (w 0x1c8439d86db0f16 0x1c1426e86b10f2e 0x99212fc79500be 0x29ca131c279032a) (w 0x12dc22c84eb07a6 0x192c2dc852b0816 0xa542d985af0fe6 0xcec581870c8733))))) (q (q (q (q (w 0x10fc1f48133092a 0x299c22f845d19b6 0x1e5c3c6868f02ba 0x4ce38284db0f22) (w 0x253c138827902e1 0x18b45b580a1014e 0x6ec2d9813d11b6 0xe644d981f9037a)) (q (w 0x316c09982bf01a6 0x137435887970f2a 0x8b438284db0f22 0x212050c7210f26) (w 0x6ec0de8197032a 0x1cec050825e814f 0x1732050c36b00be 0x54c3478c11057e))) (q (q (w 0x3282099c789029e 0x9ec4a1813d900e 0x2164057866b02e3 0x51c04c8025009e) (w 0x33c429c41bd828a 0x184c67b85b9057a 0x253c27d84650722 0x154c316864b04c6)) (q (w 0x1b6c3c585b30b5e 0x1e4c1168c5b0f2e 0x2a4a12fc4dd0f1e 0x1e1c141887f1822) (w 0x9b407886dd16d6 0xc2c347821b0432 0xab415f81f9061a 0x34412f89b30536)))) (q (q (q (w 0x1e2426d8791037a 0x316c0998793045a 0x1c1439087970f2a 0xdac050873b00be) (w 0x6f62e384648267 0x8ec131894f0a96 0x192c36e85a70cae 0x16e410d82190caa)) (q (w 0x11740dd840b0a32 0x1e4422f839914ce 0x1b6c3c6878b09b6 0x1e5c3c9822d0ece) (w 0x1c840ab84dd18b6 0x298c29041bb8f2a 0x55c5b5887f0c76 0x1e4c62d82ad1a02))) (q (q (w 0x253c26e846484bf 0x184c30d8c5b0836 0x340412f81950aa2 0x6ec15682bd0572) (w 0x1e5c36d878b0f2a 0x4cc39d87050e42 0x28602f836b0142 0x1cec3c9822d1701)) (q (w 0x7e441d41338e42 0x1cec0998793045a 0x227402f87050e42 0x143427e41338ea2) (w 0x6ee31b846509f2 0x97e2a585510b8e 0x110c222849519ad 0x1e3c260853f0a76)))))) (q (q (q (q (q (w 0x1e3426d84dd0f22 0x28402f87050ece 0x4cc159868f055a 0x1e3a099c7510e76) (w 0xb7c0a1426389ba 0x14ec1e18cd88287 0x130450581430a7e 0x136c26e87910f1e)) (q (w 0x17c38287670f1a 0x1c1202fc1330142 0x184c0dd40a189b6 0x50e66186b08267) (w 0x12c20ddc3bd0a31 0x14ea138c1e103da 0x85452a436b84a6 0xdae12b836a8733))) (q (q (w 0x25aa20dc1b31089 0x276a21fc6550b8a 0x267422c44438882 0x9dc17d450d93ee) (w 0x14e613b86848a33 0x2b822a5c39712c1 0x10443d245558aae 0x149c29045738fb6)) (q (w 0x2a3a2bcc63b05f6 0xe5c27d459584ee 0x17260e58af08b6b 0x115230fc0370bb9) (w 0x15c10646378a4e 0xaac0f182f28db3 0x79c15446db854e 0x16f43ee8ae08e1b)))) (q (q (q (w 0x214654082fe9077 0x2176189831707a1 0x1caa45cc05717d5 0x137435d48d989ba) (w 0x23fe26e826091b7 0x225e05588971491 0x156e2de80ab0ab5 0x14b248cc051135d)) (q (w 0x2a84155492d8822 0x2b8249ec1cd0552 0x13643ae493f93f2 0x254e26c87a0929f) (w 0x11524cec3d7127d 0xe5c56449c587ae 0xe341eb87d293e7 0x167c1334a5588aa))) (q (q (w 0x298e2e289868b3f 0x1ffa539c4dd0f99 0x2a2c3304a818822 0x27343324a8b92e6) (w 0x27c32d49cd92e6 0x3c6554a8f9986 0x131c6894a938322 0x1bb420989f8898f)) (q (w 0x4c007810a8ddb 0x12ac18e8a7093f3 0x2a96265853e94e3 0x1aea578c5d70671) (w 0x136c26e86bd0982 0x2c0e2098b2e95eb 0x2b825a1c3370e15 0x75c37f4b45911e))))) (q (q (q (q (w 0xa925aec239001a 0x1f045cf4b8198d2 0x1c3616c870c973f 0x101c02484a903ad) (w 0xa9c29f86210e1a 0x10dc16d80f90a7a 0x102c4f6440796d2 0x27b65ff86c28e1b)) (q (w 0x2da634c82c50fa9 0x1e825eac03f0215 0xaaa5ffc69901aa 0x174a4fcca9313f2) (w 0x2e4220cc41d0832 0x7e414d4c69856a 0x9dc3f84cab84d6 0x331e1ea85d2996f))) (q (q (w 0x1472174c2e918e1 0x1c8a638c46f08d6 0x2c2a66bc7870156 0x3dc6794cd98392) (w 0x14003810a99b7 0x27e605c89f899df 0x2e2679c41f0d35 0x39438c4cf784a2)) (q (w 0x24c173812a9a03 0x6fe0df87cc8127 0x13c230fc3630c3d 0x3cc3724d13892e) (w 0x15ac0744d1781ee 0xf5c29140e98a92 0xb4c36e454984ee 0x14e629c869c8ad7)))) (q (q (q (w 0x3c00480130c19 0x24009860a9a33 0xe5c27e4d1d801e 0x10443cf4d1f845a) (w 0x7a462e4d258f9e 0x64c04c826898bb 0x22a645482809a4f 0x13b2696c4130d11)) (q (w 0xd3c1fb44ed83e2 0x784549434f81c6 0x1aca698c1b31a5f 0x2c82657c73d195e) (w 0xb7c63a4d3385c6 0xb7c0664d3585c6 0x29dc6574d378316 0x34e616f83ea995f))) (q (q (w 0x18e2657ccaf0d0d 0x18e615f813b01a6 0x15dc2d885531955 0x136c3d74cab8aea) (w 0x34f62608a0a9a77 0x347251ac5ff1469 0x3943a44d1d8f7a 0xf7c3a44d3f8f4a)) (q (w 0x350e5498b529a83 0x198a657ccaf0d51 0x316c2964d419a82 0x2cc2296c7970f2a) (w 0x62c6994b3186b2 0x1b5e26086d69a67 0x223e363888f0fd5 0x24026a2c33713e9)))))))))) (q (q (q (q (q (w 0x33cc3ec4d4783ee 0x352624184f099e7 0x31da6a5c21909e5 0x31de00781910012) (w 0x145459cc2e31671 0x1cf2171c2e30992 0x86c68944c997a6 0x353626e87c897a7)) (q (w 0x19ca6a7c5ed0d8d 0x5d425a4d5189ba 0x346634a8d189aa7 0x25c620289710811) (w 0x1e426aac0db0239 0x1e3a6abc67507b2 0x3b44564c139826 0x26664cc81d2915b))) (q (q (w 0x13b610c84ed0619 0x30122d1c2e10b45 0x1646264c0586de 0x24261298908989b) (w 0x319a171c18b05c5 0x62c0484c6780ee 0x49614281248123 0x2ae2590c18b1641)) (q (w 0x5bc053446d88da 0x2ae64df8b3c814f 0xaa2042c16f0109 0x31c41e0416f991e) (w 0x27ae0ab89ea8783 0x6ea048c14f0121 0xdd427941bb987e 0x1e4463c89e0967b)))) (q (q (q (w 0x2a4a647c6750fa6 0x2e46a14d5983ce 0x356e06d88f69a87 0x12e29e8a310095) (w 0x75a6aec18f113e 0x27c42fc4d5f83c2 0x12e645284b893e3 0x19ba6b0c1dd0529)) (q (w 0x136c3e94d638ffa 0x359e07c8a6a9acb 0xfa2286c42b0a19 0xcac6b4c45f14ce) (w 0x35b6177873a9ad7 0x1a1a6b7c0db0d3d 0x1a6a6b8c73d082a 0x35ce35f87a314ee))) (q (q (w 0x35d616682cb18a9 0x35de16682cb173d 0x35a26bcc4dd0f95 0x289e29a845f144e) (w 0x135a6bdc85d0ec9 0xf6c3394d7d83e2 0x84c1304d7f8f1e 0x1cec1eb873e9b03)) (q (w 0x73457d8bac8e77 0xe0018b5895f7 0x181a5acc4a912f5 0xf5c3cb4d8380fa) (w 0xb8444d4d858f6a 0x2e8e60c8ba29137 0xa626c3c15d08bd 0x83c1844d898372))))) (q (q (q (w 0x136c1304d8b85c2 0x363e06982969b1b 0x10546284d91857e 0x364e220845c98a3) (w 0x8126cac1b90529 0xf5c65e4b999732 0x20426cbc6dd18aa 0x1eba6ccc3910816)) (q (w 0x366e3e9879107ae 0xc3a39dc73b0e91 0x104c3d24d9d8426 0x32fc65686b29b3f) (w 0x368e0ba84d69b43 0x36961ad81010809 0x1936208864d1259 0x2bda496c4130ffd))) (q (q (w 0x3bc5104da7961e 0x36ae55e82aa9b53 0x36b607d80ef0c19 0x10141c8840b15c5) (w 0x139c5414ae38812 0x34b669687529507 0x183a6d7c4370805 0x1f8a6d8c0fb01fe)) (w 0xf5c3c947e38092 0x262c0f18b209b67 0xad442946d78dae 0x1b6b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(19,70729023428980979902242951),(20,15772377223),(24,381132868086438622484051445136945460723722),(29,1878041729362509835),(30,66498447197157976790245524),(33,1777718),(37,626470506071740400000493387957),(47,1523798),(62,120960977551507),(66,2028404386284037923462673126735878),(67,16443482301),(72,869294244556415123),(73,76472675473257231524511897),(75,55616823422433217888854151),(80,11677868118),(83,247607957310063223079140941863),(90,10604445847),(92,1026919683100868776),(95,16174882992),(102,9335151511563211866284),(103,7969844721339317092505),(110,123615100291544634567647238),(115,396364600662286361),(116,1338782645162543749576811622776838),(134,981886983952629915),(135,878304192523108507),(136,981886983818403975),(146,1013428676367556761),(148,66498447071048940483936394),(153,1010270902270517682980631511090),(158,13909362977973501091862),(161,86871619846167),(180,80273610948643),(182,10994736874783114616842),(183,66800641758581733673123996),(184,299616552599018869327990562838),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(190,14905419600110310195234),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(200,107214464712872),(204,1324083581899038726),(205,1324087979945549830),(208,95668787273862),(215,52178486817342868605389232924977979442),(219,7416487435123968778406),(221,1085489020795371696),(222,26106216547),(223,1053944579064004651),(225,197919610052648),(227,1085496717980590253),(233,837765199746654346),(234,1053944579064430763),(235,1053937981860438154),(236,1053944578930204810),(247,869296444452053046),(249,1013397337870123150),(259,120411087610010),(277,869298094256423064),(280,1585335794821455960),(281,11289920815357093109778),(283,12483723443),(284,12081062034),(286,13288988831),(301,139104060408020),(303,503638508511097502809284319162434658304034),(304,1425454),(305,15704178735),(312,129206173704365),(319,2028399433919380983149711151349784),(323,12886417560),(325,12416557208),(337,564558995484809328130700501135),(352,123617277192009961460531234),(353,1414224301640867890),(369,139103993077933),(372,1139543211641249949),(374,1135012671898730652),(375,837753099548024890),(379,2398346976348290105366),(399,16443400338),(401,1805998431794724930),(403,1135030266098114719),(405,9298172442926029996188),(412,21878071302),(414,13490045063),(422,139104396075235),(423,12765628834200420605963),(424,1486246156249423882),(427,1085496717511073962),(432,1053962173263995018),(437,139104060121269),(443,34760196392146838867107869),(448,124808127111310),(452,842260551895662646),(458,1058470171944370350),(460,9335137971074227364009),(461,282280555423349349677619757074),(463,14228807826),(464,14631461010),(470,63140865398124028221031242144504447042),(474,15034163352),(476,134705946779861),(480,7626493056676983223126425174900802),(482,108863329386630),(498,98967590600758),(499,869291496448458905),(501,869298094323531929),(510,72846340947973834312057026),(511,106115020071065),(515,1139531114798760093),(523,15053106169082507141186),(524,15052993577442286780445),(525,1139543212647915689),(530,307039356319764441765379588124),(531,2332704912893443004169322554933273),(532,14020088509751536091179),(535,1139531116543705242),(536,8412710713539151020189),(540,4464634531228745654297),(541,8412728729037172129949),(543,209465354231867),(545,139103321710749),(546,9335079443521531822237),(548,1135030266232520860),(549,7121289987599868624982),(550,1135030266030686301),(562,23757406307),(563,1917155),(566,33853944816845430664478764),(585,13724936101522781667380),(589,14020088509751536410684),(590,1026942225639555214),(604,126035128925842303265628252),(607,13429734148749316948012),(611,139103993176234),(612,8265123232005697019962),(616,1135039063399416012),(617,1080994218401956012),(618,1135037413930541228),(619,9298240006267967209642),(623,213862528663598),(630,1085495066498539680),(642,15101288653),(643,1085473625216540847),(645,15771746443),(646,1139534415481241780),(647,197919139815464),(649,16913440980),(650,134706013634740),(651,16443408564),(652,1441218405574606903),(662,1711506403040608316),(665,1896143544348737592),(666,123708816752792),(668,85766269509660),(673,14351864145614343323654),(674,14698143883),(675,14499438098204019736582),(676,113643491624268673533354039),(677,111830250545370408986271794),(678,14942159955973048975366),(679,15089733908562725388294),(680,15089887040847405711394),(681,3449143),(682,235851083079711),(683,3514655),(684,3547451),(685,11843201539279130345503),(686,14499591230488700059682),(689,3350805),(691,3449113),(692,3514649),(693,6973711527561804357718),(694,3416349),(695,2213875024314985824278),(696,3547421),(697,1135026960918650973),(700,1020159311048953521966351392824),(701,3547423),(702,1769969634775760962),(703,109411608748178),(704,215511796105262),(705,990912325216264334),(706,1751925546499235846),(708,3285287),(710,3350823),(712,2711851),(713,3383599),(714,544983388030165023),(715,14765744323),(716,3186995),(718,869283249439776822),(719,1589801458478759958),(721,1085473624679514269),(723,3547447),(724,37783396492990288788684829),(726,3350841),(727,3383611),(728,3416379),(730,13651113095329869389874),(732,14020088512500852293692),(733,80273610948675),(738,3547457),(739,3187043),(740,846779546028187787),(741,3187015),(742,4612208489316382900253),(743,8744815164407733076134),(744,1824012830304206914),(745,1837523629186318402),(746,96768768688297),(748,3285319),(750,3911160149773751246858),(751,3318091),(752,123709756276893),(753,3318097),(754,1058466873409495179),(755,23018872888),(757,188568324751382),(758,3514711),(760,2842945),(761,414381199000330266),(763,3514715),(765,7707625169460437423101979533148226),(766,711649014735487006),(770,3514721),(771,80273610948722),(773,1080944184179867760),(774,702641815480746012),(775,80273610948728),(779,9335133493863080427692),(783,477436541720420379),(784,16443400371),(785,9334921798841869369497),(786,131953543487662),(787,29058670652),(788,1860050425496748082),(789,3416435),(790,3449203),(795,12987070842172886155325),(796,4611951758295274070038),(799,207262304403512),(800,11585118278274758623261),(803,102816082509963),(804,123708816752797),(806,4612208489316584456252),(807,1441187618846343197),(811,3383667),(814,684627416971264024),(820,106115020226720),(832,132505983885488),(849,252231819058208793),(850,27808651491857247890653210),(866,1026942225639629000),(867,12618090910408166268950),(869,80273610948662),(871,837768498281513018),(873,864771402066083904),(874,1053937981860438171),(875,9335137998015013798062),(876,96218677297287),(877,76169411027718040785748122),(878,98967590600790),(880,981864992377716826),(882,1008886590141939808),(884,76473229087284363116740802),(886,29319808829440772280672285),(888,391843957598208031),(890,1139544860841705629),(892,1135006073687965820),(894,12765561280206010277917),(895,103366643761299),(897,9335079442422825541786),(901,12618090910408166268998),(902,139104059367485),(903,37783396492985339442855992),(904,4243161012903637934102),(906,4612122917624928018491),(907,15772377289),(925,123157785288762),(952,128657491853510),(995,1135006073687965813),(1006,3383583),(1007,35738154688534),(1008,2398342472748662759446),(1009,1400971),(1010,11437373169657520209951),(1011,19260776508),(1012,1080987066072694873),(1013,1288079525166702614),(1014,783720354011013254),(1015,29058670648),(1016,35737886253078),(1017,3449209),(1018,3088705),(1019,1445722008624889912),(1020,544999333566095416),(1021,8264979067335235330075),(1022,4243161012903637934105),(1023,34760196396652087829258262),(1024,4464634536726975152184),(1025,2892063),(1026,23689682966),(1027,3088695),(1028,87421510402187),(1029,28186255416),(1030,544999332492353592),(1031,15101296729),(1032,129207382008018),(1033,15839617219),(1034,1654855),(1035,131957099675745),(1036,13557260427),(1037,1058448728514674830),(1038,8855419025868775497821),(1039,720663362090983566),(1040,10551947485560669921311),(1041,8855139778499468304443),(1042,1163335),(1043,8670739917045080899614),(1044,131953878376506),(1045,87971601784967),(1046,131954281029696),(1047,157236270161951),(1048,11437526296992653131814),(1049,1441220604597854264),(1050,157233854013465),(1051,139104596893867),(1052,2629947),(1053,176477455179807),(1054,1013416029701980302),(1055,252231819058208790),(1056,725165861937872960),(1057,8154325639884241059904),(1058,139104396075240),(1059,914316493377454108),(1060,123709823656089),(1061,1139534415481282713),(1062,132506990420143),(1063,123708548317337),(1064,35737886253082),(1065,37783396492990289057349692),(1066,1139513522008596634),(1067,96218006151322),(1068,80273610948694),(1069,87420771418158),(1070,188022327369750),(1071,2892097),(1072,1085473625417785504),(1073,37783396492986989851140125),(1074,4612231017210325770269),(1075,3383643),(1076,3579082731499056414794),(1077,2842939),(1078,2580767),(1079,37783211917454912755327005),(1080,1134987379708313724),(1081,9335079445720152146073),(1082,9335079445721964413122),(1083,1139531664957218976),(1084,981853444485333021),(1085,720663361620754478),(1086,139103322202272),(1087,3383607),(1088,4464634531777360658488),(1089,2629943),(1090,292764214899187734),(1091,2810167),(1092,1292563883072208918),(1093,16980418780),(1094,3449175),(1095,34759975017706603835285526),(1096,131956429013022),(1097,3383639),(1098,3088727),(1099,3209985700644520189978),(1100,86871821705350),(1101,869290946961080477),(1102,12885606457),(1103,9335079443522806939842),(1104,15033114678),(1105,2892119),(1106,3416445),(1107,123158187999289),(1108,2434136759790973803798492227059736),(1109,7121294490094010843182),(1110,87971601817739),(1111,102815075917963),(1112,7121285487298574753916),(1113,96768768688287),(1114,3247018808625449877526),(1115,1747451636638908482),(1116,11812593799),(1117,16980418748),(1118,138554572242991),(1119,16175005897),(1120,788217906391629963),(1121,720663362091032723),(1122,842261101920067731),(1123,1139516821147631770),(1124,436899747295928380),(1125,67706745750898610778406958),(1126,1058448728581857446),(1127,788217356300238987),(1128,842269348257251467),(1129,19647221532257293988732950),(1130,96217939001494),(1131,1085473625686343855),(1132,15703916591),(1133,128653464035358),(1134,5866762749257175728218),(1135,3416411),(1136,2842967),(1137,1302663),(1138,170976138706966),(1139,238046348001302),(1140,8412728724089369837728),(1141,5829873757557927419934),(1142,128653464576030),(1143,131957100101662),(1144,1134992872366907451),(1145,837755300248821821),(1146,104576400452743212436971546),(1147,3579078226249758515226),(1148,8265123215508995563547),(1149,842269899086880907),(1150,102816149790859),(1151,1425515),(1152,16108044462),(1153,4612231017210124443704),(1154,128657893621807),(1155,128657894260832),(1156,1139542662825058485),(1157,1058442130840871051),(1158,129206173802669),(1159,1103485275215233176),(1160,1163399),(1161,16174678121),(1162,27649384504),(1163,20871389240),(1164,96218677321867),(1165,1044958270664343648),(1166,8707908161061572706400),(1167,3039553),(1168,132503567728809),(1169,195),(1170,4612208495362153349176),(1171,4612208486566060326968),(1172,3579078226248617910301),(1173,103366643761203),(1174,34760196392146838866862102),(1175,1135037413930401964),(1176,10134601863),(1177,102816753819802),(1178,16174678183),(1179,1013412731167121555),(1180,8633918497494601515146),(1181,247613398103490317664657686534),(1182,623992811276126011666770133146),(1183,3579082729849721643039),(1184,13872496542212319518776),(1185,13872496542762679066649),(1186,1134993975368638494),(1187,16912392278),(1188,1860085060180271202),(1189,1445753894462185570),(1190,1135039612953886923),(1191,131954281111616),(1192,477901379235346250862649589906),(1193,131956025942106),(1194,226507784462365),(1195,1053947873034969143),(1196,96768768655519),(1197,96218006151195),(1198,132506721984687),(1199,11208343687),(1200,13651153631026661179442),(1201,1139543212647907497),(1202,4464580488031405129753),(1203,21139824700),(1204,1053944579265749130),(1205,175930249584699),(1206,96218677100679),(1207,8633913992245169733770),(1208,76170591763467142023053466),(1209,83567246254135),(1210,1445688469694529562),(1211,76473450479740094625972418),(1212,990912328639144095),(1213,13557424287),(1214,3121467),(1215,87971601760391),(1216,129207784136843),(1217,8264866511979503099959),(1218,129207314727054),(1219,175929981149239),(1220,1589837195895308344),(1221,1139543212648317098),(1222,96216797241383),(1223,76473265962754263198695580),(1224,103674724075314193145274424),(1225,1139544862318485724),(1226,7084261359569871495198),(1227,13651108582383788974135),(1228,6862972516324592582815),(1229,76472970792326687528386754),(1230,4464548965584940228639),(1231,1445686270402904086),(1232,2066283061724846440470),(1233,4464359791307088150553),(1234,139102986346675),(1235,139100838338653),(1236,990912328639144083),(1237,139104060407989),(1238,103915594293390),(1239,96218677321870),(1240,8633913992245169840270),(1241,11585073225236054728730),(1242,32039338462675541940060166),(1243,16443408563),(1244,16175169737),(1245,16107061345),(1246,1135026963334570077),(1247,14698438810),(1248,247615211861235712817831100434),(1249,1013416029702013078),(1250,1585333595798208599),(1251,1693481561116835896),(1252,124255954870343),(1253,1139544860908855483),(1254,105563317280823),(1255,8080624275417260540046),(1256,8412728729038447247554),(1257,7084252354570109820987),(1258,15034163405),(1259,129207717552333),(1260,1080969475833340072),(1261,123709823377565),(1262,16443138194),(1263,120410617782426),(1264,13872496542762007986201),(1265,113643639274792352479641625),(1266,1058442130840731787),(1267,111063963394207),(1268,1080970025589129376),(1269,1013416029701955726),(1270,9298140884736309698590),(1271,139104060383445),(1272,1562782060006227994),(1273,104576695600647841765384221),(1274,15772377286),(1275,1139544861244612796),(1276,564566551271195428713596698780),(1277,1288077324264357913),(1278,2842911),(1279,21139546138),(1280,35738087579677),(1281,26296350451642499535708185),(1282,1441220604597829661),(1283,846779546229530781),(1284,986391685037965471),(1285,132506990420137),(1286,869298094524833945),(1287,8412728726838417309849),(1288,175929981149209),(1289,9298244509318241878237),(1290,134702725243050),(1291,1288061931101593622),(1292,12765709902292852490266),(1293,4612122915974116999197),(1294,1269899),(1295,3579082731499056414746),(1296,7158183480144327598234),(1297,87971601694855),(1298,986376289995956366),(1299,1053966022493864088),(1300,1544765462205054998),(1301,396364601467592726),(1302,3247018808627060531226),(1303,1139516820946149533),(1304,139104395952333),(1305,869297544769020057),(1306,226514227175512),(1307,1139516820946133145),(1308,4612172457769041363003),(1309,9335079445720152416409),(1310,563003285641371677),(1311,123709554942105),(1312,16107962422),(1313,37782916774058281436413978),(1314,1013416031648391321),(1315,1139543211507392713),(1316,1288077325875011610),(1317,307044495029306091031446962228),(1318,10588976081698453446681),(1319,1589819052812550166),(1320,132506923163821),(1321,12765561280205473407007),(1322,1585399016740061271),(1323,292766965087682586),(1324,175926223003677),(1325,16175169641),(1326,8080583734224185606283),(1327,76170444176008701803921556),(1328,106114683740217),(1329,238052388118583),(1330,1558330689396105298),(1331,15101239456),(1332,1058469622188777682),(1333,869297544366366874),(1334,869297544366383261),(1335,1049444828667314345),(1336,8707921674062834335944),(1337,15704457263),(1338,414381199000330269),(1339,157236269932573),(1340,175926222970905),(1341,4612172457219889520669),(1342,32040186972370535933100038),(1343,1053937981860438159),(1344,37783175050993312446734358),(1345,544997683224911928),(1346,8892393559566422908984),(1347,108862389870731),(1348,132504104575136),(1349,10201079865),(1350,1139540462862344379),(1351,711652309847171095),(1352,106114684551229),(1353,1026919682631098536),(1354,238048629981240),(1355,940939013525403965817992208413),(1356,299616249518986732073845473305),(1357,1042471548207216034318083653688),(1358,132506923172013),(1359,157234122448925),(1360,9298023808193931870364),(1361,9298140864396686942298),(1362,1139543211641512124),(1363,1139544860908806301),(1364,1135039063265132763),(1365,9298240006267967594700),(1366,1058448728716075162),(1367,544983389170819097),(1368,12618009843415447429145),(1369,7158129430352400441490),(1370,12617969311018800898073),(1371,9298023808193931911324),(1372,8412701696994047139994),(1373,7626953570371634206016490371997718),(1374,873796744135131270),(1375,226507516026905),(1376,1085473625619144864),(1377,1896081971361939512),(1378,1288114711418036255),(1379,1085496718383251629),(1380,12765709898993713274909),(1381,1139543212648267957),(1382,14020088505352482938909),(1383,139104060408025),(1384,1819479540909793286),(1385,13652184952592550150194),(1386,190767348006934),(1387,132506990485703),(1388,1080994218401956011),(1389,1058448728715903115),(1390,8154447280511064170674),(1391,1139516821147566234),(1392,157236001693727),(1393,66196141802114400809312278),(1394,53332287078425),(1395,1585335794821431325),(1396,12685041810),(1397,842271548018737298),(1398,102815746965650),(1399,1139543212648243401),(1400,26307256326),(1401,120960977633482),(1402,1139541008456212510),(1403,7158124910807975280774),(1404,1053958323832209555),(1405,76171182131326297667141807),(1406,1058452027854921882),(1407,138554640253129),(1408,5866744739803985289270),(1409,284755528844466903999817465885),(1410,132506923581645),(1411,132506923630797),(1412,1139544860908806325),(1413,103366643843242),(1414,139103322202328),(1415,13087662239),(1416,139104396075113),(1417,864788446912536744),(1418,35738154688538),(1419,15101263965),(1420,14020088496554242416693),(1421,1288059732078313497),(1422,130306826453197),(1423,986391685037899935),(1424,139104395690157),(1425,15772262598),(1426,14020966716625669070901),(1427,562985691508981786),(1428,129207314882773),(1429,11879637135),(1430,21476384833),(1431,284755528881373903497284042786),(1432,8670987648568281907338),(1433,227052842377241),(1434,72846045570359781772984472),(1435,921139219441970303187357958226),(1436,1139544861915488429),(1437,14765744333),(1438,1085495068377850032),(1439,1540410298862329938),(1440,8412728726288393060509),(1441,12618469225971206258775),(1442,188572083085343),(1443,15772434571),(1444,128104917229738),(1445,1654985),(1446,12765583798204147130397),(1447,851283146058317978),(1448,8265136760399987286172),(1449,1139516821147631786),(1450,19194404895),(1451,93696068076206599713513494),(1452,1067482316048523423),(1453,15237528569424879747159),(1454,70729097265499619890413740),(1455,102816485294234),(1456,13557424263),(1457,111829918476942290041921591),(1458,1058449279075868826),(1459,13651153631026661310546),(1460,9298239962829606625341),(1461,11437499272096421175334),(1462,554655172828305338993608933524),(1463,1085463729074946190),(1464,986375739837407374),(1465,111063963394187),(1466,8670879551181370507406),(1467,8670879551181370278027),(1468,109413152407694),(1469,68727329415222),(1470,8892398125847945052354),(1471,129757943210096),(1472,8633923006042299809964),(1473,986404327542382734),(1474,10201784459),(1475,14832787602),(1476,9335079445721964404930),(1477,720663362090942603),(1478,129207784546474),(1479,292764765795901465),(1480,391848905736118303),(1481,12617969311018801094687),(1482,842261101920100502),(1483,8855274911783164182555),(1484,8633913992795529773222),(1485,131954280759343),(1486,131956429291584),(1487,98967590600818),(1488,8412584591307564245134),(1489,8633927509092037157030),(1490,788217906391621767),(1491,986376289995923603),(1492,8412526042313250930856),(1493,34760196396652087829258266),(1494,7158183480145401471146),(1495,7158183480145401471149),(1496,810742502202261534),(1497,16443482292),(1498,139104060145844),(1499,864790096045736000),(1500,58035339234529919429312576),(1501,842260551761551502),(1502,7158151948349799022735),(1503,986399381686542483),(1504,102816753819818),(1505,101716571013289),(1506,1139513522142945450),(1507,1139514071898759339),(1508,6862977020473640075402),(1509,16108003425),(1510,842269349196808334),(1511,8264857502583775559738),(1512,1013397337601654926),(1513,16174817449),(1514,8043492070650799079567),(1515,788217356300238983),(1516,37783396492990289057349688),(1517,16107110497),(1518,76473413397078220452782240),(1519,4132543575763265576966),(1520,1058470170803527855),(1521,8670811983991209574535),(1522,71031291772860937777823879),(1523,9002857885867424759829),(1524,564558995558641345920847175850),(1525,96768768458887),(1526,96768768532615),(1527,8892141388779454971934),(1528,1053944579802652841),(1529,1139516821147680944),(1530,70729060363004822636822699),(1531,1292583674616979482),(1532,1445706061947576346),(1533,1139544862318485692),(1534,990912328639144093),(1535,8855419025868774957083),(1536,131951998918686),(1537,391234996059960054005507743774),(1538,128657693171867),(1539,83568857112630),(1540,132503836164269),(1541,123155503849561),(1542,123155503587415),(1543,837756402579759239),(1544,15033630809),(1545,1053965468308422745),(1546,1008889887065841751),(1547,1139516820946280621),(1548,96768768655499),(1549,7121294485151041167390),(1550,8412728719690920632473),(1551,8892199937224012447774),(1552,1053962173263495306),(1553,1053962173062168714),(1554,846779546430816403),(1555,846779546430857363),(1556,6457112614357087371398),(1557,58639839069350577686372486),(1558,9298167934925336166493),(1559,6936804533559882047509),(1560,8458230325794783856397525666996250),(1561,716156463526002742),(1562,4612208486566060294173),(1563,1139534415481356435),(1564,752189109372567687),(1565,15772377230),(1566,8744810635517526139046),(1567,16175112368),(1568,8892384588107202551974),(1569,11476779147),(1570,7158129430351393734795),(1571,37783396492990288788676637),(1572,869295895300268189),(1573,13490184327),(1574,96217066496030),(1575,11745288327),(1576,114852565094406981922807837),(1577,4624869764775942602002249773301894),(1578,98967590600824),(1579,103371422700243763445039126),(1580,12618581872587074895894),(1581,138546586230870),(1582,139104395698349),(1583,8043492070650799120522),(1584,128104917229727),(1585,68915893012529460567990440),(1586,130307900096683),(1587,103366643605651),(1588,4612077867333056913439),(1589,9335115474518849102011),(1590,9335137998014611202235),(1591,139104396075184),(1592,206716307021912),(1593,13651113095330339184727),(1594,124806650757288),(1595,1026919682631073959),(1596,1135039055613829232),(1597,981870489063325789),(1598,981870489063276637),(1599,65893947393870761792094364),(1600,10201276470),(1601,111062554108075),(1602,8670843516337842946223),(1603,11745443975),(1604,990912328102273181),(1605,10478165006268456214539),(1606,103367622207080622914215958),(1607,13873086582487276978232),(1608,842270998262898835),(1609,9298240006267967250602),(1610,124826055505240290765250582),(1611,106114617524393),(1612,66195846802871445708161179),(1613,1058452027854938281),(1614,1013416031379914905),(1615,1013416030842986649),(1616,11437499272096421175318),(1617,8375664084311025746090),(1618,1139513522210095258),(1619,1053941280395296874),(1620,846779546028318867),(1621,86742604520875811462660118),(1622,981870484633411611),(1623,10552519497145816154170),(1624,1974501),(1625,3039519),(1626,1139544861982597307),(1627,544971292730974230),(1628,170982178824217),(1629,83566574952471),(1630,1008905284121591904),(1631,711654509138894875),(1632,6862891406993494630427),(1633,10200801303),(1634,11437373169657520111647),(1635,123314123386405015691821122),(1636,391848905400434713),(1637,777516413555760094553181634604),(1638,131956428595296),(1639,131957100642400),(1640,10588994098295986184221),(1641,16913440985),(1642,710595718614070529746301829142),(1643,119852807479319),(1644,1058449279075909805),(1645,842259452384034902),(1646,16108044374),(1647,1013416029702013070),(1648,238050374803487),(1649,15033311318),(1650,14942425704640249831490),(1651,129206240100438),(1652,1139543209359573167),(1653,96768768598059),(1654,1324083581899038743),(1655,981871590655615111),(1656,123617129618052973334986786),(1657,1134992875655536733),(1658,8301908634863651774621),(1659,1103507265045233832),(1660,11843327642267988451354),(1661,1139514622124294230),(1662,157240766677018),(1663,247603725590029680316829155334),(1664,837719562094108699),(1665,788221753809780822),(1666,869283249036902428),(1667,96768768688267),(1668,129207382007955),(1669,788210208736329814),(1670,1085466478122491990),(1671,15100256345),(1672,1950127362490720312),(1673,16174678185),(1674,132506923409578),(1675,8264983604474263158880),(1676,810742502202245148),(1677,173179188764703),(1678,1080962878159519856),(1679,111829881506892948957519927),(1680,96217938968603),(1681,129207314538655),(1682,9298212975316300472413),(1683,1396207703839670327),(1684,1396207697397170198),(1685,1058470170803429515),(1686,8043645193034236928064),(1687,1026919682966642856),(1688,1049464069583937707),(1689,139104395731117),(1690,1139535513248047272),(1691,9335151511563211907253),(1692,1139516820744831129),(1693,131956428505135),(1694,1139543212648046761),(1695,981886981401468955),(1696,837753100084912186),(1697,76472970675220451356410024),(1698,15772377159),(1699,16108044335),(1700,132504507252903),(1701,1085497268139204781),(1702,131957099724847),(1703,15827824379233628250134),(1704,128653061382168),(1705,71032730740514567887077510),(1706,10478165015064549482525),(1707,1080947480969617497),(1708,1067478468093370536),(1709,3579078226249758760989),(1710,76473450407667105881620661),(1711,1053939631262097546),(1712,11585046203638290464813),(1713,554643081024179251614556282911),(1714,16107110447),(1715,986394433817034909),(1716,123708481208472),(1717,9298172442923278499992),(1718,102264782659642),(1719,9297861642867312123931),(1720,8043618171438351753274),(1721,1288149350799868018),(1722,869298644482064504),(1723,869298644482064498),(1724,15704408111),(1725,22951780374),(1726,76171182140359338062487722),(1727,1053925883809448025),(1728,106114751733806),(1729,8117553791810533376114),(1730,1135030259722166361),(1731,123709555220637),(1732,1414224295265525786),(1733,869295894897729693),(1734,1425521),(1735,11584825526706189361181),(1736,11585118260681968443421),(1737,139103321718941),(1738,1414224295265525810),(1739,1008905284121591897),(1740,129207313866835),(1741,131956428636249),(1742,869295894897696928),(1743,981850695974756381),(1744,981871590654828571),(1745,5111761502371808633840335143911558),(1746,120960977199243),(1747,6457076578412974391430),(1748,7158183480144327598237),(1749,58639802099289691528446086),(1750,6899798441129537486876),(1751,1139531116342124698),(1752,842260551895662712),(1753,66528104685657),(1754,309521584070576447957808717883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfa6dbc3430195 0x107c3444db995ae 0xf5c4294dbb8ec6 0x354e2cb8d529b7b) (w 0x26124bac97514b1 0x5746c94dbf8682 0x370602b896e9b27 0x369a404c1011011)) (q (w 0x41c52e4da780b2 0xdc45794a5d801a 0x13c2854dc3865e 0x371606889b28a17) (w 0x50a6e3c22d1345 0x7fc02d4143951e 0x2a4a547cb47096a 0x31fc25a4dc98432))) (q (q (w 0x368e0c08da29b97 0x288a6e6cb850295 0x14044934a2380aa 0x5e46d14dcf858a) (w 0x3746245896e9b47 0x182a6e9c15508b5 0x20f26eac0fb01fe 0xcd26ebc9eb016e)) (q (w 0x29f23bcc7bd0ef2 0x273438d4a7d8632 0x35be6b787a6939b 0xfca6ecc27b0ce5) (w 0x1fac4fe8ddb81ca 0x36c15f86a49bbb 0x378613b88329bbf 0x117a6f1c2b50eb9)))) (q (q (q (w 0x78c4cc4de582be 0x36761428d9c9bcf 0xbfa529c8df14a5 0x222409b4de99516) (w 0x2d461948b509113 0x1d726f5c6250611 0x13643a248239046 0x23ac3614ded8e86)) (q (w 0x37be06a8b1a91d7 0x1a1c3548cd1195d 0x2aca657c73d0e96 0x2ace07b80f302ea) (w 0x3346167814f1b51 0x36a607b80f302f1 0x5d26f8c1590511 0x2b0c2bb4df38396))) (q (q (w 0x27a64f4822a9587 0x235c10b8baf0c45 0x86c6e44df585a2 0x2136260884c9b93) (w 0x25f6628897d0c81 0x50e66181430d4d 0x377a628c21704c1 0x133c6a54ddf882a)) (q (w 0x37de2bd813a899f 0x1982352c0db0d49 0x168a6fcc65b0de2 0x43c4df4dfb82ba) (w 0x37fe43586fc9bfb 0x330609b87eb1981 0x7d26e5c1cd1b95 0xd6c30341f5838a))))) (q (q (q (q (w 0x1ec2700c3831222 0x1a449d4e03871a 0x18449d4069874a 0x3ac30340618762) (w 0x2bc30343b1828a 0xa0c5cf493b8162 0xcdc1e74e05850a 0x2b6e07f8ada9c0f)) (q (w 0x20d2622c00d1889 0x14843228e098af6 0x383603a86069c17 0x1152707c1530289) (w 0xd0c4fa4e1187be 0x38560828ca49c27 0x1d4a5cac1511729 0x20941e74e178d8e))) (q (q (w 0x1b6402881769c33 0x140444a89e09c37 0x26bc0074e1d991a 0xf3a5e6c1cb179a) (w 0xd0411e4e1f9146 0x8b406988969c43 0x389611688969c47 0x14f2713c39707ed)) (q (w 0x2d141e84e2984a6 0x38ae10a8260968b 0x314a4fec9fd07ed 0x75a004c00f0012) (w 0x7843f183611906 0x248c5c48770801f 0x2e265e08b0a83c3 0x1d12629c22d0de1)))) (q (q (q (w 0x1dc5744c83845a 0x38be0c382209c5b 0x29760eb804914b9 0x38c6332809f0e35) (w 0x38ce33c809f0e61 0x7760ef81dd0531 0x28c20efca8b1399 0x17ac1e649cd887a)) (q (w 0x2c74202839101a2 0x54422d45eb86e2 0x26e443a4b1d8882 0x75271ac4590a62) (w 0x27f441741d594ba 0xe5c1f94a5d81ca 0x38e62538b0a9c6f 0x271a55ac3db1569))) (q (q (w 0x16440b649c784f6 0x76c01c836506a2 0xa6c14b8ddb07ee 0x18c431785590bee) (w 0x9aa01cc0e509fa 0x102c1f9416d91ca 0x12dc1a58a428b23 0x105424384ad096a)) (q (w 0xb54155879701a2 0x6b41008009049a 0x734156878d0ece 0x16435848e583d2) (w 0xbf42de87dd14ee 0x73415688e5041a 0xa340fb88ab0ea2 0xd646868cdc91cb)))))) (q (q (q (q (q (w 0x93403f8409040a 0x34402f82a90556 0x16f43ee86b10272 0xc3a521c75105fa) (w 0x73410b8bad17d2 0x108c11789c097d3 0x14b427c84f70842 0x1e2c3c98c5b11ca)) (q (w 0x195c3cb87950eca 0xbe42df88a50b7a 0x11643c44421855a 0x2204205841f07a6) (w 0x1084347452d986a 0x73415282d305aa 0x343410b875108c6 0xb3410d8c748843))) (q (q (w 0x11e44c3875109e2 0xd6420449c18e42 0x11f456386dc99bb 0x73468682050baa) (w 0x216466d8c2488fb 0xf9e1f38c62958f 0x3096427843b08b9 0x15aa519c2851465)) (q (w 0x29fc6e6456b85ae 0x83c5d64dcd83ae 0x1b7271dc1c5059a 0x1fc271ec2cb059a) (w 0x5544394e3f8286 0x390e38b83349c83 0x2e22722c07f0471 0x13643c74bc7978e)))) (q (q (q (w 0x9940e6892a9c8f 0x2454495c87f1c8e 0x104c1fa4e4985b6 0x1d4444e89149c97) (w 0x73447285d49c9b 0x40c67e4e4f9c8e 0x2ab40688e4f0f0e 0xb6416a82230dba)) (q (w 0x21fc723892b04ca 0x39243478e4d0fba 0x1d4402f80a10e42 0x2d8442c492b913a) (w 0x3926082810706b2 0x1a3c20a88f51869 0x39243c38c8719b6 0x9941118aad01a2))) (q (q (w 0xbfc2de887f10ce 0x24ac3cb8e47039a 0x1c843a88793113a 0x38f247ac05f0142) (w 0x15ec67e492b9936 0x13e440d8631177a 0x118c3b38947090e 0x88c5b280d10dfe)) (q (w 0x73427084d7054a 0x2c2c3c987671c76 0x284723892b039a 0x83226bc8f500be) (w 0x251e07f813f1a06 0x12945dec3811035 0x10ac6714cdb996a 0x12d2671c03f0216))))) (q (q (q (q (w 0x251c671816f19b6 0x112c5b281210dfe 0x135c4d281cd054a 0x24ac1528b0b04a2) (w 0x28447a8e47039a 0x1b6442c444b80be 0x22ac5b286ff007e 0xa340e6881b040a)) (q (w 0x64c02f80a103ee 0x1e1a26bce470896 0x1a3c47280591486 0x135c15682db15d2) (w 0x17c0e682051036 0x13643c7844b0326 0x61c4ec48ab8142 0x135c2708b0b11cb))) (q (q (w 0x64c02f81cd040a 0x28426c878f0896 0x216402986b091eb 0x2ab4068803f0272) (w 0x112c0c9881b15d2 0x227417f85bd0fba 0x135c3a884d90f1e 0x24ae47a805f0142)) (q (w 0x251e06880fb19f9 0x88c4558c5b09f1 0x23d44958947155a 0x195c3ee87950f26) (w 0x1e3c44e82ff0b7a 0x28426b875109b2 0x2ab24ecc46300be 0x23d449588ab128e)))) (q (q (q (w 0x16f43ee89d91926 0x734102889d05fe 0x135c3a884d90f1e 0x1384050844b0326) (w 0x343468940a180be 0x3c105444b8dba 0x8d44a38ca4801f 0xa9226bc4cd0896)) (q (w 0x20c442c82230396 0x342a455c193033e 0x82a36cc20d0db2 0xd0402b848d09d2) (w 0x22ac36c81cb10b2 0x133422582d509ae 0x13fc52d851e899b 0x71422582d50a76))) (q (q (w 0x21fc26685c10fe6 0x9dc17f85bd0fba 0xb5450a853a89af 0x1b645e2844a8db3) (w 0x2843c884cd09ae 0x16f443f87dd00be 0x1336390827705fe 0x2ed226bc1cd1315)) (q (w 0x2fc43a48ab86d6 0x40c245800e817f 0x2c6c358805913ce 0x302c22a86090af6) (w 0x102c60280bf0f12 0x24cc12b80d11396 0x19ac45584cb0896 0x37d41688309175a))))))) (q (q (q (q (q (q (w 0x13343a88d33042e 0x135c3c687210ece 0x3e02f80a10f22 0x1e52225c2571395) (w 0x1724563400f801e 0xb1429644cd8ad6 0x321c26bc4cd0d1e 0x85410b8751113a)) (q (w 0x17c05087911a1a 0x1d4444e87f88a5b 0x17542788e3d091e 0x17c3b3852d175a) (w 0x14b63cb80a10f22 0x123c246834109ad 0xbfc2e087f30a3e 0x85c0fe8751113a))) (q (q (w 0x1e4402f8d0d042a 0x1fdc50244d78142 0x251a3fbc751113a 0x235c153826d1586) (w 0x2843c887f71c7a 0x1334347879700be 0x216411a848f1a26 0x17c05087911172)) (q (w 0x1fde0ad8c24899b 0x1b7427881cb0999 0x71405087911a26 0x316c29684d700be) (w 0x3e00787970f2a 0x227417f894b0841 0x1e4439082170ea2 0x108602f84630142)))) (q (q (q (w 0x2ab44938c9910f1 0x9343a8889d0d1e 0x2eb41568e3d0ad6 0x1d9c3cb8c5b0842) (w 0x11f43ca81870f26 0x119c0e680a10f22 0x1b62210c05f001e 0x11f40e684210982)) (q (w 0x1e4402f800f08ce 0x123c3fc400f8142 0x11e4275442189d6 0x1e441a6846688fb) (w 0x9ec40044cd8142 0xa944a4864a89af 0x118c25b84a70a52 0x28423e87908a5b))) (q (q (w 0x2c7c0ab844c88fb 0x18c42bd8cfd1892 0x1e5462d84f90a5a 0xa9418580d10446) (w 0x1e4c2538b890552 0x13343cb846708c6 0x1b7223ec47d00be 0x2c2c0e484a71416)) (q (w 0x119c050879108fa 0x17144e0447d80be 0x1e5462d852b0caa 0x38f41658a0b096e) (w 0x1e4402f847d055a 0x11f626687970142 0x1e5c13b8c5b1249 0xab43a884b70f2a))))) (q (q (q (q (w 0x9dc62d84208a5b 0x14b63a8852d0f2a 0x9dc62d8e390841 0x11f4296875108ce) (w 0x1c840508791099a 0x1702296c79500be 0x316c4c384f10a66 0x1c8410e8795113a)) (q (w 0x13340508791001e 0x62c0c3847d0ea2 0x3224347447d8a5a 0x102c208841f0f0e) (w 0x6d45fa8288899b 0x13c45f986231712 0xe12296c2d11a66 0xe0a299c48d1656))) (q (q (w 0xa9c25480fb151e 0xd0442c82350dfe 0x1b7471e8b470a66 0x13ac0f6847d0436) (w 0x17c050879109e2 0x13342088ce683db 0x102c1e984590f12 0x22943f985290a42)) (q (w 0x227417f85bf0b82 0x1e5c02f879518b6 0x21140f6856b8ea2 0x13ac25b84dd0f1e) (w 0x3c38280a10f22 0x316c67d853a83db 0x98a3fcc42109fe 0x1e3a43cc7050982)))) (q (q (q (w 0x12dc43c84dd0ad6 0x17c3a8889d0ff2 0x1e5424b800f0e0a 0x15ae050879103da) (w 0x3443c4815719f9 0x1b742548933099a 0x14a43c784c51712 0x18f42bd88a509ba)) (q (w 0x1e5c62d851f0c8a 0x1e54247800f0e0a 0x9b427784b7061a 0x7b424b8e3d0612) (w 0x133602f80a10f22 0x13bc26684c10a59 0x3c050879100be 0x14b62888cb4899b))) (q (q (w 0x11fc67e813f0709 0x34450c85f90af6 0xee4153834b0f0e 0x1e2426e878f0956) (w 0xefc12b84590616 0x38f438282510786 0xee62968797092e 0xefe4718c2710b1)) (q (w 0x4ec53b8d051985 0x29140ac844890f3 0x9ec1e9866b078e 0x15dc3f9851f0a3a) (w 0x8d412783a110f2 0x1c8449982a70616 0xe863c38c5b00be 0xfd428e8d0f0f11)))))) (q (q (q (q (q (w 0x15dc46f87f31432 0xe840688cfd0aea 0xd743c383bf0d62 0x123c255834b06b2) (w 0x316c1dc87971c7a 0x86436e852d0f2a 0x15ac26684e9092e 0x1e44007847d03da)) (q (w 0x1c14131805f0142 0x29c413143a1801e 0x1c143c684cd09d2 0x7b424a847d001e) (w 0xee61d080a10f22 0x22743fc8b7d04c5 0x1e541d083b90ea2 0x1e443b3805f092e))) (q (q (w 0x7b400787050142 0x24cc26086d4801f 0xc22050c36b1782 0x235a0f6c26d059e) (w 0x22842d442638506 0xb4c5d4436b8e4a 0x146c5b143a185ae 0x169c0558b931942)) (q (w 0x17d4316888d0bf2 0x11fc1bf43b9872e 0xf1e1b7837e877f 0x17a439984b90e59) (w 0x11fc1e7889f129a 0x1c7c39483370676 0x3c398872f0816 0x30cc64083850e56)))) (q (q (q (w 0x11f61fd814b0132 0x1cac23e84dd10b5 0xac55e447d86b6 0x34ba25cc81b155a) (w 0x1336186830b0362 0x2af42b5c0251261 0x16a638f82d1054e 0x15fc2d48049070d)) (q (w 0xb4456f82a700ee 0x37322d4c1530282 0x10241ac818b047a 0x1ffc1e687230722) (w 0x1dc11c857f001e 0x2b9c2ff88930132 0x1c9420f866115ca 0x1ccc0a7868502ae))) (q (q (w 0x17d639781530b52 0xa9c15688530e61 0x1984572841f0bea 0x1a140ab872502a6) (w 0x16a4399872f029e 0xaac71682a88b53 0x2b9422a45a98b52 0x11f623e83828beb)) (q (w 0x387439288750e65 0x11f43918c23125a 0x1c7c39481230d0a 0x17ba23ec731028e) (w 0x25e439186c7152a 0x1cbc64081df08fa 0xab438d866100f2 0x3c25c8c330d96))))) (q (q (q (q (w 0x2643238c2b0b52 0x1c7c1c488d5028e 0x119c246438980b2 0x12e662788d488fb) (w 0x37422d4c05916f1 0xe141c185a90092 0x126710838900b2 0x25d2335c5a90479)) (q (w 0x36c72546d58566 0x1ccc23f88448dbb 0x17fc1c682310e5a 0x2c0400783cf1126) (w 0x1c8c19b86cb0132 0x1ccc156898e8e0b 0x1a142098ddf0d4a 0x2352390c7250e46))) (q (q (w 0x1c9439080eb0e0a 0x1b2c0dc83890e32 0x30ec1c28e21039e 0xe0c25483550696) (w 0x1c16024866b00b2 0x2c5a390c151103d 0x1a1415986a50086 0x1c144f5871b0e42)) (q (w 0x30ec1c187230696 0x19ac0dc81cf0d96 0x38841c487190092 0x115c1a4404980b2) (w 0x6ec22e434990ea 0x115e0ef8e3e8713 0x1b12382c38b116d 0xe0c1c287218686)))) (q (q (q (w 0x1174390845e8ecf 0xa9a390c383070a 0xb444e584030c42 0x175c59f46218856) (w 0x28c05480e30a8e 0x185a3c3c397079a 0x335c359478d9212 0x1cd23cbc70b079e)) (q (w 0x1cba3fcc74904ee 0x291240fc6bf145a 0x1afa42dc9f90596 0x1d1243cc72f15c2) (w 0x2baa44ec7a101ca 0x135247acadb03a2 0x247226ac1f10a6e 0x1eb448384d91692))) (q (q (w 0x14de0f181f103d2 0x98426c8b491235 0xc32484c7ad09ba 0x1d5434983091be2) (w 0x6140c582b5057e 0x192c24d84f89237 0xa542d985af0c5a 0x7d439f822d1236)) (q (w 0x20dc3da8501120e 0x6e40f381e50a2a 0x62c3d987251212 0x7d629b87ad0f62) (w 0x241c26c82110f5d 0xa520fac1f50f5a 0x10a62d888a50852 0x175219fc33f0919)))))))) (q (q (q (q (q (q (q (w 0x221c650449b842a 0x27c316c3cf0a6f 0x1892484c3db106f 0x20ca48dc66917ba) (w 0x1f5a48ecca11106 0x2ac3c9492b84ee 0x251e1ae8d2a9263 0x252610c821b173d)) (q (w 0xc2c0d88257173d 0x106c63741b1861a 0x28bc49984cc8837 0x3bc16d82a9029e) (w 0x25d64ee8cb49297 0x21e24c7c275171d 0x26bc11049c180b2 0x8240d6881a93b3))) (q (q (w 0x245c4184a43839a 0xdf4246491784ee 0x2f5252dc1cd096a 0x189411c4a7180f6) (w 0x28324bac9750982 0x92c2664a779162 0x9d43514a8f8616 0xf841f186e8952b)) (q (w 0xf8e16d8a0687c3 0x2e2503c0ab1689 0x136c3e84ac38422 0x1d4670b8750958f) (w 0x1ad2575cb6905f9 0x73425649ed93da 0x2c5e3ff87a09603 0x2c6e1cb84111bb9)))) (q (q (q (w 0xf3a5a2c3d715cd 0x2de61ec8b69813e 0x16442b80750291 0x166c2ec833896fb) (w 0x2e3e242837e8bb3 0x6da582cb0506aa 0xdfc19a84f10906 0x16762ce872c836f)) (q (w 0x2b7c4d2812102dd 0x2b620b7c2d116a6 0xe0c6028a8d06e2 0x82c5d08251054e) (w 0xb4471d81cd019a 0xc6c18e838696a7 0x285c0ab86bc97ab 0x2fd634c87af0e8a))) (q (q (w 0x21f422e8a4710e9 0x2cea523ccb108be 0x8546894c0b8866 0x30962bd88789847) (w 0x2f12613c33b0479 0x10cc5184bc58316 0x28c608386068867 0x2b6656c8bc509a5)) (q (w 0x2e7a518c1051461 0x1540a54c3385b2 0x319e633814a98b7 0x36b2644c4751ab1) (w 0x446224cdb81fe 0x338e0a688c2988b 0x29da673c3751b85 0x32c45094a77859e))))) (q (q (q (q (w 0x260c880089427 0x2422050c18b0141 0x2b64268419184f6 0x1a618b806889a3) (w 0x206a484c0ff1799 0x3447a4a5b94b6 0x2b6623b8e3491eb 0x17aa5e3c2d9178d)) (q (w 0x13448445eb86ea 0x2f1e0c58bc69213 0x24ba5e6ca49001d 0x2c45eb4cfb83e2) (w 0x33f60aa845c97af 0x2002681c9910799 0x26543534d0587ae 0x217e42f89c4932b))) (q (q (w 0x342e35586b505f6 0x272a686c391140d 0x5642664d2b89fe 0x57422d4d2f87fe) (w 0x36b606d86929ab3 0x370e10789ad0619 0x350e16888bb1a85 0x152e359854b0d81)) (q (w 0x8c26e6c9a50171 0x34c427549899312 0x2e365c684c309de 0x20d244dc1591135) (w 0x26543604d318aae 0x1fe63fc87189ba3 0x1cb43ae82770fa5 0x3441568b649bbf)))) (q (q (q (w 0x1a1c162874a9be3 0x2afc33d4df591e2 0x2b0e10a8ac29c2f 0x102270dce1b0419) (w 0x28e25c3c405170e 0xd8c2ee4a39856a 0x18562e586148bbb 0x8403380371369)) (q (w 0x12ac64484b4936b 0x40407e86d29913 0x2f5c5b886d29c5b 0xe0c62789ce9c6b) (w 0x257c4b749cf80b2 0x30ec25c810300b2 0x38d40b344b980b2 0x26a402c8c670246))) (q (q (w 0x12e471688570da6 0x1b6c56b8e2e9c6b 0x8f471a842b13a2 0x26a40e2812309aa) (w 0x8344b7820b18ce 0x16442b87590e9e 0x2354369807719ba 0x8f225cc4b91c5a)) (q (w 0x12e625c84d58916 0x1645c189cf0da5 0xa6a25cc5450972 0xe5c11683f710d6) (w 0x242c24484b48a8b 0xb43698047008a 0x5240a38b7d047a 0x221c1e8402d80b2)))))) (q (q (q (q (q (w 0x32c43fb475984d6 0x3ec0178c28910f 0x31f43ec402f9036 0xff61de83fc939f) (w 0x26ca56bc81507a1 0x8b44be486b90d6 0x219c5328aac98fb 0x16e426d864b04c2)) (q (w 0xa9426d882694cb 0xe5c3548a65055a 0xfcc6f885b8904f 0x136c2fb864b04c2) (w 0x88c2a5862f0cae 0x1aa43588397104e 0x1acc20586c118fa 0x1a9c21d867d13a2))) (q (q (w 0x1abc43a86c30d7e 0x209e35e88ef0d72 0x1ac40af83971805 0xf4c355845f14cb) (w 0x1a9c4a2852105f2 0x19542e289d10d66 0x1afc2dc86510fe6 0x21d436186c10816)) (q (w 0x307a328c6b90d5e 0x57c187830b0596 0x9b46e8827b0cb6 0x35a232ac6c10d4e) (w 0xc2c1868c1f0506 0x307e1cb84389807 0xb143558a651805 0x1aa432a8651055a)))) (q (q (q (w 0x209c360894518fa 0x274435986a70d7e 0x10ec33e88750d86 0x982328c6b90d5e) (w 0xb7c52248279b96 0x1cac4c387cc94cb 0x9dc2104c038eb6 0xaa453882a49b97)) (q (w 0x35465f868694e3 0x1a5434688749be3 0x37c439e4e2d8882 0x2b541f94cad995a) (w 0x37c647982fc95ab 0x982717c2230d45 0x29844d94e359846 0x154c2ba85b11942))) (q (q (w 0xb941154a618aee 0x340668087229c73 0x196a71ec21512c5 0x213a723c6c107b6) (w 0x172c2af4e4982be 0xea411f808b0672 0x15dc03585670182 0x741ed813b155e)) (q (w 0x8fe13d809b0d46 0xea64b0822d0d09 0x38a2725c27b0d09 0x238437e4e2984ae) (w 0x1962726c3970d8e 0x2d5c1e64e4b9c96 0x32f25abc89310fe 0x1ad20f8c25303e2))))) (q (q (q (q (w 0xcd2727c725112e 0x148a594cb291c26 0x140470544e789ce 0x20b41ef88450ec6) (w 0x38243228523091e 0x77c38d876107be 0x7fc130482d8cca 0x276e21d89da9c13)) (q (w 0x872705c00d15d9 0x1b4a709cc6f0836 0x322728c14501d6 0xee46ed40c9811a) (w 0xd745b94e53872e 0x395e2808b629cab 0x2a8a72cc0e507ed 0x2a8e27e84f9072e))) (q (q (w 0x1e6c3df8c730f15 0x1ad23c5c46f08d2 0x1e643d887891ac6 0x1e403a8cdc8f13) (w 0x358e4f9868898e7 0x321a72dc38d0d25 0x98434b8e5d839a 0x15e272fc4db09b2)) (q (w 0x15e62f788930b8a 0x16fc2e082ad1535 0x2a6e0e682ff0dfe 0x16f41e4865712c1) (w 0x321c30643c9923a 0x390a2f2c5e5039a 0x118c27b839114d2 0x3a2306c5051552)))) (q (q (q (w 0xdc03380210f0e 0x1b1c38583f30752 0x1a442da839707e2 0x219c32b868f0c1a) (w 0x138c294864b1126 0x19fc34686950a3a 0x1a5c29284e10d16 0xfca010c50109b2)) (q (w 0xfc4363870b136a 0x183434885b5072e 0x19fc34686950d1e 0x229429484bb0d2e) (w 0x18f444988670cae 0x149427080210c76 0x1a7428084d91cb6 0x376c1dc86848043))) (q (q (w 0x34457640378d0e 0x73429c8ad51536 0x1a1405584db0d06 0x13643478697006e) (w 0x216a033c69d0a02 0x19c34481251c76 0x1a3434a8131006e 0xf6c32c84db0d06)) (q (w 0x1a7472d83d30d1e 0x274201bc6910042 0xdc033c9f50676 0x116422f81550cfa) (w 0x196434b868d0d2a 0x13641e9868f07b6 0x86010869d1cb6 0xe5c34880671021))))))) (q (q (q (q (q (q (w 0x1a5434780210722 0x136434b8e5b0d1a 0x392c4f186588043 0x1a2413b87e4806f) (w 0xdc0aa815f0cfa 0x18c432b85a70c76 0x395c306869080cf 0x1404292868d0d2a)) (q (w 0x19c22e40e98d1e 0x3a6347822d01d2 0x1a12092c6270c61 0x1a5c270868701d2) (w 0x121c70d40e989b2 0xa9457d86ff1926 0xf4c5c943a9839a 0x19c33e85ed08b6))) (q (q (w 0x2ba42da89370c5e 0xe5c34285010446 0xee6473863080cf 0x13da22dcd7d0959) (w 0x336c33e80ab0772 0x19640338aad01a2 0x102c2808c1f072e 0x1792033c6850d2e)) (q (w 0x19c348884700fa 0x397c1d4845b08c6 0x1a5c34780e9039a 0x102c26d84d90d06) (w 0x13843468e5b0042 0x3102010c5250d3a 0x72c5a74067842e 0x4ba074cc2b1212)))) (q (q (q (w 0x53c5c5412f84aa 0xb7417080128753 0xee60aa8d6c85c3 0x52a25dc30518c5) (w 0x98c5d445298132 0xc322dacc3f0976 0x29c45b743e787ce 0x5640a981c5059a)) (q (w 0x17961f68c3f07ce 0xf9c2f28bd30b69 0x26c13443e7987e 0x64c0cf865d0d96) (w 0x1974708860e8bcb 0x82c02b80f31a2e 0x1f742a985ff0bca 0x17960798b550aee))) (q (q (w 0x1792306c8b90bf9 0x1796079860d04da 0x179420888b91195 0x29ac15285c901e6) (w 0xf9c144850703ee 0x13c416788d7036a 0x17261ef89888a0f 0x31841f3850702c5)) (q (w 0x6d45d443e789e2 0x30fc18786691582 0xf9e27883e70a0f 0x1c9433789650f65) (w 0x183626c87cc8bcb 0x2f6a313cceb037d 0x55c3d98627042e 0x1b040df895b037e))))) (q (q (q (q (w 0xbf4441826a8c4f 0x83446a81930132 0x189c3b080590e62 0x3440df81b90d82) (w 0x6fe3a482910526 0xa462058acb0ae5 0x381414182cd19b1 0x173e2e7837e8527)) (q (w 0x189e24a833b1372 0x23a231ecd15066a 0x18f457f8a1308fe 0x1d9c5958a6708ba) (w 0x1df43e0845f08ba 0x192e26c87d08c7b 0x73422d8c9315f5 0x11c1c089e48cbb))) (q (q (w 0xaa46438179007e 0x73464d8d770dfe 0x245c3eb46838cba 0x88c10681930e5e) (w 0x1d7c0e682a514e2 0xab458a875e8d1b 0x1a3606886bf0d1a 0x3fc347c0fb0c0d)) (q (w 0x1a365188da90d1a 0x1e1e029804d0c0d 0x211e58f8d131aed 0xd8457e8bd3173d) (w 0x216e4a484ef06e2 0xc0c0db83b514bd 0x12c42618b0b173e 0x25243be87c115fa)))) (q (q (q (w 0x112442d8d7915be 0x2b7c3898153029e 0x344a48847028a 0x1dc03880fb1386) (w 0x181a0dbce450472 0x8d415480ff11c6 0x28820dbc1b70596 0x1814118444982ae)) (q (w 0x258c2d287a30fb2 0x1f2c144826719ba 0x1e4c26e8c15013e 0x9b4183824b1c8a) (w 0x1ec4111872f0e26 0x19dc3be82a10892 0x6dc14e8a8f02a6 0x9ec2cf48478f82))) (q (q (w 0x1f5c606809f15ce 0x1f2c4ba87930fb2 0x88c397871309ba 0x1df415084490f62) (w 0x53c34d81530cee 0x252411a87c1151e 0x6dc14e88470612 0x8e41258dea836f)) (q (w 0x380a224c1b715d2 0x112407d80771386 0x1c4a0dbc1b70fa2 0x9ec3eb444989b6) (w 0x57c33b859f8d46 0x7b40b148478e5e 0x1e4a0f6c0bd0d46 0x1f742ff885b938a)))))) (q (q (q (q (q (w 0x30b43eb89310276 0x2524397826d17e6 0x1ec403d807f046a 0x232e498883e9107) (w 0x7b433b81591106 0x11243e88949108e 0x1afc11a82230e5e 0x1a8c33b41ed836e)) (q (w 0x2b04187826d1c0a 0x1cbc26d87d11292 0x1afc111871303da 0x1afa0f6c235036e) (w 0x1cbc11181b70b3e 0x1e4c5a287d68b3f 0x1f2c3e88bfb0fb2 0x1f7426e84db0bfe))) (q (q (w 0x1a6c39789310276 0x181a423c1590d7e 0x211c18548838682 0x167c33b8a450f62) (w 0x277457481b70e26 0x6de0f682390496 0x57c205885b0f61 0x188c5c0830b18da)) (q (w 0x17fc0db82d11a66 0x34bc15241ed8fba 0x167e16781b70f82 0x211e3d88b450f25) (w 0x11243e88949193a 0xb3416587d91c0a 0x1f742ff87d705a2 0x211a42dc59f0d36)))) (q (q (q (w 0xfac266484782be 0x1f440f687d9108e 0x1f0442d82a50892 0x1f742ff87d7036e) (w 0x1e4a0f6c59f0d36 0x7b60f6813110f2 0x51c49d80411c15 0x25421f5c1531c1e)) (q (w 0x3fc49d80ef0526 0x1afc0a988c507d6 0x357c186429383da 0x25a224c1b7054a) (w 0x54c1668d771c0a 0x3fc30382930892 0x54c46283eb01de 0x1c4a04bc1ed0d7e))) (q (q (w 0x6c44e541ed958e 0x102c4e782d110ee 0xf6c70383c48527 0x1e4c15387d719de) (w 0x26c6f78577111a 0x1e8c33b872f0262 0xb3634d81b7012e 0x2b6c471868f054d)) (q (w 0xb3435f84dd0f96 0x35da166c713036e 0x7b416683c597a6 0x8c460a8792859b) (w 0x29ac0908c6d0fb2 0x13743ee87cb0bfe 0x57435f87b1106a 0x19dc39782cd029e))))) (q (q (q (q (w 0x6dc04b81ed0f46 0x176411942cd8e26 0xf341e7819700d6 0x224c13482670a12) (w 0x17fc13d88010b4e 0x27c22a87d70c12 0xa343978793182a 0x2fea1f5c7b10cee)) (q (w 0x1f2c3ec82d10362 0x1c4c04b84dd07d6 0xfae0f682cd1582 0x1f6416781b1154d) (w 0xfac20584110526 0xb3456087a30f62 0xcec63241b183da 0x18f453f8d691372))) (q (q (w 0x117c52381bb0ece 0x25c3be87c108ba 0x6c40f682cd1582 0x6dc1e282a6812f) (w 0xa46bc41b183da 0x1c4c04b81b11462 0x39466f86be812f 0xd8c1c741b181a2)) (q (w 0x5f404285e30076 0xa3c15d8197032a 0x268c66a8269044a 0x136c2a987d704f6) (w 0x32fc04d85750aee 0x19dc35f869b1ae6 0x1bbc0af815702ba 0x1e8c39787bf0ef6)))) (q (q (q (w 0x362431e403b88a2 0x11743ec81bb057e 0x136c3e88a4708be 0x1a6c6b985750b62) (w 0x1afc3d180e50efa 0x5f611f881e810b 0xf4c3eb86770f26 0x136c3e8845f110e)) (q (w 0x44c35f872f0efa 0x1e8c35f80e5010a 0x18f41c440858076 0x291c22f8a891332) (w 0xec3be84db0fa2 0x1c4c04b8747010a 0xeb40ee846c8077 0x8c44e2836307aa))) (q (q (w 0x1efc3bd84111432 0xd3436b408581ca 0x1e4c04287d9032b 0x22942ff8d790fa2) (w 0x137426d85b111be 0x1afc41785750fba 0x1e8c04b87470e26 0x1f42042c03b0f62)) (q (w 0x137426d87cb032a 0x70a0cac0970e26 0x17240cb83390c2a 0x9ec0198b7904d2) (w 0x224c30485a7013e 0x6de20889c50bfe 0x15c41ff8d550d35 0x7b620889c50c12))))))))) (q (q (q (q (q (q (q (q (w 0xab40f68949061d 0x13b20f6c7d10616 0x9b47028523091e 0x6dc33b815303da) (w 0xf5c4e286030fe6 0x104426d87d10fae 0x1cbc38981950fb2 0x1ec43d180970e8e)) (q (w 0xee3c980850076 0x21642789d108b9 0x35e41ca848513e9 0xee01d80970e26) (w 0x1e4c04bc3d70fad 0xd640148d82832b 0x19dc1ef87d6836f 0x89613e87d683db))) (q (q (w 0xa3e33b83db0f25 0x2da2149c33b0b9d 0xb36246872f066e 0x1e4c16684a5171d) (w 0x6b454285bd1126 0x1fcc291848f09e2 0x1d7c33b82ff0b82 0x8743eb828f0076)) (q (w 0x2a1424784c509e2 0x1fcc3eb828f0a46 0xec3af82ff0b82 0xec3af8677044a) (w 0x117a112c713158e 0x8946bc428f8712 0x2c4c25742258e26 0xff426181b308f6)))) (q (q (q (w 0x283c0dd86c511d2 0x6ee22f884f14ce 0x1cbc13b89310fe1 0x1d7c0dd81550d7e) (w 0x13743e587d70076 0x89438984db0fa2 0x8720ddc7c10efa 0x13bc1bd849703d6)) (q (w 0x283c2618b0706aa 0x1f2c3e881bb08b2 0x1df43e084dd09b6 0x6ee112803b0e26) (w 0x8c420581b70f45 0x6ec3d883d7138a 0xb366bc871283d7 0x13041498ab912e1))) (q (q (w 0x12c450e847b0912 0x1fb402d8357096a 0x30ec1ac802913ea 0x1ec43e0838d0fa2) (w 0xa4e16681310376 0x1ec41188c250c11 0x6ec14987a30262 0xce662e8b208527)) (q (w 0xf5c14943639c26 0x1f643eb87b10f26 0xb3426d87d106c6 0xa4e389803b0376) (w 0x24ea1bdc93b0761 0x5340a28147009e 0xb143a3869b01de 0x89401d875f056a))))) (q (q (q (q (w 0x1e4a112c2930d7e 0x1afc28587d703d6 0x35e42e186050526 0xec3af822505fa) (w 0xd8c4dd41eb8e26 0x1ec40f587d9059a 0x28fa01dc03b0376 0x1f041c687b107c2)) (q (w 0x33fa0ddc7d10efa 0x2f2444282210346 0x14c5f6802b0e5e 0x7dc3df86ef0032) (w 0x6604c82f50076 0xec00c8b7d0c0d 0x51407587868033 0xac415780190292))) (q (q (w 0x6601d874711e6 0x3ec3c38be50c0d 0x8320f5c03b16ca 0x1e1c303802b16b2) (w 0x89601d8b7d0076 0x14ec11280590291 0x643af830b121e 0x19dc156803b03d6)) (q (w 0x121c4c040198376 0xec00c890b1182 0x2e144c088ce8033 0x380a0f5c90b090e) (w 0xea112c8f302a2 0x1f420ddc1bb03d6 0x181a0f5c019044a 0x7ac5b280fb033e)))) (q (q (q (w 0x6ec156803b041a 0x8940e68b65027e 0x643e882ad0076 0x1d7c0ab8e028377) (w 0x663e880190376 0x1e8a0ddc0571221 0x2d9466e87470fd6 0x2e4c524839101a2)) (q (w 0x16120f5c03b0156 0x124c1348633003a 0x124412483a70aa6 0xf3c29185210aee) (w 0x17bc32281eb1726 0x7dc1ed827b184a 0x1cbc05582ad0076 0x29c44ec401d8d7e))) (q (q (w 0x32145b28a31178a 0x56c3af88f3039a 0x7433b88731476 0x6ec4dd87b10f26) (w 0xec3be87c10fae 0x643e88525055a 0x2c2c0b78bdc8033 0x230200ec1cd17c2)) (q (w 0x2e941bd81eb81da 0x387a112c03b029a 0x1e8c11e8231066e 0x48c50442498076) (w 0x10c2149c0771352 0xa4c4bc86071896 0x3802149c77d0f82 0x5060a082931706)))))) (q (q (q (q (q (w 0xd043ec8abd07c5 0x1df40a0823d0492 0x3bc42b80990076 0x3ec55641418076) (w 0xec3be8607157a 0xa4c0298be28527 0x313c01d42938076 0xdee59a820a859b)) (q (w 0x231c50482490fb1 0xdec0ce81671aee 0x2640a084d90fa2 0x1df455e82930f96) (w 0x114449d8793182a 0x3ec01d885700b2 0x3a20a0c2cd0c0e 0xec3e0877d000a))) (q (q (w 0xea074c14101fe 0x12245b941418c8e 0x2604023803f1036 0x3400280ba8493) (w 0xbf43af40e981d2 0x181c55e8c908527 0xb3601d877d190e 0xe2613b8db31435)) (q (w 0x1f6434d87d70e5e 0x1df455e8ca505a6 0x1d7c074860700ea 0xec0e28b9f1aee) (w 0xe9e10b83e6871f 0x1f44611838f1855 0xec16687cb09b2 0x3a430380750efa)))) (q (q (q (w 0x9440d42cd8ad6 0x1d4556438f8056 0xe3c1d6c607157a 0xec3be80e9059a) (w 0xe3c3be83ac81d3 0x9240a082cd8076 0x2dca0a0c03b059a 0xfc10680470916)) (q (w 0x2e12023c03b0396 0x14405d814702aa 0xec00680e90f62 0x120c4a64047808e) (w 0x1df46d540e98706 0x926023860700ea 0x25ec11e847f1299 0x16f43ee813b0d7e))) (q (q (w 0x1d7c652827705f6 0x1cbc6bb8b9f0fae 0xab426c87d11846 0x1d412481c51856) (w 0x1df40238607157a 0x5043e580990076 0x9ec13440478ad6 0x5060dd803a80eb)) (q (w 0x504059890b0c0d 0xac05b40b38076 0x308c3e8402b8166 0x7143e58b9f09b2) (w 0x2e7a059c03b039a 0x13643e88c230422 0x232a0a0c03b0f96 0x8140a08aad0446))))) (q (q (q (q (w 0x71a124c0b30076 0x21b454f41c7890e 0xa621c7cd91059b 0xec10481b9059a) (w 0x1d1c3ec80d3057e 0x2c52166c6bf0d36 0x273a1d6c0d3057e 0x285c2ba8c311876)) (q (w 0x1f4426c87cb1262 0x2e8418383050e5e 0xb341d6875f042e 0x34c3ec803b0f82) (w 0xb363a3869b0d7e 0x6de20581b7139d 0xf4c13d809b0061 0x11640e087d70cee))) (q (q (w 0x6dc3d887cb02be 0x4742058423083e 0x1efc3bd86ef00a2 0xa642bb85670ada) (w 0xafc06985750b62 0x1a6c397803b153e 0x16f414986bf0fb2 0x1afc1668a9f0fba)) (q (w 0x1f643a3869b057e 0x348c07483848063 0x3a601d8059139e 0x47615f8bf905f9) (w 0x1a6c3d883890fad 0x5544428676836f 0x235404c872f036e 0x64c074811d01a2)))) (q (q (q (w 0xc43ec87470d36 0x25ba074c7d10076 0x36c3d18c3b0fc6 0x3a410681b90daa) (w 0xec02c869b0e8e 0x35241c240e98062 0x6de10b811d8416 0xec02c80e90ebe)) (q (w 0xa4a074c7d10062 0x139453d41c1842e 0xe0c1a58c3b0f46 0x13643e5803b00b2) (w 0x1e8a149c7d90d36 0x3a2166c0db1876 0xc601887470526 0xc2074c3db16d1))) (q (q (w 0x1f045cf84bb182e 0x1afa149c3030076 0xbac521813f162a 0x34401d8187030a) (w 0xbae3af811f055a 0x28c21c4c2d51865 0x4e21d6c03b1cba 0x1afc1d689cf17ee)) (q (w 0x47c34d82ad01a2 0x181a08fc2eb0712 0x3ec07f820d12be 0xec0e6811f027e) (w 0xbae593875e823f 0x1ec44a183df0c6d 0xc343eb867702ba 0x1a6c46b872f1c0a))))))) (q (q (q (q (q (q (w 0xab415a82bf0ebe 0x16c43f985ff0532 0xec2ba85770fba 0xec609c86be875b) (w 0x5221e2c15d0061 0x1641d8402b8056 0x1d9c22f43b18076 0x1f0422e83b107c7)) (q (w 0x155c292828d078a 0x1afa1f3c2990b6e 0xf4c02c879302fa 0x192401e845f07c6) (w 0x2e7c33b82550fae 0x1a6c10782131c0a 0xab415f830d0616 0x1f0439783c507ce))) (q (q (w 0xbac292828d0076 0xf9e498813682fb 0xec1f5c2171375 0x380a211c17d0f62) (w 0x226c144444982fa 0x62c0c284839b16 0x108c01d83b1075a 0x120a244c4490fa2)) (q (w 0x53c35f44838316 0xeb45cf83e70cd2 0x1224105819d0906 0x1f44211872f0076) (w 0x155c1d843ad8892 0xa6417885b7135a 0xc415f830d0cd2 0x149414683ad0d36)))) (q (q (q (w 0xbae17584230076 0xeb627884811881 0x472211cce90075 0x11262ab803b0762) (w 0x16f422481c10075 0x70614c85b70b5e 0x1cba224c09f0f25 0x150427f87d71b96)) (q (w 0x120c4dc84448907 0x85c3af877d0f82 0x2de433b44898076 0x8f411287b1066e) (w 0x224c1f386bf0886 0x24ac17f85bd0fba 0x1d7c479872f0f26 0xec0e08423042e))) (q (q (w 0x70617587d9051a 0xbac3ec801914ad 0x1f2a211c75f0382 0x1f44211844389b2) (w 0x110c3e844238382 0x7044dd44438382 0x127422f44918f62 0x1afc0ab805908ba)) (q (w 0xec3be87c11406 0x643c98a650cee 0x83c5cf84430382 0x364c34d803b0426) (w 0xbac3ec84230922 0xec1f5875e8847 0x110e2058e2887d7 0x2cc45c82350c0d))))) (q (q (q (q (w 0xec47e82a9054e 0x124e6118b9e8923 0xf0224bc0ab0e5d 0x2714118840d081e) (w 0x13c43eb848f07ae 0x5f43a343c18ef6 0x5f601d81b9039a 0xea24ec1591b39)) (q (w 0x37c41f544af9382 0x1e8c36e85f90b8a 0xec4bd834b06b2 0x181a1f5c113051a) (w 0x102c3d18da50b06 0x23cc04b88c91252 0x1f4410b875f0f26 0x1f2c26c8059190e))) (q (q (w 0xa3401d811307d6 0x1d7c224888487d7 0x83410b81930e5e 0x1f2c26c80590fa2) (w 0x17c450c44498076 0x121411e44e592d6 0x2a2c54144ed9316 0x7b427687d10fae)) (q (w 0x139601d84e50fb2 0x2e840a780910055 0xd643d184e50ebe 0x1f0402c897b0696) (w 0x89433b84490076 0x108c0dc83eb0d36 0x130417384888057 0xec10a8211173e)))) (q (q (q (w 0x122644183848847 0x234402c88d501f6 0x2e12272c03b008e 0x235406d869b044a) (w 0x13943a3802b01a2 0x38043d144ed8076 0x15ac02c860709da 0x1d1c01580d111aa)) (q (w 0x19da276c03b09ca 0x3405789690892 0x34401d88d509da 0x112627287470056) (w 0x1c543ec84231375 0x1e8c34d814f0ebe 0x16466e8857059a 0x1d1c01580d10076))) (q (q (w 0x1e4c60a844909ca 0x23542288079015e 0x1d1c01580d10076 0xfac34d442389ca) (w 0x112449d8225039e 0x34421187870296 0xec27287470056 0x242c627860687d7)) (q (w 0x53c3af88850326 0x19dc166872f0d36 0x52c0a3809907d6 0x34422484230f0e) (w 0xec27287470056 0x264442872e8057 0x16410581930cee 0x181a1f5c03b0056)))))) (q (q (q (q (q (w 0x22cc0e780eb1172 0xfac3af41cf8076 0x73c46a8857029e 0x139a0e7c02b0076) (w 0x1f5c2d9827b0fe6 0x7b400c872f0532 0xbac0e087d90fa2 0x1d1c0e7869b059a)) (q (w 0x22cc0dc8677039a 0x73e015803b00b2 0x1f2c26c811d0fa1 0xac01d8059039e) (w 0x71e0e38204839f 0x7b601d804711a9 0x3ec3c38beb0c0d 0xac01d88fb03da))) (q (q (w 0x1f440dc81c083db 0xec3e584d91166 0xbae0f687470056 0x54c00c8a570ebd) (w 0x6e40a481c10062 0x1d1c11288b300b2 0xac622893b03da 0x34417581cf0076)) (q (w 0x2354621893a83db 0x73c0f688b300b2 0x2ea015c03b0056 0x22fa0e7c8b9001a) (w 0x4b409384310186 0x76404681e303ca 0x1a6c3d181cf0c0e 0x1d1c0e080d301ca)))) (q (q (q (w 0x1afc3be87c1008e 0x1f4401d88b90056 0x30e0dc87cb09b2 0x1e8c218849509e5) (w 0x79c0f280e5025a 0x1d1c0ec81c103c6 0x49e0dc877d0f82 0x23409383a10921)) (q (w 0x308c01586bf0f82 0x181c3e584d90fa2 0x2d12093c03b1172 0x1e4c0558097149e) (w 0x1f6439783910fae 0x8d40478ca50102 0x30c01586bf0166 0x1a6c01d88b90c0e))) (q (q (w 0x34c0e040c3824e 0x49c34d80c30e8e 0x13643e8802b0d7e 0x30e3f181b90f96) (w 0x13643e8811d0075 0x271c39741278f96 0x15dc19b87f3091a 0x49c101813b01ce)) (q (w 0x114460a809d0fae 0x19dc233802b0d7e 0x30e06187930076 0x30c093c9350409) (w 0xec3e584d90fa2 0xe942be85808187 0xf344e2838d06d2 0x15dc3ee888d0bfe))))) (q (q (q (q (w 0xec0fb87bf0ef6 0x2ac09d81cf8f26 0x6543c987d70e5e 0x79624c802b0d7e) (w 0x73c3eb40c38186 0x2ac06883e7032a 0x1afc06187930e5e 0xe6a0e7c4990056)) (q (w 0x11541d283690782 0x13643e881951726 0x22342ff81cf0f96 0xf9c2bb87dd0fe6) (w 0x181c02e87930e5e 0x1afc3df877b1172 0x30c62280d10056 0x33cc46440c38076))) (q (q (w 0x61c156838905a6 0x1f4410b875f0282 0xec0f287cb09b2 0x8d424441cf8186) (w 0x2d7c0ff81cf054e 0xec3238793012e 0x5060f280c30282 0x14402b86ff0c0d)) (q (w 0xec0ca81cf03fe 0x223470c41cf8186 0x3440a041e78aee 0x125c0e781e7026e) (w 0xac35f81950f26 0x25c0f3813a8283 0x65601586bf092e 0x102c24184e90919)))) (q (q (q (w 0x1f641e78455066e 0xab415a888d0bfe 0x4ec3ef85770fba 0x25c24b81950402) (w 0x1d7c233802b0d7e 0x1f2c26c87d1042e 0x1d1c061803b03ca 0x117a015c7930282)) (q (w 0x39440f40978062 0x2c8c4bd83370d7e 0x1e8c3a3803b06aa 0xac3d8879313ae) (w 0x2d0404b40c387a6 0xac3d8877d0f82 0x1df43e086e90652 0xac3d8832f0652))) (q (q (w 0x1f744fd40978186 0x19dc35f85bd01ca 0xc40ad815112d6 0x1f643a3802b0f62) (w 0x50602c86be8187 0xac3d883c508bd 0x73e1de845c832b 0x84c5cf82dd1ad5)) (q (w 0xec187830b041e 0x1df43e08a0f07da 0xcd20f2c02b0f62 0x1df43e0832b039e) (w 0x73e1f6802b0f62 0x15d435f834b14a5 0xd0c1d8805906fe 0xf4205843b07c6)))))))) (q (q (q (q (q (q (w 0xec3be87c1039e 0x94c12a802b0f62 0xec0be8bc3173e 0xf140f2828b0fb2) (w 0x1f040ca8a0f0e8e 0xac3d8877d012e 0x6c40728140807b 0xac3d8803b007a)) (q (w 0x1f04594403d8e8e 0xf422f87a30efa 0x25c01587b1078a 0x1f742578c3a807b) (w 0x1d1c3c9896b0b7a 0x25e01e875f0fb2 0x34407288570d7d 0x349c0a441418076))) (q (q (w 0x20841d886bf041a 0x9dc2de87dd10fe 0x5040be872f130e 0x1d7c04b87a30186) (w 0xac3d887d9007a 0x1f5c3a387930076 0x19dc0c98cc8807b 0x1afc0dc8e41041a)) (q (w 0x16bc41083b10532 0x9dc17d85bd0fba 0xac3d8877d0f82 0x207a04bc7930076) (w 0x1df451d8dd7104a 0xac3d887930f82 0x43404180808187 0x44c06082230722)))) (q (q (q (w 0x8fc2b38897155e 0x1afc05a881f0c0e 0xec402c80510aee 0xf6c04f827b0186) (w 0x25c3af8a3b0cee 0x1d1c3c9877d0f82 0xec01587b10e5e 0x54434d408387da)) (q (w 0x39406d81410d7e 0x1ec401d81bb0106 0x643eb87470056 0x12145b94083807a) (w 0xd6461b8607168e 0xf404187a30376 0xf601587b10076 0x1bfc3ef82d10ebd))) (q (q (w 0x2dcc35f86070156 0x1e4c5f0848513ce 0x20e397803b039a 0x9dc34682490d7d) (w 0x1d7c0d98a5b00b2 0xb442ea819d1486 0x181c37f838905aa 0x7340dd808306ba)) (q (w 0x1f5c01e872f0032 0x1f7425740198076 0x121c4c3881b0b7a 0x1d7c32e87930fae) (w 0xf401d80190d06 0x27c33b40198e5e 0x21fc3c38bd104ce 0xbfc44b85bd0d7e))))) (q (q (q (q (w 0x344111875f04ee 0x2d9415286ff042e 0xac3d8877d190a 0xf601d81cd008e) (w 0x23440a480530d1d 0x34408f8a490d7e 0x71a041c0470076 0x2ab45af8b9f1586)) (q (w 0x261c2de87dd0106 0x1cbc01e8d770ebe 0x1f040e6849b0fae 0xf600c87930076) (w 0x20e00c81270075 0x331404c814b0d7d 0xec0c9820104d2 0x25c257820c812f))) (q (q (w 0x21fc3ee87930106 0x1f5c13b82fb0b7a 0xec3af82ad0e5e 0x27344bb845e8107) (w 0x1e1c07582ed012f 0xec3be87c1027e 0x832061c02b0f62 0x292435f80c309aa)) (q (w 0xf43c9808301a2 0x9dc17d85bd0fba 0x1cbc00c803b0fae 0x1a6a041c75f055a) (w 0xac3d881f3059a 0x1d1c0dc81c101a2 0x16f43ee879310f2 0x1cbc3eb827705f6)))) (q (q (q (w 0x64041875f055a 0x16f43ee84af007a 0x1e4c3eb827705f6 0x20e397875f055a) (w 0x1ec46fd82dd0925 0x6401d80830056 0xbc44b18b9e8187 0xec0418217007a)) (q (w 0x19a208fc0c30032 0x47a093c2df0062 0x85c0618127153a 0xf400c803b0106) (w 0x31bc018828e8107 0xac3d880190efa 0x2b645fd40c3807a 0xc44e68977023f))) (q (q (w 0x20c01e877d0f82 0x50601587b10032 0x5f6015845f0f61 0x99c060822317cd) (w 0x283c33b8287013e 0x334c291848f160e 0x1f5c13b817d07a6 0x16f443f87930e5e)) (q (w 0xbf42e085670fe6 0x2e7c10b875f11e6 0x30c0418a51042a 0x1ec400c8141012e) (w 0x1f043be803b0056 0x1df414740c3807a 0x50601587b10032 0x3044408c2f04cd)))))) (q (q (q (q (w 0x27c1ed887f0ace 0x77c3eb85bd0b82 0xad44b5872f050e 0x854108875f173e) (w 0x25c3ec8141042e 0xf43a387930076 0x30c3fb86770106 0xac3d880190f82)) (q (w 0x1fdc22b40198efa 0x54435f877d0f82 0x30c00c815d0ebe 0x1cba00cc02b0f62) (w 0xf63c987d70b2a 0x11c468868f0295 0x332433b40838076 0x30e01587b117a2))) (q (q (w 0x50601d8c451c19 0x55434d88d30ced 0x2640a0814703e6 0x80c04187470186) (w 0x1afc3c9802b0f62 0xec0cf8193007a 0xf435f803b1166 0xf435f803b12b2)) (q (w 0x3ec0a2403d8e5e 0x1e1c0f181d9008e 0x6410582051832 0xac3d88157061a) (w 0x11e01d803d0ebe 0x2e7c061c1e31165 0xc343348047033a 0xac3d8803b02ae)))) (q (w 0xa4a023c03d0ebe 0xc2425d815d024e 0x1ec401d87c1061e 0x155c43c41278056) (w 0x49c1368cc50b4a 0x1afc01d8193033a 0x1d7c3978793008e 0x141807a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,8412526041763293757582),(7,86),(9,1026919682631073939),(11,1053922586415644778),(12,1925234),(14,5132043911975460299769481612615838),(16,702630269064978460),(19,70729023428980979902242951),(20,15772377223),(21,933985),(22,8670834501989950545984),(23,581891969423525057927769604234),(24,1135009371484553330),(27,930978063257944152151251673116),(28,2332739577330310856679650824142879),(29,1425522),(30,11812094017),(33,1777718),(35,11812462706),(36,11745353782),(37,626470506071740400000493387957),(47,1523798),(48,2028471240184499819158772492877830),(51,8892384591956164337830),(52,247616118444883903609112182790),(58,11437526291493953937430),(62,120960977551507),(65,842260551023247474),(66,8412728727937257570457),(67,16443482301),(72,869294244556415123),(73,76472675473257231524511897),(75,76473450479740095162761376),(80,9335137971623983227054),(83,247607957310063223079140941863),(89,102816418193522),(90,10604445847),(92,1026919683100868776),(95,76473450448213248235290800),(97,851277098341736607),(100,7969714102104837243027),(102,9335151511563211866284),(103,7969844721339317092505),(110,123615100291544634567647238),(115,396364600662286361),(116,12618117929805699014681),(134,981886983952629915),(135,878304192523108507),(136,981886983818403975),(142,132502963740814),(143,76473450479738445291339964),(146,24897921084),(147,869295894964797554),(148,66498447071048940483936394),(151,66497856887841767004807308),(153,1010270902270517682980631511090),(158,13909362977973501091862),(160,11812528242),(161,10604445719),(180,80273610948643),(182,2029367048982220718102),(183,626459019985033346628990541982),(184,299616552599018869327990562838),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(200,36574249186331140179812377),(204,1324083581899038726),(205,1324087979945549830),(208,95668787273862),(215,52178486817342868605389232924977979442),(219,132504104591502),(221,1433735),(222,26106216547),(223,8633913962000344662043),(225,197919610052648),(233,837765199746654346),(234,1053962721006289067),(235,1053937981860438154),(236,1053944578930204810),(238,1414190210337841178),(239,12886147129),(240,76473192193796216301764812),(245,788217906391654539),(247,869296444452053046),(248,8744765601171123798112),(250,128657894252640),(259,120411087610010),(277,869298094256423064),(280,1585335794821455960),(281,11289920815357093109778),(283,12483723443),(284,12081062034),(286,13288988831),(287,36573216096597170190516249),(301,139104060408020),(303,503638508511097502809284319162434658304034),(304,1425454),(305,8892199941622327533721),(312,129206173704365),(319,2028399433919380983149711151349784),(325,12416557208),(327,1085491218274975904),(328,72846451583380283888246877),(337,564558995484809328130700501135),(352,123617277192009961460531234),(353,1414224301640867890),(368,8412584596254762442899),(369,139103993077933),(372,1139543211641249949),(375,837753099548024890),(379,2398346976348290105366),(399,16443400338),(401,1805998431794724930),(403,1135030266098114719),(412,16980517037),(414,13490045063),(415,1044959371854135431),(420,626467785988668796628127727777),(422,139104396075235),(423,12765628834200420605963),(424,1486246156249423882),(427,1085496717511073962),(432,1053962173263995018),(433,1139543212648038574),(437,67704458129436442028851229),(443,34760196392146838867107869),(445,596754805238559823592804253838),(448,124808127111310),(455,562982392370028573),(458,1058470171944370350),(460,9335137971074227364009),(463,14228807826),(464,68915745429563624255717533),(467,72846045642423973819949147),(468,869282149794168971),(470,1085496165540429999),(474,15034163352),(476,8301872591221346213946),(479,1908938),(483,14832738502),(484,436943330768375441550184389349291197915186),(496,76473229087284363452235929),(497,1026944424930967694),(498,98967590600758),(510,72846340947973834647601346),(511,106115020071065),(515,1139531114798760093),(523,15053106169082507141186),(524,15052993577442286780445),(525,139104396075177),(528,8892393559568301957176),(530,307039356319764441765379588124),(531,2332704912893443004169322554933273),(532,126035128903319903525101618),(535,1139531116543705242),(536,8412710713539151020189),(537,139104395944141),(540,4464634531228745654297),(543,209465354231867),(545,139100637536349),(546,9335079443521531822237),(549,9335043399330477580469),(550,1135030266030686301),(557,9298240006267967348906),(562,23757406307),(563,1917155),(566,33853944816845430664478764),(574,128658431328422),(587,62678001508375),(589,132502896591017),(590,869290946692620441),(604,986393883255758912),(605,68915893012529460500824225),(607,13429734148749316948012),(611,139103993176234),(612,8265123232005697019962),(614,8412584595705812050080),(615,1085495067304009901),(616,1080994218401956027),(617,1080994218401956012),(619,36574286124867380446683161),(623,213862528663598),(642,15101288653),(643,72846377683817300659396768),(646,1139534415481241780),(647,197919139815464),(649,16913440980),(650,134706013634740),(651,16443408564),(652,1441218405574606903),(660,87421510336535),(662,9335115467920034455733),(665,127558517047473),(666,123708816752792),(667,12654984380961251581974),(668,85766269509660),(673,14351864145614343323654),(674,284753715308100463677694885914),(675,14499438098204019736582),(676,113643491624268673533354039),(677,916141521358084541188770512926),(678,14942159955973048975366),(679,15089733908562725388294),(680,15089887040847405711394),(681,3449143),(682,235851083079711),(683,3514655),(684,3547451),(685,11843201539279130345503),(686,14499591230488700059682),(689,3350805),(691,3449113),(692,3514649),(693,1237127),(694,3416349),(695,2213875024314985824278),(696,3547421),(697,1135026960918650973),(700,103670001262959567227592760),(701,3547423),(702,1769969634775760962),(703,109411608748178),(704,215511796105262),(705,990912325216264334),(706,1751925546499235846),(708,3285287),(710,3350823),(712,1558366973212639258),(713,3383599),(715,14765744323),(716,3186995),(718,1080970024246829110),(721,1085473624679514269),(723,3547447),(724,109413152407711),(726,3350841),(727,3383611),(728,3416379),(730,4888538615858992838079762366996633),(732,14020088512500852293692),(733,80273610948675),(738,3547457),(739,3187043),(741,3187015),(742,4612208489316382900253),(744,1824012830304206914),(745,1837523629186318402),(746,96768768688297),(750,477436541720420362),(751,3318091),(752,123709756276893),(754,8264825949346287247398),(755,23018872888),(757,71636935409357371346247702),(758,3514711),(761,414381199000330266),(762,1585320401322819609),(763,3514715),(765,7707625169460437423101979533148226),(766,711649014735487006),(770,3514721),(773,1080944184179867760),(774,15704457329),(775,80273610948728),(779,9335133493863080427692),(783,477436541720420379),(784,9335065931622668263578),(785,9334921798841869369497),(786,131953543487662),(787,132506923376806),(788,1860050425496748082),(789,3416435),(790,284752808613717738307371589654),(796,4611951758295274070038),(799,207262304403512),(800,11585118278274758623261),(803,102816082509963),(804,123708816752797),(805,16107061355),(806,4612208489316584456252),(807,1441187618846343197),(808,1013431425616298014),(810,8892344056259103105054),(811,3383667),(814,9298240006267967332527),(820,106115020226720),(821,11745443999),(832,132505983885488),(849,252231819058208793),(850,27808651491857247890653213),(866,1026942225639629000),(867,12618090910408166268950),(869,80273610948662),(871,837768498281513018),(873,864771402066083904),(875,9335137998015013798062),(876,1139540460647653546),(877,76169411027718040785748122),(878,12765583798203610259485),(880,981864992377716826),(882,1008886590141939808),(886,29319808829440772280672285),(888,391843957598208031),(890,1139544860841705629),(892,1135006073687965820),(894,12765561280206010277917),(895,103366643761299),(897,9335079442422825541786),(898,1747451637511389250),(901,12618090910408166268998),(902,139104059367485),(903,37783396492985339442855992),(904,4243161012903637934102),(907,15772377289),(912,125359426371726),(925,123157785288762),(936,103371201222221288081719318),(940,26297162157928486757777430),(952,128657491853510),(956,1080980472493310064),(964,8265123216612265820248),(965,24832065637),(966,9335133493863080468652),(971,103371201069098900751310918),(995,1135006073687965813),(1006,3383583),(1007,35738154688534),(1008,2398342472748662759446),(1010,11437373169657520209951),(1011,19260776508),(1012,1080987066072694873),(1013,1288079525166702614),(1014,783720354011013254),(1015,29058670648),(1016,35737886253078),(1017,3449209),(1018,3088705),(1019,1026944423119003801),(1020,105565598990393),(1021,8264979067335235330075),(1022,4243161012903637934105),(1023,34760196396652087829258262),(1024,4464634536726975152184),(1025,2892063),(1026,23689682966),(1027,3088695),(1028,120407194779787),(1029,28186255416),(1030,544999332492353592),(1031,15101296729),(1032,129207382008018),(1033,15839617219),(1034,1654855),(1035,131957099675745),(1036,13557260427),(1037,1058448728514674830),(1038,8855419025868775497821),(1040,10551947485560669921311),(1041,8855301932278463569979),(1042,1163335),(1043,581900130816564151433211117614),(1044,131953878376506),(1045,87971601784967),(1046,71031476136694140270805023),(1047,157236270161951),(1048,11437526296992653131814),(1049,1441220604597854264),(1051,284752808613717738307371589657),(1052,2629947),(1053,176477455179807),(1054,1013416029701980302),(1055,252231819058208790),(1056,725165861937872960),(1057,8154325639884241059904),(1058,139104396075240),(1060,123709823656089),(1061,1139534415481282713),(1062,1139543212648046767),(1063,123708548317337),(1064,35737886253082),(1065,37783396492990289057349692),(1066,1139513522008596634),(1067,96218006151322),(1068,80273610948694),(1070,188022327369750),(1071,1445722007349723223),(1072,1085473625417785504),(1073,37783396492986989851140125),(1074,4612231017210325770269),(1075,3383643),(1076,3579082731499056414794),(1077,12802558334100885135386),(1078,2580767),(1079,37783211917454912755327005),(1080,1134987379708313724),(1081,9335079445720152146073),(1082,9335079445721964413122),(1084,157240766906455),(1085,720663361620754478),(1086,139103322202272),(1087,3383607),(1088,4464634531777360658488),(1090,292764214899187734),(1091,1085491218274820249),(1092,2066283055127776673814),(1093,16980418780),(1094,3449175),(1095,34759975017706603835285526),(1096,131956429013022),(1097,3383639),(1098,3088727),(1099,3209985700644520189978),(1100,86871821705350),(1101,869290946961055897),(1102,8855419042361449373723),(1103,9335079443522806939842),(1104,15033114678),(1105,2892119),(1106,3416445),(1107,123158187999289),(1108,2434136759790973803798492227059736),(1109,139104060145849),(1110,87971601817739),(1111,102815075917963),(1112,7121285487298574753916),(1113,96768768688287),(1114,3247018808625449877526),(1115,1747451636638908482),(1116,11812593799),(1117,16980418748),(1118,138554572242991),(1119,16175005897),(1120,788217906391629963),(1121,720663362091032723),(1122,842261101920067731),(1123,1139516821147631770),(1126,1058448728581857446),(1127,788217356300238987),(1128,842269348257251467),(1130,96217939001494),(1131,1085473625686343855),(1132,15703916591),(1133,128653464035358),(1134,5866762749257175728218),(1135,3416411),(1136,2842967),(1137,1302663),(1138,131954281717937),(1140,8412728724089369837728),(1141,9297870667657008095262),(1142,128653464576030),(1143,131957100101662),(1144,1134992872366907451),(1146,1058448727440834699),(1147,3579078226249758515226),(1148,8265123215508995563547),(1151,1425515),(1152,16108044462),(1153,4612231017210124443704),(1154,128657893621807),(1155,128657894260832),(1158,129206173802669),(1161,16174678121),(1162,27649384504),(1164,96218677321867),(1165,9335133471323024957600),(1166,37783174906860530037088278),(1167,3039553),(1168,132503567728809),(1169,195),(1170,4612208495362153349176),(1171,4612208486566060326968),(1173,62676525326391),(1174,34760196392146838866862102),(1175,1135037413930401964),(1177,102816753819802),(1179,1013412731167121555),(1180,8633918497494601515146),(1182,623992811276126011666770133146),(1183,3579082729849721643039),(1184,13872496542212319518776),(1185,13872496542762679066649),(1186,1134993975368638494),(1187,129207784300683),(1189,9335079428127496331421),(1190,1135039612953886923),(1191,131954281111616),(1193,131956025942106),(1194,226507784462365),(1195,1053947873034969143),(1198,132506721984687),(1200,13651153631026661179442),(1202,4464580488031405129753),(1203,21139824700),(1205,175930249584699),(1206,96218677100679),(1207,8633913992245169733770),(1208,76170591763467142023053466),(1209,83567246254135),(1211,76473450479740094625972418),(1213,13557424287),(1214,37783396492986988307562525),(1215,87971601760391),(1216,129207784136843),(1217,8264866511979503099959),(1218,129207314727054),(1219,175929981149239),(1221,1139543212648317098),(1222,96216797241383),(1223,35737819144217),(1224,103674724075314193145274424),(1225,1139544862318485724),(1226,864777997994369054),(1227,13651108582383788974135),(1228,6862972516324592582815),(1229,76472970792326687528386754),(1230,4464548965584940228639),(1231,1445686270402904086),(1232,2066283061724846440470),(1233,4464359791307088150553),(1234,139102986346675),(1235,139100838338653),(1236,990912328639144083),(1237,139104060407989),(1238,103915594293390),(1239,96218677321870),(1240,8633913992245169840270),(1241,11585073225236054728730),(1243,16443408563),(1244,16175169737),(1246,1135026963334570077),(1247,14698438810),(1249,1013416029702013078),(1250,1585333595798208599),(1252,124255954870343),(1253,1139544860908855483),(1254,139104395993293),(1256,8412728729038447247554),(1257,7084252354570109820987),(1258,15034163405),(1259,129207717552333),(1261,8412728717491897098397),(1262,16443138194),(1263,120410617782426),(1264,13872496542762007986201),(1265,113643639274792352479641625),(1267,111063963394207),(1268,8855306453474438545560),(1269,1013416029701955726),(1270,9298167939323516395550),(1271,139104060383445),(1272,1562782060006227994),(1273,104576695600647841765384221),(1274,15772377286),(1275,1139544861244612796),(1276,564566551271195428713596698780),(1277,1288077324264357913),(1278,1292583126337929242),(1279,21139546138),(1280,35738087579677),(1282,1441220604597829661),(1283,391858252256043039),(1284,986391685037965471),(1285,132506990420137),(1286,869298094524833945),(1287,8412728726838417309849),(1288,175929981149209),(1289,1135039612953886941),(1290,134702725243050),(1291,1288061931101593622),(1294,1269899),(1295,3579082731499056414746),(1296,7158183480144327598234),(1297,10738720903),(1298,986376289995956366),(1299,1053966022493864088),(1300,1544765462205054998),(1301,396364601467592726),(1302,3247018808627060531226),(1303,1139516820946149533),(1305,869297543762387097),(1306,226514227175512),(1307,1139516820946133145),(1308,563009333223759931),(1309,9335079445720152416409),(1310,563003285641371677),(1311,123709554942105),(1312,16107962422),(1315,1139543211976966304),(1316,1288077325875011610),(1317,307044495029306091031446962228),(1318,10588976081698453446681),(1320,132506923163821),(1322,1585399016740061271),(1324,175926223003677),(1326,409872651033993247),(1328,710635919714376543991970873366),(1329,238052388118583),(1331,15101239456),(1334,869297544366383261),(1335,1049444828667314345),(1336,65893393987035604224016527),(1337,15704457263),(1338,414381199000330269),(1339,7121285480150742540412),(1340,175926222970905),(1342,3911155618682440335366),(1344,37783175050993312446734358),(1345,544997683224911928),(1346,8892393559566422908984),(1347,108862389870731),(1350,1139540462862344379),(1351,8412584595705744941216),(1352,106114684551229),(1353,1026919682631098536),(1354,292764215704543257),(1355,940939013525403965817992208413),(1356,299616249518986732073845473305),(1359,157234122448925),(1360,9298023808193931870364),(1361,916151799441142539984130727986),(1362,1139543211641512124),(1365,9298240006267967594700),(1366,1058448728716075162),(1368,12618009843415447429145),(1369,58639802126322834567553158),(1370,12618117929806504124441),(1371,9298023808193931911324),(1372,8412701696994047139994),(1373,7626953570371634206016490371997718),(1374,873796744135131270),(1375,226507516026905),(1378,1288114711418036255),(1380,12765709898993713274909),(1381,1139543212648267957),(1382,14020088505352482938909),(1383,139104060408025),(1384,1819479540909793286),(1385,13652184952592550150194),(1386,3394610782210705539094),(1387,1540342129074257942),(1388,9335156015711991300290),(1390,8154447280511064170674),(1391,1139516821147566234),(1392,157236001693727),(1393,66196141802114400809312278),(1394,53332287078425),(1395,1585335794821431325),(1396,12685041810),(1397,11807051246232075632705),(1398,102815746965650),(1399,1139543212648243401),(1400,26307256326),(1401,120960977633482),(1402,1139541008456212510),(1403,7158124910807975280774),(1404,1053958323832209555),(1406,1058452027854921882),(1407,138554640253129),(1408,1062978719843836079),(1409,284755528844466903999817465885),(1410,16175161549),(1412,1139544860908806325),(1413,103366643843242),(1414,139103322202328),(1415,13087662239),(1416,139104396075113),(1419,4868318081494279149040043335278614),(1420,14020088496554242416693),(1421,309519770017737215012013072406),(1422,1139534415279677597),(1423,986391685037899935),(1424,139104395690157),(1426,14020966716625669070901),(1428,8670996655769617268930),(1429,11879637135),(1430,21476384833),(1431,284755528881373903497284042786),(1432,8670987648568281907338),(1433,227052842377241),(1435,921139219441970303187357958226),(1436,1139544861915488429),(1437,14765744333),(1438,1085495068377850032),(1439,1540410298862329938),(1441,12618469225971206258775),(1442,12987070844371909402653),(1444,128104917229738),(1445,1654985),(1446,12765583798204147130397),(1448,1008927827197239452),(1449,42041703709562138819154842291598049422),(1451,1022573837773095336522956595222),(1453,15237528569424879747159),(1454,70729097265499619890413740),(1455,102816485294234),(1456,13557424263),(1457,111829918476942290041921591),(1458,1058449279075868826),(1459,13651153631026661310546),(1461,11437499272096421175334),(1462,554655172828305338993608933524),(1464,986375739837407374),(1466,8670879551181370507406),(1467,8670879551181370278027),(1468,12618009843414642122777),(1469,68727329415222),(1470,96218006151315),(1471,129757943210096),(1472,8633923006042299809964),(1474,10201784459),(1475,120410080493714),(1476,103366643884202),(1478,8892389114799929794740),(1480,391848905736118303),(1481,12617969311018801094687),(1482,1013412731167154326),(1483,8855274911783164182555),(1484,8633913992795529773222),(1485,131954280759343),(1486,131956429291584),(1487,98967590600818),(1488,8412584591307564245134),(1489,8633927509092037157030),(1490,788217906391621767),(1491,986376289995923603),(1492,8412526042313250930856),(1493,34760196396652087829258266),(1494,7158183480145401471146),(1495,7158183480145401471149),(1496,810742502202261534),(1497,16443482292),(1498,139104060145844),(1499,864790096045736000),(1500,58035339234529919429312576),(1501,842260551761551502),(1502,8670992142822127558798),(1503,986399381686542483),(1504,102816753819818),(1505,101716571013289),(1506,139100771688618),(1507,139100771786925),(1509,16108003425),(1510,157233854013466),(1511,8264857502583775559738),(1513,16174817449),(1514,1597582),(1515,788217356300263559),(1516,37783396492990289057349688),(1518,76473413397078220452782240),(1519,4132543575763265576966),(1520,1058470170803527855),(1524,596758131740044754020080148640),(1527,8892141388779454971934),(1528,1053944579802652841),(1529,1139516821147680944),(1530,5801363416200768434147452510797846),(1533,1139544862318485692),(1534,990912328639144093),(1535,8855419025868774957083),(1536,131951998918686),(1537,175937565491306),(1538,128657693171867),(1539,83568857112630),(1540,132503836164269),(1541,16980336845),(1543,837756402579759239),(1544,15033630809),(1545,1053965468308422745),(1547,1139516820946280621),(1548,96768768655499),(1549,7121294485151041167390),(1550,8412728719690920632473),(1551,36574286205931623916429337),(1552,1053962173263495306),(1553,16174669993),(1555,13490315423),(1556,6457112614357087371398),(1557,58639839069350577686372486),(1562,4612208486566060294173),(1564,752189109372567687),(1565,15772377230),(1566,8744810635517526139046),(1567,16175112368),(1568,8892384588107202551974),(1570,96768768565387),(1571,37783396492990288788676637),(1572,869295895300268189),(1574,96217066496030),(1576,132504104607790),(1577,4243142982560129671199),(1578,98967590600824),(1579,103371422700243763445039126),(1580,12618581872587074895894),(1581,87421510402183),(1583,8043492070650799120522),(1585,68915893012529460567990440),(1586,130307900096683),(1587,6936818032266620067982),(1588,4612077867333056913439),(1589,9335115474518849102011),(1590,9335137998014611202235),(1591,139104396075184),(1592,206716307021912),(1593,129207314342035),(1594,124806650757288),(1595,1026919682631073959),(1596,1135039055613829232),(1597,981870489063325789),(1598,37783396492986988307603485),(1599,65893947393870761792094364),(1600,10201276470),(1601,8855274888140710928435),(1603,11745443975),(1604,1058470170803470504),(1605,10478165006268456214539),(1606,103367622207080622914215958),(1607,13873086582487276978232),(1610,124826055505240290765250582),(1611,106114617524393),(1612,66195846802871445708161179),(1613,1058452027854938281),(1615,1013416030842986649),(1616,11437499272096421175318),(1617,8375664084311025746090),(1618,1139513522210095258),(1619,1053941280395296874),(1620,846779546028318867),(1621,86742604520875811462660118),(1622,8043618172539943247899),(1623,76170370253894177950154810),(1624,1974501),(1625,3039519),(1626,1139544861982597307),(1627,544971292730974230),(1628,170982178824217),(1629,83566574952471),(1630,1008905284121591904),(1632,10552375365460568563734),(1633,10200801303),(1634,11437373169657520111647),(1635,123314123386405015691821122),(1637,777516413555760094553181634604),(1638,131956428595296),(1639,131957100642400),(1640,873804443132616861),(1641,16913440985),(1643,119852807479319),(1644,1058449279075909805),(1646,129207314825370),(1647,1013416029702013070),(1648,238050374803487),(1649,87421711753363),(1650,14942425704640249831490),(1651,15906595021),(1654,1324083581899038743),(1655,981871590655615111),(1656,123617129618052973334986786),(1658,8301908634863651774621),(1659,1103507265045233832),(1660,11843327642267988451354),(1661,1135037413930401981),(1662,123709823377561),(1664,981886976972283931),(1665,5131994359914411246737367526473750),(1666,4464634536726975143992),(1667,96768768688267),(1668,129207382007955),(1669,4543735167950094162212434165039134),(1670,950307354829053983),(1671,15100256345),(1672,1950127362490720312),(1674,132506923409578),(1676,810742502202245148),(1677,173179188764703),(1678,1080962878159519856),(1679,111829881506892948957519927),(1680,96217938968603),(1681,129207314538655),(1682,9298212975316300472413),(1684,1396207697397170198),(1685,1139531664957333621),(1686,8043645193034236928064),(1688,235848935399449),(1689,139104395731117),(1690,1139535513248047272),(1691,9335151511563211907253),(1692,1139516820744831129),(1693,131956428505135),(1694,1139543212648046761),(1695,981886981401468955),(1696,837753100084912186),(1697,9334921798841533825192),(1698,15772377159),(1699,16108044335),(1701,1085497268139204781),(1702,131957099724847),(1703,15827824379233628250134),(1704,128653061382168),(1705,581900130890490747562029564038),(1707,1080947480969617497),(1708,1013430876934512797),(1709,3579078226249758760989),(1710,76473450407667105881620661),(1711,1053939631262097546),(1712,11585046203638290464813),(1713,7018189138991282721664266175774751),(1714,16107110447),(1715,986394433817034909),(1716,123708481208472),(1717,9298172442923278499992),(1718,102264782659642),(1719,9298140883638609731611),(1720,8043618171438351753274),(1722,869298644482064504),(1725,22951780374),(1727,1053925883809448025),(1728,106114751733806),(1730,1135030259722166361),(1731,123709555220637),(1734,1425521),(1735,11584825526706189361181),(1736,11585118260681968443421),(1737,139103321989277),(1738,1414224295265525810),(1739,1008905284121591897),(1740,129207313866835),(1741,131956428636249),(1742,869290946692645017),(1743,981850695974756381),(1744,981871590654828571),(1745,76171182131329593450250374),(1747,788217355763269766),(1750,8264843959346414444571),(1751,1139531116342124698),(1752,842260551895662712),(1754,309521584070576447957808717883),(1755,7416487435122425118868),(1756,132506990493897),(1757,9298023790046486437952),(1758,37783396492990289057341500),(1759,129207314268295),(1760,8633913992245169700999),(1761,869290946961080462),(1762,11585253399457786454071),(1763,36574249060222102396944409),(1764,8892357570357997478059),(1766,9335079442970366541992),(1767,37783396492987538466078749),(1768,105563719933982),(1769,1013430876934234265),(1770,8855279415932480438384),(1771,8301904115318756851846),(1772,8633760840166997958711),(1774,3394610782212584628246),(1775,131954281152569),(1776,11806479223652350386231),(1777,8855301915236033339451),(1778,123709555220633),(1779,6973707025061889966239),(1780,21476081729),(1782,131957100331066),(1785,7158178969948368552070),(1786,1135009371148263485),(1787,29058392086),(1788,5829855722268092940312),(1790,986395533261389980),(1791,11621863147636018077725),(1794,869296444452053106),(1796,97318255845422),(1799,869282149592932502),(1802,9335038892431912616083),(1803,15201252107413974097985),(1805,7158142941151282643090),(1806,309521584070549423609117614102),(1808,11745353863),(1809,34759827313132582266462237),(1810,34759827313132582266462234),(1811,12765664862997775466522),(1812,139102986379445),(1813,132503030800430),(1814,1139534415615557660),(1815,806175123316138009),(1816,864774697177841687),(1817,83570937487383),(1818,16174620718),(1819,12765664863547799822362),(1820,9334921794991900827800),(1821,873804443132747949),(1822,1139543212647899305),(1823,711652308370784287),(1824,9335079445720152137881),(1826,14161445043),(1827,711652309981650974),(1828,123708548587673),(1830,284754017687192385712879280150),(1831,67705675501939922743738394),(1832,475417337985142373782020735040),(1833,299616249518986732075724759071),(1834,129205905252491),(1835,916113412467674390415538610231),(1836,12765556771658043711519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc2cd85890331 0x1ac1e782330046 0x19dc11d8ab507b6 0x38145cf828d0fae) (w 0x81400c81f703b2 0x99c662888d1832 0x154c39786bf0156 0x1e4c0a088790aee)) (q (w 0xf43af8127008e 0x57c14540338076 0x49c01981e3061a 0xac3d8803d0ebe) (w 0xce01d8141040a 0x61c0c280b303b1 0x50460c82050032 0x9b401940478076))) (q (q (w 0xf43af8047024e 0xf602c87208067 0xcc01d82170c95 0xf200cc0190f96) (w 0xec01587b10f82 0xf3c04f872e8067 0x16f422c889307a6 0x1d1c0188a5910ea)) (q (w 0x238c19b833b0106 0x1df43e08059047a 0x643af87930076 0x55433b81510d36) (w 0xae01587b10066 0x643af892b0fe1 0xac35f8793092e 0xae13a87f08033)))) (q (q (q (w 0x18c200cc0190e5d 0x1a22018c4f91bee 0xf0c289403381b6 0x37a201dc45915b2) (w 0x27bc1f4403d8b8a 0x6ba023c4c115de 0x1ae11685a70ab2 0x20e206840f116d)) (q (w 0x2ce07782db1441 0x2f1c1448c230c2d 0xc8418e8be0824f 0x4fc01783848283) (w 0xb445b28981003a 0x386c1008380803b 0x742528141039a 0x3340e682a50dfe))) (q (q (w 0x350c5ee82d1196a 0x2d4a00ec2170426 0x7f416888bb17aa 0x350c00e8a1503fe) (w 0xe1a00ec2170426 0x5f6105802f8916 0x4840be813f02c5 0x24cc12b89cb180a)) (q (w 0x1494458830d024e 0x741848b89039a 0x2fc225412185a2 0x13c40da89231a86) (w 0x7343c688bb0242 0xb4400e83091712 0x740e28bc4803b 0x2f140e48900803b))))) (q (q (q (q (w 0x2fca05fc01d1a66 0xb445858b890c4a 0x5dc03f8cdc8243 0x26fc4048c5b03ae) (w 0x49e0818a09163e 0x5f633a809f0e59 0x34aa0cac23f01cd 0xd640ea41af8816)) (q (w 0x1c8c0818b1f15c6 0x252c3428019125a 0x2fc00e82d11176 0x2e020d8c00f180e) (w 0x102c6368bd31b9a 0x17fc1c684550e5a 0x6c4353813b0fba 0x2fc00e82d11176))) (q (q (w 0x3320d8c00f180e 0x3365c0861704a2 0x6d637d84db0e59 0xdfc4fa81d502dd) (w 0x39c3fe83370e46 0x55c5e986a71a86 0x2fc00e81b5148e 0x198438f800f180e)) (q (w 0x39e0d887250032 0xc2c11580a11235 0x2c0c39241b185a2 0x1a1400c81b102ae) (w 0x50c093894b0e46 0xb4445d80e70132 0x301c38e86c9017e 0x2e1a073c01d001e)))) (q (q (q (w 0x27a2093c103177e 0x12a40b741b18142 0x94456e844682df 0x2a3429d852d06de) (w 0x1ffa0b7c2d102de 0x1acc0d7cc1f035e 0x6d632d86c10d6a 0x6560ca87fd0f49)) (q (w 0x6560ca87110cd9 0x58c0898407036a 0x3044073801d001e 0x6bc34841b58032) (w 0x28d44e541af8d3a 0x1e7a0e0c4ff16ae 0x200426e840b18da 0x24b43d2827b0382))) (q (q (w 0x252c0d7892d0e0e 0x19b20d7c2d11176 0x252c0d78659125a 0x31b20d7c2d11176) (w 0xa9c5c080d10b22 0x169c46f82670446 0x1e642f785e9072e 0x3c0d7898318b2)) (q (w 0x39c05f801d05a2 0x6be0da80191822 0x9440ea84a91969 0x6bc5048b1f024e) (w 0x2fc00e82d1036a 0x6bc5e98d42835f 0x354432f41af817e 0x3445d5866c836b)))))) (q (q (q (q (q (w 0x102c12882a71412 0x640da8c6d17f6 0x27c3378bd31a86 0x3c60881af0286) (w 0x39c05f801d05a2 0x2fec409803a835f 0x6bc16880470982 0x6d621581e08077)) (q (w 0x169c570865504cd 0xf6c3d241c18af6 0xf3c1e883970cda 0xd2400581a0838f) (w 0x17bc0e3833708fa 0x10ac65a84e90382 0x2845f98dcd04a2 0x39c45d800f030e))) (q (q (w 0x6bc00c81570286 0x2fc01d8b810446 0x2e045ae82d1003a 0x2fc00e82d10076) (w 0x20fc1ed86c08077 0xec48040a19bf2 0x2b8457a41af803a 0xcdc0e385ef0af6)) (q (w 0x6cc5da84a7091a 0x64312821f035a 0x16946a786b28383 0x9b4133883f0142) (w 0x6416881c10612 0x48415086210242 0x2fc0078223035e 0x7413080e70076)))) (q (q (q (w 0xe1a050c1570286 0x70418488ab0952 0x33bc0e3805b066e 0x50c130815d0076) (w 0x6415281d102ae 0x223400e80bf1702 0xa9c0688a490aee 0x39c00782d10142)) (q (w 0x14442548af2835f 0x10ac4fb8c6b0a1a 0x6bc60041c185a2 0x2845c082a50382) (w 0x74168815704c2 0x3162050c03b017e 0x2c5a0d7c66f013e 0x7063d7817d103a))) (q (q (w 0x2846088019071a 0x1c220e7c00f0076 0x252c0e081cf09b6 0xb4445d800f1122) (w 0xec0508c11003a 0x26dc29d41cf8032 0x2824093842f0952 0x73c20381630206)) (q (w 0x7416880cd0242 0xee050803b017e 0x304400781950031 0x58c08980e71986) (w 0x101c050803b0262 0x28401d813102c6 0x148c3d9403b803a 0x1fcc2ff848f08aa))))) (q (q (q (q (w 0x15dc3ee8193091a 0x28b45248889066e 0x8ac00e81b08143 0xee168803b0616) (w 0x39e260816f0955 0x2c677833d1ab9 0x6b46a1821f0342 0x2fcc2928a771656)) (q (w 0x2fc311830b02a6 0x49e01d801d05a2 0xc6c677833f1ab9 0xff4065416f891a) (w 0xc6c0b788991b6e 0x93c36c84e9091a 0x39c5c082a1134a 0x29dc45d821b1a86))) (q (q (w 0x54c0af8bf30a4a 0x2fc311830b024e 0x39e01d801d05a2 0x2c2c25487ed0705) (w 0x272a0b7c625019a 0xcfc44f899b063e 0x2c00382d11176 0x33bc10f81b30952)) (q (w 0x2fcc0a9812702de 0xc2c073852514ee 0x7416880bf0c46 0x39c3128b0b0076) (w 0x2fc3118bf3003a 0x2fc066803b05a2 0x336073801d05a2 0xcd2073c07b13b9)))) (q (q (q (w 0x204c1fd836f16a2 0xf0c0738b810956 0x22ec0668a8d0a76 0xc2c0af852514ee) (w 0x7416880bf0c46 0x211431240cd8076 0x2fc3118bf3176a 0x39e01d801d05a2)) (q (w 0x39c26084a70241 0x74066846708f2 0x391466e881c819b 0x1f7448085ff14aa) (w 0xe3439680ab0276 0x18944488d3b118e 0xef406540e784c2 0x75400284470176))) (q (q (w 0x32d45fd84cb1abe 0x37341288235049e 0x231c073821b1b92 0x57c0a980cd15be) (w 0x29dc3118bf30616 0x22ec00e80bf0076 0x2ee292800f05a2 0x100a05fc47719ed)) (q (w 0x298409b40cd8856 0x486215859681cf 0xa5a093c22d107d 0x1a720b7c2b70452) (w 0x141c27841959592 0x73e1b8837e8363 0x35d415241d1925e 0x88c0c982050426))))))) (q (q (q (q (q (q (w 0x15dc2a987e504d2 0x34a470d41e18e62 0x35d415286ff0446 0x78e39887811936) (w 0x79624d8d7511ad 0x1f340f284d90fa5 0x154c0f0826d03c6 0xd2c1df41e18aee)) (q (w 0x1e9410b84f107ea 0x3cc08287d318f6 0x72c3e6817509b2 0x2ec0f087db039a) (w 0x237c0688781001e 0x18343e941e18aea 0x321c10b81cd03c7 0x78636081e11172))) (q (q (w 0x16f43b08b2d0dfd 0x2ac52487dd03c2 0x3ec36087950e62 0x287430741e181a2) (w 0x321c30741e5990e 0x31344b68db083cf 0x3440f081370d82 0x16409d86c083db)) (q (w 0x1f740f682aa83e7 0x315417e824d0b7a 0x35d43b082ad135a 0x1643ef86c083db) (w 0x35d43b082ad03da 0x7840f241ed8552 0x1bfa0f6c1ed03cb 0xa8c3b087df055a)))) (q (q (q (w 0x183c3e281e1040a 0x164360891900ae 0x2ac3ca4201935e 0x1b04100821b8e62) (w 0x8060ce89af00b2 0x1b043ca80ab03d9 0xaac55e873111aa 0x1e04003800d03c2)) (q (w 0x15c0c041e18402 0x31540f489ad1a0e 0x8043c08b5f0552 0x7340f0c1e503c2) (w 0x16410d86c083cb 0x136461187d283db 0x283c586892e8403 0xefc1be83710ee2))) (q (q (w 0x1e043e284f109de 0x1dc470a892e8437 0x8d41be84ef06e2 0xe74340844e843f) (w 0x102403e8ca50742 0x89611a8105177e 0x1e543d2839715ad 0x6410d82250453)) (q (w 0x2a4c26c87d3043e 0x183c3e287cd0402 0x7140ff805100ae 0x15dc44681e503c2) (w 0x281210dc1ed03e6 0x1f6c34e876103be 0x2efc65283a11aea 0x8a411a87c5020a))))) (q (q (q (q (w 0x1f7444685bd0436 0x87c00c81f30aee 0x80454984d90fa6 0x183c3e287cd03da) (w 0x7140ff805100ae 0x1d6a0f6c1e503c2 0x10f40da41f3929e 0x86e55682608403)) (q (w 0x6c210fc3d30799 0x208c3a241b1842e 0x8a66cf87b2844b 0x147a124c2771b9d) (w 0x37fc32042539226 0x3b607688ce850f 0xa262de887f1941 0x1e92025c18f0095))) (q (q (w 0x1c2a149c79907ae 0x104c1eb89c51146 0xb364a9879e856f 0xbae39584d90e59) (w 0xbb64fd83971499 0x77a178c43d13a9 0x1782194c15702aa 0x38fc353432b82a2)) (q (w 0x1c6c021845f02a2 0x56c0218d8703be 0x33e2197c04308be 0x1d0c06d864f0566) (w 0xcf63cf86970eb6 0xacc19fc9671365 0xce01987528687 0x1e921a4cdad0f31)))) (q (q (q (w 0x18fc28f438981b6 0xe2434e439b84ee 0xe9625e852e8713 0x9961338ced04c9) (w 0x31c14182850025 0xef60dd8da68763 0x8b4363826d1451 0x1d143d087e9145e)) (q (w 0x315a1e0c0bb0d7a 0x8e21e2c5ed071a 0xa9c095824f00e2 0x9361268236849f) (w 0x10e21f3cd570381 0xfae3d983e98a02 0xf1665083c50b49 0x1cfc1fac09f1941))) (q (q (w 0xf5c59743fb8e4a 0x108e07f8646880f 0x1a62217c08f018d 0x25b221dc7451ab6) (w 0x21ac5a6443d80a6 0x1d1434c872d044a 0xbee4cf82fa888f 0xfea224c2750bcd)) (q (w 0x11540d7444b8b4e 0x2ac20d7c5ed0c0a 0x102c3ff4457872e 0x120e2b987b288fb) (w 0x3ec37f820318cd 0x30fc26c87788407 0xccc198832d03fa 0xaac55e88d483fb)))))) (q (q (q (q (q (w 0xb5463b8ca703fa 0x30a400a80fb0406 0x2d7c63b41fd8846 0x2c040b9847501f6) (w 0x121c0fe81cd0282 0x506211819d033e 0x5ce0a080591035 0x17ba0fece211b61)) (q (w 0x37cc1e88bbb007a 0x1e9419b8341072e 0x52c04c8bd5047a 0x3340b3420383fa) (w 0x51c0a58bbb00f2 0x30ac101833385b6 0x37cc3b081fd0296 0xccc633448997aa))) (q (q (w 0x308c3ae433381f6 0x146460184d91772 0xcdc0e385ef0b8a 0xb5404c8333047a) (w 0x3ec633814b055a 0x238c6f98bbb0912 0x5cc02c820d17aa 0x98400780490282)) (q (w 0xe5c1f441418176 0x14643a986650ec6 0xcdc0e385ef0b8a 0x2d5c4f04173847a) (w 0x1fcc2dc867b07b6 0x16f42df85c1114a 0x12e42c1840b05f2 0x77c156809902e6)))) (q (q (q (w 0x3ec5dd8c670296 0x108c1de804900b2 0xcce0e6866a82e7 0xdec10189d10b05) (w 0x9a462a819305a6 0x1f4c43f8c23184e 0x77c17c84d90b7a 0x2bdc6158bbb055a)) (q (w 0x1f140f08049161e 0x52c04c87cd0ec2 0x16421181fd028e 0x3c199817311c6) (w 0x2e140a988c08297 0x32f20fec8d101fe 0x1f1c37c8d190b9a 0xb2c182820b033a))) (q (q (w 0x2eec6338c11055a 0x1645be814f13d6 0x7f44718da701f6 0x52e13081410296) (w 0x7f66fa89d30ec5 0x222a101c4151c6d 0x215c35c42d38856 0x19c406880e502b6)) (q (w 0x31f460f85450d2a 0x1e740dc834b0e82 0x2aac2568c891602 0x1ee43e38729001e) (w 0x136c26c801904c2 0x1f1423a833108e2 0x63c0c681890df2 0x11d42398b7f09c2))))) (q (q (q (q (w 0x32c426c87bc831b 0x2c046c643318f72 0x32c435287bd0e82 0x3224256834b0372) (w 0x624238818f0662 0x14ec156832d1c5a 0x222c205847508ee 0x6260c682d30f3a)) (q (w 0x6243d58cb11795 0x63642f85188313 0x2a0a0c7c42d17f9 0x165a169c27707ae) (w 0x148a087c10f085a 0x27f2196c3cd112a 0x1aea198c7eb01ca 0x36143ed43338276))) (q (q (w 0x7f46fa873486f7 0x1c8c198871883fb 0x11c647f8ca68847 0xea2239c14d03d5) (w 0xa1443043a9809e 0x62444d8ba888eb 0xc1c1bc84ee88ef 0x2e32096c12b025a)) (q (w 0x86423843798312 0xdc61b884ef042e 0x13c4267821708e1 0x2f4c1b8837f08fe) (w 0x11c61728aa486e3 0x282c23c8d4b18e9 0xdc61b884c306f2 0x1dcc3738d25165d)))) (q (q (q (w 0x3c3c488ff0f3e 0x4bc62443799822 0xdfc1b98379029e 0xdc416e83ff08e2) (w 0x4be00c8b3b160a 0xde41d480910305 0x11c4192812f0682 0x2cec582837107fe)) (q (w 0x2acc61e40918032 0x22e42778481025a 0x235c10b895d04aa 0xdc416e83250122) (w 0xdbc1df4091960a 0x361c048837509d6 0x4b60c483348123 0x21d2097c18910e5))) (q (q (w 0x62447442558312 0xcd60c4889e864b 0x4a1b7c189141d 0x6244bb40138312) (w 0xdce0c4843086e3 0x2e21bac1890889 0x62451d40b98312 0xea60c4870286f3)) (q (w 0xa8a1dfc1890d89 0x6245d442a38312 0x11160c48ba08863 0x3072238c18918c5) (w 0x6244fc44898312 0x12460c48a928917 0x2742249c1891571 0x62400444978312)))))))) (q (q (q (q (q (q (q (w 0xe860c483a08013 0x1fda252c1891295 0x62472044a98312 0x12be0c48be88957) (w 0x31da266c1890999 0x6241f044cf8312 0xff60c483fc87c3 0x12ea1f1c18907c5)) (q (w 0x62417044bb8312 0x13560c489da85c3 0x2a3a042c1890109 0x62459444e58312) (w 0x25e0c4809689cf 0x6d2100c1890401 0x6241d841b58312 0xec610b89068313))) (q (q (w 0x13ba03ac09f00e9 0x13a618681f183e2 0x3462280b7119d 0x22cc10581d9004e) (w 0x54c145802780b2 0xec44838bf109d2 0xec4459890689d3 0xa54116801889db)) (q (w 0x260c13485a10b62 0x306402085290326 0x13b40dc81d9188a 0x1cfc483830f0e4a) (w 0xec42748309055a 0x241c27483090186 0x6dc66740c38762 0x2fc40f841b780b2)))) (q (q (q (w 0x85c186830f0362 0x155c5e641b1999e 0x2d240dc82990b6e 0x1cfc16e869301a6) (w 0x13c45e984bb197a 0x6c40db86b50e4a 0x7d446b82ad042e 0x1a4c37a879883e3)) (q (w 0x64c44480d301ca 0x95c337809b1732 0x1cfc5f88cbd04c6 0x9b410b81b70d6a) (w 0xce40d881f10606 0x58a00ec01d0e4a 0x32f42da824b1ace 0x1dbc1d38799175e))) (q (q (w 0x1ed40d88303036e 0x7c410b801d1242 0x64c2f2800e803b 0x32f45cc848f04c6) (w 0x24840d8830309e2 0x7d400e81f1042e 0x146200ec7ad199a 0x2ac3f041b19076)) (q (w 0xda403080c0836f 0x7c6639842e80c3 0x31342fe8b771309 0x14c428941f586b2) (w 0x9740ff83c30962 0x1ec0f883050706 0xd640fa807d011e 0x84c5d8810d181e))))) (q (q (q (q (w 0x1c5c096407b841e 0xc1c03d408f876e 0x2ce42438189040a 0x195c27c84ff128a) (w 0x31cc25a84630bfe 0x6435386a9045a 0x10244e2806f06b2 0x3c03e840b011e)) (q (w 0x339c24486b50d82 0x16400a83590962 0x1ec0ac80c880f7 0x31cc2588ce709ce) (w 0x64203dc01506b2 0x1aa403d865b1a8a 0x1b043538019001e 0xa8c238407b80b2))) (q (q (w 0x1ec64d8105177e 0x2dd44c2407b86b2 0x35ea03dc35900f6 0x3263b2808f8156) (w 0x43618b831916cd 0x94a0c4c1f711fd 0x11c446b863b04da 0x4343808657042e)) (q (w 0x1e0c5e981890a02 0x6263bf80190176 0xf5c3568a3f0039 0x35ec1e580ab07a6) (w 0x64431786670bda 0x1d94116877f09fa 0xc5c18c83130032 0x85c02c811c83e3)))) (q (q (q (w 0x23fc0f88736823b 0x23a0c4c4990312 0x5cc31786ad0bda 0x1dfc3b28525021a) (w 0x40d38bde811f 0x11644e681b48003 0x148c2a483d30eda 0x169c31d8cc50002)) (q (w 0x2ac42e85ef1126 0x1e0c19c81410d5a 0x1d943bf8277011e 0x6243a6849909c2) (w 0x647f81f70032 0x5344d982b30d15 0x16446a814901a2 0x2ac04f86ad0cce))) (q (q (w 0x15642f6885d0132 0x8b427e86310c5e 0x1cdc00c83170632 0x447f81890e9a) (w 0x64c44240018eca 0x12741ff8476811f 0x281c3b24141842e 0x265a0b9c3170626)) (q (w 0x39620c4c3170632 0x1bf20dac317062a 0x374c34587690816 0xc440aa84a9010a) (w 0xf5c3bf41f1862e 0x27c33381f10eda 0xc4c1e5885d07a6 0x17b40b986ad062e)))))) (q (q (q (q (q (w 0x640c4862f0bee 0xbc456741f18eca 0x4343c184c106e2 0xf4c1e585e90c56) (w 0x1dfc18b83110626 0x298c2f741f58eca 0x1dfc18b83130796 0x1cdc05d874d0eca)) (q (w 0x55404b41f183e2 0xf6c1eb86670eda 0x1d943bf81f10622 0x43b981730d5a) (w 0x2141f88768812f 0x1db46e981550816 0x17b42fb83cb07ae 0x4341f4862f0cce))) (q (q (w 0x1d940fa80970f06 0xc4418a83130efe 0x640008773062e 0x2afa000c1730d5a) (w 0x1ab204bc0e91126 0x4360da83f71a42 0x4320b9c2c30969 0x1c02086c317062a)) (q (w 0x6d6000877709b6 0x620f8c0c90d59 0x389a0c4c62f0312 0x1da43b280c911c2) (w 0xc5407d81050d5a 0x13f41118aad01a2 0xc5c18c862f0032 0x43bb84d90ee6)))) (q (q (q (w 0x7d60da81890e6e 0x1444a3835d1779 0x73464381f50b76 0x13643b981890e6e) (w 0x1460da80010eee 0x16ec1fb81070ed1 0x2ab40c4cc8701a2 0x7d618b8315039a)) (q (w 0x1ddc0fa84d90ee5 0x6d402885f70002 0x7340c48b6483eb 0x7d457484d90ee6) (w 0x43bb8317062a 0x62602885f7036a 0x6d41ae897b03e1 0x35ea0f8c0510bda))) (q (q (w 0x26143b4810d0132 0x15e3b980570682 0x1dcc02b81f10b75 0x1ddc0c4873709b2) (w 0x17dc2f681b50002 0xfdc3b4400180a2 0x26446a80d101fa 0xc540648d7b0d5a)) (q (w 0x17dc2f681b5062e 0x82a000c00100a2 0x80422c4051842a 0x3261598d8e80af) (w 0x1162086cb4b0925 0x438e4189892e 0x1ed405d87548003 0xcec1aa812c836b))))) (q (q (q (q (w 0x67402841f18636 0x101403e810880a3 0x103c2068a4a8213 0x37843a241f58002) (w 0x1f543ae872d0fa6 0x94e055800e8497 0xbd46ef87f10e5a 0x5f43f48ae284af)) (q (w 0x27143d742998f5e 0x3362151c40b0856 0x268c3e942c385ae 0xbc63a2822d0d7a) (w 0x26ac4fa8c0b09a5 0x83c2ff8d1d0546 0x39c3ee83370426 0x366c0558a49116a))) (q (q (w 0x1af43e9884b0f22 0x34417886750e8a 0x1f544ff8d90841f 0x8b434c86bd041e) (w 0x3f408280f50e8a 0x14643ca420f81a2 0x16bc2ab85bd1492 0x1d7411280c90b6e)) (q (w 0x3f435e80d1041e 0x1d1411680f50d32 0x2a7a107c72d020a 0x32ac52442f18fce) (w 0x1cb43c8822d0156 0x1af4068820f04c2 0x64082874501fa 0x1af4205899c841f)))) (q (q (q (w 0x9e430d81c28607 0x148213cc51d19e2 0x1a62188c7e5100e 0x34dc11243138c72) (w 0xc0c3e943159b5e 0xc0e3c8842d0f5e 0x1d1418183130d79 0x1cb435e80ab0806)) (q (w 0x377c17b43038f22 0x34dc18a8b970eba 0x2ac18187d51b5e 0x353413088d50d7a) (w 0x2af4111872d046e 0x3374003800d002a 0xc0e3c8807f041e 0x83c189ccdd1201))) (q (q (w 0xdf4537848c862b 0xc5e109819d0416 0x84c18b829d0ba9 0x5418a8e3b1a3a) (w 0x119c18182350812 0x84e03f820f19ba 0x48c17980cd02c9 0x2f0c54a8675018e)) (q (w 0x1af43ae872d1616 0x200218acd1d11aa 0x1a640c787af1b36 0x26a420580190492) (w 0x1f4c3ea8c7904ee 0xc5414e853b031f 0x1cb44d480710446 0x277c66e84d1046a))))))) (q (q (q (q (q (q (w 0x1c0068abd041e 0x1fc18182130eba 0x2f140c74315802a 0xc0c3968315038a) (w 0x2404109875d00fe 0x63e107807f19ba 0x2e4c1e984591b35 0x84e3c8839107f2)) (q (w 0x52c18ac5550d79 0x83c0fb82ab038a 0x63c39687910032 0x1e4418a872c8633) (w 0x63c11a8bb2862b 0xf2c24b8d9a86ab 0xe441bf83370676 0x83c00a8409080a))) (q (q (w 0x2be219dc5ed0f22 0x30aa1aec07911aa 0x1c18c88d5010e 0xd641ae89a9002a) (w 0xc6610783150676 0x26a418c83551271 0xc5419d835906ba 0x365218ac20f001a)) (q (w 0x18c425882bf0ab2 0x13f434c8ce70faa 0x118c249812d066a 0x1d140068b310e2e) (w 0xfe41ce83910032 0x342466e8015041e 0x1d14116820f1202 0x84c1bf43198032)))) (q (q (q (w 0x281c2bb8337111a 0x235435e872d15c2 0x1e4403c8391041e 0x16c61d8af88427) (w 0xcee109800d000e 0xbf41bec3150b85 0x1fc19d8a09055a 0x383c4e1829880ff)) (q (w 0xd741ac807f0eba 0x1e4403c820f0676 0x1e4109831880f3 0x83c18980798e5a) (w 0x1114183825c80ff 0x13fc17e875d060a 0x6e4250820909f2 0x20945bc4209852a))) (q (q (w 0x1e4404c822517ea 0x53c6f187d48427 0x16f410482131b5e 0x155c2f685b10c56) (w 0x9ac2d285a110fe 0x1dc4b786750326 0x16404c806d015e 0x1f24006885711aa)) (q (w 0x1fc107807919ba 0x82600c8745045a 0x1f543ae8ddf1239 0x6404c87451b5e) (w 0x2472109c20f00f2 0x94411b42258136 0x9d411242378606 0x84c040808d0cea))))) (q (q (q (q (w 0x1af43a280190eba 0x36bc3ea82370412 0x323a109c20f00f2 0x64650887f0c76) (w 0x19d404d8daf0e8a 0x1e411b8081011a 0x89610486bd041e 0x894128c27b0fa5)) (q (w 0x83c040808d0cea 0x2d2112c23700f2 0xb8211bc2250412 0x8dc0ac8a0d1b3a) (w 0x1fe109807f04da 0x148211bc42d1091 0x8dc3e98d9b18f2 0x2d410780791b5e))) (q (q (w 0x1fc650887f0c76 0x6410982250132 0x1f4a03fc2090e8a 0x1f542ff84030546) (w 0x2ac52486390fba 0x1a643a2822d0f22 0x82435e807f172e 0x1cb400c820f00f2)) (q (w 0x21c18b80be80ff 0x26a466e8467031e 0x38ec10780790812 0x1f4a043c07f002a) (w 0x6418a86530b72 0xab403c89a90816 0x21c15388c70faa 0xbe2043c07f041e)))) (q (q (q (w 0x21c3ae807f06fa 0x83c15382ad1bbe 0x26a41aa808700fe 0x3374480807900fe) (w 0x32203cc20f00f2 0x347203fca1710da 0x193a043c2850506 0x36c22340b58512)) (q (w 0x5340aa86990f5e 0x2cba05fc145051a 0x5343d7881d1b36 0x1e4437588c5126e) (w 0x63e00080790f42 0xe5c0c780bf0e89 0x2bc70780790f42 0x1eba05fc0190f22))) (q (q (w 0x1e4205881d19fa 0xa1a0c7c0bf01d6 0x1e8400c822d072e 0x1f543c8874500f2) (w 0x375400a8155025e 0x2fc0758699000e 0x10ea097c18f0e5a 0x1e4400c83971b36)) (q (w 0x1e40038dd50f42 0x4bc3d780bf01d6 0x1cb40be83c0800f 0x11243ae40bf8f22) (w 0x264396814f0d8e 0x1e43d088d510ae 0x4be07580070cea 0x18ac17f827d166d)))))) (q (q (q (q (q (w 0x2cfc2f785e90b8a 0x171c2e5863508ca 0x1d7400087050ba2 0x103420887d5017e) (w 0x4bc47f8b2f081e 0x19d409887bb0dd6 0x1e446ab8451072e 0x1e43d080070032)) (q (w 0x110409440bf8002 0x1e441f485350faa 0x51403687d30cea 0x3ac0a8872d001a) (w 0x1e841cb80bf0f5e 0x1c00c879100f2 0x1e443f481c0817f 0x2d2097c00700f2))) (q (q (w 0x87c230418f84ea 0x109c2d2840b0bda 0x55c12883971942 0x1cb406d818f0eba) (w 0x1f541f487d28413 0x1d141cb872d0076 0x1a64097817d0412 0x19d400c8791017e)) (q (w 0xee03c87a1000e 0x29e42de8c950fa5 0x1cb40be803b0eba 0x1e843c880070cea) (w 0x193a003c01900f2 0x19241b7403b84ea 0x4be1f1845c817f 0x1f4c3c8823f01d1)))) (q (q (q (w 0x4ec2bb888d0226 0x117c05f86751976 0x1cb400386bd002a 0x1d740158674817f) (w 0x56c3968cbb02ba 0xae00386bd017e 0x1b1a05fc62b16c5 0x237c3d08e371a1e)) (q (w 0x4dc2bb888d0aea 0x1af403c802b17fe 0x1e42015c791000e 0x1c35e802b0156) (w 0x44e00c872d0057 0x1154118824103e9 0x1f743f985ff0a42 0x292444b815b8aee))) (q (q (w 0x4dc0ad89a083eb 0x56e000854c826f 0x1092104c0010a9d 0x4191420f8002) (w 0x87e00085d08427 0x174a112c001116d 0x42be42378002 0x9460008542847f)) (q (w 0x2cba13ec0010a8d 0x406e42898002 0xa66000846c81bb 0x105a151c00119c9) (w 0x405342e18002 0xbe60008418814f 0x331a181c0010bf5 0x438243058002))))) (q (q (q (q (w 0xe0008002860f 0x101a041c0010105 0x403043138002 0x186146805e8003) (w 0xb0a18ac1311959 0x342c36042c38316 0x2ac17543179ba2 0x136434b431991de)) (q (w 0x1a5c116838e8647 0x1f3c39587430d76 0x345c3433b91fe 0xd561ad881906b6) (w 0x5e41aa8d091aa5 0x89203ec07d06aa 0x9dc55d422584a2 0xd760aa808486b7))) (q (q (w 0x2b2a1bece170fb5 0xd414b438f8856 0x128c14d4035852a 0xe9e2ba83310b62) (w 0x77615e81dd0a5d 0x29b416784e50551 0x13d450f43b181de 0x84c11980e3081e)) (q (w 0x157c2b0859904a2 0x6c03183b30116 0x1592031c2410182 0x250c13480631666) (w 0x1a8c69886430b4a 0x10c2031c3df0136 0xd6403e408b8cd2 0x19cc120c0290467)))) (q (q (q (w 0x30e46d3425189ba 0x984016875a8767 0xb63ae84db09b2 0x22b44158b7d1b4d) (w 0xf065d28e50876f 0x5d21decb7d0779 0x136430543c39246 0x43c4df43e3802e)) (q (w 0x165c21b8dfc821f 0x1016641872c87ef 0x101e205853f13d9 0xa6a206cce10c61) (w 0x2142207c831131a 0x20e428c44179bbe 0x135c33144199366 0x12a212c7491a82))) (q (q (w 0x39439a442f86ea 0x38a471c44478ea6 0x118663e80208893 0x8634f80210d31) (w 0x982236cde70999 0xac305447192de 0x12760d288a888ef 0x329a250c47b0965)) (q (w 0x54c23a8d390672 0x20ac1aa80168947 0xf3c3c744b382a6 0x2a1c0a483370132) (w 0x224c4158017009e 0x12cc3cf82310bfe 0x177c30e44b382a6 0x322c1b38351097e))))))))) (q (q (q (q (q (q (q (q (w 0xafc56686dd03ba 0x338c0a2869701a2 0x54c5d3879f015e 0x15c42ac8867114a) (w 0x8c430485ff0c02 0x12cc5d3879f1a4a 0x128c3e7815309c2 0xf5c3e641dd902e)) (q (w 0x329a1b3c78f06a3 0x11d4334830d1812 0x33c18544a382a6 0x128c10c8ca70506) (w 0x7741e9815308ea 0x54c41540cf902e 0x2314457801683bb 0x54c067874303ba))) (q (q (w 0x34941a887fe819f 0x1aec39580ab0176 0x1e3c3cf8019019e 0x9b451b86968433) (w 0x377444b8d250826 0x8643a1822d01ca 0x2ac3cf8019072e 0x33c35d872b0f1e)) (q (w 0xf5c2f584d28433 0x9844548c1711ae 0x76c0fc81a50a7e 0xa6c13582ad0486) (w 0x9b42d885531366 0x292444b85750aee 0x2f417a87b70dce 0x33c35d878f0156)))) (q (q (q (w 0x8643958743045a 0x14f404a851683b7 0x56417280930256 0x76c06880d30d2e) (w 0x24e3a180cf0d76 0x9ac4e282bb0939 0x154c2ff89b302de 0x15d42bb87dd0b62)) (q (w 0x1a5c0698a171c46 0x1b9c049840b086e 0x2ac05e82f50f6e 0x86406786bb0f1e) (w 0x24e3958743045a 0x16ac15e83a50425 0x2c6204ac2811152 0x6941ea80950486))) (q (q (w 0x328413589c508aa 0x1f7445285530bfe 0x2b8411685750aee 0x2f417a87b70dce) (w 0x2ac3a180930f9e 0x1e3c06786bb0e56 0xe1419b862c812b 0x314c3a1416f88a6)) (q (w 0x1e3c06786bb0e56 0x8c1b383ce83b7 0x1aec395878f0156 0xae42a84213819e) (w 0x84c06e89b3057a 0x223413581a505c2 0x15d42bb85b10aa6 0x1f3c04a81db15c2))))) (q (q (q (q (w 0x1b9c3a1822d0126 0x1cac3c780ab0f6e 0x2712049c0cf0d76 0x3e43e6824f0816) (w 0x24c3c78159059e 0x90c08d40958432 0x9ac0d28281048a 0x15d42b680ab112e)) (q (w 0x46e52485770aa6 0x8bc11380890231 0xbd42b185ad0236 0x29242ba856d017a) (w 0xf541c583050e56 0x1a5c5738b45083e 0x29243ee85ff012a 0x1aec395878f0f6e))) (q (q (w 0x24c05d87cf019e 0x1cac1b3893e8113 0x2563c780cf0d76 0x93a05ec5011a09) (w 0x107c34b8159059e 0x22406880950816 0x6404980bb0f9e 0x24e0cf8dc08113)) (q (w 0x22433983df0f99 0x1d0c6e386ba812b 0x100c4d480d101fa 0x169c6508742819f) (w 0x13fc2f787cf1396 0x9ec21c8ab107d2 0x1cac0448673013e 0x371c02986ba8233)))) (q (q (q (w 0x14e06887431362 0x1aec050841f0d2d 0x2ec08180f90f9e 0x34400b819f00a6) (w 0x4641c88403019e 0x27c13d835508a2 0x1f3400c84670f1e 0x1cac0448673012a)) (q (w 0x34145ab85fe80a7 0x64029840b08aa 0x27c3e6827b012a 0x1cac04486730f1e) (w 0x6ac2c2808280a7 0x1d44e285230036 0x224c2d385ff0c76 0x1d613d80e90bde))) (q (q (w 0x169465080e503e9 0x1aec3768d3100c6 0x9ec03a8337047a 0x7dc3db86e70f9a) (w 0x1e3c04f80530f3e 0x304c39580890ce6 0x99a029c08908a2 0x2f4c65340758b4e)) (q (w 0x14c0a789010b46 0x3941168136812b 0x1aec04d80630d46 0x9ec3db86e7012a) (w 0x19cc3e683df0e56 0x83a04ac6970112 0x11541d783690a4e 0x15bc3f985ff1286)))))) (q (q (q (q (q (w 0x4d405385770fba 0xf7c13d89a11112 0x6c00040a18136 0x154c2ff826908aa) (w 0x9ec2bb87dd0ace 0x284070833307be 0x14c13087b70dce 0x1aec04d80950f9a)) (q (w 0x604486730e56 0x43a18e2f1acd 0x1f34395827b0d76 0x1e7c34b80890ce6) (w 0x328400c4001812a 0x6204dc87f0037 0x26c31d89430a02 0x2643e78cd10e86))) (q (q (w 0x53c07881451c72 0x1dd404a879f0002 0x19cc3e6872b04f6 0x143a000c6970112) (w 0x6ac10f80958c32 0x250c2918369075e 0x9ec2ff863b08aa 0x9843db809b07be)) (q (w 0x19cc3e6827b00a6 0x6204dc72b0112 0x12943e78d2517b2 0x1b9c3cf80630d76) (w 0xf7c395827b0f6e 0x1a5c04486730f9a 0x75415440a18e86 0x26c3a180a101f2)))) (q (q (q (w 0x416e818b00a6 0x27c3c740018d2e 0x19cc395800100a7 0x14c39540018112) (w 0x1e3a029c0890ce6 0x115440085ff16ae 0x1f3402983df04f6 0x6439580890ce6)) (q (w 0x45408b89b28137 0x16842b485b10182 0x1d0a050cca10b4a 0x107c3e780a10176) (w 0x402980190136 0x19cc3e6827b07be 0x1462000c72b0112 0x300a029c53d055a))) (q (q (w 0x328443f80898b7a 0x143c130409b8002 0x70a053c1a3042a 0x2c243a18b6b034e) (w 0x186427880a7194e 0xda43e7821f0672 0x250427f8501091e 0x21fc3f985210a46)) (q (w 0x102c3db85bd0b82 0x43ad8a830f92 0x9aa053c0011806 0x28f43cc40c1845a) (w 0x33e34887530f4e 0x982070c21104c1 0x71413041159c76 0x20846598e56822f))))) (q (q (q (q (w 0x46e10f86108233 0x1aaa09bc6c70f49 0x1c3a0cfc755105a 0x32e465041ab856a) (w 0x108c36680628387 0xcb41f780e508d6 0xe5c3ff892d05da 0x1c8c629873c80c7)) (q (w 0x14dc363406380c6 0x17bc0da844a838b 0x7563cc8c571c3a 0xbb20edc14f0761) (w 0x1c8c35387191b42 0x278c3d341f5865e 0x8462f786450d8e 0xf32109c4110511))) (q (q (w 0x1fcc2a9888d06b6 0x8665708577042b 0x89e39e8a810e95 0x1c8c39e8275024d) (w 0x49e04e87fd0ea6 0x982117c2270e7d 0x17044c3424397c2 0x93e0ad858a848b)) (q (w 0x202a134c7fb0f31 0x229c3f84281842a 0x1cec11742b98eaa 0x8660558218845f) (w 0x4de4468215026d 0x2b82167c88d0ea2 0xb7605582cf0aee 0xc166cd83d70c19)))) (q (q (q (w 0x3943e1808315a9 0xa4c1eb80ab072e 0x1d4a041c0611142 0x223c16787a5048a) (w 0x1e82030c0610156 0x2b2c5d8424585a6 0xc741e184b4865b 0x2ac0604333802a)) (q (w 0xcce00583328183 0x84c32682b50da1 0x2c6a1a8c3d70a02 0xf5c1bd86c10156) (w 0x2a0c35e435b9142 0xd9e35586c11ba2 0x2bc21d2c0ab111d 0xcbc342427d84fa))) (q (q (w 0xec615a88630832 0x84a1e1c91f12d5 0x9dc0db43df87ae 0x6de39186910f4a) (w 0x1f3a191c3230d31 0xcca1f7c7d509b2 0x1f0a190c3210022 0xacc20c433398e2)) (q (w 0x14540c3821c8807 0x13045908c6f17f6 0x26ca21ccb2d0847 0x1d8439887db056a) (w 0x114e3c284a88897 0x1062235c4a90cd9 0x35c41244475856a 0x39468d844a893b))))))) (q (q (q (q (q (q (w 0xab409284f68897 0x264c29f812589fe 0x1cfc39d82890816 0x118c26086cd0e6a) (w 0x1f9a251c05f072e 0x39441785f30e1a 0x2d0c1bf44a58982 0x29742bb834b111a)) (q (w 0x3302259c397105e 0x1cec17784b58952 0x16f42e081370fba 0x1d2438c89870156) (w 0x182177c05f0e6a 0x1c6c3aa876107ae 0x1162252c397094a 0x27344dc837104aa))) (q (q (w 0x204c02f82ef094a 0x1cec14042ef8982 0xa0602f80ab0e92 0x49c2bb84b50cc5) (w 0xa0402b83d3042a 0x1c643fc805f0156 0xbbc39c87350e92 0x8b405583a6824f)) (q (w 0x39439887cd1042 0x9dc7274281872e 0x12cc45083d7045a 0xe921d3c0e50262) (w 0x1c6c3aa84a587ae 0x10a140c281074e 0xa0402b83d3074a 0x49e177812700be)))) (q (q (q (w 0x1b3439f873b0425 0x12a4117428180be 0x2ac43786630d0e 0x140402f8397183e) (w 0x1cd43a487190e96 0x225a117c1270e72 0xec4399822d04ee 0xbbe1cb80e5074e)) (q (w 0xbbc38d81190ec5 0x49c117844b00be 0x49e1e387708233 0x147208cc1190031) (w 0x13ac247896b0fea 0x10fc295422f8a02 0x140415a822f096e 0xf6c23581b6845f))) (q (q (w 0x1dac030805f0526 0x1c8c3d287530e7a 0x394a030c0190232 0xf5c02f41198816) (w 0x7c61d181f0836f 0xbbe030889d082d 0x1cec3a487f91505 0x8b4206825e8747)) (q (w 0x97c139885084bf 0x39419f82b1055e 0xe40de808284bf 0x1ecc02f8397074a) (w 0x229a041c731045a 0xe8c0728851071a 0xb4c02f41bd85de 0x1e943d087990e46))))) (q (q (q (q (w 0x97a030c061037a 0x1d2437987c309b2 0x1d2422585250e62 0xf44011827c837b) (w 0x2ac66280e301be 0x224c02f83971492 0xbfc2de87dd10fe 0x37e38c87f90d9a)) (q (w 0x97e1978a010d09 0x97a0dec1bd04ee 0x3940de805f1c4a 0x18603082ef01be) (w 0x16f443f8cd71941 0x1c8c13b872305fe 0x186030873d0f4a 0x225c2ba851b017d))) (q (q (w 0x8b402f83a51042 0x111c3a9871b017f 0x6403087610e6a 0x37e1b9824080c3) (w 0x17c055807f0d3a 0x1e043a48731045a 0x6f603083591696 0x85457185771589)) (q (w 0x1cec38c805f0156 0xcd4120425f86b2 0x9dc068889684fb 0x7f43998493045a) (w 0x63439942af856a 0xabc158c3d710a6 0xbbe2058240855f 0x248c13e805f055e)))) (q (q (q (w 0x1841ac8b4b04be 0x2ac48e41bd837a 0x17c157c7b504bf 0x1dbc39288a704fa) (w 0xd645a581bd0e7e 0x2ac10a41bd80c2 0x6f60de8018866b 0x2b8c06888151459)) (q (w 0x1c6c02f83d70156 0xd640de87550ec2 0x97c34f41bd80c2 0x125a12fc6850a72) (w 0xdce120833f9696 0x18e434443a786b2 0x11441f6842d1086 0x6f408783a68763))) (q (q (w 0x32f20dec0610262 0xba656582e91c7a 0xf1e3a489c50e7d 0x2521d1c3a30e89) (w 0xf5c322851d0546 0x125429984f0812b 0x36bc1ce812d0752 0x7640f382a381ea)) (q (w 0xd5423384330672 0x2e4439841e78f02 0x1a740f387db056a 0x8b402f80ab00fe) (w 0x1d243e6873111fe 0x269a03fc061037a 0x14641e38521055a 0x1fbc2e086030c8a)))))) (q (q (q (q (q (w 0x79e39d805f066a 0x1fe40f389030e95 0x79e03f873b0e32 0x7641518c870d95) (w 0xab41598b210d0a 0xea6219835508ce 0x1b2c15182f10d09 0xea4049827706aa)) (q (w 0xd5413b872b11fe 0x6f4233807f03ce 0x184219813107ee 0x1cac055809a85e3) (w 0x13d459f43c78f5a 0x83c11f80c90bae 0x224c30289c506d2 0x16f42e185030b5e))) (q (q (w 0x1c9c1d483011102 0x4c41fb852507da 0x17c629805f07ae 0x16f418f80528193) (w 0x21fc21b82a31b5e 0x393c3f2869301a2 0x4c4392822d1c46 0x14c06488fe80a7)) (q (w 0xfdc21982f1078e 0x1840f3805f0262 0x14e0de846700fe 0x9dc39983d7045d) (w 0x1fc0f3805f114e 0x314c39940c980a6 0x1c92107c3d70356 0x14c064820f055e)))) (q (q (q (w 0x14e03f81e700be 0xf1c26c80790c15 0x17c04981e304ee 0x14c1758ded1202) (w 0x14e0308355037a 0x271415d8cf105f1 0x1f742d885ff1366 0x34c7118a170aea)) (q (w 0x10cc151407f8156 0x33c4170893e8193 0x1b443ab83d7057a 0x10a42ba8ae083cf) (w 0x3432107c501045a 0x10d41bf8401066e 0x79c3b042a386a6 0x140410783110e36))) (q (q (w 0x1fc34480c90ec6 0x24c369805f07ae 0x119c38d822d11fe 0x1b443a7806106aa) (w 0x1d6c3b087350eae 0x2e740298755037a 0x2842029c01900a6 0x1d2433183350b82)) (q (w 0xdbc02f81df18a6 0x10cc586804307a6 0x1fe02980610242 0x15a090c1bd1bda) (w 0x136404441e78086 0x24c650847710fe 0x2ac0f1890104ee 0x1fc02f812103ce))))) (q (q (q (q (w 0x14c0de806106aa 0x86402f407f8032 0x116402183d30e92 0x1fc0de8aff092e) (w 0x226029892300c2 0x4860ef8cbb05f5 0x97c19b80d31459 0xdbc1a9805f06fe)) (q (w 0x8b41e981fd0242 0x125c22c80430112 0x18403f81bd15fe 0xdf2069c0531246) (w 0x32ec133891d10fe 0x8b406984a903be 0x125c22c80430112 0x6f4030892315fe))) (q (q (w 0xbaa044c07f00a6 0x37b2069c089037a 0x1832090c1bd0112 0xfba0f3cddf04ee) (w 0x2ac09081e7123a 0x1fc044805f01a6 0x20fa03fc019037a 0x2c341b781df1976)) (q (w 0x1cd4116874f0866 0x184029807f0e36 0x1fc0de875b129e 0xa8c103812c8113) (w 0x3d44a78aff08b2 0x2ac1d886390d12 0x98404986d300be 0x8b4044876309ba)))) (q (q (q (w 0x1d3c030835500a6 0x1c6c0de875b0e6a 0x2142029c01900fe 0x16bc207406184ee) (w 0xf74181407f90fe 0x34e1b780ca8113 0x8ba090c42d0465 0x249c205812d901e)) (q (w 0x83e17789c4840f 0x31d210ccdb904f9 0xf5c542422f8836 0xd6426082188467) (w 0x4d40688ae28433 0x97e229867a826b 0x21211bc0dd046d 0x74130408582be))) (q (q (w 0x4d6401813484cf 0x9f62ed8391167d 0xbac47f82170759 0x9f466e42a38e56) (w 0x4e405480d101ba 0x17fc2bd88930276 0x17c151820f0c12 0x114445087310d92)) (q (w 0xda410f8ad081bb 0xf3c22a83930046 0x235a09cca2b0666 0x4e418282171746) (w 0x17c00084dd11fe 0x115213ec19308a2 0x3372151ca2b1b32 0xa6c27e80d10722)))))))) (q (q (q (q (q (q (w 0x9841ca81f908c6 0xe3426f8306855f 0xa8c1ea82af03ee 0x9f424c820f0f86) (w 0x22342ff80c1034a 0x16c431587f30aa6 0x15d42bb87dd04da 0x17c0558ae10de2)) (q (w 0x62206ec0dd045a 0x10c1758b0d15fe 0xcfc40841898e3e 0xf341c8818906b2) (w 0x1a1450b8577111a 0x37941978143180e 0x4c4021871f0e4a 0x7600e89068313))) (q (q (w 0x11da13ecdd90f99 0x23fc26c809300ce 0x1414087848904fa 0x154c060819306aa) (w 0x4c457086f10aee 0x7402f8189045a 0xaec2ae406781ba 0x3d42c389b30d26)) (q (w 0x8c204819901a2 0x2ac51583cf0722 0x5ac44685750b62 0x15dc2a980c1034a) (w 0x1ea411686f115c2 0x118c0b984088047 0xd6427d84f90722 0x1b9428d802281eb)))) (q (q (q (w 0x1bc412383550f66 0x43c19f4023845a 0x2d8403e80f50046 0x154c06082af03ee) (w 0x15d42bb85b10c56 0xd64116813115c2 0x17c06e818900ce 0x13d428e40238032)) (q (w 0x13c40c9848f04d6 0x15dc3f985531882 0xf5c0558ae11456 0x23fc6f682170e32) (w 0x259433140678e86 0x31040af848f0326 0x19c39f828f09e2 0x1d0c6f688ff042e))) (q (q (w 0x4d2033c7190e72 0x3761ac820f07ae 0xcfc2738d590211 0xd6406e873f13ae) (w 0x1ce41aa813100ce 0x6402f87190156 0xa6a011c0230e92 0x7e40cb8369046e)) (q (w 0x154c2ff80c1138a 0x15dc3ee83930b62 0x2ac5708a2b0aea 0x4e2033c3d7045a) (w 0x22342ff80c1034a 0x15dc3ee87f30aa6 0x8b40558ae1107e 0x13d43f989e08183))))) (q (q (q (q (w 0x2b84515883f0aee 0x14aa087c27b0156 0x16c445282bd1ac2 0x4ec41f857519e2) (w 0x184c3158ad2826b 0x8b409d81350aea 0x5640f7830a826b 0x1ccc34282e305ca)) (q (w 0x223c1098d5b0286 0xbac4508723072e 0x4e622881310d92 0x4ee3d084a50fa5) (w 0x30414983d70105 0x4e409d84d909b6 0x1e92041c45100be 0x30627c87a70a02))) (q (q (w 0x6441480230105 0x228425987228107 0x4e602f84510e32 0x504336827b00c5) (w 0x34fc18a80e507ae 0x18e055821701ce 0x1b7c3cd80670f49 0xa4463a4067874a)) (q (w 0x377419c86d71a7a 0xa4c1eb839706b6 0x98447f800100ce 0x2ac228813100c6) (w 0x17c01180830272 0x1cf439d871080c7 0x17c09c80ab00c6 0x5c2031c4510046)))) (q (q (q (w 0x19b43d380678a02 0x18c00c40838f4a 0x4e616f826280c7 0x19d402f81191091) (w 0x1e843a287d31b8e 0x8c3d7872d113a 0x46613084db00c6 0x102c0af8a990cc1)) (q (w 0x340422c845f00be 0x10c39887250e46 0xde4443833a8277 0x8b407289a31aa2) (w 0x241c3a187cd0f3e 0x4c449188ff04c2 0x1e9c28081348283 0x4d636f879b0f4a))) (q (q (w 0x26cc5b185270f69 0x102c2d8862b08b2 0x20846ee83d30aea 0x4d40728397074a) (w 0x13fc01841358156 0x1b5c2318d350a76 0x2ac09a84c11a7a 0x4ec116814111fe)) (q (w 0x17c01180630232 0x198c2548cae8063 0x1cf41cb874b07d2 0x26e412a8aca826b) (w 0x4d419c84c10d9e 0x1d2439f8bd300be 0x248c09d81410062 0x18c01181310232)))))) (q (q (w 0x12a40ae8a268063 0xc601880188233 0x198443183790e65 0x17c0fa8685072e) (w 0x1cc43928723065e 0x2fa09ac71f0e32 0xb346f681e301ca 0x32842d38210817f)) (w 0x12a433683db04f6 0x8b43d386390d22 0x9dc76b0156 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128655813328993),(1,143617366974359995321851920390),(3,131952066846832),(4,810744151738220686),(7,86),(9,98967590600851),(11,1053922586415644778),(12,114),(13,1396148323836420118),(14,128657894416480),(16,1135039057962623004),(17,120409476775967),(19,70729023428980979902177432),(20,15772377223),(21,8855450546118566215735),(22,1080969474423906368),(23,13557358734),(24,106115355754527),(25,8043645193032022056987),(26,1414163272303001611),(27,930978063257944152151251673116),(28,2332739577330310856679650824142879),(29,11806208973589176360985),(30,29059383361),(33,1777718),(35,1139543212648243352),(36,11745353782),(37,76473450412170705508991157),(40,132502896582798),(41,12886425631),(43,139103926231256),(47,1523798),(48,544971292730974234),(49,106115355123743),(51,309521584070576429813651939350),(52,247616118444883903609112182790),(53,1072109273214080734491128037431),(58,1950089428668399638),(60,131956093378672),(61,71032472445554695557242910),(62,1058466873409618054),(63,8377068488243220769338017951662106),(65,5111707007920773706026071016005654),(66,1013430325702303897),(67,8855306451825036828784),(68,63140865400600512910112788594914197593),(69,7121235942205115662496),(71,752136875589967894),(72,1085486271210987677),(73,1053944579131261063),(74,71780847373202465641225140472098709544),(75,4464503917492562223129),(77,579390698914018514471194386454),(80,2332707387865794179039422354497558),(83,4746383463504526401794694638403639),(89,9334926302439818911901),(90,34759015656393339046174742),(92,98968060395688),(93,16980123835),(94,37783396492990289057341496),(95,72544183234991227618648095),(96,111834936455214295537106994),(97,72846414716920335732826208),(100,76473450439202748633424019),(102,1139534415481421978),(103,76170591758956942238367832),(105,68009604498704457622798484),(110,71032472121252635862097942),(111,1058466322378670237),(112,132503030833198),(115,477898052143236709364611104790),(116,12618117929805699014681),(118,788217356501565579),(122,916170538418977218556842172466),(132,66499000662538279307149450),(134,120410080518298),(135,36574249190844085387386905),(136,981886983818403975),(137,131956496031856),(138,873804443132731438),(139,102815948431406),(140,8634089656272016646301),(141,195170025504844),(142,132504104591519),(143,76473450479738445291339964),(144,1058469622188318854),(146,9039755839675749253185),(147,128657693294790),(148,66498447071048940483936394),(150,596755109130037024306250653755),(151,15100805262),(153,1010270902270517682980631511090),(154,65893578449966141736222774),(155,1042411403778606690308607893526),(156,9335137974922249625753),(157,41875245949164102999940961671299129375),(158,13909362977973501091862),(161,10604445719),(165,842267698989522990),(173,1823976541990764550),(180,80273610948643),(182,2029367048982220718102),(183,2880386919247455449561810877210646),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(190,1080947480969535511),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(198,36573585126071831024336951),(199,34759015656392787545497622),(200,36574249186331140179812377),(202,104577839343832351218745375),(205,1324087979945549830),(207,71032656908482485968330816),(208,95668787273862),(213,37783396492985339442847800),(215,1062220261596219708961398120503),(216,4464503914743447609375),(218,1008909129190473792),(219,102262702350425),(221,1433735),(222,129205502689311),(223,8633913962000344662043),(224,4868332967906213989869155313713239),(225,299616248522718419864634204182),(226,284753715345052498620337020950),(227,103371201042077302919839766),(231,15906480326),(232,1135037413930352812),(233,837765199746654346),(234,304929224678502319489074725318529946689558),(235,1053937981860438154),(236,1053944578930204810),(237,106115422740637),(238,106113543643271),(239,12886147129),(240,102816082641016),(241,16108044408),(242,129205167054968),(243,8855491103250868281399),(245,788217906391654539),(246,102816082419832),(248,129206240993365),(249,131957100380224),(254,1135012671697158205),(256,139103926231261),(257,104576695600647841765367834),(259,40047557224702996404623561875719151672),(260,1841990940500246534),(263,12987566294208600612951),(265,37783175050993312446734370),(266,1042382087327481035551121268758),(268,1139543212648259778),(269,1058448728715903022),(271,222657816199244),(274,30226244885662377158197254),(275,5111707018196643172749321368453142),(276,1008926171352244253),(277,869298094256423064),(279,9335137998015080857772),(280,1585335794821455960),(281,72846488039973085749190712),(284,12081062034),(286,13288988831),(287,216060746432588),(288,15772385499),(289,1058470170803527726),(290,594277109778700493727029796919),(292,37783396492987538466070557),(293,11807051246234492158064),(294,12685099187),(295,1328580582980009990),(296,990912324745682968),(297,3691241495),(299,131948912058399),(301,139104060408020),(303,1135030811692597272),(304,1425454),(306,93702597957880921314410536),(307,1053965471059804206),(308,8265123232001669980187),(312,129206173704365),(316,62476170260689030605502825692962062370),(318,1053925882802413623),(319,2028399433919380983149711151349784),(320,8264979083279765037114),(323,37782326473739374294351901),(324,34760196396652087829258274),(325,12416557208),(327,1085491218274975904),(329,1008926169338945623),(332,4132561623150076985388),(344,623958354049063037782119161916),(347,36574249231378683204780061),(348,1008911876089962518),(352,123617277192009961460531234),(353,129205167038621),(358,131957100593242),(359,1042411406619526875401050054678),(361,4464621025927757307959),(366,65893541236683935987458079),(369,139103993077933),(372,626470506330012842424777547872),(373,16108044342),(374,36574249204354882658844697),(379,2398346976348290105366),(386,8855491120845202071639),(393,36574249231379233229168674),(394,981886983817388059),(395,67706930159762862749745182),(396,1080992564033282071),(400,1925315),(401,131957100085276),(402,1013426477814300832),(403,1135030266098114719),(404,123705863954489),(405,123709756268701),(406,626470506329994801637519245342),(407,15100780598),(408,3357676757270472679446),(410,1042382087327481035551121268767),(412,16980517037),(414,4746623647146921537925904060579895),(415,1013431426891727042),(417,4243043903368260198426),(420,8265123215508995792923),(422,139104396075235),(423,12765628834200420605963),(424,475406758482079015850253934651),(426,1794187),(427,1085496717511073962),(430,1013430325702025369),(432,1053962173263995018),(433,1139543212648038574),(435,1080969474289106974),(437,67704458129436442028851229),(439,1013429226861772953),(440,9335137998014409965762),(441,1058469622188687554),(442,1139532215182966941),(443,34760196392146838867107869),(444,1139534413803561113),(445,138553498501209),(448,124808127111310),(452,981870488727281691),(455,9335137998014946959541),(458,1058470171944370350),(460,9335137971074227364009),(461,4464634540573453680695),(463,14228807826),(464,6973711529761297465501),(465,8855446067262714814522),(466,34759975017706603835482143),(467,129207717552322),(473,52896666541324006736380042),(474,15034163352),(475,788217906391654553),(476,8301872591221346213946),(478,96218006151306),(479,121510599155912),(480,3894655971277770160843957770207296),(481,203967796092987),(482,4543799527835889275194493997867030),(484,436943330768375441550184389349291197915186),(495,37783396492990288990232610),(496,9335110970919087521945),(497,1080992563228393606),(498,98967590600758),(499,4868332967906213989869155313786967),(500,37783396492984790827851801),(501,554634920774896850668200845337),(503,138554573144188),(506,93695994163116321169399833),(509,767590531065540951830738436121),(510,8892375600152152965314),(511,106115020071065),(513,36574249087245900795060250),(514,1080966172868739123),(515,71334888480496226650529822),(524,36574249087246450819522586),(525,139104396075177),(528,8892393559568301957176),(529,9335137998012732113070),(530,56220658944749553590943799),(531,2332704912893443004169322554933273),(535,76473450322095414023987357),(536,810744701695393960),(540,96723400707168346708492353),(541,594267439663483219696270639186),(542,96218677239943),(545,139100637536349),(546,869293696008708238),(548,76472675527314171149656216),(550,1135030266030686301),(555,103367400765086945107173401),(557,9298240006267967348906),(560,386275075653531644853609783351),(562,23757406307),(563,1917155),(566,58337533795944879548006559),(568,8633913987295756763182),(569,788217356501590155),(570,37783396492972694656442394),(571,72543850833281343355224119),(574,66797394721744412639682582),(577,1135030266030391389),(580,1013422079365095577),(581,65893357062023359596052636),(584,98967590625448),(585,986399382491603098),(587,1013431426891710658),(589,132502896591017),(590,36225235799600312400859215044494680093),(592,8707921676810002686122),(593,42041724009312877802553067389812695098),(596,123708078530713),(597,1139534413803282585),(599,72846451475300494398054560),(604,986393883255758912),(605,7121294495597542572193),(611,139103993176234),(612,8265123232005697019962),(615,98967590600871),(616,1080994218401956027),(618,1013419880341561501),(627,1058466323519602882),(642,15101288653),(652,1441218405574606903),(667,12654984380961251581974),(668,85766269509660),(676,113643491624268673533354039),(677,916141521358084541188770512926),(680,15089887040847405711394),(684,3547451),(685,11843201539279130345503),(693,1237127),(700,103670001262959567227592760),(701,3547423),(703,109411608748178),(704,215511796105262),(710,3350823),(713,3383599),(718,1080970024246829110),(723,3547447),(724,109413152407711),(727,3383611),(732,14020088512500852293692),(738,3547457),(742,4612208489316382900253),(746,96768768688297),(750,477436541720420362),(758,3514711),(762,1585320401322819609),(766,711649014735487006),(770,3514721),(773,1080944184179867760),(775,80273610948728),(779,9335133493863080427692),(783,477436541720420379),(787,132506923376806),(788,1860050425496748082),(789,3416435),(807,1441187618846343197),(808,1013431425616298014),(811,3383667),(814,9298240006267967332527),(820,106115020226720),(867,12618090910408166268950),(871,837768498281513018),(873,864771402066083904),(875,9335137998015013798062),(876,1139540460647653546),(877,76169411027718040785748122),(880,981864992377716826),(882,1008886590141939808),(886,29319808829440772280672285),(888,391843957598208031),(892,1135006073687965820),(895,103366643761299),(903,37783396492985339442855992),(925,123157785288762),(940,26297162157928486757777430),(952,128657491853510),(965,24832065637),(971,103371201069098900751310918),(1006,3383583),(1007,35738154688534),(1012,1080987066072694873),(1015,29058670648),(1016,35737886253078),(1017,3449209),(1020,105565598990393),(1023,34760196396652087829258262),(1024,4464634536726975152184),(1026,23689682966),(1027,3088695),(1030,544999332492353592),(1043,581900130816564151433211117614),(1045,87971601784967),(1048,11437526296992653131814),(1049,1441220604597854264),(1051,284752808613717738307371589657),(1054,1013416029701980302),(1055,252231819058208790),(1056,725165861937872960),(1057,8154325639884241059904),(1060,123709823656089),(1062,1139543212648046767),(1063,123708548317337),(1065,37783396492990289057349692),(1066,1139513522008596634),(1067,96218006151322),(1068,80273610948694),(1074,4612231017210325770269),(1075,3383643),(1076,3579082731499056414794),(1079,37783211917454912755327005),(1080,1134987379708313724),(1085,720663361620754478),(1086,139103322202272),(1087,3383607),(1088,4464634531777360658488),(1094,3449175),(1096,131956429013022),(1097,3383639),(1100,86871821705350),(1104,15033114678),(1106,3416445),(1110,87971601817739),(1118,138554572242991),(1119,16175005897),(1120,788217906391629963),(1121,720663362091032723),(1126,1058448728581857446),(1130,96217939001494),(1132,15703916591),(1133,128653464035358),(1134,5866762749257175728218),(1135,3416411),(1137,1302663),(1138,131954281717937),(1141,9297870667657008095262),(1142,128653464576030),(1143,131957100101662),(1144,1134992872366907451),(1146,1058448727440834699),(1147,3579078226249758515226),(1148,8265123215508995563547),(1151,1425515),(1152,16108044462),(1154,128657893621807),(1158,129206173802669),(1162,27649384504),(1166,37783174906860530037088278),(1167,3039553),(1169,195),(1170,4612208495362153349176),(1171,4612208486566060326968),(1177,102816753819802),(1179,1013412731167121555),(1180,8633918497494601515146),(1182,623992811276126011666770133146),(1186,1134993975368638494),(1190,1135039612953886923),(1194,226507784462365),(1195,1053947873034969143),(1198,132506721984687),(1200,13651153631026661179442),(1202,4464580488031405129753),(1208,76170591763467142023053466),(1209,83567246254135),(1213,13557424287),(1214,37783396492986988307562525),(1215,87971601760391),(1217,8264866511979503099959),(1218,129207314727054),(1219,175929981149239),(1221,1139543212648317098),(1223,35737819144217),(1224,103674724075314193145274424),(1225,1139544862318485724),(1226,864777997994369054),(1228,6862972516324592582815),(1238,103915594293390),(1239,96218677321870),(1240,8633913992245169840270),(1241,11585073225236054728730),(1246,1135026963334570077),(1249,1013416029702013078),(1250,1585333595798208599),(1252,124255954870343),(1254,139104395993293),(1258,15034163405),(1265,113643639274792352479641625),(1267,111063963394207),(1272,1562782060006227994),(1273,104576695600647841765384221),(1274,15772377286),(1289,1135039612953886941),(1294,1269899),(1296,7158183480144327598234),(1297,10738720903),(1298,986376289995956366),(1303,1139516820946149533),(1305,869297543762387097),(1308,563009333223759931),(1311,123709554942105),(1312,16107962422),(1315,1139543211976966304),(1316,1288077325875011610),(1320,132506923163821),(1331,15101239456),(1336,65893393987035604224016527),(1337,15704457263),(1338,414381199000330269),(1340,175926222970905),(1342,3911155618682440335366),(1344,37783175050993312446734358),(1346,8892393559566422908984),(1347,108862389870731),(1352,106114684551229),(1355,940939013525403965817992208413),(1360,9298023808193931870364),(1361,916151799441142539984130727986),(1369,58639802126322834567553158),(1371,9298023808193931911324),(1380,12765709898993713274909),(1381,1139543212648267957),(1385,13652184952592550150194),(1386,3394610782210705539094),(1392,157236001693727),(1394,53332287078425),(1397,11807051246232075632705),(1398,102815746965650),(1403,7158124910807975280774),(1406,1058452027854921882),(1407,138554640253129),(1410,16175161549),(1413,103366643843242),(1415,13087662239),(1416,139104396075113),(1422,1139534415279677597),(1423,986391685037899935),(1426,14020966716625669070901),(1438,1085495068377850032),(1442,12987070844371909402653),(1445,1654985),(1451,1022573837773095336522956595222),(1453,15237528569424879747159),(1455,102816485294234),(1456,13557424263),(1457,111829918476942290041921591),(1458,1058449279075868826),(1461,11437499272096421175334),(1462,554655172828305338993608933524),(1464,986375739837407374),(1469,68727329415222),(1470,96218006151315),(1474,10201784459),(1475,120410080493714),(1482,1013412731167154326),(1484,8633913992795529773222),(1485,131954280759343),(1486,131956429291584),(1490,788217906391621767),(1494,7158183480145401471146),(1496,810742502202261534),(1499,864790096045736000),(1503,986399381686542483),(1504,102816753819818),(1505,101716571013289),(1506,139100771688618),(1511,8264857502583775559738),(1513,16174817449),(1515,788217356300263559),(1527,8892141388779454971934),(1528,1053944579802652841),(1533,1139544862318485692),(1536,131951998918686),(1540,132503836164269),(1544,15033630809),(1549,7121294485151041167390),(1551,36574286205931623916429337),(1552,1053962173263495306),(1555,13490315423),(1562,4612208486566060294173),(1565,15772377230),(1568,8892384588107202551974),(1570,96768768565387),(1571,37783396492990288788676637),(1576,132504104607790),(1578,98967590600824),(1579,103371422700243763445039126),(1581,87421510402183),(1583,8043492070650799120522),(1586,130307900096683),(1588,4612077867333056913439),(1593,129207314342035),(1596,1135039055613829232),(1598,37783396492986988307603485),(1599,65893947393870761792094364),(1600,10201276470),(1603,11745443975),(1606,103367622207080622914215958),(1611,106114617524393),(1612,66195846802871445708161179),(1615,1013416030842986649),(1616,11437499272096421175318),(1617,8375664084311025746090),(1618,1139513522210095258),(1620,846779546028318867),(1627,544971292730974230),(1637,777516413555760094553181634604),(1641,16913440985),(1646,129207314825370),(1647,1013416029702013070),(1649,87421711753363),(1658,8301908634863651774621),(1661,1135037413930401981),(1665,5131994359914411246737367526473750),(1666,4464634536726975143992),(1668,129207382007955),(1672,1950127362490720312),(1674,132506923409578),(1679,111829881506892948957519927),(1681,129207314538655),(1686,8043645193034236928064),(1690,1139535513248047272),(1692,1139516820744831129),(1694,1139543212648046761),(1695,981886981401468955),(1699,16108044335),(1707,1080947480969617497),(1709,3579078226249758760989),(1712,11585046203638290464813),(1713,7018189138991282721664266175774751),(1714,16107110447),(1716,123708481208472),(1717,9298172442923278499992),(1718,102264782659642),(1719,9298140883638609731611),(1727,1053925883809448025),(1728,106114751733806),(1731,123709555220637),(1734,1425521),(1737,139103321989277),(1739,1008905284121591897),(1741,131956428636249),(1742,869290946692645017),(1744,981871590654828571),(1745,76171182131329593450250374),(1747,788217355763269766),(1751,1139531116342124698),(1754,309521584070576447957808717883),(1757,9298023790046486437952),(1758,37783396492990289057341500),(1759,129207314268295),(1761,869290946961080462),(1762,11585253399457786454071),(1763,36574249060222102396944409),(1768,105563719933982),(1769,1013430876934234265),(1770,8855279415932480438384),(1771,8301904115318756851846),(1774,3394610782212584628246),(1776,11806479223652350386231),(1780,21476081729),(1782,131957100331066),(1785,7158178969948368552070),(1796,97318255845422),(1805,7158142941151282643090),(1806,309521584070549423609117614102),(1812,139102986379445),(1813,132503030800430),(1816,864774697177841687),(1817,83570937487383),(1818,16174620718),(1819,12765664863547799822362),(1822,1139543212647899305),(1826,14161445043),(1827,711652309981650974),(1828,123708548587673),(1830,284754017687192385712879280150),(1834,129205905252491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b46e38d930629 0x1e943cc813b06f2 0xeac08d41418ed6 0x3774234846506ca) (w 0xe5c1d280390662 0x17c11680ab0282 0x2fc24c803103ee 0x8c0988063026a)) (q (w 0x102c18a8ad48073 0x1d2a05fc8490952 0xbb41f483151b26 0x2ac1cb80bf0cc6) (w 0x1d2439e873f00be 0x18c09a80390e72 0x4ea01cc1310046 0x3940ae8923148e))) (q (q (w 0x39c69f831504d2 0x18c09a805f0156 0xe410b81310046 0xbb402f40bf8062) (w 0x57c0ae8663062a 0x1d2439e873f051e 0xe410b80bf0e72 0x6401880630046)) (q (w 0xc620a82868047 0x1374000c0010f59 0x16a031c2610073 0x90424b834512ba) (w 0xd540148c3b13ea 0x35a41a38a1280b7 0x21422f887d08ba 0x2b453e8d1e817f)))) (q (q (q (w 0x15fc0588da681cb 0x98443d8b7d13ce 0x3f4639814481cf 0x1542bf89848237) (w 0x46c0bc882b12fe 0xd6407381f7072a 0x26c2073c35507da 0x215c02c8b7d0766)) (q (w 0x22b467186e48263 0x8c44841359056 0x156454882948277 0xe0c30481b903fe) (w 0x17c2fe820f00f6 0x136c13081bb0d82 0x1ad435483550d7a 0x6411683590046))) (q (q (w 0x1ee01186a90432 0x76433485d50861 0x23bc47f8339042e 0xd54011807b0002) (w 0x506098806280f7 0xd5403d817181ce 0x156432b80f480f7 0x251410786090bfe)) (q (w 0x1aa4116805f0d82 0x3d601186bf0046 0x19f402f86091689 0xab460d86c100d6) (w 0x64187830d04da 0x23bc47f8bd3042e 0x1ad435480f50002 0x5c403d80230d86))))) (q (q (q (q (w 0xe64218406b86aa 0x1b5c10b830f0cd2 0x17c203831280f7 0x1a8403d8d3d1a6a) (w 0x1b0426086b30d6a 0x4ec19c86bf0046 0xf7c02f40f58046 0x1b0401186b30d42)) (q (w 0x3d435f80230d86 0x3d601186b500d6 0xc345f88c091761 0x23fc10b830f0cd2) (w 0x8c07a800111de 0x1142d48e5481eb 0x8aa022c857077a 0x28bc1728e29010e))) (q (q (w 0xe5c144843b0816 0x1ebc6cd86eb0f42 0xb8c022826109b6 0x3d4035801900be) (w 0xce41a6807a810f 0x2da043c08700f7 0x31140a484451a72 0x1400688c1009a)) (q (w 0x21c000814111fe 0x22b4305400581ea 0xa1c6ab86991056 0x104402f83970512) (w 0x1d1437587a1080a 0x136c00387af0faa 0x13600c804504c2 0x85c6e180510115)))) (q (q (q (w 0x244094405180b2 0x338c0a283b500da 0x26f4456887101d6 0x1bdc1bd82890816) (w 0x5a41ef40878f4e 0x20a045c60f0dc2 0x244113812908fa 0xed4608809900da)) (q (w 0x22c0758ce3028a 0x1a42036c05f115a 0x1cf43d28293188e 0x1a7433f83de8107) (w 0xe5c140822d050e 0x17c036844d0106 0x3d402f806b010e 0x1a4c09a866e80db))) (q (q (w 0x1ecc1cb8c7d07d2 0x1b439f87990f6a 0x14026801900be 0x3d451180f500d6) (w 0x23fc50e88c0800b 0x3d400280010282 0x1a9c1aa8170800b 0xa22026c0050046)) (q (w 0x1ec39984111142 0x290439187250d92 0x18c002805f009a 0x290401186a700a2) (w 0x2662002c019000a 0x2e1a026c46d0316 0x36006810106be 0x302031c3d7188d)))))) (q (q (q (q (q (w 0x1ad2035c22d1a3e 0x12036c0230186 0x1546df407b9246 0x1c043c60b0107) (w 0x2461aa813b071a 0x1e94336827b07e9 0x1fa40e0805e8183 0x1ec0a78153071a)) (q (w 0x1a4433f82888187 0x4ec04880c281eb 0x1ebc6918d8c8123 0x260c04f81d48187) (w 0xbd402f8c110f66 0x24406181530cde 0x982048c07b0276 0x24c30540c392f6))) (q (q (w 0xd541f3805e8253 0x240426c80070252 0x53c0a980910002 0x24400e807b0276) (w 0x213436b401d8032 0x17fc23186288123 0x102c22a86d709fe 0x2b2c1eb884d17f6)) (q (w 0x8b45d8805f05be 0xce436086bf1a7a 0x4d601186a9003a 0x1b0c360814300cd) (w 0x1ec0ac865b0d7e 0x19e01181350d52 0x1afc36081b7188d 0x1b0c35480670cfa)))) (q (q (q (w 0x1092033c023026a 0x1a1c3a4841f0a02 0x115c3d341358e96 0xd34048413b8cf6) (w 0x121457b83948123 0x3f409f89850682 0xd541938b0512e2 0xddc06040fd86b2)) (q (w 0x304407a81af0b4a 0x640a9813500be 0x53c04880fd137a 0x19e00e806700f6) (w 0x10ba01bc0370d39 0x67426783b5117e 0xb9447f82171732 0x19c000807b02b2))) (q (q (w 0x7419c80230d5e 0x133c09c81628183 0x23fc10b8b99033a 0x19c000807b0182) (w 0x9a060c01d0672 0x3040a988ff042e 0xce4033800100f6 0x311c00c4027803a)) (q (w 0x2e62060c6c10cfa 0x2574184828b0902 0x6dc06081591836 0x1b0c5e9807b0d82) (w 0x7410b86a9004e 0x8c033800111fe 0x408e88fe804f 0x9e00e802700ce))))) (q (q (q (q (w 0x278a033c09100d9 0x260c02f83fb100e 0x19c3da80190f66 0x9c35a81530cde) (w 0x76011807b003a 0x55c51784410891 0xd641aa8108804f 0x1f6c54b87a480cf)) (q (w 0x4446eb406d8e92 0x9ec0e2407b99be 0x196c1e9805f0286 0x1afc354837908be) (w 0x1b0443e86b30046 0x141427340918046 0x307c02f40c188be 0x1acc23084a90cb6))) (q (q (w 0x24436189450182 0x1afc36086bd0d52 0xcfc03340918046 0x2440ae806786b2) (w 0x391c050842681fb 0x9ec354805f0286 0x368401186c10cb6 0x57433e80fd0d66)) (q (w 0x7435f809102be 0x8c47780230d52 0x98426d84768123 0x1ec022804f00aa) (w 0x55c0738379004e 0x12a401040278032 0x1f5460f897d0cea 0x1f4c2028c790f42)))) (q (q (q (w 0x11413084db0e8a 0x55c073805f004e 0x7dc0d040278032 0x1560e68260809f) (w 0x98203dc20504c1 0x7dc0e940e78416 0x4260fb81d681fb 0x982088c1f70439)) (q (w 0x72c130411d841a 0x16602c8260826b 0x98209cc19d04c1 0x26bc1304141935a) (w 0x56646682608293 0x9820b1c23d04c1 0x2e941304169961e 0x5ce5d6826082e3))) (q (q (w 0x9820c4cbef04c1 0x10c413041979786 0x67646a82608333 0x9820d0cca904c1) (w 0x326413041a59946 0x7060fb8394835f 0x9820e5c1f70dad 0x310413041cd9566)) (q (w 0x7560fb893883a7 0x982004c00904c1 0xe8413041d796ca 0x7be6ce826083b3) (w 0x9820fac4af04c1 0x12413041ff90ae 0x81624d82608093 0x982105cc8704c1))))))) (q (q (q (q (q (q (w 0x309c130420d97ae 0x85e25c82608423 0x98210ece1b04c1 0x12ec130422794a2) (w 0x8de0fb83628457 0x9820ddc1bb04c1 0x197413041eb83d6 0x91e49e8260847b)) (q (w 0x9820f2c1e504c1 0x78413041ed83da 0x9566f9826083c3 0x982131c47304c1) (w 0x10f413042699caa 0x9b66d3826084d7 0x982076c0ed04c1 0xf0413042819362))) (q (q (w 0xa2e64b8260850f 0x982148c3bd04c1 0x348c130429b876e 0xabe71e82608547) (w 0x98215dc1f70871 0x7dc026405180a2 0x7de0fb8422809b 0x982098c13104c1)) (q (w 0x24c13041298252 0xaf65b082608127 0x982022c04504c1 0xba4130407f80fe) (w 0xb864a28b6284c3 0xb8e2318d1f0031 0x1c7c00282190b39 0x1cac00e80230d4e)))) (q (q (q (w 0x2dec00c42e5803a 0xafc3928ae50b9a 0xb9434287190e66 0x140a98661029e) (w 0x7401186a70e3e 0x6471b800e857f 0x36c2fa85ff10ce 0x198415f87230826)) (q (w 0x1a1438c872502a6 0x1a9c38f8005029e 0x122002c01d0046 0x7401186a709ba) (w 0xc841b94005800a 0x11200ec00506b2 0x55c3a28ded09b6 0x12022c0050122))) (q (q (w 0x1d62013c091004e 0x64c1668337072e 0x404543800f0132 0x7fc098883d0502) (w 0x8b40138d4700b2 0x244022800502ae 0xdc408f40278032 0x34f45d889cd05be)) (q (w 0x9c00280230672 0x1944427865a808b 0x1acc007845d183e 0x2460028023003a) (w 0x19f463e801d0d65 0x1b0c4a2809102ba 0x1b043548005008a 0x2594358401d8046))))) (q (q (q (q (w 0x123c0af81930cb6 0x3144278828f03a6 0x1401186bb09ba 0x7435f4045804e) (w 0x7601186c1008a 0xefc19284c30941 0x117c427836f07fa 0x35a2022ca6708ba)) (q (w 0x13402780450c4e 0x55c02888e317a6 0x13600e8027000a 0x1f343e78c7d0d2d) (w 0x137408c879f0e86 0x1340288a47017e 0x14013801d02ae 0x117a00ec9230032))) (q (q (w 0x8c35381570086 0x83a002c005003a 0x145ce401d8c0a 0x9e0a6829a8047) (w 0x13604c80d10339 0x1062027cca100fe 0x1a7c47880b5009a 0x74226404d84ee)) (q (w 0x23c4327818d0b86 0x11a00ec2770d3e 0x1b4a023cb1d0952 0x1460b88287015e) (w 0x1d3c2548e31001d 0x24602c812e80ff 0x2fe237846909f1 0x2642d78dc50339)))) (q (q (q (w 0xad4419891d0b7a 0x38e07185dc81b7 0x40619b834b070d 0x47e14c85af1ac1) (w 0x17bc13a809f00e9 0x1ffa03ac13b0cf6 0x9c3328e3107b2 0xab45fd412f8d12)) (q (w 0x9d404f891c829f 0x5762ad830082a7 0x1cd20e9c0990289 0x1aaa0ffc0050746) (w 0xf5c1b34217842e 0xa8c13ac6c10d6a 0x38c40b74281801e 0xa24696802703be))) (q (q (w 0x1d843aa875307ae 0x1e92143c0590da2 0x2e140764245848a 0x67404c83c481db) (w 0x3b4136800701d6 0x6ec01381df1822 0x916122879881d7 0x6dc34e83890685)) (q (w 0x356c169869c851f 0x9141cb828f0876 0xd242014245801e 0x91612287b30d26) (w 0x3c13a828701d6 0x140de81ff0502 0x1460a6805081d7 0xaf409041ff84c6)))))) (q (q (q (q (q (w 0x50c681428186b2 0x3c22084a91c8e 0x247c6f042878d82 0xe5c14386c305c2) (w 0x1b0400782810d66 0x3684201867c8503 0x1aa4355828100ce 0x140de86c1132a)) (q (w 0x7ac148406781d6 0xcfc03e428182a2 0x37a2143c3590376 0x198c04f81370b82) (w 0x1cd400784ab1ada 0x3ac0338287000a 0x4dc24e874a826f 0x3ac1408687050e))) (q (q (w 0x1439a874900ce 0x1d4c0508e4c826f 0x38c4344828707b6 0x5540a883290cca) (w 0xb60078761005a 0x63a050c5371919 0xa3e3368691013e 0x67432c80d10805)) (q (w 0x32320cec099013e 0x2d42d286590bda 0x12ac147819d1942 0x19e2147c0db009a) (w 0x1a7425580b5013e 0xa0406d828f0fb6 0x14e401887da8503 0x1e941cb80270956)))) (q (q (q (w 0xa1c140897304ee 0x19c09b822d005a 0xb600780eb000a 0x4400a826d0d5d) (w 0x140de802d0016 0x461f08b1c8017 0x562608233001d 0x26540db81ab0d86)) (q (w 0x6f435586a90d82 0x1304119402d800a 0x3c1eb81ab0d86 0x1ad435586c1132a) (w 0x1104157832c80cf 0xdb408f40eb8672 0x249449385bd0756 0x25146f082b50356))) (q (q (w 0x138424c80eb0d86 0x332a075c22d0d82 0x162c2c7826502f6 0x20c400f811f82b6) (w 0x36406b887f0b5e 0x193c05a84190b7a 0x1264075867d0566 0x19c11686a10d82)) (q (w 0x1b044ca86a90d56 0x19e0058005037a 0x102c20882410e79 0x1cfc0078d0501af) (w 0x140400287f90e92 0x1cd43fc80150e96 0x2c002873f0e92 0x2fec27f8d0481d7))))) (q (q (q (q (w 0x3c56582e70816 0x4de19c82af176e 0x3465080511c61 0x104432287530b4e) (w 0x14041eb8d050a42 0x14609b8763001e 0x1d8402881ff03bd 0xd4127826480a3)) (q (w 0x2dac29182ad034e 0x1fcc5fd80ad014a 0x13fc5ab85a70ab2 0x341430485ff0c06) (w 0x2b2c1eb840b08aa 0xce41578bb7001e 0x3a09bc6d1045a 0x4dc3b18dbb017a))) (q (q (w 0xfe40578080817b 0x83400684b10da6 0xa5406880330372 0xab41268259052e) (w 0x2c4428e4033800a 0x1fcc0198bfb09fe 0x115430486030ab2 0x3c56583d70816)) (q (w 0xce426082af176e 0x3a019c22d000a 0x77c019876300c6 0x1d540288689017a) (w 0x3ac00580050ec2 0x8441ba403380ce 0x14613b801504c2 0x98c0b888c310e1)))) (q (q (q (w 0xa8c03a4063829a 0x8b41eb81ab00c6 0xf240d5406384ee 0x1ed4040cde100eb) (w 0x8b4028800f00c6 0x29408f405184ee 0xacc05a8035015a 0x1b8c349887f0b5e)) (q (w 0x261c00a85bd001e 0x5613b822d0932 0x5ac00f8065023d 0x16bc5b58ca1006a) (w 0x146420c85bd10fe 0x14400a81fd00c7 0x2c002849904ee 0xcc03380eb045a))) (q (q (w 0xd41048132802b 0x2b405285af0cae 0x8b418080b50b7a 0x7c411f40338566) (w 0xe2c2c080c302c6 0x126400a87c30f66 0x56033800b09c2 0x3c2808c1f0e79)) (q (w 0x12a43a586630656 0x54033800b008e 0x35b45ad40518e92 0xe3c0aa840b0e7a) (w 0x16f4007845f1596 0xabc4c383710d9e 0x19c0058339139a 0x1439a8749002a)))))))) (q (q (q (q (q (q (q (w 0xf4c6e98d6c80cb 0x1d2c124870f0816 0x144343806503fa 0x143a487350ff2) (w 0x1d4a028c01500ce 0x1fc3b186651c3a 0x282032c1df0ec2 0x1fe12f87a7013e)) (q (w 0x11d448e80d103a5 0x19e2050c15100fe 0x19405087db02a6 0x12a40ef832b001e) (w 0x7144214047808e 0x38c45db83db1596 0x19619c85250cca 0x16f443f819d1941))) (q (q (w 0x5541948065130e 0xabc1b8800f08be 0x2860238451139a 0x1994718813d13c5) (w 0x3c3a9835d03be 0x2be344876318fa 0x7f4057827700c5 0x11c11684990142)) (q (w 0x2c033801500a2 0xca40194063800a 0x3154007845f0476 0xce44e682af06e2) (w 0xce37984990a4a 0xd7433c809f0f29 0x16bc43388a500da 0xc0405a85bd0b7e)))) (q (q (q (w 0x11c34e80330566 0x5402880630ec2 0x1b6002800b00ce 0x1e9401883970f29) (w 0x1f6c036897306ba 0x18c3b0869d0066 0x14028822d008e 0xc8400a80670016)) (q (w 0x2c26d87448017 0x15240c989c8802b 0x1fcc41883cb05c6 0x170443f88930cae) (w 0x8b41cb82ff0b7a 0x34043403384ee 0x3c6cd80330f42 0x300426d80070f5e))) (q (q (w 0x5400281bd0016 0x360058d650046 0x8e0028b9b0015 0x5f44c88c8d0f41) (w 0x441e9832b0cea 0x5f2008c441163a 0x4434c80b50956 0x92a008c4db04ee)) (q (w 0x3c00887d500ea 0x2c600827709b6 0x541168005037a 0x2c6b28023001a) (w 0x461ac8b86801b 0xce420d8acb176d 0x8643a982890816 0x560db80050da2))))) (q (q (q (q (w 0x8e1ac80f10219 0xd4462387530d12 0x6dc00780150ec6 0x1d8439a800d0eaa) (w 0x5600281bd0d56 0x12ac20d81df00c9 0x1992023c4510ec2 0x25f460f86890952)) (q (w 0x1d8c28083a70ea6 0x8b400a800f008e 0x6f439a87610d56 0xaea00ac00d000a) (w 0x128c39e40478b7a 0x14600281cb0432 0x1d2c28080d71001 0x1fe439f873b00a2))) (q (q (w 0xa52028c0050e92 0x13e40fc84ff029e 0x21fc2d786571062 0x18e11689870b7a) (w 0x347c31885c50575 0x18c10c800f0f4a 0x14400a81cb08c6 0x196002800b001a)) (q (w 0x140de802d0d69 0xcc01187a6805b 0x3c3da837b003a 0x8b413b800f0102) (w 0x3c4249401d805a 0x2cf413880fc8047 0x27d44b8847b06ae 0x8c041807d11ba)))) (q (q (q (w 0xd541ac81c11696 0xd4072402387da 0x16f405286310b5e 0x8b4419891d1a22) (w 0x12f451c4033856a 0x1844309821f0aa2 0x11941e1806a80cf 0xcc139826f00ce)) (q (w 0x1e94241828907aa 0x1ecc3ed800f0046 0xb400e86f30f86 0x3424c805100ca) (w 0x28fa00ec00b002a 0x108433184c306de 0x8dc3a5850107d2 0xe9c007873d072e))) (q (q (w 0x2c00281bd0d52 0x5413b800d003a 0x72c23180628047 0x7f46b78418805b) (w 0xce13b800500fe 0xcc28082b5040d 0x8c01683a7001e 0x54006800b04ee)) (q (w 0x12a434e4023803a 0xe5c0a980310cf2 0x8dc00787a50fb6 0x8c3a4822d074e) (w 0x2c0028015003a 0x2e00c8321001a 0x36339803b0d2d 0x56005800503e5)))))) (q (q (q (q (q (w 0x7626c82d30f59 0x914011c02701d9 0x74003812906aa 0x14c47781e31bda) (w 0xb6005800f000a 0xc8c16681511449 0x35fc04f818f038a 0xc600782770ce6)) (q (w 0x4a40c780ed0645 0x1364015867502fa 0x5a401684ab0062 0x78c477800f00b2) (w 0x37b400a800500a6 0x31a400740158016 0x37b400a83ef11de 0xae002800b03e6))) (q (q (w 0x7cc01581e701b5 0x2c00283ef1bda 0x2c6a34015802a 0x2341cf4015802a) (w 0x10dc6d7812b0776 0x5600a80188057 0xb60a881eb0261 0x7fc3448377001d)) (q (w 0x3c71881c48063 0x85c3a9803103be 0x1aac3b08735036e 0x143aa800500a6) (w 0x1d3c25540318032 0x3c19b81908067 0x1cd4019866502c6 0x1402986ab0ec2)))) (q (q (q (w 0x1d6c26e80190062 0x9b2018c0050016 0x1641aa8b710126 0xadc08088688067) (w 0xcc39e84c9072e 0x2c0138687001e 0x11c201dc0590e7e 0x1322028c00b011e)) (q (w 0x14422a802306aa 0x3c04f82150c06 0x1cec02c803b0cc6 0x1aa43a480310e7e) (w 0x25a031c00500a6 0x58c331800f066e 0x1d2435480630956 0xc400280530e72))) (q (q (w 0xebc06c822480c7 0x106444080ad083a 0x19f415980b5031a 0x24c2fe805d0192) (w 0x1abc6e8801506aa 0x3c0db86b70d42 0x1b04018800b08ce 0x176031800500a6)) (q (w 0x8cc19b84cb0ee1 0xbfc2de88930f2e 0x1b040db800f00ba 0x1402986b51ba2) (w 0x17600580150062 0x9dc116887f009d 0x9dc48a804f80b2 0xc4031805d00cb))))) (q (q (q (q (w 0xacc4f88e3680cf 0x1a7411487a50712 0x1a72019c0270066 0x27c05a80510046) (w 0x3c01981df0cf2 0xc4002806700b2 0x174031822d0016 0x196c0a181c28047)) (q (w 0xf4c54284cb06de 0x2c00a803100ae 0x1b046e8802300c6 0x14600280530d5e) (w 0x176018806300ca 0x3c19b83d3106d 0xca40b180570cf2 0x248c02e8a470956))) (q (q (w 0x8c031800b002a 0x236c011c01900a2 0x146005800500a6 0x1e7c0a680f10055) (w 0x6341448673055a 0x26c053800f013e 0x1f344ab80190dce 0x115405380188057)) (q (w 0x1a5c32785c30c0a 0x255c3e681b70056 0x1426e89050e86 0x14401180310016) (w 0x3c04f801a8057 0x19cc00685bd10fe 0x1d0c52384ab02a2 0xc413b84dd1246)))) (q (q (q (w 0x2c01580510046 0x2c0118a73002a 0x6e19b8162801b 0x1d4c0078411025d) (w 0x13740db8217188e 0x1d8c3b086ab0eaa 0x3400587350eb6 0x3a2011c00500a6)) (q (w 0x3c33185790036 0x1cec01d85011002 0x1fe439f86a909ba 0x343a1874b0e92) (w 0x8c005800500a6 0x19ec04f816e8037 0x3c01385ff138a 0x13402c8277009e))) (q (q (w 0x9e3da87db0d86 0x2584492836d00d1 0x5ac0df85010b72 0x26cc14a8035017e) (w 0x16bc32b88a516d6 0x16f42df80ad10fe 0x14c0058833123a 0xae15a822d000a)) (q (w 0x374413b803312e5 0x34013800f0056 0x8c00280530016 0x6aa013c01b045a) (w 0x1f3c3e68957036e 0x6c01384dd120a 0x3400580050046 0xee4440401b8032))))))) (q (q (q (q (q (q (w 0xb4280809103fa 0x1d2c3a487f90d52 0x14029800d0e6a 0x132011c00b0036) (w 0x1d8c3ed86c3005a 0x14029800d0016 0x4b2013c0230036 0xc636086ab0ca2)) (q (w 0x248c3b0802d015d 0x2bfc01180270062 0x54029801b001a 0x242016c0050016) (w 0xb4007802b0652 0x14c01180270062 0x3400d8aff000a 0x8e00c80150016))) (q (q (w 0x248c19e84970259 0x143ad801515fe 0x3400587cf0e86 0x1f344ab84d50032) (w 0x14c01184dd0d76 0x6c57f8923000a 0x2e00a800b001a 0x124353400d8d4e)) (q (w 0x56005800500a6 0x3600280530019 0x2c39684db0029 0x1ccc2058db48037) (w 0x20c1ac821900fa 0x1c7c38c80050e36 0x2c39881b7001a 0x7dc23181248047)))) (q (q (q (w 0x1ccc20581cb1326 0x1c8c1098289072e 0x1c6c00a805f0046 0x1cc40db86c9000a) (w 0x2c39280190016 0x137400a401b8036 0x6e00d800b0e56 0xca43998c810355)) (q (w 0x1cb422f8237147e 0x3400a804309b6 0x6c38c80050e36 0x2c46c80190016) (w 0x160058731002a 0x1992005c94d0705 0x1d8a006c753191a 0x563b08755168a))) (q (q (w 0x1200dc28d0009 0xb2c0024023846a 0xae16a8004804f 0x12016c1c90009) (w 0x41c002403180aa 0xd608280048067 0x1201dc0f90009 0x3fc00240498206)) (q (w 0x13e1508004809b 0x12028c0f70009 0x3ec002405381de 0x176079800480ab) (w 0x1202fc2a50009 0xa9c00240638552 0x19e16d800480cb 0x12034c2ab0009))))) (q (q (q (q (w 0x4d4002406b822e 0x1d6168800480db 0x1203ec29d0009 0xb5c002407f85b2) (w 0x20e14f80048103 0x12043c9330009 0x2bf4002408d926e 0x2460ac8004811f)) (q (w 0x12049c6ff0009 0x28840024097963e 0x28600d8bce8137 0x12052c1730009) (w 0x31fc00240ad9782 0x2d65df8004815f 0x1205ecca50009 0x69400240bf8342))) (q (q (w 0x3260d780048187 0x1206bc1cd0009 0x1b6c00240d999ea 0x3966ea800481b7) (w 0x12075c1db0009 0x122c00240ed83aa 0x3c6585800481df 0x12079c8270009)) (q (w 0x86c00240f783ae 0x3ee36c800481f3 0x1207ec1d90009 0x7d400240ff9466) (w 0x40e08a80048203 0x12082c8f50009 0x2bb4002410789a2 0x4561218004821b)))) (q (q (q (w 0x1208bcbc50009 0x8ac002411f94e2 0xe00d8002824b 0x1200dc23d0009) (w 0x2ec0024129848e 0x4ae0f280048177 0x12096cb5f0009 0x784002412f83da)) (q (w 0x2ce05980048263 0x12099c2550009 0x2e5400241358296 0x4f60da8004826f) (w 0x120a5c2c30009 0x524004400590aa 0x1c6c52486aa8013 0x5262e2857b05fa))) (q (q (w 0x6245db806107c9 0x1242030ce2b18a2 0x8ba0a6c283050a 0xc44c584c101f6) (w 0x14402e818281f7 0xc24f84fc829f 0x2a4592834f07e2 0x219c32b88a50146)) (q (w 0x17fc30088050b8a 0x2fa001c3970c12 0x185a03fc01300fe 0x2394179407d80fa) (w 0x2a647586aa8147 0x3bc03780ad0195 0x12a41b78c5f0216 0x3341ce825a815b)))))) (q (q (q (q (q (w 0x20411040bf8856 0x40f9408181fa 0xbac0f1801d09b2 0x33603c80f9001e) (w 0xb341f783051501 0x3c05d82670632 0x141f740fd81f2 0x1bb43ff83230822)) (q (w 0x7cc00e87af1b36 0xbac0f18319059a 0x3e400780fd04ea 0x43c33940cd819a) (w 0x4bc47684d91afe 0x124409c8d8101ce 0x1414013848905d6 0x3e4007806b00ca))) (q (q (w 0x1242073c0cd0226 0x5340f7830b004e 0xe5c1f4867302be 0x78c16684d907de) (w 0x1ac05d80e705d6 0x33408980f9001e 0x2494271839a81cf 0x78c1f782770a02)) (q (w 0x41c05f82eb03e6 0x3e40328505055a 0x35417b40bf8226 0x140328323055a) (w 0x842548672800b 0xfbc280886f1c3a 0x136413b8397000a 0x23bc18c82cd03e6)))) (q (q (q (w 0x39c05f82eb03c6 0x33408980f9001e 0x2fe0dd8132800b 0x6c40f94005800a) (w 0x1a40028018819b 0x1e454087a0800b 0x99c000830509b2 0x136413e883e8003)) (q (w 0x36040008113193e 0xfbc05f80230922 0x3c17588ef0632 0x2ec03580050446) (w 0x1f2000c0190062 0x1405f80230062 0x366c406407d80d6 0xfbc00e82770a02))) (q (q (w 0x3c17581e303e6 0x184c56940e78062 0x5743f782c10c62 0x9dc28086e70f6e) (w 0x23bc0f983ef09b2 0x39c08982eb03c6 0x8c24881a300fa 0x1ac11180bf001e)) (q (w 0x640188001000a 0x43408180128003 0x1f6000828b025a 0x39e0cf81430fbd) (w 0x3c13a8165018e 0x1aac2e0851881f3 0xf4c02186f1059e 0x77c0b0814308be))))) (q (q (q (q (w 0x131c00780f901a6 0x19c03f819719ba 0xab4095807d0446 0x1c40968e4501ee) (w 0x14000810d00ee 0x3f6167857680ff 0x32c1e982dd0085 0x2440f480c301ce)) (q (w 0x6c1568275090e 0x3543a9401b801e 0x2460d880ab02da 0x1c6c39988650e45) (w 0x251420a8c348187 0x1aac6e886b30d86 0x1ec0c980c30122 0x4c04081e90042))) (q (q (w 0x21040634081855a 0x24637881b103be 0x1b0c28c891f0a95 0x4a419780910d56) (w 0x11440408185032e 0x88c66e800f0036 0x391407b82ad0256 0x43403b8071025a)) (q (w 0x1f4000800500fe 0x23bc06682ea800b 0x3c0988063055a 0x64002807d0002) (w 0x1d546dd8dbc8003 0xdac34240058ec6 0xbda00dc7310e66 0x14158827711f2)))) (q (q (q (w 0x33ea002c0ab089a 0x13c4277847f039e 0xe1423f800a80e3 0x2f403280711c12) (w 0x40188e350922 0xa4c067400b80d6 0x4cc011800a80fb 0x471a84910376)) (q (w 0x1400d400b80d6 0x3846044005801e 0x19f420a892680ff 0x374435986c3128a) (w 0x2c03440818d56 0x4b403f80b88123 0xa03fc20500c6 0x228439282310822))) (q (q (w 0x242001c6c9001e 0x6005800100fe 0x7cc19a801d1b35 0x3c1758a490aee) (w 0x2ac07e8a488017 0x15c00ec3d30086 0x2e477800f0016 0x6ec099803501a2)) (q (w 0x15e05d80010062 0xfbc16688df0405 0x23bc1758a490aea 0xd402b80218042) (w 0x78c0dd813300ba 0x40688031001e 0x401a80be80af 0xe5c22183f280ff))))))))) (q (q (q (q (q (q (q (w 0x237c608829316da 0x2ac2ba8577059e 0xe5c47b40919492 0x1c8c34288a10e4a) (w 0x12a048c00f0122 0x27341b082011696 0xe5c1eb88f68097 0x1b04359867d0d6a)) (q (w 0x34405d804b0122 0x38d4248808300da 0x1fc007889900d6 0x6ec099806f00ba) (w 0x12e00080570062 0x13c4277847f03a1 0x38dc149406d98a2 0x15d42bb82cf11be))) (q (q (w 0x1c6a048ca490156 0x1cac39987230006 0xe007844d0122 0x246093847f1425) (w 0x334c0b080c504b9 0x2f6048845908ba 0x113400180a9062d 0x1bc025806d017a)) (q (w 0x1244099800f00ba 0x1ac0688e350376 0xc4000804f0106 0xe00c807f00ae) (w 0xd401981790229 0x19c078403186b2 0x17402881831b46 0x5fc03780f88097)))) (q (q (q (w 0x24077803f032e 0x12c01882ad0056 0x444c81170176 0x872027c0030416) (w 0x24c08f80af0702 0x10a02bc0f300be 0x117c2e083d3059e 0x50c0b0800d1bd2)) (q (w 0x13c0a480d30bde 0x5fc62f806f001e 0x24077803f032e 0x2ec08b84c70056) (w 0x15c156813101a2 0x410580310096 0x9c00940098006 0x7a408580a30516))) (q (q (w 0x121c242807b04d2 0x2422d820b0062 0x82c018804b00ae 0xf8a004c0030002) (w 0xd4019803f8416 0x12e00480030002 0xfe02e8051007d 0x12c09880bb0015)) (q (w 0x406880030012 0x344007803f0042 0x12c00480030002 0x2e08b80fa8013) (w 0x14406b818300c1 0x82c068814b00ba 0xfe09281008043 0x287405681611ad5))))) (q (q (q (q (w 0xc468a8205044e 0x12e00080030416 0xfc02580050101 0x2c0108057055a) (w 0x410581310062 0x2e0018009040a 0x8603e844d1c6d 0x3240c1818100c1)) (q (w 0x82c06880350066 0x29401581988063 0x24c50e81768067 0xcc030802b00be) (w 0x82c10280d1022e 0x2c03880a48057 0xc00481310056 0x7422c40338002))) (q (q (w 0xab404080050122 0x472002c00f01a2 0x1408f80af005e 0x31440708061029e) (w 0x4c4018802b0066 0x2400080d10416 0x600c800b0006 0x18a001c39714e9)) (q (w 0x602002c0590282 0x154026806b04d6 0x1ac00240098002 0x409a8009026a) (w 0x22411840018032 0x17fc2ba88a50822 0x116c07840058fba 0x255c12987f08013)))) (q (q (q (w 0x2ec005c4dd0eb6 0x236400088db0002 0x8dc000401d8002 0xbe00e80bb0057) (w 0x1af4018c4db0001 0x2017c02f0067 0x95a01fc0bb1736 0xac01f404b89b6)) (q (w 0x201fc01d0176 0x12e01f802f0096 0x2ec57087dd008d 0xbc007803f0096) (w 0x1cb2017c01d0002 0x2ec0008031046e 0x43a00ec02f003a 0x57c060402f87b6))) (q (q (w 0xfe45e80008063 0x1e4008803b15d5 0x2b5407183f08023 0x1eba01dc41107aa) (w 0x2b2434c803b0952 0x443d083970d8e 0x22342de898f0cea 0x15d42bb87dd11be)) (q (w 0x1d7400780ab15c2 0x424c84db0f76 0x740008d47007e 0x37401887ae8023) (w 0x12a434c40318fa6 0xe5c0028ac90f5e 0x19d446f80310f42 0x2ac570802f0aea)))))) (q (q (q (q (q (w 0x1eec3e98c79001e 0xfc000849909b6 0x7400880011a8e 0xdec10a87da800b) (w 0x5434440118ec6 0x1fc44aa8538802b 0x2d2c06f8011002a 0x15dc0558359074e)) (q (w 0x3c57087dd0bfe 0xe5c01d82b8802b 0x1e2c46f80110526 0x2ac16785750c56) (w 0x460078ae10aee 0xc63b18cb70fb5 0x1d8400688411ac5 0xe5c0ca400d8ea6))) (q (q (w 0x9dc4b987a50952 0x117c018800d0fe2 0xb3c1e9801108a2 0x15dc46f888d002a) (w 0x3c0558ae10aea 0x1d82006c01d0932 0x1b443a9875507be 0x374014860e8023)) (q (w 0xa4372401586aa 0x37c4b88035002a 0x2c141ac83551696 0x14007801d0156) (w 0x1e9c1bd86c6802b 0xa4c1cb803a8053 0x1472018c57511be 0x148404a80358352)))) (q (q (q (w 0x1b1c22a87a50a02 0x22343f9857b0062 0xc63ee85ff0aee 0x3fc1ff814b1b2d) (w 0xe5c5648c110d26 0xa4018879918ae 0x126400080150f16 0x18ac46f801d0156)) (q (w 0x2b842bb888d0aea 0x19ea00ac00d001e 0xa63d387db191a 0xbe3d2802f0cd9) (w 0x1b1c01b83d31b0d 0xa401783971592 0x223400a805b0912 0x15d42bb88df0fe6))) (q (q (w 0x2ac582801d15c2 0x360068005001e 0x1f32005c0010016 0xf4c26e8251021e) (w 0x2bfc042849708b2 0x34007801d0072 0x16002800b0002 0x1f3c3cf89f30d2d)) (q (w 0x2b842ba84dd11be 0x2c00280390232 0x74000800d001e 0x9e2005c033000b) (w 0x1fcc42988010592 0x83c33e8603083e 0x251436080df07ae 0xe9c5a586b10d6a))))) (q (q (q (q (w 0x1b0c35b86a106b2 0x2c2708005003a 0x1ad41ef86c0801b 0x1ac400e86c30d42) (w 0x56002800d0d66 0x108425b82c51249 0xa636086ab1ba2 0xa472486511091)) (q (w 0x307c32d84a90cfa 0x1ac400a89450d82 0x1b0c005800d0d66 0x1446d8005003a) (w 0xd413f40058002 0xb2416387f31a0a 0x274301841f058a 0x37410786850036))) (q (q (w 0x1cc45bd88a101be 0x1c9c36483591696 0x2e392800f0e66 0x2c39183df0e61) (w 0x3c39986c90e4a 0x1c8c20580028017 0xcbc1d384590d0a 0x2364021800f0016)) (q (w 0x400e80050d4e 0x1600887628007 0x422005c1750219 0x3b408682390316) (w 0x4647180e4801b 0x43408288e302e9 0x1c6a380110006 0x46001800109b6)))) (q (q (q (w 0x2e00181050015 0xbcc4ea80870195 0x48c0b38219089e 0xe740398145121a) (w 0x31cc1ac8d09016a 0x15ac62d401599ba 0x7603b80ec8037 0xfc2014c02b0021)) (q (w 0x16f443380210c3e 0x1a741cb82c505fa 0xf54149837b0f86 0x26f4007800507ae) (w 0x1bdc14487a68043 0x18242e282fd058a 0x26f4010845501ea 0x1cca010c00f000a))) (q (q (w 0x16f428088930276 0xbe24182ff101a 0xbc22a803d0c11 0x846718c1103be) (w 0x8600784dd000a 0x338c22682490d25 0x1ed41cb83e90cde 0x8439287990f66)) (q (w 0x40018029000a 0xc0058015001e 0xce408440058022 0x140404b83550f9e) (w 0xa2468282ad0f3e 0x1f341eb80a7031a 0x1cac373875b12ae 0xc0078005120a))))))) (q (q (q (q (q (w 0x6c00084dd0022 0x22c42c40058006 0x60400b898b0df2 0x5e40ba817f0306) (w 0x154024804d0142 0x1447180158006 0xc008800109ba 0x46020810c800b)) (q (w 0x2e2010c0390001 0x4a011c02317a6 0x8c032802717a6 0x23c00084db000e) (w 0x6c0058003000a 0x4e00280210006 0x137426d80150c15 0x4c02a804d0002))) (q (q (w 0x9ec4f140158006 0x1c8c3d3866d0f4a 0x180c43387f31c6e 0x3c60884550bfe) (w 0xe5c1f540218176 0x4f439287990cde 0x113400782f50042 0x14c00a81dd0176)) (q (w 0xc00980d10092 0x440064005800a 0x242628aa0801b 0x4b403480f1095a) (w 0xd6419f8d088013 0x1d82008c00b000a 0x1d8c71887531c3a 0x13c2009c1df0cca)))) (q (q (q (w 0x3c40048ab708f2 0x3192004c12d00d2 0x5627884ef08fe 0x19ec33688650cb1) (w 0x184c2c6819b01d2 0x7c7198aa308ca 0x123419b81fb038e 0x164c44986570446)) (q (w 0x13ac2de80db094e 0x37a40c381a3035a 0xb400a81110366 0x4400980090372) (w 0x3c26d80070056 0x2c00184990002 0x117c1e982ce800f 0x3c00982fd0b82))) (q (q (w 0x48419782ad0132 0x54406c80b3026e 0x1e0018005000e 0x1f342e08d7f0429) (w 0x19cc395809f14f2 0x400784dd0eb6 0x6c0014007800e 0x2c0064007800e)) (q (w 0x2340a280b10013 0xc0028155028e 0x35aa003c0070002 0x3ac04d80750236) (w 0x337c01281570016 0x2e00280031386 0x2c05b8b850039 0x270c66f80250002))))) (q (q (q (w 0x22005c0050006 0x337c012800b011a 0x1400180011386 0xbcc02f4007800e) (w 0x5dc0c081750306 0x1c02a8053009a 0x5f410a40098006 0x37a400785c107b6)) (q (w 0x1d743e9872d0cea 0x2ec000823709b6 0x273409f8c208017 0x1240268005148e) (w 0x46a38003000e 0x238c004400b8016 0x35aa004c00b0006 0x14004800b02ae))) (q (q (w 0xc00380530092 0x5c022860a8013 0x20ac0ba84dd09b6 0x13402a800902aa) (w 0x40018005000e 0xe18d80018032 0xdfa000c31d0001 0x10006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h95 h103 h115 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1161,(R Z2324 u111 111),Z3759⟩,⟨Z455,Z1420,(R u123 (R u115 Z2629 115) 123),Z3942⟩,⟨Z659,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2966,Z4020⟩,⟨(R u82 Z902 82),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3495,(R Z4100 u124 124)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1234 u72 72),Z2348,Z3818⟩,⟨Z524,Z1490,(R u55 Z2713 55),Z3961⟩,⟨Z701,(R u98 (R u65 Z1695 65) 98),(R (R Z3094 u59 59) u64 64),(R (R Z4039 u91 91) u107 107)⟩,⟨(R Z964 u91 91),(R (R Z2116 u107 107) u121 121),Z3574,Z4129⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),Z2371,Z3861⟩,⟨(R Z588 u16 16),Z1513,Z2781,(R Z3979 u124 124)⟩,⟨Z755,(R u115 (R u103 Z1791 103) 115),(R Z3229 u128 128),Z4058⟩,⟨Z1043,(R u98 Z2158 98),Z3616,(R Z4148 u121 121)⟩⟩,⟨⟨(R u1 Z411 1),Z1344,(R (R Z2487 u104 104) u128 128),(R Z3923 u91 91)⟩,⟨Z632,Z1540,Z2859,Z3998⟩,⟨(R Z824 u72 72),Z1903,Z3417,(R Z4077 u124 124)⟩,⟨(R u82 Z1103 82),Z2262,Z3670,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1179 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3764⟩,⟨(R Z483 u2 2),(R (R Z1444 u91 91) u124 124),(R u115 Z2636 115),Z3946⟩,⟨Z665,(R (R Z1654 u95 95) u128 128),Z2978,Z4025⟩,⟨(R u82 Z909 82),(R u40 Z2025 40),Z3503,(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),Z1242,Z2357,Z3833⟩,⟨Z530,(R (R Z1497 u95 95) u125 125),Z2736,Z3965⟩,⟨Z719,(R u98 Z1735 98),(R (R Z3198 u61 61) u64 64),(R Z4043 u91 91)⟩,⟨(R u18 Z985 18),(R u34 Z2126 34),Z3582,Z4133⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),Z2378,Z3868⟩,⟨(R Z613 u68 68),Z1520,Z2788,(R Z3983 u91 91)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1850 u68 68) u104 104),Z3321,(R Z4063 u124 124)⟩,⟨Z1058,Z2174,Z3632,Z4158⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨Z639,Z1546,Z2898,Z4008⟩,⟨Z830,(R u40 (R u34 Z1916 34) 40),Z3437,Z4083⟩,⟨(R u82 Z1113 82),(R (R Z2273 u107 107) u124 124),Z3718,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1212,Z2332,Z3773⟩,⟨Z491,Z1455,Z2665,Z3951⟩,⟨Z669,Z1659,Z3010,Z4030⟩,⟨(R u82 (R Z916 u66 66) 82),Z2064,Z3525,(R Z4120 u107 107)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1256,Z2362,Z3841⟩,⟨Z543,Z1502,(R (R Z2750 u119 119) u125 125),(R Z3970 u107 107)⟩,⟨Z724,(R u98 Z1740 98),Z3220,(R (R Z4048 u91 91) u124 124)⟩,⟨(R u82 Z1007 82),(R u34 Z2135 34),Z3591,(R Z4138 u121 121)⟩⟩,⟨⟨(R u103 Z342 103),(R u82 Z1323 82),Z2435,Z3876⟩,⟨Z618,Z1530,Z2800,Z3987⟩,⟨Z807,(R Z1875 u39 39),Z3328,(R Z4068 u107 107)⟩,⟨Z1069,(R (R Z2196 u47 47) u59 59),Z3639,(R Z4162 u121 121)⟩⟩,⟨⟨(R u65 Z440 65),Z1398,(R u98 (R u82 Z2577 82) 98),Z3933⟩,⟨Z648,Z1551,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4012 u121 121)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),Z3458,Z4090⟩,⟨(R u82 Z1120 82),(R (R Z2297 u47 47) u61 61),Z3733,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨Z88,Z1223,Z2342,Z3799⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),Z2700,Z3957⟩,⟨(R (R Z693 u6 6) u16 16),(R u34 (R u1 Z1669 1) 34),(R Z3017 u124 124),(R Z4034 u91 91)⟩,⟨(R Z940 u51 51),Z2086,Z3553,Z4124⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1285 u91 91) u121 121),Z2367,Z3854⟩,⟨(R (R Z563 u91 91) u107 107),Z1507,Z2755,Z3974⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R (R (R Z1769 u36 36) u39 39) u51 51),(R (R Z3224 u125 125) u128 128),Z4052⟩,⟨Z1023,(R u98 Z2151 98),Z3596,Z4144⟩⟩,⟨⟨(R u103 Z346 103),(R u82 Z1331 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3918⟩,⟨Z626,Z1535,(R u63 (R u55 Z2808 55) 63),Z3992⟩,⟨Z815,(R u103 Z1892 103),Z3339,Z4072⟩,⟨Z1074,Z2230,Z3647,(R Z4166 u121 121)⟩⟩,⟨⟨(R u65 Z447 65),Z1403,(R u123 (R u115 Z2622 115) 123),(R Z3938 u124 124)⟩,⟨Z654,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z2934 u59 59) u61 61),Z4016⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1950 98),Z3465,Z4096⟩,⟨(R u55 Z1142 55),Z2307,Z3741,(R u55 Z1142 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1167,(R (R Z2325 u111 111) u125 125),Z3760⟩,⟨Z459,Z1432,(R u115 Z2630 115),Z3943⟩,⟨Z660,Z1644,Z2968,Z4021⟩,⟨(R u82 Z903 82),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3496,Z4101⟩⟩,⟨⟨(R u1 Z104 1),Z1235,Z2349,Z3820⟩,⟨Z525,(R Z1494 u95 95),(R u55 Z2716 55),Z3962⟩,⟨Z713,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z3096 u59 59) u64 64),(R Z4040 u91 91)⟩,⟨Z970,Z2117,Z3575,(R Z4130 u121 121)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),Z2374,Z3863⟩,⟨Z598,Z1515,Z2782,Z3980⟩,⟨(R Z771 u95 95),(R u98 Z1827 98),Z3317,Z4060⟩,⟨Z1046,(R u98 Z2160 98),Z3618,(R Z4149 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z1349,Z2488,Z3924⟩,⟨Z633,Z1541,(R u55 Z2860 55),Z3999⟩,⟨(R Z825 u72 72),(R u40 (R u34 Z1906 34) 40),Z3420,Z4078⟩,⟨(R u82 Z1107 82),Z2267,Z3694,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1180 u95 95) u119 119),Z2329,Z3765⟩,⟨(R Z484 u2 2),(R (R Z1445 u91 91) u124 124),(R u123 (R u115 Z2640 115) 123),Z3947⟩,⟨Z666,(R (R Z1655 u95 95) u128 128),Z2989,Z4026⟩,⟨(R u82 Z910 82),(R u40 (R u8 Z2026 8) 40),Z3505,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),Z1247,Z2358,Z3835⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3966⟩,⟨Z720,(R u98 Z1736 98),(R (R Z3199 u61 61) u64 64),(R Z4045 u91 91)⟩,⟨(R u18 (R u4 Z986 4) 18),(R u34 Z2128 34),Z3585,Z4134⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u82 Z1316 82),Z2379,Z3873⟩,⟨(R Z615 u68 68),Z1527,Z2793,(R Z3984 u91 91)⟩,⟨(R (R Z776 u95 95) u111 111),Z1852,Z3323,Z4064⟩,⟨Z1063,(R (R Z2191 u47 47) u59 59),Z3633,(R Z4159 u121 121)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),(R Z3929 u107 107)⟩,⟨Z645,Z1547,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4009⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1917 34) 40),Z3445,Z4084⟩,⟨(R u82 Z1114 82),(R (R Z2274 u107 107) u124 124),Z3719,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,Z2333,Z3774⟩,⟨Z497,Z1464,(R (R Z2670 u36 36) u51 51),Z3952⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R (R Z3012 u121 121) u124 124),(R Z4031 u121 121)⟩,⟨Z917,Z2067,Z3536,(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1260,Z2363,Z3842⟩,⟨(R Z559 u91 91),Z1503,(R Z2751 u125 125),Z3971⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z1742 98),Z3221,(R Z4049 u91 91)⟩,⟨(R u82 Z1009 82),(R u34 Z2137 34),Z3593,(R Z4139 u124 124)⟩⟩,⟨⟨Z343,(R u82 Z1325 82),(R u40 Z2446 40),Z3878⟩,⟨Z621,Z1532,Z2802,Z3988⟩,⟨Z809,(R u103 Z1880 103),Z3333,Z4069⟩,⟨Z1070,Z2223,Z3641,(R Z4163 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z1399,(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨Z650,Z1552,(R (R Z2911 u104 104) u128 128),(R Z4013 u124 124)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1938 98),Z3460,Z4093⟩,⟨(R u82 Z1121 82),(R (R Z2299 u47 47) u61 61),Z3735,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1226,Z2343,Z3800⟩,⟨Z518,(R (R Z1473 u31 31) u61 61),(R u55 Z2701 55),(R Z3958 u121 121)⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1689 65) 98),Z3087,(R Z4035 u91 91)⟩,⟨(R Z941 u51 51),Z2089,Z3559,Z4125⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),Z1288,Z2368,Z3858⟩,⟨(R (R Z564 u91 91) u107 107),Z1508,Z2767,Z3976⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u115 (R u103 Z1778 103) 115),(R (R Z3225 u125 125) u128 128),(R Z4054 u107 107)⟩,⟨Z1025,(R u98 Z2152 98),Z3613,Z4145⟩⟩,⟨⟨(R Z347 u72 72),(R u82 Z1332 82),(R (R Z2484 u111 111) u128 128),Z3919⟩,⟨Z628,Z1536,(R u63 (R u55 Z2815 55) 63),(R Z3995 u107 107)⟩,⟨Z816,(R u103 Z1893 103),Z3341,Z4074⟩,⟨(R u18 Z1081 18),Z2233,Z3651,(R Z4167 u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z1404,(R u115 Z2623 115),Z3939⟩,⟨Z656,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2935 u59 59) u61 61),(R Z4017 u91 91)⟩,⟨(R u18 Z890 18),(R Z1955 u104 104),Z3467,(R Z4097 u121 121)⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2311,Z3745,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3762⟩,⟨Z460,Z1437,(R u123 (R u115 Z2634 115) 123),(R Z3944 u91 91)⟩,⟨Z663,Z1646,Z2971,(R Z4023 u107 107)⟩,⟨(R u82 Z906 82),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3498,Z4102⟩⟩,⟨⟨(R u65 Z125 65),Z1236,Z2354,Z3821⟩,⟨Z528,(R (R Z1495 u95 95) u125 125),Z2732,Z3963⟩,⟨Z716,(R u98 Z1731 98),Z3177,(R Z4041 u91 91)⟩,⟨(R u18 Z972 18),(R u34 Z2122 34),Z3578,(R Z4131 u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1302 18),Z2375,Z3864⟩,⟨Z610,Z1516,Z2783,Z3981⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1828 98),Z3318,Z4061⟩,⟨Z1051,(R u98 Z2161 98),Z3619,(R Z4150 u124 124)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),(R Z2511 u51 51),Z3925⟩,⟨Z634,Z1542,(R u55 (R u40 Z2862 40) 55),Z4000⟩,⟨(R Z827 u72 72),(R u34 Z1910 34),Z3432,(R Z4081 u107 107)⟩,⟨(R u82 Z1108 82),(R (R Z2270 u107 107) u124 124),Z3697,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1181 u95 95) u119 119),Z2330,Z3767⟩,⟨Z486,Z1447,(R (R u115 Z2643 115) u119 119),Z3948⟩,⟨Z667,(R (R Z1656 u95 95) u128 128),Z2990,Z4027⟩,⟨(R u82 Z912 82),(R u40 (R u8 Z2031 8) 40),Z3506,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),Z1248,Z2359,Z3837⟩,⟨Z532,Z1500,(R (R Z2748 u119 119) u125 125),Z3967⟩,⟨Z722,(R u98 Z1737 98),(R (R Z3200 u61 61) u64 64),(R Z4046 u91 91)⟩,⟨(R u82 Z997 82),(R u34 Z2131 34),Z3587,Z4136⟩⟩,⟨⟨Z340,(R u82 Z1319 82),Z2380,Z3874⟩,⟨(R Z616 u68 68),Z1528,Z2794,Z3985⟩,⟨Z804,Z1860,Z3325,Z4065⟩,⟨Z1064,(R (R Z2193 u47 47) u59 59),Z3635,(R Z4160 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z1394,(R u34 (R u18 Z2560 18) 34),Z3930⟩,⟨Z646,Z1549,(R (R Z2907 u119 119) u128 128),Z4010⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1922 34),Z3452,Z4085⟩,⟨(R u82 Z1115 82),Z2276,Z3722,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1215,Z2339,Z3793⟩,⟨Z498,(R (R Z1469 u31 31) u61 61),(R u115 Z2679 115),Z3954⟩,⟨Z678,(R u34 (R u1 Z1666 1) 34),(R (R Z3013 u121 121) u124 124),(R Z4032 u124 124)⟩,⟨Z922,Z2070,Z3539,(R (R Z4122 u107 107) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z1267,Z2364,Z3848⟩,⟨(R (R Z561 u91 91) u107 107),Z1504,(R (R Z2752 u119 119) u125 125),Z3972⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 (R Z1745 u66 66) 98),Z3222,Z4050⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3594,Z4140⟩⟩,⟨⟨(R u103 Z344 103),(R u82 Z1328 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3879⟩,⟨Z622,Z1533,Z2804,Z3990⟩,⟨Z810,(R u103 Z1881 103),Z3335,Z4070⟩,⟨Z1071,Z2224,Z3642,Z4164⟩⟩,⟨⟨(R u65 Z443 65),Z1400,(R u98 (R u82 Z2586 82) 98),Z3936⟩,⟨Z651,Z1606,Z2922,(R Z4014 u124 124)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),Z3462,Z4094⟩,⟨Z1126,(R (R Z2300 u47 47) u61 61),Z3737,Z1126⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z1229 u72 72),Z2344,Z3816⟩,⟨Z519,Z1478,(R u55 Z2704 55),(R Z3959 u124 124)⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 (R u65 Z1692 65) 98),(R (R Z3092 u59 59) u64 64),(R Z4036 u91 91)⟩,⟨(R u115 Z950 115),Z2097,Z3561,Z4126⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1290 18),Z2369,Z3859⟩,⟨Z565,Z1509,Z2773,Z3977⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u103 Z1779 103),(R (R Z3226 u125 125) u128 128),Z4055⟩,⟨Z1037,(R u98 Z2154 98),Z3614,Z4146⟩⟩,⟨⟨Z406,Z1337,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3921⟩,⟨Z630,Z1538,(R u63 (R u55 Z2821 55) 63),(R Z3996 u107 107)⟩,⟨Z819,(R u103 Z1894 103),Z3363,Z4075⟩,⟨(R u18 Z1083 18),Z2235,Z3661,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z450 65),Z1413,(R u115 Z2624 115),Z3940⟩,⟨Z657,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z4018⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1997 103),Z3488,(R Z4098 u121 121)⟩,⟨Z1156,Z2320,Z3756,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1178 u119 119),(R Z2327 u125 125),Z3763⟩,⟨Z472,(R (R Z1443 u91 91) u124 124),(R u123 (R u115 Z2635 115) 123),Z3945⟩,⟨Z664,Z1649,Z2972,Z4024⟩,⟨(R u82 Z907 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3500,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),Z1239,Z2356,Z3823⟩,⟨Z529,(R (R Z1496 u95 95) u125 125),Z2733,(R Z3964 u91 91)⟩,⟨Z718,(R u98 Z1732 98),Z3196,(R Z4042 u91 91)⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),Z3579,Z4132⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),Z2377,Z3866⟩,⟨(R Z612 u68 68),Z1519,Z2787,Z3982⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1839 98),Z3319,(R Z4062 u121 121)⟩,⟨Z1053,Z2166,Z3620,Z4152⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),(R Z2539 u121 121),Z3926⟩,⟨Z638,Z1545,(R u55 (R u40 Z2865 40) 55),Z4007⟩,⟨(R Z829 u72 72),(R u34 Z1911 34),Z3434,(R Z4082 u107 107)⟩,⟨(R u82 Z1109 82),(R (R Z2272 u107 107) u124 124),Z3716,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1210,Z2331,Z3769⟩,⟨Z488,Z1452,Z2647,(R Z3950 u107 107)⟩,⟨Z668,(R (R Z1657 u95 95) u128 128),Z2991,Z4029⟩,⟨(R u82 Z914 82),(R u40 (R (R Z2032 u36 36) u39 39) 40),Z3524,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),Z1251,Z2361,Z3840⟩,⟨Z539,Z1501,(R Z2749 u119 119),Z3968⟩,⟨Z723,(R u98 Z1739 98),(R (R Z3201 u61 61) u64 64),(R (R Z4047 u91 91) u121 121)⟩,⟨(R u82 Z998 82),(R u34 Z2134 34),Z3589,Z4137⟩⟩,⟨⟨(R u103 Z341 103),(R u82 Z1322 82),Z2381,Z3875⟩,⟨(R Z617 u68 68),Z1529,Z2795,Z3986⟩,⟨Z806,Z1872,Z3327,Z4066⟩,⟨Z1065,(R (R Z2195 u47 47) u59 59),Z3637,Z4161⟩⟩,⟨⟨(R u65 Z437 65),Z1395,(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨Z647,Z1550,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4011 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),Z3456,Z4086⟩,⟨(R u82 Z1119 82),Z2285,Z3724,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1217,Z2341,Z3794⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u61 61),(R u115 Z2680 115),Z3956⟩,⟨Z690,(R u34 (R u1 Z1668 1) 34),(R (R Z3015 u121 121) u124 124),Z4033⟩,⟨Z934,Z2076,Z3540,(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1283 u91 91) u121 121),Z2365,Z3849⟩,⟨(R (R Z562 u91 91) u107 107),Z1506,Z2753,Z3973⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1746,Z3223,Z4051⟩,⟨(R Z1021 u68 68),(R u98 Z2148 98),Z3595,Z4143⟩⟩,⟨⟨(R u103 Z345 103),(R u82 Z1329 82),Z2474,Z3881⟩,⟨Z624,Z1534,Z2805,Z3991⟩,⟨Z813,Z1886,Z3337,Z4071⟩,⟨Z1072,Z2229,Z3644,(R (R Z4165 u121 121) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z1401,(R u98 (R u82 Z2587 82) 98),(R Z3937 u121 121)⟩,⟨Z652,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z2933 u59 59) u61 61),Z4015⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1949 98),Z3463,Z4095⟩,⟨Z1129,(R (R Z2302 u47 47) u61 61),Z3739,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1231 u72 72),Z2345,Z3817⟩,⟨Z522,Z1481,(R u55 Z2712 55),Z3960⟩,⟨Z700,(R u98 (R u65 Z1694 65) 98),(R (R Z3093 u59 59) u64 64),(R Z4037 u91 91)⟩,⟨(R u115 Z962 115),(R (R Z2114 u107 107) u121 121),Z3572,Z4128⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1296 18),Z2370,Z3860⟩,⟨Z575,Z1510,Z2776,(R Z3978 u121 121)⟩,⟨Z752,(R u115 Z1782 115),(R (R Z3227 u125 125) u128 128),Z4056⟩,⟨Z1038,(R u98 Z2157 98),Z3615,(R Z4147 u121 121)⟩⟩,⟨⟨(R u1 Z408 1),Z1343,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3922⟩,⟨Z631,Z1539,(R u55 (R (R Z2829 u39 39) u51 51) 55),Z3997⟩,⟨Z822,Z1898,Z3412,(R Z4076 u121 121)⟩,⟨(R u18 Z1094 18),Z2242,Z3668,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z452 65),Z1415,(R u123 (R u115 Z2628 115) 123),Z3941⟩,⟨Z658,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2965,Z4019⟩,⟨(R u82 Z901 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3489,(R Z4099 u124 124)⟩,⟨Z1158,(R (R Z2323 u111 111) u125 125),Z3758,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
