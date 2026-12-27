import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2574513 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66524816023593) (lf 8265118743802991411352) (lf 3342661)) (node (lf 31337759301641) (lf 9298010295745849426076) (lf 1884387) (lf 95667175669776)) (node (lf 11879653513) (lf 6241755211) (lf 1085497268139327664) (lf 117660227125306)) (node (lf 8855234388183685070992) (lf 133605361344659) (lf 1056831) (lf 8855234388183685070992))) (node (node (lf 110512261243017) (lf 106115288604825) (lf 53332555767837) (lf 3440993)) (node (lf 1532051) (lf 106115557171377) (lf 1908841) (lf 100065759117336)) (node (lf 3288702989) (lf 12322848423588720623686) (lf 68727597867123) (lf 136352327729216)) (node (lf 837769598330101906) (lf 14832836821) (lf 3326211) (lf 837769598330101906))) (node (node (lf 1695879) (lf 12550824107) (lf 123709890863261) (lf 3375473)) (node (lf 53330676293661) (lf 127008023060679) (lf 1117024664621220008) (lf 105563585773596)) (node (lf 1360121175547961382) (lf 62127843434513) (lf 1117027414004367540) (lf 133055269191766)) (node (lf 12685090997) (lf 14497276102) (lf 3309861) (lf 12685090997))) (node (node (lf 1728659) (lf 68723570745373) (lf 53332555800657) (lf 3449251)) (node (lf 100616656707719) (lf 14027399367) (lf 1695919) (lf 123156980039726)) (node (lf 62126769446957) (lf 132506252353681) (lf 136904768684216) (lf 1884262)) (node (lf 12349530290) (lf 136903762043093) (lf 3326265) (lf 12349530290)))) (node (node (node (lf 2617319431) (lf 106115288719541) (lf 12765570287955625001034) (lf 3359063)) (node (lf 84628054252200188107210760) (lf 4228341815) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 15637749897) (lf 7315628109) (lf 1666395641519816754) (lf 1523770)) (node (lf 32439284424723) (lf 1089990970819895442) (lf 8658067569) (lf 32439284424723))) (node (node (lf 15944059559947) (lf 7084382990303170461848) (lf 68725718556701) (lf 3539297)) (node (lf 1286173) (lf 12953518256) (lf 66527500754985) (lf 117657945423896)) (node (lf 15906218155) (lf 14027448519) (lf 68727597867061) (lf 123159127523406)) (node (lf 3825639475) (lf 14832803989) (lf 3514795) (lf 3825639475))) (node (node (lf 10035389090458612408332) (lf 35738222026797) (lf 9298167940976811344076) (lf 3506545)) (node (lf 53330676293649) (lf 118211393151111) (lf 1639371844329504812) (lf 123155772080156)) (node (lf 11879702695) (lf 62127843385361) (lf 66528306077753) (lf 126458467762266)) (node (lf 16443220149) (lf 66526426882133) (lf 3457327) (lf 16443220149))) (node (node (lf 954848893111279762) (lf 106115557187741) (lf 106390194929471084095537232) (lf 3391869)) (node (lf 127005875298439) (lf 14564335817) (lf 62129722499121) (lf 102266795671606)) (node (lf 106114751783085) (lf 63228026200147) (lf 68726792364093) (lf 138553901154406)) (node (lf 35737953558581) (lf 123709622509721) (lf 3277117) (lf 35737953558581)))) (node (node (node (lf 1368199) (lf 106115288719513) (lf 14832853203) (lf 3539287)) (node (lf 118757524668552) (lf 35738222010417) (lf 15638257891) (lf 126453501706256)) (node (lf 1342104577746755594) (lf 15906513101) (lf 134706483585203) (lf 138550948364346)) (node (lf 102816619602099) (lf 7852433491) (lf 8658034785) (lf 102816619602099))) (node (node (lf 112711552966797) (lf 1531963) (lf 139103322218715) (lf 3342691)) (node (lf 12684861589) (lf 1745101) (lf 136905372803303) (lf 1245208)) (node (lf 12684992653) (lf 1712209) (lf 139104933028083) (lf 133054732320846)) (node (lf 3825639445) (lf 48934106587159) (lf 3490065) (lf 3825639445))) (node (node (lf 14026940553) (lf 33539064438813) (lf 9298154428528259072156) (lf 3424627)) (node (lf 1482925) (lf 1646665) (lf 132507057627309) (lf 133051376877596)) (node (lf 1450033) (lf 132506252353743) (lf 13872528070710125068344) (lf 136354072559706)) (node (lf 31339772796967) (lf 66526426882121) (lf 3277107) (lf 31339772796967))) (node (node (lf 47830433718291) (lf 106115557138589) (lf 123709890961617) (lf 3383707)) (node (lf 3825541159) (lf 14564270217) (lf 13577380161131920359472) (lf 123157516910646)) (node (lf 132504104607919) (lf 63228026183699) (lf 14020102025498287898684) (lf 2064508)) (node (lf 35737953558553) (lf 136904298930389) (lf 3440961) (lf 35737953558553)))) (node (node (node (lf 92919001325703) (lf 136901614297241) (lf 68725987057755) (lf 3490139)) (node (lf 1286291) (lf 96718788228421268288241712) (lf 15504007335) (lf 136349106503696)) (node (lf 1417261) (lf 15906480269) (lf 134156727763122) (lf 123158187999296)) (node (lf 102816619585683) (lf 14564368595) (lf 8657838145) (lf 102816619585683))) (node (node (lf 11745239175) (lf 1414164371881812010) (lf 139103053766813) (lf 3244397)) (node (lf 35736342732825) (lf 56630687948871) (lf 136905372803241) (lf 138548666662936)) (node (lf 1433647) (lf 53331750412361) (lf 139104664576181) (lf 123159664394326)) (node (lf 12416622771) (lf 12617996332616565440534) (lf 3490077) (lf 12416622771))) (node (node (lf 3422740499) (lf 68723839311925) (lf 6376087639) (lf 3252619)) (node (lf 30239724199943) (lf 7047094345) (lf 1974479) (lf 102266258800686)) (node (lf 62125695688745) (lf 132505178579089) (lf 136904835801273) (lf 131956428636256)) (node (lf 11437260579116744491030) (lf 66526963769417) (lf 3424567) (lf 11437260579116744491030))) (node (node (lf 47832446984199) (lf 139101174472861) (lf 15101264080) (lf 3506559)) (node (lf 11879653543) (lf 50033081278475) (lf 16175145169) (lf 136351656640566)) (node (lf 106114751733905) (lf 133605361361107) (lf 139104597278908) (lf 136355683172466)) (node (lf 35737953542169) (lf 123709622395033) (lf 3547567) (lf 35737953542169))))) (node (node (node (node (lf 1204359) (lf 66524816023577) (lf 9150562459341049888920) (lf 3359055)) (node (lf 48932092846103) (lf 4362592315) (lf 1982691) (lf 100065222246416)) (node (lf 15637815465) (lf 6241787981) (lf 1990771) (lf 119859250413626)) (node (lf 1466419) (lf 1089990970954121427) (lf 778303) (lf 1466419))) (node (node (lf 900812294115631238) (lf 136902151184553) (lf 68725987057741) (lf 3473761)) (node (lf 1794195) (lf 106115490054320) (lf 66528037642343) (lf 102264782405656)) (node (lf 7315267629) (lf 1504253957957607498) (lf 66528306159701) (lf 138551351017536)) (node (lf 1089971177462849682) (lf 16443449557) (lf 3350935) (lf 1089971177462849682))) (node (node (lf 1695919) (lf 103366643826858) (lf 139103322218653) (lf 3441009)) (node (lf 35736342700049) (lf 118210990497927) (lf 1941613) (lf 113260167282716)) (node (lf 1360121175480811558) (lf 62128917192781) (lf 1135041812513849524) (lf 136353804124246)) (node (lf 12416622741) (lf 14430126278) (lf 3326245) (lf 12416622741))) (node (node (lf 14161436819) (lf 95509714816837451367415836) (lf 53332555800609) (lf 3187075)) (node (lf 127005875314855) (lf 14564270279) (lf 131956832059566) (lf 1425454)) (node (lf 35737416572945) (lf 8855378520966094717072) (lf 1121530463204868280) (lf 131956831289446)) (node (lf 12349530278) (lf 119311441764505) (lf 3359035) (lf 12349530278)))) (node (node (node (lf 1122439) (lf 101717107974297) (lf 1558297154291458130) (lf 3408215)) (node (lf 119309428007061) (lf 4228341807) (lf 1612345848116297766) (lf 117657408552976)) (node (lf 1400875) (lf 14027432139) (lf 1666395641519685682) (lf 131953878499386)) (node (lf 63225878470707) (lf 1744981) (lf 8658067553) (lf 63225878470707))) (node (node (lf 24740957921293) (lf 9150449853405433594024) (lf 68725718491165) (lf 3162467)) (node (lf 51131384569877) (lf 178126521466952) (lf 66528037642313) (lf 119856968712216)) (node (lf 12685025453) (lf 14027448519) (lf 13724918087124272185396) (lf 126457662455886)) (node (lf 4094074931) (lf 16443416725) (lf 3547567) (lf 4094074931))) (node (node (lf 10035389090458612408328) (lf 35738222026781) (lf 8265136760400524181660) (lf 3539313)) (node (lf 160532187676712) (lf 127008023044231) (lf 1639378441399271468) (lf 126454307012636)) (node (lf 1450159) (lf 62128917192721) (lf 66527500640313) (lf 1785946)) (node (lf 9002857885867424759956) (lf 53332287348809) (lf 3506479) (lf 9002857885867424759956))) (node (node (lf 954862087250813074) (lf 139101174472891) (lf 106390194929471084095537184) (lf 3416479)) (node (lf 819750800968704134) (lf 15638077641) (lf 13577380161132188991568) (lf 105565330604086)) (node (lf 132503030849709) (lf 63227623530515) (lf 14020102025498824900700) (lf 1966192)) (node (lf 31339772813337) (lf 136903762043081) (lf 3350935) (lf 31339772813337)))) (node (node (node (lf 1630343) (lf 136902151184567) (lf 120960977617098) (lf 3359067)) (node (lf 118759605084308) (lf 35738222010401) (lf 128108608643271) (lf 1179664)) (node (lf 102816082665643) (lf 14027432077) (lf 133605898215603) (lf 113262583201856)) (node (lf 100617462112403) (lf 7852466261) (lf 8658034753) (lf 100617462112403))) (node (node (lf 112161729937549) (lf 33539064487979) (lf 123709890977949) (lf 3424615)) (node (lf 14832345237) (lf 14228750536) (lf 136904835915977) (lf 131951596797976)) (node (lf 15906349229) (lf 53331750412365) (lf 136905641320661) (lf 136353267253326)) (node (lf 7852204085) (lf 12617996333166656897094) (lf 3522833) (lf 7852204085))) (node (node (lf 14027202705) (lf 68723570860077) (lf 6510338139) (lf 3277173)) (node (lf 12081004712) (lf 5436416071) (lf 139104127393965) (lf 136349911810076)) (node (lf 35737416622125) (lf 123709085573265) (lf 13872528070709319761976) (lf 138553095848026)) (node (lf 11437260579666835947558) (lf 66526426882073) (lf 3391797) (lf 11437260579666835947558))) (node (node (lf 30238247673863) (lf 139101174472885) (lf 123709823844560) (lf 3408255)) (node (lf 7046766631) (lf 15638012041) (lf 16175177961) (lf 126456051843126)) (node (lf 106114751766673) (lf 120410953392339) (lf 139104664395965) (lf 133057014022256)) (node (lf 66524816023607) (lf 123709622493337) (lf 3473729) (lf 66524816023607)))) (node (node (node (lf 92919001391241) (lf 106115288703129) (lf 53332555816989) (lf 3318163)) (node (lf 1532061) (lf 96718788228421268288241696) (lf 127008828350631) (lf 138548129792016)) (node (lf 4094009387) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 126456722931776)) (node (lf 133603213631667) (lf 14832804051) (lf 3162371) (lf 133603213631667))) (node (node (lf 1433745) (lf 1414164371814629418) (lf 139103322218709) (lf 3309933)) (node (lf 53328528777241) (lf 47834057990151) (lf 136904835670185) (lf 95667980976156)) (node (lf 26941189349415) (lf 44535523123217) (lf 139104933028053) (lf 126458199326806)) (node (lf 12685058227) (lf 118761685926086) (lf 3178789) (lf 12685058227))) (node (node (lf 1220755) (lf 68723839311917) (lf 6376087631) (lf 3375481)) (node (lf 56628540203047) (lf 7047159881) (lf 1974447) (lf 105564793733166)) (node (lf 35737416622097) (lf 132506252353737) (lf 136905574121688) (lf 133055940280416)) (node (lf 101717107957927) (lf 53332287234073) (lf 3506487) (lf 101717107957927))) (node (node (lf 1253401) (lf 139100905971869) (lf 1859683) (lf 3539327)) (node (lf 12416524455) (lf 13826097355) (lf 16175145137) (lf 138550679928886)) (node (lf 132504104607913) (lf 133605361377491) (lf 139104060407996) (lf 138554706460786)) (node (lf 66524816023605) (lf 136904298930329) (lf 3178821) (lf 66524816023605))))) (node (node (node (node (lf 1196166) (lf 66524279021593) (lf 9150593986187708924056) (lf 3457359)) (node (lf 48932092911641) (lf 4362592311) (lf 1892455) (lf 102264245534736)) (node (lf 12416524425) (lf 7315529805) (lf 64329148424243) (lf 123157785346106)) (node (lf 32439284441139) (lf 981902380739747986) (lf 210015311609918) (lf 32439284441139))) (node (node (lf 900812294652502150) (lf 136902151184537) (lf 53332555702301) (lf 3490145)) (node (lf 1794235) (lf 12953551032) (lf 62129454243881) (lf 105563317338136)) (node (lf 7315365933) (lf 1504253957957607494) (lf 66528306159669) (lf 117661569302606)) (node (lf 1089973376486105234) (lf 14564368533) (lf 3449251) (lf 1089973376486105234))) (node (node (lf 113261375783046) (lf 1548349) (lf 139103053717661) (lf 3457393)) (node (lf 53328528744465) (lf 127007083520135) (lf 68727060930637) (lf 117658213859356)) (node (lf 97318524510375) (lf 62127843418129) (lf 1135043461982617780) (lf 138552827412566)) (node (lf 16443187381) (lf 1777753) (lf 3162411) (lf 16443187381))) (node (node (lf 29139004497941) (lf 106115557187765) (lf 53332555735073) (lf 3219847)) (node (lf 100617059360903) (lf 15638012103) (lf 1974385) (lf 131953073193006)) (node (lf 62126769446953) (lf 1728595) (lf 2072701) (lf 133056342933606)) (node (lf 12282380454) (lf 123709622509769) (lf 3391803) (lf 12282380454)))) (node (node (node (lf 11208302727) (lf 136901614297269) (lf 1558297154291458122) (lf 3424599)) (node (lf 119309428007049) (lf 4228309039) (lf 1612345848116068390) (lf 119856431841296)) (node (lf 32438747504683) (lf 15906480331) (lf 1666395090623021106) (lf 133053390143546)) (node (lf 11289668611578937106450) (lf 5973385299) (lf 8658067521) (lf 11289668611578937106450))) (node (node (lf 95118293082253) (lf 9150418326558640242840) (lf 123709890978005) (lf 3260771)) (node (lf 10478164998020239958036) (lf 1679561) (lf 66528037642281) (lf 123155503644696)) (node (lf 11879686285) (lf 13893198023) (lf 13724936101522781667380) (lf 1687630)) (node (lf 7852171315) (lf 1761367) (lf 3383707) (lf 7852171315))) (node (node (lf 82209907429036952849055752) (lf 68723839311931) (lf 9298167940976811344028) (lf 3359091)) (node (lf 1417385) (lf 963883583378350214) (lf 139104396091597) (lf 1277980)) (node (lf 11745452199) (lf 123709085573325) (lf 13872528070710125199448) (lf 131956025983066)) (node (lf 1499191) (lf 66526963769431) (lf 3522863) (lf 1499191))) (node (node (lf 954862087519248530) (lf 139100906021045) (lf 106390194929471084095471648) (lf 3441021)) (node (lf 1035923583082487942) (lf 14027399305) (lf 13577380161132188991536) (lf 113261912113206)) (node (lf 106114751783081) (lf 63228026216531) (lf 14020102025498824900668) (lf 1982578)) (node (lf 66524279136309) (lf 119311441666201) (lf 3375425) (lf 66524279136309)))) (node (node (node (lf 13356032135) (lf 101717107875993) (lf 1810525) (lf 3391835)) (node (lf 972878684850651272) (lf 35738221944865) (lf 15638257831) (lf 131951059927056)) (node (lf 11678351531) (lf 15906611405) (lf 134156727894226) (lf 117660629778496)) (node (lf 133602945179827) (lf 5973385237) (lf 8657969249) (lf 133602945179827))) (node (node (lf 112161730035853) (lf 11584834534455804051498) (lf 139103053766869) (lf 3457383)) (node (lf 990895282651824268) (lf 1630279) (lf 136904835915945) (lf 133051108442136)) (node (lf 15906218125) (lf 62127843434573) (lf 136905641320629) (lf 138552290541646)) (node (lf 7852236853) (lf 12617996333166656897046) (lf 3424537) (lf 7852236853))) (node (node (lf 936845489248239752) (lf 68723570860061) (lf 6510338135) (lf 3309941)) (node (lf 1368103) (lf 5973286983) (lf 131957301805228) (lf 138548935098396)) (node (lf 62125695688749) (lf 132506252353741) (lf 136905641238745) (lf 126458870415456)) (node (lf 11437260579666835947542) (lf 66526963769429) (lf 3359031) (lf 11437260579666835947542))) (node (node (lf 47832447000599) (lf 106115557073053) (lf 15101296856) (lf 3441023)) (node (lf 3825606697) (lf 1663051) (lf 16175177937) (lf 1490998)) (node (lf 132504104607917) (lf 133605092925651) (lf 139104597410012) (lf 136355548954736)) (node (lf 66524279136297) (lf 136903762026649) (lf 3506497) (lf 66524279136297)))) (node (node (node (lf 110511187435657) (lf 136902151184565) (lf 68725718605853) (lf 3375457)) (node (lf 1794205) (lf 96718788228421268288176160) (lf 15503777959) (lf 85772107743256)) (node (lf 3020251149) (lf 1695823) (lf 133605831098546) (lf 1572928)) (node (lf 133602945163411) (lf 16443416787) (lf 3285391) (lf 133602945163411))) (node (node (lf 1695889) (lf 12685107379) (lf 123709890928797) (lf 3342701)) (node (lf 35736342732817) (lf 56630687883271) (lf 1080992019110232232) (lf 100066027552796)) (node (lf 11142112670088899674150) (lf 62128917192783) (lf 139104933028021) (lf 1753174)) (node (lf 12148170901) (lf 118761685926086) (lf 3195173) (lf 12148170901))) (node (node (lf 12013707411) (lf 68723839311901) (lf 6376054863) (lf 3408249)) (node (lf 56628003266567) (lf 5973286921) (lf 1892559) (lf 113261375242286)) (node (lf 62126769446959) (lf 123709085524113) (lf 136905574121656) (lf 136354475212896)) (node (lf 101167352135846) (lf 66526963769369) (lf 3522871) (lf 101167352135846))) (node (node (lf 31338296188951) (lf 139100905906333) (lf 23757373539) (lf 83572547584016)) (node (lf 15637749927) (lf 1679437) (lf 132507057660081) (lf 105565599039546)) (node (lf 132503030800529) (lf 120410953375891) (lf 1139544861982818492) (lf 138555109113976)) (node (lf 66524279119897) (lf 136903761928345) (lf 3227973) (lf 66524279119897))))) (node (node (node (node (lf 1105927) (lf 94300641405253634983526424) (lf 51133398278219) (lf 3490127)) (node (lf 84628054252200188107210772) (lf 4362592303) (lf 57731273482311) (lf 105562780467216)) (node (lf 15637881001) (lf 5436448781) (lf 1666395641519816786) (lf 126456320278586)) (node (lf 63225610018867) (lf 1089988771796639890) (lf 8658067577) (lf 63225610018867))) (node (node (lf 5033517067) (lf 136901614182553) (lf 68725987057693) (lf 3514795)) (node (lf 119859250954386) (lf 12953551024) (lf 66527500755017) (lf 113259898847256)) (node (lf 11879686315) (lf 1504253957890457670) (lf 68727597867093) (lf 119860592590926)) (node (lf 1482805) (lf 16443482325) (lf 3482023) (lf 1482805))) (node (node (lf 1187857) (lf 35738222026805) (lf 139103053652125) (lf 3482023)) (node (lf 53330676293657) (lf 127008023109831) (lf 68727060930605) (lf 119857237147676)) (node (lf 11879702695) (lf 62128917192777) (lf 2039929) (lf 123159932829786)) (node (lf 12685058197) (lf 53332287348821) (lf 3440943) (lf 12685058197))) (node (node (lf 99516339658901) (lf 106115557187757) (lf 53332287299617) (lf 3375485)) (node (lf 127005875364007) (lf 13490512009) (lf 62129722695729) (lf 138550143057966)) (node (lf 62126769446929) (lf 50033618231379) (lf 68727329235005) (lf 136354877866086)) (node (lf 1515577) (lf 136904298930391) (lf 3522875) (lf 1515577)))) (node (node (node (lf 13355786375) (lf 106115288719529) (lf 1558297154224275530) (lf 3490135)) (node (lf 101165338624136) (lf 1581121) (lf 1612345298024710182) (lf 123154966773776)) (node (lf 32438747488267) (lf 14832771277) (lf 134706483716275) (lf 136351925076026)) (node (lf 11289920815357093109778) (lf 6241820755) (lf 8658034801) (lf 11289920815357093109778))) (node (node (lf 112711552868493) (lf 9150449853405299277976) (lf 123709890977997) (lf 3309923)) (node (lf 10478164998020239958028) (lf 1745097) (lf 13282196222757367775272) (lf 126454038577176)) (node (lf 15906250925) (lf 1695943) (lf 13724936103172250435636) (lf 131955220676686)) (node (lf 4094107701) (lf 48934106587207) (lf 3293449) (lf 4094107701))) (node (node (lf 11879456905) (lf 33539064504349) (lf 9298167940976811278492) (lf 3391859)) (node (lf 1482921) (lf 1035941177416278150) (lf 139104396091565) (lf 131951865233436)) (node (lf 1433767) (lf 123709085573321) (lf 13872528070710125199416) (lf 133055537627226)) (node (lf 34638441930803) (lf 53332287348761) (lf 3162419) (lf 34638441930803))) (node (node (lf 30238247673875) (lf 139100906021037) (lf 106390194929471083827036192) (lf 3359103)) (node (lf 1384489) (lf 15638143177) (lf 13577380161132188794928) (lf 119858981978166)) (node (lf 106114751783057) (lf 50033618214931) (lf 14020102025498824769596) (lf 2031736)) (node (lf 35737953558569) (lf 136903762043033) (lf 3408193) (lf 35737953558569)))) (node (node (node (lf 9740205152083657170950) (lf 136901614297257) (lf 53332555817037) (lf 3440987)) (node (lf 118759605084296) (lf 35737953509409) (lf 15504007367) (lf 133050571571216)) (node (lf 12483674283) (lf 14832738445) (lf 134156727894194) (lf 119859653066816)) (node (lf 133603213615283) (lf 7852499029) (lf 8657969217) (lf 133603213615283))) (node (node (lf 1187975) (lf 1414164371881812018) (lf 139103053766861) (lf 3342697)) (node (lf 18143888220177) (lf 47834058006599) (lf 136905372803273) (lf 136349643374616)) (node (lf 8707709976289488486540) (lf 44535523155985) (lf 139104664576213) (lf 119861129461846)) (node (lf 93091568025198314593337364) (lf 12617996333166656798742) (lf 3490073) (lf 93091568025198314593337364))) (node (node (lf 1204243) (lf 35738221977629) (lf 6510338127) (lf 3342709)) (node (lf 30239724216359) (lf 5973352521) (lf 1974503) (lf 100067235512366)) (node (lf 35737416622121) (lf 123709085556881) (lf 136905641107641) (lf 1835104)) (node (lf 11437260579666835849238) (lf 53332287332377) (lf 3408183) (lf 11437260579666835849238))) (node (node (lf 47832446984211) (lf 139101174472877) (lf 15101296848) (lf 3473791)) (node (lf 7046897705) (lf 50033081294923) (lf 16175177905) (lf 131953610063926)) (node (lf 132503030833297) (lf 118211795902611) (lf 139104597409980) (lf 138554572243056)) (node (lf 66524279136281) (lf 136904298930377) (lf 3522881) (lf 66524279136281)))) (node (node (node (lf 110512261177481) (lf 136901614280857) (lf 68725987057749) (lf 3408225)) (node (lf 12550643859) (lf 96718788228421268019740704) (lf 1044962122311188646) (lf 95667712540696)) (node (lf 7315234859) (lf 44535523139655) (lf 2007157) (lf 131954281152576)) (node (lf 133603213598867) (lf 14295916693) (lf 3293443) (lf 133603213598867))) (node (node (lf 1433735) (lf 12685107371) (lf 139103322218701) (lf 3285391)) (node (lf 53328528777233) (lf 118211393167559) (lf 1117020816129196200) (lf 102265050841116)) (node (lf 1360121175547961386) (lf 53331750412305) (lf 1135043461982863540) (lf 131955757547606)) (node (lf 16443154611) (lf 14497276114) (lf 3260709) (lf 16443154611))) (node (node (lf 1466515) (lf 68723570810909) (lf 1843297) (lf 3424633)) (node (lf 100617059377319) (lf 7047028745) (lf 1892527) (lf 119858445107246)) (node (lf 62125695688721) (lf 132505178546321) (lf 136905573990584) (lf 138553498501216)) (node (lf 101167352135846) (lf 123709622509781) (lf 3211577) (lf 101167352135846))) (node (node (lf 48930482233367) (lf 7084401006900703232156) (lf 23757471843) (lf 85771570872336)) (node (lf 12416589993) (lf 5436448843) (lf 132506789224625) (lf 113262180548666)) (node (lf 132504104607889) (lf 133605092909203) (lf 1056863) (lf 132504104607889)) (node (lf 35737953443865) (lf 9150593986187843240136) (lf 3293509) (lf 35737953443865))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dfe0af81670db5 0x1dfc340815d0d0d 0x1dfe17482b28d03 0x1e063aa84a30eb9) (w 0x17da3c1c6710bd9 0x198432f45f78b56 0xaca2f8c5f10f0b 0xa1436b478787da)) (q (w 0x198431046d7850e 0x1e2e23787898cbe 0x16123c6c4a30a99 0x15422d6c5ad0cde) (w 0x187232fc5a50cbe 0x19c4337478f8ce2 0x1e4e2c2861d0f23 0x19c42f1479588de))) (q (q (w 0x1d8c1a586908bc7 0x18d62d386348f2f 0x16143c8c7910cb5 0x1e6e0f381e08f33) (w 0x1dfa3cec2eb0981 0x19c4320479f8616 0x196431c47a18cde 0x17f615584cb0bfa)) (q (w 0xa7a2d8c6270b61 0x106c367463982ba 0x19e42c246598e9a 0x1e9612586d28f47) (w 0x11ba3d3c24b0d9d 0x1b6a3d4c34b018a 0xa0c36c47ab8516 0x152c27846d9850e)))) (q (q (q (w 0x1eb60cf80048a97 0x74a2e7c6630b9d 0x93414c47af83e6 0x1ece0e285448f63) (w 0x1ed617082e90781 0x17b23dbc1b90341 0x16fc06547b98bc6 0x10c439147bb8b3a)) (q (w 0x15823dec7170e32 0x86c06947bf87de 0x1f0e11081690f83 0x187a3e2c3f908f1) (w 0x11e23e3c6690cd6 0xa0c14e47c986a2 0x1f3631386248f97 0x1f4623687cf8bea))) (q (q (w 0xaa2302c6470c09 0xd6c23c47d382f6 0x181e31386068fab 0x9cc06947d78b96) (w 0xa94095817b0fb3 0x16942ec47db8552 0x19a433585ee8b4b 0x184e33886128bb3)) (q (w 0x19ac2f247dd8c3a 0x1d1c2cc87168bcb 0x1f8630986668fbf 0xa023f1c0990009) (w 0xa9415487e58256 0xaac2d186008fcf 0xd3c15947e98b86 0x11e421f843b0fd7))))) (q (q (q (q (w 0x1faa3f7c4750fdb 0x19d42c247eb885e 0x10fc1a684768ceb 0x1fbc1fc83f30566) (w 0x10fc21d82b28fe3 0x15ec09782a68fe7 0x8843e047f584ee 0x1e1e1f187868f83)) (q (w 0x1cda3fbc37b0775 0x17223fcc45b08ba 0x17cc0a087fb8b4e 0x1c4c27086da8ffb) (w 0x20061a682b28fff 0x11d423b83f907e6 0x201605180049007 0x176a2eac6710ba9))) (q (q (w 0x1e7c20948078b52 0x1832404c43108ee 0x19c4304460d8cc2 0x150418885748c13) (w 0x191c33b480b8566 0x5042e4c5850b92 0x2036108808e8c8f 0xa9a2e6c5ab0b99)) (q (w 0x204613b880f82d2 0x19a2409c4370565 0x40c06948158cd6 0x1c640f9875c902f) (w 0x19942de48198de2 0x7822dec0cb0bbe 0x189423645df8432 0x5b406945a98b52)))) (q (q (q (w 0x206e0b480d28ccb 0x16fc0c7859d0ba1 0x16762fd82aa831f 0x170a2dfc277054d) (w 0x18042d1c0cb0b46 0x120d8c2ab0362 0x14c42af45c38142 0x206e0b6881a8ba3)) (q (w 0xa7240ec26501a5 0xa3436d481f8f9e 0x16f62de82068db7 0x76411b85e50bad) (w 0x208e29885169043 0x180a412c7fd0539 0xc94301c61d0ce2 0x20a61ad87f2904f))) (q (q (w 0x182c415c66b0c29 0x16342c387208c17 0x20be1b6840a905b 0x20c639a83510eed) (w 0x1c82419c5310ab5 0x1d7241ac58f0b2e 0x1c8241bc58f0b2a 0x1d7241cc7190b22)) (q (w 0x20e641c85990b26 0x16fe069881b0b7d 0x157c2b081c9102d 0x5d415348178256) (w 0x34c41ec2771077 0x1f6c1078209107f 0x206c0dd81de9083 0x2c4036484381ce)))))) (q (q (q (q (q (w 0x25c1d281c700b6 0x211610882a5101a 0x211e3b2836d0e91 0x2126126824b0da9) (w 0x161414e87830cdd 0x1c1c12586ca8f07 0x1b3412e87709097 0x213e251848c909b)) (q (w 0x16c1d480b300d9 0x214e0de806c90a3 0x21561f18377077d 0x1dd233cc6270cf1) (w 0x20de41b87590b22 0x215e13281910485 0x1d1a42cc5a70c89 0x216e364875f083a))) (q (q (w 0x217606680d10459 0x68a42fc15b053d 0x1942430c24300be 0x19c432646518cc2) (w 0x12338c5ed0c9b 0x176414d48638082 0x219633585d68bb3 0x154a433c1c10501)) (q (w 0x115c39648698cb6 0xa6c3dc823690d7 0x166e331859a90db 0x21be06580010b76) (w 0x1b2327c66b0c9d 0x25c1328871874a 0x8a439c2a5011e 0x7cc38e487585e2)))) (q (q (q (w 0x77243cc76f10ef 0x19b243dc0d50306 0x1484285465f8cbe 0x7c40f986b690fb) (w 0x5ec14082a290ff 0x220e06680cf1103 0x1d2a435c86b0ead 0x179a442c75708a6)) (q (w 0x36c24745ab8b56 0x221e0f9829e8bcf 0x21b22d3c5a70be5 0x15fe2c1857f0496) (w 0x15e22d3c5a70c89 0x191628f85f3848a 0x1502409c4351025 0x6fc2bc486d8746))) (q (q (w 0x105428f85789113 0xb2616480049117 0x15ec2ba81c90a81 0x223e0c58236911b) (w 0x68a448c20f0545 0x13f426a4893837e 0x22561d3857a89fb 0x1faa44bc5210e69)) (q (w 0x1fae23a8479085a 0x15244cc03f0009 0x9ac2bc489b85e2 0x1b940ad8694913b) (w 0x227e09c815d0dcb 0x1c82372c6810dc9 0xb8c16748a183ee 0x22961e183bf1147))))) (q (q (q (q (w 0x18ca453c0610009 0x6940f046338cc2 0x22ae21782b29153 0xaca456c3a10565) (w 0xf9415948af8746 0x4ac13f48b187be 0x22d61fb82b29167 0x8ba30ac8650c29)) (q (w 0xe6c1594865819a 0x15840e28542916f 0x10b445548b98ab6 0x22f61e985509177) (w 0x15e445fc13309a9 0x1582461c5751183 0x12f2462c1e70942 0x231e2ad855f020e))) (q (q (w 0x2002464c1030ac1 0x3ec0764801869e 0x794466c1e11197 0xd3c1a688b6919f) (w 0x11e419483ba91a3 0x234e22d874a8653 0x235615481c1054d 0x235e06780d10302)) (q (w 0x17ea469c8d30e59 0x166e15580010b36 0x1edc0d081bb0549 0x236626f84808bf7) (w 0x236e0c2818910dd 0x23762b981c90a89 0x235c0dd88d90a2d 0xcbc45383c291bf)))) (q (q (q (w 0x52c15348e191a6 0xa9407f822c8297 0x4ac15448e3854e 0x2396471828110ba) (w 0x2382473c35b0565 0x6940f248e1900a 0xd5446b880b11ca 0xdec20884771162)) (q (w 0xf9c1cc80a5013a 0x2d2405c3e507d2 0x202c46948e584ea 0xfc00880370786) (w 0x10400983c10006 0x66c0f2480b91c2 0x11e4187847491c3 0xab4158840311d3))) (q (q (w 0x1c9c22c872491d7 0x202c39e47f98ff2 0x23be22c874a91db 0x1cb2476c0a311da) (w 0x1fa406548f188ba 0x205e40b82a48fd3 0x23ce154812b0549 0x1cf247ac4d70901)) (q (w 0x202e40588f191e2 0x23de23b82e908e9 0x15d247cc2450af5 0x13d415988fb8746) (w 0x218c40548fd86aa 0x56c36e480b91da 0x1b7637284d90d12 0xaca476c0db0d5d))))))) (q (q (q (q (q (q (w 0xb8c166401f803e 0x23fe40f846a859b 0x113622682b1089d 0x1922227c34b08dd) (w 0xdec1df46498c4e 0x240e3c383c09203 0x157a482c3a70a29 0xefa483c55b020e)) (q (w 0x32a484c3c305c6 0x82440d418f831e 0x24361ab84769217 0x1e462c287910aa1) (w 0x1e4c235490f8a42 0x244641586728f27 0x62c205861503a9 0x166a30ac28906da))) (q (q (w 0xefa489c2f705f2 0x4cc2ba491587ce 0xbee17d8412922f 0x24660df85110a81) (w 0xdbe1b783670b35 0x166e1fc83f30565 0x239a45ac3f11169 0x72412148e786aa)) (q (w 0x1e2c2a9491b837e 0x923c5c4a307ba 0xf0a012c0550016 0x1f74235491d858e) (w 0x192431247dd8816 0x19260cd85168c4b 0x11ba403c8070c1d 0x9e4152491f8672)))) (q (q (q (w 0x161433c860e9243 0x248e33985848cf3 0x1e4a492c4270f25 0x19ac33949278832) (w 0x15ac334c5850cd2 0x180630082aa8ce7 0x19be337878f08d1 0x19ea307c6270c1d)) (q (w 0x161411d878f8b56 0x17762fc85dc8477 0x24a62c281d50cf6 0x1e4a495c07503ee) (w 0x95411b492d818e 0x24c608382a8925f 0xeea499c00b0121 0xcf42774935859e))) (q (q (w 0x24e61f38472926f 0x24ee18a831108e5 0x12223d0c7a10b09 0x83c0ef44898946) (w 0x24fe1ce855a927b 0x12f24a0c5310ae9 0x147c2b740fd81fa 0xaae2ff82aa9287)) (q (w 0x145428e81bf0a89 0x48e09185fc8bff 0x12337c66f0b09 0xfd42af4945806e) (w 0x18663138618928f 0x15d23c7c78f0b09 0xf7c1df4949886a 0x15fe05c857e9297))))) (q (q (q (q (w 0x15d23c7c78f046d 0x253e29b894d8876 0x24462c289110815 0x254623b83a108f1) (w 0x15d24a9c1070545 0xad419249558fe6 0x2566109855e92af 0x1b92429c05d10a5)) (q (w 0xe9c46e46e5851e 0x1e362c7878c91bb 0x1ea236ec28f0db9 0xa0c3d847a98b2a) (w 0x1ebe14287ae8f63 0x210a227c595089d 0xa2441048438542 0x23f623888fc9043))) (q (q (w 0x249a47fc59911fd 0x114c3ee492788a6 0x1e2e2c8878a8fbb 0x22cfc59f0001) (w 0x16ec06540018b42 0x32e2e080ca8b43 0x16120dbc5d3036d 0x19dc2c245bb8cf6)) (q (w 0x6de33581b68b0b 0x16da2dac6610b69 0x189c2dc45b78c4e 0x16ce2fc85b28b73) (w 0x17122e0c6630c55 0x18fc31645c58cc6 0x16be30d85ae8ba7 0xaaa2cfc61b0b3d)))) (q (q (q (w 0x17ac2f042ab8c36 0x62f580008bc3 0x13f22f5c39d1231 0x16343d844fd8622) (w 0x186e1ad88fc8bf3 0x1852313c58b124d 0x72446f461588b2 0xf441e482aa8c57)) (q (w 0x18be317847e8c5b 0x13b42b682910a9d 0x16b442c88150cb6 0xa6a31fc5851246) (w 0x12a43f446618496 0xc4674663894e 0x19de2d685ec8cd7 0x241233dc5a709dd))) (q (q (w 0xe7428e47b18736 0x23044a648df8a2e 0x23f612d85a29183 0xa9a166c0130599) (w 0x18c1c2490584ea 0x249e00086309233 0xa724a6c4411219 0x19dc14f467b8cf6)) (q (w 0xa7c2f8855292b7 0x25760ba80d28be3 0x60c4afc3650a31 0x258e00180a692c3) (w 0x1e6a4b2c19d03c1 0x9ac2bd479b8306 0xc2e185841292cf 0xf0a4b4c37f0785)))))) (q (q (q (q (q (w 0xdc4489496b8596 0x25b62fb829a86e3 0xa923f0c7e10815 0x88c069496f83ce) (w 0x19dc14d4971843a 0x9543f0856e92e7 0x24bc282840a8fc3 0x5ec06949758ade)) (q (w 0x25e613282a912ef 0x25ee15d82b71225 0x18ea4bec20f01a5 0x494264c4c90556) (w 0x249e493847c8c77 0x20415481510095 0x10743f0497f83ce 0x260613880d28fc3))) (q (q (w 0x260e26384c50fd1 0x1524154815109e1 0x4ac0c0498583ce 0x154a4c3c2a9054a) (w 0x1534320865b130a 0x99c15349858cb6 0x24fa4c5c1751313 0x14ec46144f989f2)) (q (w 0x263629d8574927f 0x25d24c7c51f0abd 0x169c2784975883a 0x83c0c04991853e) (w 0x19ae031866a9327 0x6024cac2b50785 0xa94154812b0202 0xf0a4cbc8450422)))) (q (q (q (w 0x30447f49998026 0x267609580d29337 0xaca4cfc33d0cdd 0x23ea4d0c445088e) (w 0xa6a47dc88d0742 0xd9420549a3818e 0x269e0bf82a6934b 0x26a629b83750a29)) (q (w 0x34a4d5c5390a2d 0x5e406949ad81f2 0x13c41848122935f 0xf02091c4a309d6) (w 0x168c31b49b1856a 0x15bc3e3846a8c6f 0x26ce07481e48f8f 0x266a4dac7b303c1))) (q (q (w 0xb2c1e0499b8496 0x26e62f6829e936f 0x7821c3c061070d 0x239c23b49bb80be) (w 0x93433b87ca937b 0x270615c83b2937f 0x13aa4e1c1270229 0x11d219ac335098a)) (q (w 0xf02275c9bd07be 0xd9428542c18582 0xaee15d8912938b 0x34a0efc19b03bd) (w 0x191414d49c784de 0x5fc15449c98f22 0x273616183c09397 0xa8a2d4c5a90f45))))) (q (q (q (q (w 0x13342ba49cf8426 0x78c0dc81a493a3 0x275607489d383ca 0x79c4ebc3c50abd) (w 0x255e4ab83c093b3 0xf861f583e10565 0xfd61fe83f50565 0x1dfa4edc2250551)) (q (w 0x104a3bfc3a1061e 0x93414d4387870e 0x277e12687ca93bb 0x278629e820d0ab9) (w 0x278e15782eb1171 0x150a4f2c19903c9 0x9f42bd49e78392 0x27ae10b856093d3))) (q (q (w 0x27b625e80cf0a85 0x244a1b4c36906e1 0x27021b8c2b700ee 0x15ba33cc67906da) (w 0x5dc28045d98bb2 0x11b2268c4d11383 0xc3420949ef8c4a 0x10dc4a0430d862a)) (q (w 0x27ce09680b493e3 0xc361bd830d07c1 0x27d629a81970a31 0xc361f0830d13e1) (w 0x25024f8c4cf0aed 0xde440982b3099a 0x145448c851693ef 0x27e613382a29233)))) (q (q (q (w 0x25d24fdc19b03c1 0x40c25e497584aa 0x12e425880ec93fb 0x24fe49f82b293ff) (w 0x2636409898d0565 0x28061a580bf08d9 0x15ba501c51f0ac5 0x1e242354a058a42)) (q (w 0x1f6613b87d88f13 0x168a503c2af0895 0xa92504c16102ca 0x8941524a0b8426) (w 0x1e8c30c840c941b 0x28461bf83be941f 0x284e1ba85330a29 0x285615682b107fd))) (q (q (w 0x11ba50bc1bb0341 0x13c0114a19879a 0x28761cc83889437 0x223250fc0611239) (w 0x3aa510c2b1099a 0xc4445f40eb81f2 0x135245fc5790aea 0x18942784a238562)) (q (w 0x289e1a5844f144b 0xed2514c27501a5 0xdb41d94a2b86da 0x28be3ec82a4945b) (w 0xaca518c53d0abd 0x1dfc2ad4a33874e 0xfdc3f94a358aea 0x15e251bc47908ee)))))))) (q (q (q (q (q (q (q (w 0x5d44bb4a398a72 0x28f62d582389477 0x22d230ac0750c29 0x88c2b04a3f869a) (w 0x290e09785769483 0x157c15283a713cd 0x150e1d1854293cf 0x2fc3e34a458aba)) (q (w 0x73c0c647c7884e 0x11f4283850906d6 0x168c2d086310b9e 0x197c2b7418d9306) (w 0x260a0e7c5810a42 0x6321b5c5290a4e 0x97c12a84ad0956 0x15442a6878d04c2))) (q (q (w 0x1604290856f0ad6 0x187c40a861d0c9a 0x261a0c6c6210f0a 0x97e04b8101009e) (w 0x9862b7836b0ae1 0x48418383950361 0x2b605780ad01ea 0x11a2057c2030df1)) (q (w 0x1f444ef4121904e 0x97437d41b18832 0xe5612a8570860f 0x173e25584ad1305) (w 0x197e0fd82590535 0x96414d81b30add 0x110421e82b28df7 0x209e20d899a8fa3)))) (q (q (q (w 0x266e0a981570195 0x110421f83070d79 0x440a380ea860f 0xe8c1cc851481d7) (w 0x29261cc8384948f 0x22aa525c1bb0af1 0x65c12148ab8742 0x293e1a98476949b)) (q (w 0x2602528c2210551 0x86c152498184ea 0x241252ac27114a7 0x9c41524a5782e6) (w 0x57425185f094b3 0x42417980248be3 0x99c40e42f380aa 0x296e02f8242903b))) (q (q (w 0x22e645c89ed118d 0x4fa4f6c4810a39 0x28741e04a5d8b9a 0x14540df81a094bf) (w 0x4a40694a618a3a 0x29961be88a494c7 0xdec28a81bf0a39 0x299c0d0851c94cf)) (q (w 0x2f43e54a6986f6 0x8240d247cb8496 0x218a535c1e503c6 0x21ac4428a6d8146) (w 0x33c07d88a890d7 0x112a442c9d301da 0x22a62bc8577062a 0x1a12537c517047a))))) (q (q (q (q (w 0x62c2854a7182be 0x17162e285a094e7 0x4f253ac64f0a15 0x62c0e9413d8b9a) (w 0xbbc17283c094ef 0xefc00988a285cb 0x444e948a38786 0xf144d84a79910a)) (q (w 0x56c126829c9363 0x29f6087886e94f7 0x36c3aa4a7f821a 0x2a0e08189869503) (w 0x34a542c4d30af5 0x28fc23b4a878266 0x2a2e28184829513 0xa6014802b10dd))) (q (q (w 0xc92015c5310c91 0xd042784a8d8572 0x1b5c36d86ea951f 0x1b6e54086f08daf) (w 0x259a540c25d0d91 0x1bd24b3c4c3082a 0xa243844a918422 0xdb43ee4a919522)) (q (w 0x86c4c480d29527 0x1f0e3e18a910442 0x2626371828d0de9 0xe223e1c2110f86) (w 0x1c72548c4110736 0x237c3d947c38f86 0x1e242a84a958a2e 0x4402180ec8f13)))) (q (q (q (w 0x1eae3d586fc952f 0x2a6638d82b90e29 0x90a3f0c36d0fc1 0x9bc4304a9b8382) (w 0x2a7e1cd8384953b 0x79244ac8950a81 0x120c24f4aa180be 0x2a6e0dc8a9a9547)) (q (w 0x1cba29fc8950a7d 0x1b5244ac33f0696 0x1c22552c4190836 0x13c2553c0050142) (w 0xd2c064841b13de 0x1a1435f87030946 0x28c387870b0e0e 0x160c2c080a10132))) (q (q (w 0x2a9a4f7c0050506 0x2a9e3e18283007e 0x1b8a554c96b1145 0x2a9c3e18aab850e) (w 0x1400881e48f87 0x29a120c0a10482 0x247454b4aa786f6 0x1aec05d869e923b)) (q (w 0x1a8c05d86be952f 0x247424e88a2955b 0xf0c02f81e501f6 0x1a7248ec00500c2) (w 0x1aaa557c6d307ba 0x1eaa558c75107ba 0xb9425f46d98db2 0x1e2e1a5878a8f57)))))) (q (q (q (q (q (w 0x41c17284d70981 0xb2c0f28513093e 0xc4ea80e912d6 0x3940dc81e49567) (w 0x8be3e186d9045e 0x83c55ac03f0db1 0x1e2e062878a956f 0x138a482c90501a5)) (q (w 0x29c48280d302ea 0x10401f8aa906f6 0x824559800314d6 0x4448e8ab7045e) (w 0x155c28a422f923a 0x84c55a4a6b877e 0x1bd2117c91d045e 0x8bc38482898512))) (q (q (w 0x1c1420d86be845f 0x11dc18980b4923b 0xdfc45243138882 0x2ad605088989567) (w 0xa1438e4ab7845e 0x79255dc6f51573 0x2aac38e4abd81ca 0x2aa255fcab71557)) (q (w 0x297e020801314be 0x1c72560c0a5000a 0x8740694ac3850e 0x2afc1098988958b) (w 0x8240694ac7956e 0x1202565c20f1593 0x66c4708a9501d2 0x1b1c2138752959b)))) (q (q (q (w 0x225c3984aa5954a 0x198e3318768912f 0x1a5a567c5210ed9 0x1e22568c69b0a42) (w 0x15da569c5830b02 0x8b40c081c509ee 0xe641c488e110ba 0x4405283c30782)) (q (w 0x3fc05080370026 0x1f0c13582a7000a 0x2845638abf156e 0x2b3450e4ad5845e) (w 0x2a6c47183c30782 0x2845638abf0f86 0x8bc052801315aa 0x2b1e4e182a68f87))) (q (q (w 0x1f0e55f8ab70f86 0x1f0c11e81e51311 0x1f0e1178ab70022 0x11d455bc8e908a1) (w 0x2b3652385fe957f 0x8be11787c30b85 0x3fc3e1c12701a5 0x2b5e298857695ab)) (q (w 0x6404b8871011d 0x2b6613282a490e3 0xdbe17c82f706dd 0x15e42bb831509a9) (w 0x2b76136824295b7 0x257a56fc101011d 0x22644c4495f8a3e 0xab4157845095c3))))) (q (q (q (q (w 0x216e552885a95c7 0x2b82572cae311ed 0x88c1544ae18142 0xd5c1ae82b295cf) (w 0x1fcc409844a95d3 0x2bae1d389a1061e 0x15742af82ef01f9 0xb74004801681fb)) (q (w 0x242d780ca8013 0x26024804b023a 0x13b200bc33d08d9 0x5f406940498946) (w 0x47625b85008097 0x5f62bb8aeb0af5 0xb7628084d7097d 0xaca2d7c8e708e5))) (q (q (w 0xc1674aeb86be 0x15e2576c3890782 0xbbc2604aef84f6 0x41e2ac810715e3) (w 0xaca3ebc7d70281 0x9f42be4af38966 0x7c44ad4af59342 0x283a57bc0c70b32)) (q (w 0xf4c3514a0f8516 0x203c0694af98e1e 0x88c10e8afb9302 0x78c0a382a895fb) (w 0x2bfe1098560828f 0x2c061e683d30d59 0x2c0435b83cf0eb9 0x1ce41ee86a89603)))) (q (q (q (w 0x2c1610782a89607 0xbac5194b0782da 0x158423c88e908ea 0xd8a584c55f1467) (w 0x1d0a585c2af0562 0x1ac2580cb011606 0x2c0e39e8757079e 0xa8a586c27701a5)) (q (w 0x15f2587c16904ee 0x2c46158843b09aa 0x1f52589c5cf09dd 0x1e3258ac2ad0b36) (w 0x5cc4d74b178f32 0x11dc1ef88009633 0x2c7645884789637 0x22aa589cb1309e1))) (q (q (w 0x4bc27e4b1f87ca 0x202e405886a89fb 0x2522548c0611521 0x16344ef49498a6e) (w 0x13461ac84d093bf 0x28aa502c5871409 0x161c32f4a2b88b2 0x5e2ca80168cbf)) (q (w 0x27524d1c5991345 0x116c33c49d58006 0x209e14188268cf3 0x21c253dc28714f5) (w 0x163c58b4871819e 0x243e2c3890e962f 0x17624cfc595133d 0x114c0d845d98b1a))))))) (q (q (q (q (q (q (w 0x1bee2c686fa8363 0x26fa3e3c58b0f8d 0xa1457b42838506 0x17c614385f0937f) (w 0x25fa496c5991259 0x163c4c2407d80fa 0x18fe2c3863e92ff 0x28b219ac5890669)) (q (w 0x115c00b498588b2 0x209e2298826802f 0x21c2516c58d14f5 0x115c4cf48718006) (w 0x6c62cc81b0933f 0x17c2141c58d0505 0x163c09145f18b2e 0x29ee12587828247))) (q (q (w 0x115415c833f0649 0x9ac132854495ef 0x27e642e89f89643 0x2c8e46f85450a2d) (w 0x2812592c0e513a5 0x5b44c04b27883a 0x2a4a594c2a9054a 0xcfc34d4a938836)) (q (w 0xcfc3614b2b8e6a 0xae42464b2d8cfe 0x2cc60dd81e0965f 0xaa415382751595) (w 0x69400180ec9667 0x2cde26d86e2966b 0x3f2167c2cf0781 0x1b0207ec1e301ce)))) (q (q (q (w 0x2a8444c4b398176 0x128c3be42898512 0x53c1444b3b8ed2 0x11dc45684788513) (w 0x26ec0024b3d91d6 0x2d0620d868c967f 0x1f1e12a85210f8d 0xac41cd836308e5)) (q (w 0xa243714b43855e 0xa402642898516 0x13631b84ae8053 0x12145ca5901a5) (w 0x1ca2072c1e301ca 0x2812257c68f0682 0x128c3bc463784aa 0x128c3b747658eca))) (q (q (w 0x28ac39c4b458ec2 0x1d125a3c75b0e8e 0x7825a4c7410a42 0xe741df4b4b845e) (w 0x2d3e1448708969b 0x2d46068811510ad 0x2a52448c17b1121 0x133c2bd4b538336)) (q (w 0x133c29f89f096ab 0xf742138ad293e3 0x2d5e22088b095a7 0x2b2a1a4c3491305) (w 0xaa4153898384ce 0x1db4290876e96b3 0x2d760c880d296b7 0x2d7e3bb85210ee5))))) (q (q (q (q (w 0x2d86369841d0ea1 0x99442b81450545 0x17a63dd85e8828b 0x1eee111816d0545) (w 0x34a42bc37b0a29 0x16045004b6396a2 0x9944d74a018b06 0x26be15282a904ce)) (q (w 0x157a5b2c0e103b9 0x66c12149439286 0x2da60938aca96cf 0x2dae0708b5d03c1) (w 0x15da5b6ca090c01 0x2a442bc453f8a7e 0xb8c45645eb8bd6 0x15025b7c3bf0786))) (q (q (w 0x288e56d853f1446 0x2dc629d83a10abd 0x15825b9c01103c5 0x34a5bac2eb05d2) (w 0x2dcc0024b7781c6 0x288c097853e96f3 0x1494040802896f7 0x16cc3c2854d0aa6)) (q (w 0xa6278864b0c86 0x2062c386691409 0x199c205895f0add 0x16ce3d185ad0c32) (w 0x982321ca4515fd 0x150c2b0464b8cce 0x150e11184b50aba 0x257e1548101012d)))) (q (q (q (w 0x752522c2230ab9 0x291456241d58316 0x8a42af4a458aba 0x2bfe3fe8298958b) (w 0x15e25bec0610a31 0xf1c3f44917922e 0x2dfe298855c8fd3 0x28bc5c0c17b15cd)) (q (w 0x2e0e1358242945f 0xefa517c971145d 0x20f451748b7916e 0x2fc05d867c945f) (w 0x16443ca4b858d9a 0x29de1448a76970f 0x16ea5c4c2730549 0x36c3b3413d827a))) (q (q (w 0xba43fb4b8b8df2 0x16242c24b8d85c2 0xa243c74b8f8512 0x2e460cb89aa8f1f) (w 0xa725c9c3a30f65 0x6240ec4b9582ba 0x3c40d980ca972f 0x6ce25a8a4081e3)) (q (w 0x2c22539c36d14e5 0x147c4eb4b0987f6 0xbb4028802293af 0xc9415c876080a3) (w 0x227c340871e9733 0x227e06d87608d03 0x1c725cdc1410dea 0x1dd25cec7710bf2)))))) (q (q (q (q (q (w 0x256a5cfc5970b26 0x5bc153495b83e6 0x2e8e0cd85189743 0xa9a5d2c3a30805) (w 0x3444324ba782e6 0x16d62da862090cb 0xaaa310c7990a9d 0x96447e4799883e)) (q (w 0x108c20f860091fb 0x247e1ec891e9753 0x78a3ccc4230f31 0x3dc0264bab81d2) (w 0x7d40f685a2809b 0x17f618485fc975b 0x157a5d7c41908d9 0x28f42dd4bb187f6))) (q (q (w 0x2ece1a98478947b 0x2ed623a843d15d1 0xe125dbc167151d 0x16a246fc51d11be) (w 0x2ee63628427067e 0x2eba3ccc7990195 0x16a25d7c5890696 0x21ac39c834b084e)) (q (w 0x2ba423c47398b12 0x23c00688749777 0x360e081c70126 0x16b25dec82b1349) (w 0xc442cd4bbf8512 0x2f0e25a84809783 0x14ba5e2c41b0815 0x147c4e243918722)))) (q (q (q (w 0x26f41f884748a5f 0xe961d280b4938b 0x2ba2447c289111d 0x2f1e23a847707e6) (w 0x223a5e4c5310af1 0x15f25e5c5ed0bc6 0x16a25e6c47709fa 0x2ec25e7c2890836)) (q (w 0xbcc2804a339466 0x7d406b81d285e7 0x2f4621788b483eb 0x236a245c47f0915) (w 0x43408780d901ae 0x2f561ec846897a7 0x34c5ebc21d0549 0x2f6e45a87d497b3))) (q (q (w 0x22d25eec8b508f1 0x2f7e23b84790882 0x2f862d085c108f9 0x11f428483910a19) (w 0x16842d185c10cae 0x168603181a08723 0x11da5f1c5370af1 0x2f0447d4be586c2)) (q (w 0x2f06218847708ea 0x2ec25f3c7f308e9 0x155c23a4be9844a 0x2fb613981a097d7) (w 0x782575c35915d5 0xbbc4fe4bef832a 0x26824fec5d116fe 0x17445bf8bc905de))))) (q (q (q (q (w 0x12f4177855e97e3 0x26aa4f0c9e10a7a 0xe4c2964bf3832a 0xa0a5fac54f0aa6) (w 0x37c0f14bf782ba 0x2fee45a847497f3 0x2ff623b8bd108f1 0x7725ffc35d0fe5)) (q (w 0x360dd80cf001a 0x1af2600c21303c1 0x10643a84c0383e6 0x2c8c3b64c058efa) (w 0xf3419f8732980f 0x1fa2604c46b08da 0x58c14f47e98796 0x1322605c1ef02c7))) (q (q (w 0x17a413144c986ce 0x17a61a5877684c7 0x179a606c25d0d85 0x97436645e78572) (w 0x11ac1e68698981f 0x2cb450c4c099812 0x2cac50c4c118da6 0x302460884270efa)) (q (w 0x302629a80d29433 0x1a4244ac8950d25 0x6345004c11867e 0x7cc3b74a01884e) (w 0x305619f87269827 0x305e235846f0832 0x15741d082ef0801 0x7c433e4c198abe)))) (q (q (q (w 0x2bc3504c1b8d06 0x228435240af90fe 0x1d435846a190fe 0x22860f886b090ff) (w 0x1a7a60ec33f0d19 0x1e0a34fc6a5050e 0x14c43b64c1f82ba 0x14f410f855e9843)) (q (w 0x309629889189847 0x309e298890701a5 0x15ea3d0c7a109e1 0x30a64d082b3099a) (w 0x2d52323c0db0c8d 0x7cc3414b5584de 0xa6c0ad8c2b8d32 0x57449b4c2d853a))) (q (q (w 0x24dc3128016926f 0xcf451280168c4b 0x1a6c20c868c944b 0x1b3c12e8776985f) (w 0x5c3e786389863 0x109421086009867 0x30de12b85a2986b 0x158261cc24d0ee1)) (q (w 0x16643ab4c3b83ce 0x30fe12586cc987b 0x1f5e06d87d71519 0x1a4a5f8cbf10ed9) (w 0x60c3c74c4182b6 0x31165f780d29887 0x78a071c0e303c5 0x50414f80d503ce))))))))) (q (q (q (q (q (q (q (q (w 0x12c62588560988f 0x15ac2b783050c75 0x20ac17f840c8ad7 0xbfe20b89230b52) (w 0x105e14d86391861 0x18ee369825d0ef9 0x23a624c245026d 0x12e43df4c4b80ce)) (q (w 0x5744ad47bf844e 0x43446d4c4d8b26 0x307e2cb8c1e91b7 0x19fa627c18b0f1d) (w 0x2f52628c0c10192 0xda42054bd58672 0x5743b54c53881a 0x315e06d8b2e98ab))) (q (q (w 0x31661d083a90121 0x1cca601cc030da5 0x157262dc6ed03e6 0x1e4a62ec227096a) (w 0xa1c4124c5f8182 0x318606086c2904b 0x14360c5836d0a19 0x29ee2cc80c114f5)) (q (w 0x1dc4631c4190e95 0x145c03187b698cb 0x14d42ae4c678a2a 0x31ae20d86c098d3) (w 0x31b613589771445 0xa9a637c27713e1 0x2ee43a24c719632 0x28bc3b74bb98d16)))) (q (q (q (w 0x162c639c7710ed6 0x25741534c758b22 0x88410d883e98ef 0x2bdc34947db8fb6) (w 0x2bdc342483f8ec2 0x20fc3964c798e0e 0x31ee3fa80d2907f 0x2b6a63ec5910edd)) (q (w 0x31ca63fc0d104e6 0x57c3494c818b22 0x72428b4c838ed6 0x321e05f8692990b) (w 0x78a644c27314a5 0x3440c04c8b81f2 0x29c43854c8d819e 0x323e2ca876a94e3))) (q (q (w 0x1e52648c267174d 0x1ce43454c938696 0x1ce636287450e7e 0x25da64ac9810549) (w 0x1c7a4bbc2a904ea 0x1cca64bc6b3018e 0x1c3a64cc6a707ba 0xf7433e4c9b87ba)) (q (w 0x11b464c833f0d32 0x8345184c9988d6 0x2e261048b889463 0x1c2264ec20f0549) (w 0x1a2a64fcc9d04d6 0x2e9a650c6a9018a 0x32960698ca384ee 0x329e35c83dd0ef9))))) (q (q (q (q (w 0x1cd264dcc9b0d45 0x2caa654c6c3084e 0x32ae237846b0832 0x32b63bb84270d9d) (w 0x32ac64c8419194d 0x32be0bc8ae69957 0x3e408181df0c85 0x31da658c20f019e)) (q (w 0x325463bc2091302 0x1f4e10787d29967 0x1b0a65ac2450549 0x1ae265bc6a70176) (w 0x30bc06286ab0832 0x117c58088950cde 0x1acc05d86ce9973 0x32f665b899f1977))) (q (q (w 0x1d3a65fc81d0549 0x1b1c3a9874d031a 0x2d242b7418d8ea2 0x1b325a4c7450e86) (w 0x12ec2004cc1920a 0x10065bf85d1148e 0x229225dc0d118dd 0x31be0f183c3002a)) (q (w 0xefa24ec49d0785 0x1e523d9c7b30746 0x12540f14cc3867a 0x1d4c5588c16892b) (w 0x2ac664c8cab185e 0x17a260bc3a30a35 0x11bc2358c2f18c6 0x318e52b80d28bd3)))) (q (q (q (w 0x2d4c655c4990901 0x66c0f088e10426 0x1ddc4878772998b 0x1cc44878734998f) (w 0x331c3ba4cc98e66 0x1a54568878c998f 0x331a3cbc6990f2e 0x138a665ccc9067a)) (q (w 0xb1c1e04ccd8272 0x14043da817c999f 0x34c13b84cf02ea 0x28bc3d588f517e6) (w 0x16b443447ab89ae 0x125624a8b7e90d3 0xb8c24b89a90809 0x2b6a668c3bf0786))) (q (q (w 0xb8c2024a439486 0x21a2669c3bf0786 0x1e2c3424cd58946 0x1e2e38787070e16) (w 0x1504269839d05f5 0x222266bc5790af6 0x1c0a444c1a504e6 0x2d342a0491d923a)) (q (w 0x2dbc2bc4b4d90da 0x29545144cd9969a 0x295609781809453 0x1dbc34987c70d99) (w 0x1f1e3b887090eda 0x273e64681c9139d 0x128c1a5815f09e1 0x1e8625187a099b7)))))) (q (q (q (q (q (w 0x2cd60f08b3503c5 0x34a66ec15f144d 0x32c613282671962 0x187450c8bb90e49) (w 0xd2c6564bb98b5a 0x196c3c987950f2e 0xf3439c47978b5a 0x1ce62a3845f0f2e)) (q (w 0x117c42d8b010f25 0x29644bb82a48f2f 0x78c5b980ec92ef 0x32b626b813916e7) (w 0x65465680cd1101 0x1f1a0cac97703c2 0x5ec59a47c79602 0x2cb2440ca590552))) (q (q (w 0x1e4c3ca8b2b084e 0x6fc27d855c92ef 0x220c59a81bb0546 0x13ee09c888103c2) (w 0x32646538427155d 0x16b430e8b8512ee 0x13ec5a784d91107 0x135c0ca81391102)) (q (w 0x1acc1e7873e832b 0x19fc1a586ce89f7 0x225465c87949103 0xaa4645898692ef) (w 0x65609c81951657 0x31e63808c790dfd 0x322e35183cf0e01 0x32663ca89251101)))) (q (q (q (w 0x326434d8c930eed 0x1a741e786c49927 0x117c5808c929933 0x273c2ae4cad970a) (w 0x33743bb49cf8c86 0x2d6c2b74cb98d36 0x1ddc59d8cb896b7 0x337e4b28b789973)) (q (w 0x338622f885b133d 0x32ec67084dd196d 0x2d3c22f8b010f2e 0x33865d580048f2f) (w 0x654671c0991289 0x5cc598828099cb 0x65467282a50552 0x32f665e8792832b))) (q (q (w 0x2de2672c09916f1 0x343f24ce79376 0x1f9667282a50552 0x1f94672c037167d) (w 0x20fc6504195832a 0x16b4302861d1562 0x84426b8b4f0b0a 0x1f8c04e80410426)) (q (w 0x2d3c4bb47e5832a 0x84422f8b010fca 0x1f8c04e80410426 0x27cc15347e5832a) (w 0xab422480d304ea 0x26641ba840500d6 0x82422f87e50782 0x26410782130422))))) (q (q (q (q (w 0x6543f18013013a 0x1e2e3c586a2880b 0x2e1438482891925 0x84422f8b01080a) (w 0x305a3f2c1950426 0x20fe1e18cd30936 0x120442b837b0f65 0x25de289849e8f67)) (q (w 0x1c0463c86031431 0x1f924f9cbb90512 0x287c00247e589ae 0x2a9c4b54ab1808a) (w 0x4e43f28ab10006 0x13644f947e5880a 0x3b455049f3970a 0x1ecc05340ed8006))) (q (q (w 0x84c10889f30f67 0x83c3f280ed080a 0x26624f9c139032a 0x29c0028bb986f6) (w 0x27cc3c58289195a 0x4e420287e501da 0x83c109821103ce 0xdc4024405832a)) (q (w 0x1e2c10887968f17 0x84c26b840519c6 0x20fc5504797832a 0x25140ce837f1422) (w 0x84c108845f0f2e 0x21a23cbc405032a 0x3b400247e58512 0x101401b8797107f)))) (q (q (q (w 0x10160ca820f0272 0x1c3c35f852115a5 0xa2435187110e1a 0x1f1e22f87c68f2f) (w 0x31da41dc2751075 0x10143e349f3841e 0x27cc0ca82110426 0x10144ea8ab1032a)) (q (w 0x1e5c64947c78272 0x2c043e387e3170a 0x117c09c89d51562 0x654109821103ce) (w 0x3b453c47c7880a 0x83c09c87c713e7 0x1e5a3e3c405032a 0x20fa3cbc289155a))) (q (q (w 0x654107813909ae 0x32f241fc7c7006e 0x1e5c051885b007a 0x79c3e3883f19c6) (w 0x84c108845f1602 0xdc0028405032a 0x332c0904aad8f8e 0xefc15a83c51992)) (q (w 0x27cc0308a1f0786 0x2ab44a280a310b6 0x1f1c41f8ce30f2e 0x844109820f080a) (w 0x117c09c819503ce 0x14600580508243 0x8da0cac1390d01 0xa2411c42378512))))))) (q (q (q (q (q (q (w 0x8d614482348473 0x2a32202c289125d 0x165c5db468188ba 0x20fe2298bc48f8f) (w 0x150a25dca2f0975 0x8844af4543819e 0x18e62cb8638925f 0x12248fc457123d)) (q (w 0x114c5d740498b1e 0x217e143885e88a7 0x2f524afc2851815 0x163c66d4a1f8b22) (w 0x230621d88c0951b 0x27c2556c1c11661 0xe645a149f181a2 0x2d0e0cf8b7c95a7))) (q (q (w 0x191a006c1c10019 0xa346264647851a 0x8ee144823a96fb 0x2bfa5cdc2891735) (w 0x16545134aff850e 0x116622c8b98944f 0x30ca4adc28512b5 0xa2451e4b998b32)) (q (w 0x190e1098642947b 0x28624bac28912e9 0x161c589445588aa 0x75614481d49433) (w 0x247a31cc2870c71 0xa340fa491f8b22 0x115e22b8a1e83eb 0x278a460c5371181)))) (q (q (q (w 0x165451249e385d2 0x24de2cb8936943f 0x256a0a2c2090289 0x165c312495b8b26) (w 0x28961438b988c4b 0x314a3ebc28d0fad 0x163c014445b88b6 0xc5418785008053)) (q (w 0x262c4bc82a49627 0x4844bcc98b1596 0x2b060508ac09733 0x1cbc39588970f19) (w 0x1dc4500876c912f 0x1a4c3b5876f0d9a 0x2ebe22f8b011926 0x1dd439f8b5f1179))) (q (q (w 0x2a343bc473f8d66 0x211c1b686970ee6 0x216c649818d0e7a 0x2c042f4862310b2) (w 0x6343ee8ce108be 0x2e645808c930bd2 0x2d6a0c6c45f10b6 0x33845cc8cb9196a)) (q (w 0x2e642f4861f102a 0x122f4c45f10b6 0x17a41e280970016 0x63609080a1031a) (w 0x284002800b10e5 0x26c052818d170a 0x2a0c154418d8242 0x2e6409c818d139e))))) (q (q (q (q (w 0x17a601b85c2831b 0x4844fd8121031a 0x26c5c28bae831b 0x63410882131732) (w 0x187e09085e90242 0x99c5b38127054d 0x4840c6861f1596 0x6345608120831b)) (q (w 0x31b2090c121198a 0x9ac5a8853f025e 0x22041a58b40831b 0x187e3c987950cb2) (w 0x9ac1538a0b0319 0x2dea0c6c1210272 0x128c5134623991a 0x1c1c387868502be))) (q (q (w 0x34c14480e30e16 0x2d94002461f8c3e 0x33430f80a3034a 0x24840c68179019e) (w 0x9cc06981210552 0x187e09082a504ee 0xaa41e2825f1601 0x16c428888884bf)) (q (w 0x4045c2880d03ba 0xaa4490817901f2 0x187c06982a504e6 0xa94139827704be) (w 0x4e40c6812108be 0x1e4c20a8c7a8203 0x187e22f8b01169e 0x1a5e34280c50d45)))) (q (q (q (w 0x2e1413c8623054d 0x824108861f194a 0x48409c8101041e 0x4060908841031a) (w 0x63613b89ad03c5 0x282c30fc2a904e6 0x40609081010426 0x1dac3b084a319b9)) (q (w 0x1e52311c76f0d26 0x1f7626e8895169e 0x20361358ac716cd 0x40440687dd0c45) (w 0x97a311c1390242 0x2c1212fcb010422 0x248435f47dd82f2 0x1a1434b80bf0422))) (q (q (w 0x138c0768862908f 0x137444a866e90e7 0x6043fa841510e6 0x8445c28279054e) (w 0x211c1448b2b041e 0x203422f825f0c46 0x60609c81210202 0x34a12fc4f7054d)) (q (w 0x188e41e84f78fa6 0x6060908b890302 0x19be65187dd01a5 0x6060908b890302) (w 0x28bc154849513f9 0x48408081810426 0x60641f86cc8203 0xa9c09789451325)))))) (q (q (q (q (q (w 0x9ac29f80a1054a 0x83c4dd44959712 0x2ac2423c9f314f2 0x125442389d50cde) (w 0x295415344959712 0x144413c85770cdf 0x441bd81e5014e 0x83c4a280051332)) (q (w 0x3344076488199ce 0x1254406888106fe 0x12566738211041e 0x1252406cb8901a5) (w 0x40467382131082 0x40609c845f0242 0x173c2b641218eae 0x1e1440a84290a9a))) (q (q (w 0x19d4491808103fa 0x14841448255121e 0x149c102834883fb 0x154c27684f10a52) (w 0x121c28342058a9a 0x19343c289850a9a 0xdb4333866d0c12 0x10a625085008693)) (q (w 0x1ac2243c7e10d55 0x26ec670449587a6 0x15361048ad88a0f 0x20543668b270e95) (w 0x1936290878d0cba 0x1d3420e83491409 0x1d84290864d0d9e 0x9143b784950693)))) (q (q (q (w 0xa2326c0a50eda 0x261451582bd00e2 0x2544198897f0c12 0x1da405b82b307a6) (w 0x1ae43bb87531676 0x1b543be877b0d36 0x5440778ae50c9a 0xa94154898704d2)) (q (w 0x4844758139014a 0xa410788728053 0xd8a014c73d0272 0x26c5728b3d09ba) (w 0x265c47580a50052 0x2cf2014c1210272 0x772038c8eb06c6 0x3e41408099034a))) (q (q (w 0xaa44c3812b191a 0xaf609c8029054a 0x1c2c39f8bbf0cb5 0x2cec1e987e48c9b) (w 0x1e4232ec6b90e22 0x14843848289092a 0x19343b7873d0cba 0x73c57c87008c9b)) (q (w 0x19320e7c0810512 0x79c0148139132e 0x1d94434464d857a 0x1c343b983d30512) (w 0x193435a87410ef2 0x4e44cb82bd03ce 0x275440242bd8052 0x1c43f18ae48c9b))))) (q (q (q (q (w 0x27544cb864d09ba 0x121c34e464d8272 0x2442243c3d315f2 0x1c3c1b6865d8512) (w 0x20ba336c75116c2 0x1afc3818613083a 0x243c2a882890cb6 0x1484243473f8a42)) (q (w 0x20239fc73f090f 0x1cfc336478d883a 0x1b14144878c8e7f 0x1d0c38087371302) (w 0xaf23c6c2450e8a 0xa609080290c9a 0x32443ee8ac9135d 0x13c15442bd8052))) (q (q (w 0xd22326c211108a 0x19340698a59090e 0x1e34154812b048a 0x1dbc3b887dd054a) (w 0xd263b68029057a 0x1f86381841d0d7d 0x1f965c788591431 0xdc40285070691)) (q (w 0xaec19143498052 0x21a430284ab064a 0x1cd41e982890b0a 0x1ae438887770ea6) (w 0xacc1c5873f0efa 0xf4198800500ae 0x295c0988ae5004a 0xa84475803701a6)))) (q (q (q (w 0x79c1048c710f1a 0x193415e87dd0692 0xe5215dc1210052 0x21a433385290b9e) (w 0x10741c585ad0f22 0x1b4415983d30512 0x1c343bd87730e9e 0xaec35a87410ef2)) (q (w 0x34c52b878b15ca 0xaf41a481e70412 0xa43ee864d11d6 0x193401140298242) (w 0x1f4c58a88450016 0xa9c104895c8577 0xa43e982bd854a 0xaa409584f68693))) (q (q (w 0x1936336877c89ef 0xa41a48aad09ed 0x1e4414487e089ef 0x121e2908487039e) (w 0xa2433c84d70ed1 0x1c443a9883107a6 0x193459e84870d72 0x1394069883b15ca)) (q (w 0x10740e74487848a 0x1d0c39b89810d8a 0x1db412284870e8a 0xaec3e981e70412) (w 0xd24090802912f2 0x28c5bc412189ee 0x14041778b3c839f 0x275453c42bb88f2)))))))) (q (q (q (q (q (q (q (w 0x25e409080a3000a 0x2cea014c1390052 0x11d2090c869121e 0xe1a1a4c43d074a) (w 0x11e21d2c4770f3e 0xfcc4de44878b36 0x190a336c47509ef 0xa02321c0cf0206)) (q (w 0x32c40958b31192a 0x84c15486431416 0x6ec60040298052 0x28ac15c87488c87) (w 0x187c15246d1876e 0x21b45e6461f8052 0x1504521473f88ea 0x4043ab873f0876))) (q (q (w 0x1f640148b89054e 0x188c014861f041e 0xaa230fc0291712 0x187c1098a0b031a) (w 0x2d9a014c0291712 0xd14155418d96d2 0x12b425580cb1432 0x22f443485290a4e)) (q (w 0x1cf434986b107a6 0x196c320876f0ee2 0x1a021a2c76b0b5a 0x2d3c1a2461f8682) (w 0x544564811902e6 0xa940f38211031a 0xaf40148c9d054e 0xf4c102418d993a)))) (q (q (q (w 0x1dc435886410cb6 0x128c38482890b5a 0x1dbc0a8873d0ec2 0xa844fd87dd0d26) (w 0x1dc2102c18d0052 0x1c2414485ad0c96 0x1c416888f7082a 0x1dbc077820509ba)) (q (w 0xa844fd87570fba 0x4040c682450052 0x4e43ee876b132e 0x63409582a1188a) (w 0x105413042058052 0x1c22130c2d111ee 0x63410282a91306 0xd161448344857b))) (q (q (w 0x12b419882610049 0x14a429388690fca 0x1cf435888bd07a6 0xa242d686670cb6) (w 0x4041a2876f0eae 0x1dc4098811903ce 0x84415e820f1592 0x63412282050552)) (q (w 0x10ac1ca42618ed6 0x32c25585cf0556 0xf4c294852710d2 0x1cf466086b1117a) (w 0xa242d686670cb6 0x5640aa876f0ee2 0x84410781e711aa 0xaf4130876b0552))))) (q (q (q (q (w 0x226c0124155840a 0x10ac155402588f2 0x1ec423a41598196 0xa2102c481148e) (w 0x634154812b188a 0x239a130c1550fa6 0x2b2409982bb040a 0x8440aa87d30052)) (q (w 0x1d5c0c682610542 0x125439e418d8202 0x55426b818c840b 0x60c3c78c9f02ab) (w 0x91415480f9127a 0xa9a0c6c20f054a 0x2e241358b670f86 0xa40c6870904c3))) (q (q (w 0x8143c8402982aa 0x79c01482890ede 0x290c28f82a50422 0x6345868155054e) (w 0x11da014c1551712 0x188c014418d8862 0x1b8a014c1551712 0xf34382415589be)) (q (w 0x4843b242bb8e02 0xf4c357412190d2 0x18dc35c42bd8e76 0x2d221a2c69d0d6a) (w 0xf4c3a286c504aa 0xcc42398415068a 0x16b4320866709e2 0x10ae1e282890946)))) (q (q (q (w 0x1c143428a010d7d 0xa24388870d0e16 0x1b240fe8704892b 0x1d7c3ad87590d5a) (w 0x2c0440e84950e72 0xa243cb870483fb 0x207448582a4892b 0xa43718b5902da)) (q (w 0x18de5c287568c47 0x242c152876f03fa 0xa920fec16f02da 0x5b406988430412) (w 0x34140464b82d2 0x7f410882a5001b 0x7f60b781690c96 0x125466381210edd))) (q (q (w 0x79c10884df1602 0xa2a0fec1fd0552 0x5a40b681fd1216 0x1b8c31181fd1666) (w 0xa437141fd8052 0x2a3c27088968517 0x1dac32d86410946 0x105450244958ec2)) (q (w 0x10ac23a87730eee 0x1d843498495078a 0x1c2414485ad0cce 0x5bc0a881fd048a) (w 0x1b8c325890b054a 0x1932215c0290c46 0x10ac3bc8743039e 0xa431186e31216)))))) (q (q (q (q (q (w 0x5b448582a51302 0x320e7c0290dc6 0x844152816902de 0x188c371816d1452) (w 0x73c10882a50052 0x4860908cc6801b 0x2d2457c83d30689 0xf1423a84150cd2)) (q (w 0x1dbc1228b4f0242 0x188c0fe897d04ea 0x8440f382a711aa 0x1b8c26f800d0552) (w 0x360148b370052 0x516591814503bd 0x66c37188d916a6 0x77e1028cd4839f))) (q (q (w 0x3401481cf169d 0xd161e6875683fb 0x5bc0b4862b0501 0x73c37182a9054a) (w 0x5620b7c00d0052 0xdac06983950232 0x14a429387070d96 0x154466a84ad0956)) (q (w 0x79c104820f0aa6 0x16b4333865b02de 0x7f40068029039e 0x79c0ef82bc801b) (w 0x7f43b7816f001a 0x5bc0f381de801b 0x7f4006877d0ed2 0x83c4858904801b)))) (q (q (q (w 0x1b8c0068b290412 0x203a006c76b0052 0x8440a3415984ea 0xa437184df001a) (w 0x66c5a981e0801b 0x2cda0b7c481028f 0x11d2006c00d0052 0xf1457288e9116e)) (q (w 0x79c1178121014a 0x1dbc0808757001a 0x1ed415941cf99ce 0x23a423c8475087a) (w 0x27c035831283bf 0x77c1ef83e50566 0x1d5c13482a50412 0x343718101039e))) (q (q (w 0x27e567854e80d7 0x1d7c29087810c41 0x73e3ad87590eba 0x228c0528ad30711) (w 0x8bc0e780a1128a 0x2c8a0e7c1e7001a 0x77e0cd848116a2 0x7f63b1815f0d21)) (q (w 0x392035c1df00d5 0x6665a5822f0332 0x10c04d8883039d 0x66467380a1128a) (w 0x5120ccc06b001a 0x12040cc8b530336 0x3e465f406b80d6 0x1ac10881e30552))))) (q (q (q (q (w 0x78c07c8b3480d7 0x51615482a51662 0x206c0c9814913a5 0x1ac0a281e100d6) (w 0x18c4ca848c828b 0x6ec0f181a501aa 0x19d431984a303c2 0x1dbc3b0876b169e)) (q (w 0x514006806b0546 0x16b432d809e828b 0x1ac5a784a30ee2 0x1d843b5814503ce) (w 0x1ac5a7409f8ede 0x22c42208280828b 0xa9423c84770256 0x1d5c0a884f10662))) (q (q (w 0x33c62241498202 0xa94154812b0292 0x5262d686410946 0x1b8c1548bef1035) (w 0x1ac00681450292 0x5163b58761013e 0xf1419884790ead 0x19042518cd509e2)) (q (w 0x8bc08087610b5a 0x79c006881b0dc6 0x5260a281510412 0x146a0c9caaf0d91) (w 0x1b341ba84050306 0x23a423a827508a2 0x1d5c28f8857054e 0x196c1e283dd0a9e)))) (q (q (q (w 0x16ec2d68cd50b56 0x1c2435880d30512 0x27c0358481001a 0x83c108820903ce) (w 0x6662518149028a 0x9d42288375077d 0x215c15388e908ea 0x329c2a7875f0a3e)) (q (w 0x16b466a865b078a 0x66438880d30512 0x1ac240800d0946 0x84410481e7013e) (w 0x1d840a48145041e 0x102a035c76f0ed6 0x178c309823712c2 0x38e10780e2813f))) (q (q (w 0x26da0a2c4970785 0x2945588aa9143a 0x1ac26e80a1128a 0x18424e4149801a) (w 0x275455889451542 0x5260a4800d00d6 0x6660018aa71331 0xf0c24d8b930a35)) (q (w 0xdfc5508a11033a 0x33146738199000a 0x137c035800d0292 0x25dc0f2419980d6) (w 0x26dc07482cb020e 0x339c04c80051332 0x20ac205874a839f 0x1ac0e7800c83bf))))))) (q (q (q (q (q (q (w 0x1aa0a4c1990292 0x2ac2035c14909be 0x25e4035414993aa 0x66603584d7108e) (w 0x1eca0e7c7b10bfd 0x5bc3e98ce701da 0x32cc006819900d6 0x1ac26b806b0fa6)) (q (w 0x3362006c06b09b6 0x134c5318b830bd6 0x2d44511853f019a 0x1ae006828b04d6) (w 0x3b6153854d16f5 0x2d9c08a80cd04c1 0x1ae006826b00d6 0x9ac44889f116c5))) (q (q (w 0x9ac035889104c2 0x9ac076406b801a 0x24f406940ed801a 0x12044d5814d0226) (w 0x136c076819b16ce 0x211c006826b00d6 0x3b63f9847680d7 0x26a43f7880107ca)) (q (w 0x40424084e30eae 0x3403586e30052 0x40615d870e80d7 0x34a089c16d0551) (w 0x5364088b89160e 0x213a0b7c41b0ea1 0x1aa0ccc2b501aa 0x32035c00d029a)))) (q (q (q (w 0x982035c06b1082 0xa9c1528b7b041e 0x5220a6cb8904d6 0x1b8c0148b89194a) (w 0x38e03580e3001a 0x110c13c873f054d 0x340a680e28293 0xdfc24e8aa081c7)) (q (w 0x53437180291102 0xa600680e300d6 0x11dc15384fd0af5 0xa2071c44304f2) (w 0x1ac26b806b09be 0x1ae06286868053 0x1a8a0a6c9e50009 0x2382104c6fd018e))) (q (q (w 0x2a82108c19b119a 0x14130c9bb1196 0x1a140b389ee84d3 0x26444c42818076) (w 0xa8e08f82388517 0xaf60f2806313a5 0x1b6437e82890501 0xa0614480290b86)) (q (w 0xa2414085c30e15 0x1ae03586a48503 0xf141e683bf0e79 0x10ae04c86ca8627) (w 0x12224ac4e10e55 0x28242d18783024a 0x8040fd83970c02 0x16b43208cd5162e))))) (q (q (q (q (w 0x2e1c3c98343068e 0x4e466187fe8093 0xf040cc82bc8937 0x1cf40ccca110626) (w 0x1424d83c5079a 0x1215ec6750c66 0xf141e6873d0332 0x19d431982bd0092)) (q (w 0x66666184948093 0x66215ecc6b0e2d 0x12400280610626 0xa414082690b86) (w 0x24c43a808e8093 0x77406f803b170a 0x1402f805b0132 0x1241e68cd503ce))) (q (q (w 0x228a0ccc28104d2 0x1cf400280610086 0x14060842a8503 0x12414081990e36) (w 0x1dbc3b5802904d2 0xe340d48b6c8093 0x1e4c17f878f068e 0x29ec5e7883f0536)) (q (w 0x16b42f6824b0836 0x66614487a30c32 0x6a60ce83810a39 0x217a17fc3c5077d) (w 0xb3a1a3c2870cee 0x22941c482af0732 0x58e10081628703 0x22f21bbc3770009)))) (q (q (q (w 0x17b44e4442b8406 0x6fc52544958b5a 0xb8c17380948937 0x127654c871285c7) (w 0x134e39184270d81 0x233a27ecc150d19 0xa0602f83ad0502 0x1d2c3b68a930d99)) (q (w 0xc4c04c82810e7a 0xa06402800500c2 0xc4e02f80610a39 0xa062408281000a) (w 0x153606480c70cf9 0x314436080bf0d0d 0x1404c803b0bc7 0x9a613482810052))) (q (q (w 0xa0643583e7136d 0x188614084dd0ff1 0x1b0c37f857f0d4d 0x1c7439e818308ba) (w 0x79c109821903ca 0x29426e8ce1013a 0xc07482810c42 0x117602088f08503)) (q (w 0x5f22bfc7eb10d5 0x16bc15988b91276 0xc4e9417d90d6 0x188411e81e48c43) (w 0x54161893902fa 0x24041e0841106e6 0x21ac22e83e7077e 0x23bc39e417d8502)))))) (q (q (q (q (q (w 0xf020bec17d0503 0x5f41f386218026 0x20242a2417d90d6 0x2404533885707be) (w 0x11740be886b06f6 0x10401f84e282fb 0x5f40018a788c47 0x29431184db0902)) (q (w 0x135c08381e282fb 0xb2c1bd8483093e 0x5f4074896b136e 0x41e02088d308ba) (w 0x21f20bec00314bd 0x41c002445d8ce2 0x1472311c4810352 0x2b6a315c19d06fe))) (q (q (w 0x18ac002464b84fe 0x12043118281020e 0x3440998cd68c47 0xbec1b9888d09aa) (w 0x2012326c86b0862 0x10c1304669820e 0x10e0838005020e 0x1fe445280610701)) (q (w 0x41c31186690086 0x41e23b886a8087 0x12021c4dd0085 0x234a241c48312d2) (w 0x23ea021c0430cd2 0x188e1f388b10622 0xbea334c9451561 0x24ec326430b8616)))) (q (q (q (w 0x17e2326c86b111a 0x11760f9818b08ba 0x11722fcc8e70c99 0x59c4c8445d82ce) (w 0xd3446088008c9b 0x7dc358435186a2 0x19de05e867c8ce3 0x41c4698b1f10d5)) (q (w 0x61e0c387ae820f 0x22ec083847310d5 0xbea083c8d310d6 0x23c21bcc2b106f2) (w 0xf4c3534107820e 0x1b1644f87ae8d6b 0x1b6605c80c30cfd 0x12042ff837f10c5))) (q (q (w 0x41c435895109ba 0x1c36405871c8e03 0x11dc43587f30e01 0x303c2ec470190d6) (w 0x1b642c1c583159e 0x17663588415007a 0x1da437380b90be1 0x2bc2ec86d50eee)) (q (w 0x1c3427086b10086 0xfa426e84d90fa2 0x21ac23c8477078a 0x41e3b78701020e) (w 0x3b608380ed10d5 0xa02083c6770d39 0x22ec23b40ed81da 0x11e2076c0ed10d6))))) (q (q (q (q (w 0x1cf4076886b07ca 0xf9447845d991de 0x3b6076886b08f2 0x17622f8c0750e79) (w 0x1bd2076c0ed14da 0x1f1c34945d983e2 0x11e41f382808cef 0x3b2140c0ed10d6)) (q (w 0x3b6140886b17fa 0x1dba140c3751229 0x23441df45838b06 0x234c076886b08e2) (w 0xd3445884748dcf 0x1b9c43588d301da 0xc2a373c8ef0e7a 0x21ac5c6837b1176))) (q (q (w 0x13aa380c6e701da 0x3b4435835b1176 0x1ce617083ba86b7 0xd6e373835b0ed5) (w 0x1ac405786d90b05 0x22ec57482e11206 0x1054187842d0866 0x1b9c076804310d6)) (q (w 0x1174384442d8e02 0x1dbc02186f50d26 0xdcc574876d014a 0x21ac216830b06ca) (w 0xd6c38086e701da 0x219a021c7710e1a 0xd6e15482a710ba 0xdec1b986230bf1)))) (q (q (q (w 0x21ac02184310616 0x15fa021c6e701da 0x3b4435834d1162 0x278a021c6e70086) (w 0x3b421888bb171a 0x10c1f3847510d6 0x29b447886e710d6 0x6140db40438dce)) (q (w 0x43c46d406580ca 0x6de1cd83be81db 0x1afa083c6d9020d 0x1baa185c6a30172) (w 0x161c3bb434d8d42 0x19c43b743738b1e 0x77e02181de885b 0x1dd222ecb9b0e11))) (q (q (w 0x1a222bfc5870b12 0x160e39487130192 0x17e634680c90e2d 0x1c74338c0c90d25) (w 0xa244ee46e78eae 0x1ac405c86cc8dd7 0x1b1a386c71d0e03 0x1ac239dc6ab0172)) (q (w 0x14aa39fc71d018e 0x87452c46538ca6 0x1d1665780d28e83 0x1d3e58c8a5101a5) (w 0x11423adc7d50fa1 0x16ca0dbc8e9036e 0x16ce02182891886 0x6da140c281157d)))))))))) (q (q (q (q (q (q (w 0x10c141475b8eb6 0xab415784488507 0x135c31082ce8893 0x1d5a167c75b0892) (w 0x30c34746718ce2 0x50a2a6c54d0d5a 0x172602180db0b92 0x24d23adc1e71285)) (q (w 0x12e44f547658006 0x157c3b287b68ee7 0xe6c1d3851912b2 0x16cc126871c8ecb) (w 0x9542d94779882a 0x1dee3da83628b67 0x10f4474847915d2 0x15fc20a85b30d9a))) (q (q (w 0xcf44ab4781859e 0x1e8c30387570ed6 0x1cb402182890afe 0x1e063a582cf0f02) (w 0x1c7a3c6c37f0341 0xb3c3bc85890b1a 0x1ec4248855a8ef3 0xb041594797874e)) (q (w 0x1d9455f47978f2e 0x2bf4271476595c6 0x1d943e88b750f67 0x8c447484790f2e) (w 0x1d963c08779059e 0x28443cbc9b70009 0x1f960218bbe8f6f 0x15bc12287b30549)))) (q (q (q (w 0x231c28f87e50cce 0x1d9422684490f6e 0x1e043bc82cf082a 0x145c10e878c8893) (w 0x1d964ac855f0a2a 0x1de611188c915cd 0x11243c0c5890ed5 0xb3e3b8874b059e)) (q (w 0x1df2224cabd0dc5 0x16cc366478d86e6 0x1fe62c3876e8f67 0xf9c5ab874b0f66) (w 0x2b9a3d9c2cf082a 0x2ef44cc416d82da 0x10c3ffc0051246 0x1a3419f84689013))) (q (q (w 0x143d180370f9a 0x10c04c88090e4e 0x11341e28289082a 0xb3c3d987570b16) (w 0x10c4d288a2859f 0x44e11081128f67 0xb3c3b8480981a6 0x102e021840a859f)) (q (w 0x15da32ec0430cb9 0x1d2a405c5011166 0xefc1b2880f8cba 0xb84481481b882a) (w 0xd7423c482f8f8a 0x1c742c9876e9063 0x20d45cf871e9083 0x206e420881a906b))))) (q (q (q (q (w 0x210e1188a11014d 0x1d5a422c92d0d4d 0xd941df473f8e7e 0x1c9c41f86c2908f) (w 0x219e1568a0690af 0x1b1a435c0bd0d19 0xa62439c7170182 0xbac51b487582ba)) (q (w 0x2206298855b0fe6 0x156c42182e51341 0x206e167881b0a62 0x220e2ca85990e3d) (w 0x1ae2a6806b0e31 0x6840148c810ead 0x15943f988a904e6 0xdfc28b89a909ca))) (q (q (w 0x8c426b84810a2a 0x153602182cf1036 0x15362a687d510cd 0x26a428b8bed1151) (w 0x8c450887b70902 0x1fcc02188370052 0x1ede167881b0a9a 0x22263b7858f0ed5)) (q (w 0xb841dd8365101e 0x15343db886708f2 0x9e412f454d882a 0xb3c40d82790aee) (w 0x290c153425f8a9a 0x97c2a682790f6f 0x140212fc2cf1036 0x153651d82dd12a6)))) (q (q (q (w 0x2423d5c8910f55 0x238c48182e70166 0x237440d89a1088e 0x97c16788430a72) (w 0xa43d588368167 0x237442184430166 0x10c167881b04be 0xacc1cd83ba8167)) (q (w 0x120418a84b30926 0x241c3b287d915ae 0x206c05985310ab6 0x1fca059c2cf0462) (w 0x3184389425f87ca 0xd9426b88a285cf 0x97c20a88390cba 0x1b1a249c0b3059e))) (q (q (w 0x124c38b874718be 0xa2420a825f1072 0x10c16780b3078a 0x197622187568927) (w 0x1cfa3b2c2cf0926 0x10541e287930f0e 0x111c41c80430512 0x2cc16787650886)) (q (w 0x97c3ab44938926 0x1b3a3b2c2cf0166 0xb9c4cf871f0182 0x20d414480430f26) (w 0x57441347ab878a 0x203e38e86cd0ed6 0x1d923d3c7a70e3d 0x2cc24984150f56)))))) (q (q (q (w 0x1976167865d0f57 0x325c4cf88450e25 0x10c1e287930f0e 0x20d40598289082a) (w 0xb3c3d584470926 0x20ac3d944938cba 0xa2420a865d9246 0x1d9463e804309ae)) (q (w 0xdfc0a283128f57 0xa2432e8231014e 0x1eac021845f106e 0x290a32ec765082a) (w 0x9e415388e30a72 0x1e1c3d588370052 0x124c059865d088e 0x10c3b2845f059e))) (q (q (w 0xf9c3ab44938e96 0x12e426d8b728cbb 0x202c0d085590ecb 0x208c28a81bb06fe) (w 0x22a411884d70902 0xc5418782cf0a62 0x124c1f383a10896 0xcf464b41a18166)) (w 0x220c235846905ce 0x5598086 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(4,370242004494155684002153376734995881852945),(6,9298276011972355948638),(11,12987016787981905813536),(15,954875282531164297),(18,68009751991583457846370444),(20,1116998822741934174),(21,9335174031210079281335),(33,95),(36,614090803521052000414520320094),(37,1085466478122467473),(38,36271648864101102483046444),(40,14027128969),(50,8458052024947925037261734990290969),(53,1008911879848984609),(56,614090803336724210853124178064),(62,82214076537326543715885073),(64,37783396492988639789695036),(79,1022612225890261608217790873659),(86,47189460052425859839010432891090108445),(87,1116992773347090489),(89,73450397984372782437875771),(101,222104838832168),(113,139103321989277),(114,101167352111250),(117,12215263399),(118,17833685210873310782750726),(120,1819518574713471015),(126,9187577558970179969199),(128,9150593984536695742522),(131,702645114417717281),(137,106114617516185),(142,9187564045973885362352),(144,343045836833112708383660386748562493915192),(145,7464233779847732961745848897241160),(158,38689094494803559316799526),(162,127008828481746),(163,9298276039463032807607),(164,76473708765680673073037469),(165,12953551023),(166,102816619479174),(170,1892398),(172,106114617548957),(177,792320315233275877970132860945),(182,136902151102633),(183,9150566911255912357917),(190,133055538454663),(192,1558331239487463506),(195,93696215650149293718151206),(198,139103322202320),(199,34456525915544702910005266),(201,9150593952648576835612),(202,1080969473349263407),(204,2596428233036211833611294427316253),(208,4929222287587486748823265175896123),(212,1094498968963309715),(216,309514329630138468605683433504),(217,1121523315305357481),(219,76170628665970186218299548),(231,9298276039463033086162),(234,11437499272096421175318),(239,229262804877394),(250,11437526291494759424041),(254,8855473062466562695215),(258,117657945710681),(260,7084387477404552478753),(264,8966153550553756844166),(279,14429921343),(282,1414163272303001642),(283,172627352576050),(284,172627352576042),(285,576512433309761578),(288,12550856875),(303,1139534415615697111),(304,1035928531287302278),(305,37478951172067865624117276),(308,614087779472288341232139903070),(320,623997044398233718815549218972),(321,562985691509030944),(324,516155),(325,1433757),(337,1414190210405064749),(341,222656742391880),(349,8265105217604838694970),(350,8043645193034236928064),(352,127008090284233),(356,118211393151122),(358,119311374598343),(359,76171292748756839694975035),(366,74962293209714411527602344),(369,905332938857717908),(370,15638126793),(371,7600923335265207566369),(377,72846488431829688402452620),(381,990912328639299788),(383,14430126169),(387,68010231737541454230691894),(389,6862891440529069260833),(390,9335174031209609765079),(393,16309305491),(404,1013428677844287695),(410,13577366650333038239821),(418,123153423212631),(419,38689094508318756245340177),(420,1013427026764472460),(422,9150449851754151936057),(424,1139544311488717007),(429,623996740321928747607938793624),(436,34759974995184208725999622),(437,37783396502006285545832488),(439,27506272503543844001349638),(440,1845914700889494800026899499376646),(441,138554572284025),(443,118211795902598),(444,1094495670428672206),(448,73148498570861901555843206),(451,8929215044004330766538),(456,7504798598752878630140239046606888),(458,114852675792881974466011165),(466,73148314112430563477078228),(496,136903762043084),(506,136903761952921),(512,5132066197314019215469570044534936),(514,1414199006430904349),(517,190221686366290),(523,53174231592875126823705870541974265888),(532,1085497266528452713),(533,113643749955257344492838937),(534,136349642858551),(548,100617260425262),(550,1135030266232520860),(551,106389641527148872540094481),(553,106390084321065885076029457),(554,58491143595836943550005854831098126368),(555,12987052816778924777545),(556,12323460919185893883983),(557,104576326562183575608295430),(558,11142869350701659979823),(577,124808999780486),(579,123709018439833),(580,13208413754460270772294),(581,13209463093723271061542),(585,74962366929142210520268859),(586,42041297813759991379561097946252902432),(589,139102986346675),(590,8486466157489234174016),(599,8265069165717538734161),(600,1121528813870317752),(605,1139543762806513837),(612,277331515386208960439967612972),(616,1085495067303846033),(617,9298023790046486437952),(629,132506252443863),(635,1085491220020142233),(636,9187564034979104710865),(637,8855401009271242760281),(638,8043708236831950323793),(643,15503655095),(646,111829881506892948957519927),(663,1666466566462398514),(671,9335169527061367193780),(673,9298280542513239957673),(677,911162559004888571988586995760),(678,614091105973980459235259416756),(684,7140002453971008934284202261315672),(693,7707632599820903830486333428211784),(703,136355549028477),(705,8265069192107898028065),(706,233105055793214),(717,123709622419609),(718,213310893555784),(719,222652312666118),(720,950361788171845811),(721,224853617901608),(722,3449143),(723,3023169),(724,38689205319407381120532512),(725,3547451),(726,227057741840446),(727,1085491220020134100),(728,3514641),(729,73446966471072129072193565),(730,2892057),(731,3514649),(732,3514653),(733,237503102304318),(734,36269877760486248263516184),(735,1139516820677845160),(736,3187043),(737,1532038),(738,164380478373928),(740,4722830387719816208426),(742,3547439),(743,37783396483989687744757812),(744,1139547611231617208),(745,3285347),(746,3383607),(748,100059920670745),(750,3547447),(751,136901480038553),(752,3350841),(753,864776900026572833),(754,3416379),(755,108202661326189092844003375),(756,1532049),(757,9335169527059689472179),(760,117651435364375),(761,139104597278781),(763,3547457),(764,8043645186437167136801),(765,869296994879168658),(766,4575283473772280610860),(767,9298276039463033012434),(768,224306009833544),(769,2892111),(770,3481935),(771,3514703),(772,3383639),(773,2842967),(774,3449175),(775,3514711),(777,3383643),(778,284754017687187866719888007193),(780,3514715),(781,1139543211977154769),(783,12322934004626561294353),(784,14497276039),(785,76473487328187847724949713),(786,279807093454708262015361998880),(787,4612122917624927993888),(789,1094498968694874259),(790,1824024375511933004),(791,27112915043),(793,3449191),(794,3481959),(795,1008892088639684641),(796,11806425149669892284448),(797,9298275991627162460221),(799,2535600817008984084450777093382206),(801,1121502422772408501),(802,139102985822269),(803,4722830405312002261039),(804,1099011914909311159),(805,626471413208700860254316232860),(806,2596428235151315392007591835205649),(807,3416435),(808,3449203),(809,14757935755252007075892),(812,8855419025868775497821),(814,136903762042976),(815,96718677800160054565314592),(816,792320313167227029267520159773),(817,5111736710019457214804648511569964),(818,869293696008708268),(820,1040449723100708998),(821,1035943925054292115),(822,132506252443801),(823,72544293802866782663671952),(824,123154966519841),(825,38690238436163497690366014),(826,230906032537662),(827,13577452218725958279233),(828,316947410474810426097557692478),(829,2596428236360241211622221278478368),(832,1504258906229702735),(843,6862873421734660751393),(847,864786796167815192),(848,1116998270905163831),(858,7600743172038122463310),(866,93700237067378960164601903),(872,6937153602757642903437406078885910),(875,105565331505215),(876,702640711069343769),(877,8486511180284925698087),(878,783705505234690097),(882,1080959577744744497),(883,123158188392481),(885,96718788498638895130804256),(893,940931148534558564588705980448),(896,85772108046369),(902,105563586494497),(924,972895731106586825),(925,8043483061248158343201),(927,123158188458017),(928,136902151151773),(930,1121502422168338577),(935,869293695672983697),(941,940909693458729988909940834361),(946,9187564044326094176439),(953,1121528812863414441),(956,136903694753961),(957,8855405544213260632208),(959,14832836817),(960,16107184253),(961,38689094508322055652769824),(962,3449209),(963,119311441690777),(964,2596448045819348736855267885908000),(965,1794193),(966,1135043461646393468),(967,576512433376944178),(968,38690090862203211029659704),(969,38689205319407381657403424),(970,38689205319405182097276960),(971,127008090284178),(972,37782510950181812616658984),(973,12281389107),(974,1117024664621293736),(975,119311240405195),(976,316949224232528776009104212016),(977,235304079048766),(978,9150287688076867641403),(979,8855301932278463569979),(980,106389641527148872540037137),(982,133603213598854),(983,11437526296992653131814),(984,133605831188693),(986,14430118089),(987,1139544862251032764),(988,2629947),(989,1121502422705234089),(990,8154325639884241059904),(991,1121528812796190873),(992,106115288629401),(993,98967926169768),(994,123709018415257),(995,13577312602188029632529),(996,132506252411087),(997,96718788228419618215272465),(998,3514721),(999,2892097),(1000,123709890822301),(1001,132504104657065),(1002,132506252411081),(1003,255044061059643080644877484079),(1004,139101174472872),(1005,139104395731097),(1006,106115154387089),(1007,1008926176184377434),(1008,8043618171438351753274),(1009,1286278),(1010,27717009467),(1011,9298028310144627409052),(1012,29319735037954830299922472),(1013,123709756735695),(1014,1139534415615688911),(1015,139103322177743),(1016,139103322103961),(1017,139103322218696),(1018,139102986444973),(1019,1094495120471548102),(1020,16644055165),(1021,3481903),(1022,1445689568468000806),(1023,64985149830068276854218814),(1024,123709286916303),(1025,123709823770777),(1026,1794182),(1027,2810167),(1028,869293695874465945),(1030,1139516820879147176),(1031,594269253052145084346885693487),(1032,139101174358189),(1033,139103053766856),(1034,3416445),(1035,1121515067424571569),(1036,9150593972441799458873),(1038,106115557187752),(1039,106692426240241958979502112),(1040,2213875031463086571542),(1041,1139547611231699122),(1042,38688024574640084908032032),(1044,1139543211977187537),(1045,3416411),(1046,136352327803005),(1047,1013428127350202521),(1048,123709555286161),(1049,1139547611231748312),(1050,136355549544577),(1052,136354475802753),(1053,132504104575133),(1054,139104395731117),(1055,1558298803491717149),(1056,16644571265),(1059,14497275987),(1060,1134992872366907451),(1061,8486340029205837258813),(1062,138548934615101),(1063,13208413754460270542886),(1064,14832533653),(1065,116560246309013),(1066,118211795427475),(1067,104580127104908852632109134),(1068,3481969),(1069,1135030266030686301),(1070,1116994424628682904),(1071,96718788228417968880746513),(1072,8929070911221921120426),(1073,1695890),(1074,1116998273120706712),(1075,1008927827197239452),(1076,38690090808160015501213752),(1077,8043428983966091452445),(1078,1117027414004408500),(1079,1918659564040838266886),(1080,828755250638954631),(1081,8043645193034236903457),(1082,792320314938127972792055300143),(1083,105561236906039),(1084,136352327213111),(1085,101167351095335),(1086,13651153631026661179442),(1087,83568722632727),(1088,9335174031210012451032),(1089,131954281291873),(1090,73148498426729119146459270),(1091,792320315233275877971072516128),(1092,16644964481),(1093,139100838338653),(1094,9335169527061367455956),(1095,1414193508939948087),(1097,1103514961828012178),(1098,1080977169931051089),(1100,1433746),(1102,1139544860908855483),(1103,126447528566823),(1104,83567246254135),(1105,126458267320526),(1106,1035946125889749126),(1107,1728646),(1108,76473561110659443088392348),(1109,1013431426891849928),(1110,121510599164104),(1111,134704738697416),(1112,123709622509772),(1114,136904298930380),(1117,123709890977992),(1118,113643749955257344492765209),(1119,1139544862251253969),(1120,9335147007962980720844),(1121,1139544862251253964),(1122,136903694032953),(1128,1013431426354913487),(1130,12953493680),(1131,1080970025589129360),(1132,1859759),(1134,136355885326525),(1135,8966135553199758000274),(1136,133603213631654),(1137,9150454358654328406168),(1138,8117436682278578323596),(1139,132506252378321),(1140,15101264077),(1141,1117016417008984216),(1142,8486186851289478258712),(1145,12953518253),(1146,1974499),(1147,15101296841),(1148,139104060407869),(1149,9335169527061367455961),(1150,1842040971433844776),(1151,1967626492090138453476072975892512),(1153,118211191816345),(1155,136905573990569),(1156,14430126281),(1158,123709823754385),(1159,37783396492988639521259576),(1160,4722789871818260496446),(1161,27506161805062804009533446),(1162,136904298914002),(1163,139104597278893),(1164,9003105606939157643476),(1165,134702725243050),(1166,8265123232005697019962),(1167,12987052816778052313120),(1168,139101174431901),(1169,228707009282110),(1170,316950432568012044583183843357),(1171,459421589025406982),(1172,38689094494807957900247062),(1173,316949223531480426020239458329),(1174,29319919527920163474620441),(1175,118760209195161),(1176,128106058088617),(1177,118757524668551),(1179,111225344855148633803726895),(1180,1121520017039089872),(1183,9335174029560409325768),(1184,1139547611231781084),(1186,1196177),(1187,1121530461929537689),(1188,1139544312226996437),(1189,123709488275666),(1190,123708816728209),(1191,1139544312227045589),(1192,15101239504),(1194,1139544861982859464),(1197,4464535439940503601184),(1198,1085473625149415592),(1199,96718788228417418722279441),(1201,119859250954375),(1202,133603012305043),(1203,1139516821147066461),(1204,133605092802707),(1205,127008023134343),(1206,130870942632534542473691168),(1207,12953550905),(1208,136902151184556),(1209,38689094508322055652835360),(1210,63145348290971402350547985950191345693),(1211,73450803871286449283686566),(1213,27506272508047443628711954),(1215,124526480408516941180502096),(1218,12618090910408166268998),(1219,8855306451275415355536),(1220,12215238719),(1221,132504104689837),(1222,9335174027361318961352),(1223,136903694680181),(1224,2596428235151315392007591835336736),(1228,14430126215),(1229,1819489987075645487),(1230,103915929870504),(1231,4169401060405654708286),(1232,139103053611165),(1233,96717644530288698296041497),(1234,1558361475855908955),(1235,132504104698001),(1236,1139544311555875029),(1240,14429134919),(1241,127005875388551),(1242,9298276040561604878514),(1244,124524082079557739037982752),(1246,132506252443860),(1247,3579091724402445123609),(1248,8892393620597372199057),(1249,11879694507),(1250,136905372737756),(1251,1139514622124392616),(1253,132504104665233),(1254,118761685852295),(1256,1139544862318362829),(1257,1089973376687325330),(1258,1089998115900416135),(1259,136901546647641),(1260,136905572950073),(1261,136902151110809),(1263,11806479192865622065184),(1264,626472924366146514227314466984),(1265,1135044011537080521),(1267,76171514204262965718819000),(1268,1139540462862180509),(1270,133606099534002),(1272,9335169527061702738093),(1274,1121529911972421813),(1275,76473745663681217957617864),(1276,74960522101592658407694488),(1279,9187564044322335940742),(1281,1121523865061097589),(1282,14020088512500852293692),(1284,1842034374364004401),(1285,136902151209143),(1286,136902151209113),(1287,38689094629935189449990191),(1288,133605160050835),(1289,1121529913046393045),(1290,1117015867454570701),(1291,851282596369686674),(1292,911161652310523858267926855728),(1293,900817243528568966),(1294,1089990971155439762),(1295,34155991763780352463994912),(1296,9335169527061703000269),(1297,76473708765688919074701484),(1298,279803768724178326555694850080),(1300,869298643206906009),(1301,12618090910408166268950),(1302,96718677547955175890878481),(1303,139104932995265),(1304,1139547609419407541),(1305,1121520016770400409),(1306,9335174031760506552529),(1307,139104932864208),(1308,1139544311153000629),(1310,576512433376944170),(1311,1121520016837714127),(1312,1121523865061171369),(1313,1139544862250991793),(1314,1121530463204679852),(1316,981904030141407378),(1318,1094478076094881962),(1319,123709823770769),(1320,106114684625049),(1321,106115490029721),(1322,8855504605810728960144),(1323,106114483200145),(1325,103366643761299),(1326,1950092726733496362),(1328,8966135548799832473746),(1330,8486488680436113498246),(1332,73450582456316567458594962),(1333,9187573047676051800249),(1335,5132053817913626361669021955743900),(1336,8855274904080005603375),(1337,111829918476942290041921591),(1338,1878064824006098994),(1339,11437499272096421175334),(1340,8929260061856581927058),(1342,146092642405521987571854491654),(1343,17833574512392270791196678),(1344,8264843975289668640829),(1346,1139531665762648237),(1347,130304812941480),(1348,1121520017039106255),(1349,1859699),(1351,111225898279992691517685777),(1352,16242155731),(1354,9298276039463032791218),(1355,6420169582762187407393),(1357,102816753819818),(1358,76473487157030168680571050),(1359,995415378779332754),(1360,12282282131),(1361,1089998668676251814),(1362,1135026963334570077),(1365,12886327359),(1367,9150287705671201398812),(1369,8966153565948462915718),(1370,1532079),(1371,76170628665970186218274972),(1372,12885418039),(1373,12886392895),(1374,100617260753031),(1375,9298172442927037055132),(1377,12885418031),(1378,616567892008974100318041473176),(1382,9298276039463033053394),(1384,9298248963432396005392),(1386,101716906614955),(1387,1139547611231781052),(1388,106115422945461),(1389,1139544862250991788),(1390,1139513522210095274),(1391,828759649557880980),(1392,12550848575),(1393,1135028616763613340),(1394,1135030815786868892),(1395,136902151110825),(1396,123709286916241),(1397,132505379938449),(1398,4908912642396202648349303235002568),(1399,1139544860908757149),(1400,1117024664621359272),(1401,1121524415823773900),(1402,9335151509361906786461),(1403,12322888965331752706065),(1405,869293695874433181),(1407,38688024574644483021725734),(1408,1117015867252736089),(1409,123159664853081),(1412,136904298659993),(1413,1080981022584717456),(1415,1139516820946280621),(1416,76473561182720885484126380),(1417,1085495068377850032),(1418,132506252288153),(1419,36574286196931022201487422),(1421,1013430877001801935),(1422,123709488234700),(1424,9150688559029829476539),(1426,8929061901823173083271),(1430,7600761199081552486428),(1431,13208337187767973437478),(1434,599232499111769452597506064552),(1435,1974318),(1436,7084252339176946802713),(1437,9298276032309361516649),(1438,9150598488137800417432),(1439,12349530246),(1441,134156727574675),(1442,136354877808745),(1443,846824135148410040490903928854),(1446,1117027414004392116),(1447,1523775),(1450,1139543211641364653),(1451,1013431426757615773),(1454,842273747646120104),(1459,1094478076094898346),(1461,6899911046515666509959),(1463,121510464995532),(1464,1139547609755197624),(1466,136903225057464),(1467,1040432131317530791),(1470,36574175430877293685628960),(1471,1139547611231748280),(1472,136905372475561),(1473,1139516821147631786),(1474,702645114417979425),(1475,36573585135079581041541152),(1477,9150620988537844391975),(1478,1094495120404390089),(1480,1139544311555645621),(1482,792320314938127972792055226400),(1483,93694038682141518159069203),(1485,11142869348494382333999),(1486,11807051219837286547504),(1488,106115489980561),(1489,1099011913835569335),(1490,9150688561780017922200),(1491,106115489964177),(1492,1837537373954220104),(1493,127005942538375),(1494,1842038771873669164),(1496,1121530462734844057),(1497,123709555335313),(1498,1013428677441200273),(1500,133605361377415),(1501,123709555376273),(1504,9335169527060629250201),(1505,136904835883177),(1507,123709823328401),(1508,1139547611231649980),(1509,1445718706331541559),(1512,1121520017106231513),(1513,2176963526717933445159),(1515,136902151209141),(1516,1121502422705209512),(1517,1121528813467566281),(1518,136904298856652),(1519,136904298856605),(1520,459421591307386920),(1521,1139544311153205436),(1522,132506252443793),(1523,139103322177736),(1524,1121530462734917785),(1525,1121531012490952889),(1527,133603012305077),(1528,9335174000970690699378),(1529,1139544311555612853),(1530,7627107077052457967525339045756980),(1531,37783101250491923128770592),(1532,101167352111273),(1533,136904298954956),(1535,1139534415615631505),(1536,136902151168178),(1537,9150404801458388541468),(1538,9298276025712023183453),(1539,9298276030114096889970),(1540,1121531013698519208),(1542,7600761188634916823101),(1544,8486150848334338334799),(1545,136343804387383),(1548,75264635291046463315312792),(1549,6715299469142836846608),(1550,8043428987816060264527),(1551,34155622684767196247613472),(1552,139104933027954),(1553,1139547609419391129),(1554,76473745663672971553325268),(1555,9335174031209408135340),(1556,9335137985368885264541),(1557,9150404794861318774800),(1558,53174150319632040882461218977415028768),(1559,9298140877039728304144),(1560,9298239962829606625341),(1562,1837521980522823709),(1563,15089729419808250069021),(1564,138542827675707),(1565,136904768684089),(1566,15033442369),(1567,85766269542459),(1568,79169199677487),(1571,6491118844265341811969377731731488),(1572,8707655931444491026493),(1573,828761847775830152),(1575,4722884448507866341431),(1578,131945757810735),(1579,108202698242195238399959087),(1580,121510330310792),(1581,9150512902143969075257),(1582,1121530463137374361),(1585,869293695404581009),(1586,138553095626845),(1587,9003105606937009922230),(1588,1121529913448792245),(1591,8486470663288825249975),(1593,106111194562672),(1594,106111530041441),(1599,1139544862251032757),(1601,131951059410991),(1602,1094498966950027442),(1603,79171347030045),(1604,139101174407321),(1605,7896044216647773003834),(1607,16107184225),(1608,106115422855313),(1612,7895909108658951888924),(1613,9150422813660022513722),(1617,139101174341777),(1620,9298086840441269624910),(1621,1859751),(1623,136902151053457),(1627,7600761203479598972961),(1629,8855139800492855271457),(1630,39881018436209064592208930336062242878),(1633,316946805790553200696800821280),(1634,1135040709713682615),(1638,131956832059439),(1639,127008090284239),(1640,626472622245376600604285747352),(1642,316949224232528776009641082936),(1647,16308961463),(1648,127005942538386),(1649,1286289),(1650,12349530257),(1651,1507511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574513,get4 s2574513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c24089a50a29 0x1874309880f0dc6 0xfbc1e281a10ab2 0x2cc24985310cba) (w 0x6860218415059e 0x27e021809f0c39 0x11ac234833d1975 0x27c64780430e5a)) (q (w 0x105432e81a1145e 0x22a412283ef078a 0xf9c16785310742 0x1d9204fc0b30926) (w 0x1bbc0f38b7f09ae 0x18a42fb89a303e2 0x1b1c05d87df08d6 0x1d1c1448415078a))) (q (q (w 0x14c41d088a9048a 0xfbc35583e7059e 0x10c38b80b30926 0x3f607e86e28343) (w 0x1bbc0d0874d02ba 0x17dc4d181e703e2 0x1f7c47f846b0c52 0xf1414484150e2e)) (q (w 0x14c41d088a9048a 0x1aac36380bb059e 0xf9c04f874707de 0x68602180b30926) (w 0x684517899f0e99 0x105404f87270e8e 0x2cc1f383c50512 0xb3c4d082cf0926)))) (q (q (q (w 0x27e059849307d6 0x1c8a059c0430f05 0x686416877d0b26 0xb3e324819b1369) (w 0x24420dbc1b70899 0x136c1b282cf0dae 0x1c2426b84810bfe 0x27c20a81b70742)) (q (w 0x25ca0dbc0430342 0x68438e8043015e 0xc1c5be863a87d7 0xfac38e80431862) (w 0x26cc33443078dae 0x1144183819b0142 0x27c38484df0dc6 0x41a0dbc44d036e))) (q (q (w 0x1c740508005006e 0x6de04f8709036e 0x17fc1bf8ae10ffd 0x120416783078086) (w 0x27c38481a1036e 0x303439a41a1882a 0xfa431085c2836f 0x113404f87090342)) (q (w 0xb3e1cd894a8343 0x2e520d0c44d0342 0x6843a543eb850e 0x27e04f87088343) (w 0x1402249c0431221 0x72a2acc2dd1262 0x99448d81971536 0x15640bd811501a6))))) (q (q (q (q (w 0x262c55f83e900d2 0x17fc187831506fe 0x136c47a82cf08a2 0x11340d0809f15c6) (w 0xeec24b81ce80d3 0x5160a285fe8397 0x10540a283650925 0x72a0a2ccc515c2)) (q (w 0x11340a2839b07be 0x72e2bf878c828b 0x341834145828a 0x51424082cf0086) (w 0x27c20a80690396 0x363a5844d0342 0x113400683e70501 0x1c742c68770801b))) (q (q (w 0x1a4406d868280d3 0x68607488e0828b 0x73e3e88b570fa9 0x36006809b013d) (w 0x10c236881f0e39 0xe6c1d083be8503 0x1d8c06d86f6859f 0x27d44838ac4860f)) (q (w 0x14721ddc39b074e 0x1f543f945598306 0xb022bfc00d04be 0x17fe00687f304be) (w 0x193231dc33108f1 0x1a4c251863b0172 0x1b343b0876b0d62 0x1a84418876f0e3a)))) (q (q (q (w 0x1fcc41a843f105e 0x17fc2bf800d04be 0x1d5a2bfcabb0dea 0x17fe0f9876b144a) (w 0x1d5a31dc41502aa 0x1dbc31d86cd0182 0x135c2bf872d0e3a 0x1ff414f463b8dea)) (q (w 0x152326c1f301b6 0x140416e86930212 0xc3c326815102b6 0x1dbc3718317062a) (w 0x1c72084c7610e3a 0x424326c6cd0182 0x219c26d88390eae 0x3424089a90896))) (q (q (w 0x42637a863b0afe 0x1b8c0b3803b0d25 0x1dac25185ff143e 0x1d5c3b7871d0ec2) (w 0x17fc32687568bff 0x15fc31d81090e5a 0x42655d86f5082a 0x422173c2e70e51)) (q (w 0x52a084c09f0136 0x27c084814b84d6 0x290c4fc457f801a 0x238a2ffc26b15b6) (w 0x135c13585ff0a72 0x26644bb8b828bff 0x1409384c10596 0xa9407587c10442)))))) (q (q (q (q (q (w 0x135c2ff80a1054e 0x3404f810904d6 0xc3c18a854c81d7 0xb3c2718b910896) (w 0x3413587f30902 0x27c084857f01d6 0x130646b88e281d7 0x137c26b82ad105e)) (q (w 0x9ac15688b11062 0xab441788e28a9b 0x219c2a684811722 0x42404f826b01d6) (w 0x3ae04f809b001a 0x29ba084c3e71101 0x27c26f84811352 0x3407581090a62))) (q (q (w 0x23d41678a6e8a9b 0x34075809f0a62 0xeee1d083ba8aff 0x220c5c288950501) (w 0x1b8c4a28757032a 0x153420a8b430afe 0xeec29888a9048a 0x340758109013e)) (q (w 0xb3c4e388a88503 0x340758531013e 0xfbc2e88907043e 0x3ac29881090502) (w 0x12045374281801a 0x8bc26f810916e2 0x14c404f82810dae 0x1eda084c00d01d6)))) (q (q (q (w 0x27c0848a2f04d6 0x42600680eb0a62 0x14c41f082e50ab5 0x3ac08489a1088e) (w 0x9045b340eb801a 0x23d432488dd0213 0x6860d08004845f 0x12120c0eb013e)) (q (w 0x66c12084e3157a 0x8be075809f045e 0x18ac24184971149 0x3ac117800306fe) (w 0x2e8c1bf81a0845f 0x27c01584810a62 0x3600680eb045e 0x341df82cf15d9))) (q (q (w 0x3ae0218788813f 0x11ba0d0c0430765 0x10c235422f8086 0xa0602187a88483) (w 0x10221d9c0430819 0x10c23643bb8086 0x103602184688813 0xee21dbc043076d)) (q (w 0x10c1da43b98086 0x103e021840e876b 0xc92191c0430645 0x10c19043258086) (w 0xc9e02183268643 0x23fa234c0430f25 0x10c227446b8086 0x11b6021890e889f))))) (q (q (q (q (w 0x24aa237c0431251 0x10c2d644838086 0x15fe02187908a9b 0x16ea2d6c0430c7d) (w 0x10c33a45bb8086 0x18ee02189228bff 0x161231fc0430f45 0x10c11d45858086)) (q (w 0x192602189748477 0x283a32ec0430f29 0x10c49646698086 0x1b5e02189be8ceb) (w 0x2c5a2d4c0430b51 0x10c33947298086 0x20602180808ce7 0x256a3b1c0430f1d))) (q (q (w 0x10c5c347658086 0x1e260218bf68f07 0x191a09ec0430279 0x10c3eb46478086) (w 0x1e3e0218a3c8f1b 0x313a3c8c043183d 0x10c09047938086 0x1e560218cd48243)) (q (w 0x21a2368c0430da1 0x10c49247a38086 0x1eae0218cbc8f53 0x9a2014c0430051) (w 0x10c1a342698086 0x1260218048868f 0x1e823d9c0431985 0x10c0cc47a18086)))) (q (q (q (w 0x10e02184948333 0x290224ac8bb013d 0x183c1db44b98972 0x1f7e60489188faf) (w 0x12a3fec1c1184d 0x23d448c404b89a2 0x1346298843b0862 0xf9c2ad84b70fe5)) (q (w 0x2ada268c53109a2 0x22ec00687df1076 0x1f5426c88f50f62 0x271426880690972) (w 0x23cc06947df8eda 0x2e0448c85350aae 0x1db4268806911ea 0x27143ef83e707e2))) (q (q (w 0x27143ef83f71156 0x116622c873c8a6b 0x11643a486810e6d 0x1e063c087708fbf) (w 0x276a3ffc1e71761 0xfbc04b8987009e 0xf6c300404f844a 0xc24277480b87ae)) (q (w 0xd0c30e86410812 0xb9617284bc8613 0xd0e001866b1149 0x311a265c9df0995) (w 0xa62335c5f70b9a 0x167c06581e9048e 0x35c06c810d021e 0x17dc2e68141027e))))))) (q (q (q (q (q (q (w 0x1f342064285850a 0x167e2c883cd0c7e 0x203e23a88510121 0x18ea00dc01b05b9) (w 0xa1c3c8481b902a 0x207e12e83ea8f23 0x209e0698b5d15b9 0x1c72416c36d0925)) (q (w 0x201c1db482f987a 0x103e1b6840e900f 0x1520e0c1c10af1 0x1daa41ac12b0262) (w 0x20e638e88378b2e 0x12542d784f908e5 0x13e626c84d7077e 0x158a421ca9b10c1))) (q (q (w 0x22d4420421f843e 0x21164178355105e 0x1be635b80750df1 0xd32151c1250545) (w 0x10fc51040af815e 0x211451b8068869b 0x11da420c82f1082 0x210441b484595d2)) (q (w 0x110c23a48378e3a 0x21a64188be69083 0x220615782b1127d 0x2f9a441c06d0121) (w 0x10c43a547d58faa 0x14ec57683829123 0x20e43ea882e8707 0x27a2034c069106e)))) (q (q (q (w 0x15344dc482f899e 0x20e61b6840a906f 0x1b221dcc36d0771 0x1a438c87050cc2) (w 0x226e0618346912f 0x157a455c4d90e59 0x1612459c53d1536 0x316c38948b790b2)) (q (w 0x231e0b384ee9173 0x161441b88590a95 0x16ce20e85b28a97 0x2032464ca750c75) (w 0x16ea465c7dd1946 0x1f4433648cd92da 0x106412048cf962a 0x155c0e2822a91a7))) (q (q (w 0xabc174888291af 0x220e10e8c6885d3 0x220246dc3f50ba1 0xd2c2044881886a) (w 0x23be1fc883091bb 0x210a478cbc70fe6 0x23fe093812f15ae 0x63a480c059031d)) (q (w 0xcf411741ab8356 0x242e20d83b2920b 0xd2c46e896709dd 0xde447b82b2921f) (w 0x2b6a1bcca4f121a 0x18fa488c0d10a7a 0x20745ec491b8c0e 0x90a40ec98b1702))))) (q (q (q (q (w 0x2bac2804923822a 0x10440308384924b 0x321449143858736 0x65e0cb80d111ea) (w 0xbea1cdc81b0ae1 0x22ec23a42fb8732 0x24a664181409037 0x24ae1e383cb0c01)) (q (w 0x24b61538ad50549 0x24c62c584270b51 0x2f412580690165 0x1f5c31f4935851e) (w 0x9341cd47d78572 0x19ce29086728737 0x37623f80dd091d 0x1b32247c8f300d1))) (q (q (w 0x24ee3b888f3883a 0x24f638781f30df9 0x1a6211dc18b0475 0x14aa4a1c67d03ee) (w 0x9341cd856d072e 0x24da295c54d0cce 0xd402a456d8b4e 0x15b62b683ea806b)) (q (w 0x22b249bc44308ed 0xbc6047809305e2 0x5440ad80550d35 0x1f444a68bfa915b) (w 0x254e1b6874a9297 0x28da1dcc2b90771 0x2a124abc7ef147e 0x1fcc49f895984de)))) (q (q (q (w 0x2a8c25a84b301a6 0x256621f8958927f 0x256e0348ac30c7d 0x142a27dc4fb0eb1) (w 0x1b44393495392a6 0xe761ce83888da3 0x1d624b0ca810e31 0x19fa257c895095e)) (q (w 0x2a5c370496784ba 0x3ae2c880ea8dc3 0xc924b6c2731221 0x8345f749738682) (w 0x8641fd856092eb 0x25e603a83b692ef 0x339a4becae1169d 0x16044c0c0290426))) (q (q (w 0x138437189891586 0x53c0a649838e5a 0x39c371414d807e 0x53e109898681cf) (w 0x290a45bc8b709e1 0x3e44c349938a62 0x6ec4ce49958552 0x84c50582a90fba)) (q (w 0x72e46581ca8fbb 0x26040e587dd1801 0x72c06f89948397 0x37e10781e3041e) (w 0x53a107c8891301 0x53e10780df0396 0x84c587896d01a5 0x1dc410780df029e)))))) (q (q (q (q (q (w 0x37e4c0876b0b12 0xa601487f90ee1 0x282c154864312b9 0x25a20a7c2130fa6) (w 0x5447041cb858e 0x236424c82108427 0x66c00181e50626 0x66c65581e48423)) (q (w 0xf0405288de858f 0x84413781470aae 0x145c0e280d30426 0x66c0f281e101f6) (w 0xb1c10880050212 0x4260688a9c81f7 0x1a4a0a3c3cd0481 0x5740ad876b124a))) (q (q (w 0x38410a81dc8337 0x38410b81e28423 0xe8c31183a48427 0x1cf2163c475031a) (w 0x204a1d2c4a118ae 0x14c428a44998966 0x65e26d81968a2b 0x2992311c2b11181)) (q (w 0x163437546438006 0xfae2cb83ea8dd7 0x234a3eec59511b9 0x165448247f98b16) (w 0x9a62c882689183 0xc2240fc597103d 0xa2433043098b2a 0x58e2c981628cc3)))) (q (q (q (w 0x192130c00304c1 0xa2449a4065849e 0xe6e144839a9197 0xba22b6c5990ad9) (w 0x4ac47f42e985da 0x1ea62c587a891a7 0x1e822cbc5971321 0xa1c61647a18b1e)) (q (w 0x105e143841691bb 0x132a470c1510551 0x5440cd44cb823e 0xe0e2aa83828337) (w 0x19aa090c3730241 0x3040cc4287850e 0x10e2c980428333 0xa7614780690539))) (q (q (w 0x1e52134c54704d1 0xa342e443738b1e 0x1960f58064851b 0xe6a0f5c5870ce5) (w 0x8344f0439b8b1a 0x163e2ca87b28b1b 0x4821c1c5310705 0x16640cc41218a8e)) (q (w 0x3ae1e680ea8333 0x6344de835505f5 0xd561398a3885f7 0xbce098813305e5) (w 0xa22c9c83d0051 0x83c2c987d3101a 0x83e48d861e8053 0xa22c9c91b0fbd))))) (q (q (q (q (w 0x254a014c0df029e 0x82438240df8c9e 0x1a8c101870e829f 0x17260fb857e8413) (w 0x187e38488490e39 0x19ae5e48a871281 0x1dd2339c93d0dd1 0x1ba637b871f03e6)) (q (w 0x25021d1c3a30a89 0x1baa2a2cbc90266 0x59c059479583e6 0x1f4e20c87348f67) (w 0x1c9a406c53915dd 0xae40d047d38fa6 0x23fe24f87609093 0x25a482c4e10dc5))) (q (q (w 0x1d4357491b8042 0x212642483b50de6 0x1b2438c80bd0d1d 0xcf438945e38bc6) (w 0x1b9405949258e3e 0x8bc19c8ba8926b 0xb5c056493d8482 0x21be03b886e815b)) (q (w 0xd765ef835d1295 0x110c42088f7115d 0x2c744588bb4915f 0x72c4f6494b929a) (w 0x12520cec19d06fe 0x1fca0e5c3e70f92 0x10fc110859b1236 0x246e0af878c892b)))) (q (q (q (w 0x12f24a9cbeb0af9 0x1dba27fc2eb09fe 0x221e38e86f5110e 0x2576095812f0af5) (w 0x25a621f843b15e5 0x394371498192ba 0x260427f847881cb 0x2b5c3b644ff819a)) (q (w 0x2646095812f1303 0x185c3288a730de9 0x147c3a5836d0816 0x257421884150ab6) (w 0x26564c8802909fe 0x79c14c854d0bd9 0xa2427f81510ac2 0x265e034871d0496))) (q (q (w 0x1af41b6818b1191 0x10c422189970d8e 0x13fc2ad851f12ba 0x20da35ec0690512) (w 0x1b0434e88690db2 0xa244ae844302a2 0x15840f3897700d2 0x20b236cc4ff0d7a)) (q (w 0x20da4cbc289082a 0x265c35587170172 0x25dc2b081e70db2 0xa244ca80690d7a) (w 0x10c44c884ff02a2 0x22444ae46bd92ba 0x60c12187088db3 0x102c30b86510a16)))))))) (q (q (q (q (q (q (q (w 0x105409386d906da 0x4ac4ae855b0a3e 0x1cf44c886bd09fe 0x1fcc1708478824f) (w 0x49e4ae81270782 0x24604b81c30121 0x9dc153812711c5 0xdba27fc02901a2)) (q (w 0xd2285c3b3056e 0x241a00fc179003e 0x92c38940358a62 0xfec258455b8d86) (w 0x223c3228a728963 0x238a30bc64f0bca 0x1aaa322c02904f2 0x1cdc38b87510856))) (q (q (w 0xd04349442b80d2 0x1af61a088c68c9f 0x13ba36cc95917f5 0xe4585489182ba) (w 0x13bc3b5403989c2 0x138c18e83530dba 0xd4e19880690e3a 0xd4c26e88691615)) (q (w 0x1b8c561858510b2 0x1401480690072 0x133c0948a5b0986 0x11cc2a0826f0af6) (w 0x34448b86d910da 0x9bc52d88628073 0x1fb401c41298252 0x344094853f116a)))) (q (q (q (w 0x138a094c95904de 0xb020a6c129029a 0x20b439242c19162 0x1c9c39887f30582) (w 0x10c420a89591306 0x1054555882c86a7 0x534014806909be 0x11ce3b6873d0072)) (q (w 0x24fa36cc10b027d 0x158400281db058a 0x34429f88b50966 0x1fcc0a6826f12b2) (w 0x23c401242c58072 0x1af4277868d0662 0xb14261812f026a 0x1fec36c824314b6))) (q (q (w 0x574561858510b2 0x11cc3de874d0dbe 0x9bc066845f0aca 0x5341a984df0862) (w 0xa403480390252 0x9416087f2804b 0x9601c8959029a 0x10ec3f988e70239)) (q (w 0x27c426788b5024e 0x9bc4ac8039004a 0x1e7423c402581f6 0x15643b1403995e2) (w 0x1864205824b06ca 0x2eaa08ec2890c7e 0x7140e041278432 0x28ac305840a8253))))) (q (q (q (q (w 0x23c43ae413586da 0x2f406086b70d32 0x32434c414d8172 0xc55941c18eba) (w 0x2cb420d84fc8583 0xa32162c4690cba 0x1dc5cb428d821e 0x2f243fe85d086a7)) (q (w 0xdd41f183be88e7 0xf8e2228be286eb 0x2ce2259cc670abd 0x30435244fd8cea) (w 0xaf22acc69d0d5a 0x1b2227ec4fd018e 0x13f438c860b8172 0xac13f44fd8ab2))) (q (q (w 0xae5f985451792 0x11da2acc3cd0cb9 0x181c19346758fa2 0x1b6647788ba8d7b) (w 0x2932239c54508e5 0x2f4c3c746dd84ca 0x22d460c46df8ec6 0x174629888db0ba2)) (q (w 0x1972398c52114e5 0x1b2a3cec33f018a 0x20da3dec76904ba 0x37c31d47ed82a2) (w 0x1b96372883681bf 0x2c923fec60f0769 0xd1c34748c78006 0xa6c0a88c4891b7)))) (q (q (q (w 0x82c6254907853e 0x15e448b827e927f 0x257663a806884ff 0xe6a40dc8ef1035) (w 0xe6e14185a909d2 0x1e0a477c15d106d 0x5741478ac30a96 0x25de56683be8a97)) (q (w 0x1f3e31c87cf1181 0x24e61988939095d 0x260e34981670e39 0x23924c8c3e708f1) (w 0x2ad45a740318062 0xa44be48e59556 0x146c3b648e591ca 0x162c20c85a88a37))) (q (q (w 0x282432b852a8b17 0xb4588452b8512 0x253457488af0692 0x22d21a4c44308ee) (w 0x24b2457c475121a 0xfec49748b597ae 0x11bc122896e925f 0x4fc0a08bd30dbe)) (q (w 0x75a4a6c5bb0b9a 0xaa412281e70dbe 0x25340a8896f854e 0x25ba4a6c5bb0bba) (w 0x19b24b7c5bb0bba 0x22ea4becb151176 0x26564e2842f17b6 0x7fe0ab81ff106d)))))) (q (q (q (q (q (w 0x2b21c5c38b0565 0x1ea449888cd0b72 0x75a056c4270c7e 0xcf449845b983ee) (w 0x25e61e98978932f 0x10a190c4070641 0x202203c20307a6 0x25a4419499d84aa)) (q (w 0x2e3445d496988e6 0x9343ad86ea9347 0x13fc45980d28eb7 0x1de613588b50ef2) (w 0x1dea459c9a30019 0x119c340477b861e 0x10324d1c63f0c0e 0x3741b743218642))) (q (q (w 0xccc2ce85c1064e 0x1f3431a83210672 0xdb4561895b0b0a 0x124a06ec2b906ce) (w 0x4ec11a43218b32 0x243a2ccc18b14ee 0x4222cec6410c3a 0x3441358029125a)) (q (w 0xa9c46988e28b83 0x3441358029054a 0x28417487f291a7 0x26c3fa88d3090e) (w 0x1eb2243c0d112b2 0x219c29b83ff1266 0x214405282430aee 0xa9c4968225025e)))) (q (q (q (w 0x9ac04d87f5054a 0x234c24385c101a2 0x9ac2988ada87ff 0x2182243ca2f07fe) (w 0x9ac014853d022a 0x2b6c24383ff0296 0x121e517826b07fe 0x1bd2260c0290981)) (q (w 0x164411745318052 0x1ab403a8b468a7b 0x238c4e18a9a8b23 0xa424382a5054e) (w 0xa920a5c14b04d6 0x9ac1ff814b0f82 0xffe2ca895c8297 0x14d42818a2f13cd))) (q (q (w 0x1d5c1fd8069044a 0x1d5c1fd847507fe 0x239c5ef448787fe 0x17c44104595887a) (w 0x1b3457282550396 0x1d8406d89c50b2a 0x265424384d70d62 0x28bc29a8c730316)) (q (w 0x1a401486f50a8e 0x121e3b583ff0eae 0x14d63ea825f09d5 0x13643ea843105f5) (w 0xae440381d685f7 0x1d426b876101b6 0x14d439683c50e7a 0x16040fb84d90faa))))) (q (q (q (q (w 0x1d5c03480290dea 0x1fcc27b45c187fe 0x1ac427bcb150faa 0x1dbc2c387710b82) (w 0xffc3ab8709090e 0x14d40a544878ed6 0x1a43b583ff0eae 0x161c40e876e8b83)) (q (w 0x1dac24385c10ee2 0xf9c3bc448780d2 0x161e135814b141a 0x6cc55183e70599) (w 0x29dc03e81d88367 0x16940c580690b02 0x36c2e385cb0b62 0x1db40d987611736))) (q (q (w 0x3e4081869316fe 0xa9413980d302f2 0x1bd447082a9091e 0x28dc19889570052) (w 0x16243b884e51112 0x1f603483ff0eae 0xa9c52a847112a5 0x25c413b8ca309fe)) (q (w 0x4e4358807d0446 0x28dc03485870e12 0x16243b884e51112 0x1f61ff8757090e) (w 0x23c423a8495130d 0x1dc403e822507f6 0x121c27285891112 0x4e403483ff0eae)))) (q (q (q (w 0xb8c007802280fb 0x32007c3bd012a 0x1a2011c7f709b2 0x14743b64095854e) (w 0x6ce4c9876c81f3 0x88e51b8bff115d 0x2942166c53918fd 0x344a0417b82f6)) (q (w 0x2540b8888885c7 0x256034807d0dc6 0x1a403e88110dc5 0x1f437187bb17b2) (w 0x1b8a04ac069012a 0x9cc13b807d0cca 0x252139c069012a 0x2b9a04ac0690fb2))) (q (q (w 0x1a6034809504e6 0x1f437184db1111 0x1b8c26d878100d2 0xd0448d406980fa) (w 0x256160876c80fb 0x2ecc40d800d178d 0x1a443a427387d2 0xef6034863e8583)) (q (w 0x1daa1ffc069116d 0x25ec1914471968a 0x123e10e8ad8890f 0xf742e4888b08d1) (w 0xdec3b644ff80d2 0x69628181a486f7 0x1db228ec5390ed9 0x14643b645178a2e))))))) (q (q (q (q (q (q (w 0x14e628185408a33 0x1db2287c50f0ed9 0x1a414f45138a26 0xa660348298853f) (w 0xe220d1c5030345 0x1a411743898a06 0x9060348240845f 0x154229bc5370ed9)) (q (w 0x1a42a9454180d2 0x153e034854e8aa3 0x1db21bfc37f0ed9 0x1a427745118a22) (w 0x154e034857089df 0x1022276c06909d9 0x1a4206440980d2 0x15be034856e881b))) (q (q (w 0x1db2299c5330ed9 0x1a414d419f833e 0x13c603484f08537 0x11a22b8c50310d9) (w 0x1a4237446980d2 0x16064a0876c88df 0x1db2241c0690905 0x188c3b64587929e)) (q (w 0x1706281888c8b13 0x15322e3c9a90ed9 0x1a42bf454d80d2 0x16ee03485ba8aff) (w 0x18ea2e5c0690bfd 0x1a42c245f180d2 0x17fe4b2876c8b0b 0x1db2311c7b10ed9)))) (q (q (q (w 0x1a4324463b9292 0x1926509876c8c7f 0x1db2332c50313a9 0x140c1c3430d861a) (w 0x1de628189e2870f 0x1db23c0c9f70ed9 0x1a433c47ad9232 0x1ec628188fa8cf3)) (q (w 0x1db23ddc0690fc9 0x140c44247d994d2 0x1fde28189d28fcb 0x1f2a32ec0690cb9) (w 0x140c53c47cb80d2 0x206e535876c900f 0x19a240ec5031521 0x1a4547466980d2))) (q (q (w 0x214654a876c9043 0x2b42411c8230ed9 0x1a42d4486d8a06 0x21d628189f08b53) (w 0x288a29fc5030a7d 0x1a445e48858a06 0x17ae28185ea9113 0x2bfa2a1c5030a85)) (q (w 0x2dfc3b6488b80d2 0x22de530876c911b 0x1db23b1c0690ec5 0x140c5e048bd9686) (w 0x2ce03480b291a7 0x1db2470cbc90ed9 0x1a45fa48df91be 0x4f6034813c91f7))))) (q (q (q (q (w 0x191a42fc06910bd 0x1a42b5464780d2 0x1e3e034878e8ad7 0x1152487c06912bd) (w 0x1a4412445580d2 0x1e4e0348792904b 0x2cd2090c5030241 0x140c5a649198a06)) (q (w 0x24b666f876c9237 0x1db225dc5030975 0x1a43d144018802 0x24ce668876c8f47) (w 0x1eaa1cac0690729 0x1a41a347ab80d2 0x1260348048868f 0x1db2315c62b0ed9))) (q (q (w 0x140c0be41a98352 0xe06281838082fb 0x1db20a4c5030291 0x343b643138626) (w 0x124e0348492801b 0x16ca4a0ca110ed9 0xd322d9c76d00d2 0x1a4416434d8a06)) (q (w 0x25262818aa2905b 0x2182421c5031085 0x1a441b48618a06 0xa1e0348286906f) (w 0x1db2142c0690509 0x14543b6494f984a 0x20ce419876c8a2b 0x226a268c4d10ed9)))) (q (q (q (w 0x140c449489b80d2 0xde61bc876c9127 0x198211dc0690475 0x1a446e466180d2) (w 0x1f5e03487d691bb 0x1db2441c8830ed9 0x1a40a34197832e 0x3ee07d876c828f)) (q (w 0xb1a4a9c5031439 0x1a446442c78a06 0x83e034820e9193 0xe7220bc069082d) (w 0x25d43b6439d8a06 0x426281810892b3 0x164a2a2c5450ed9 0x1a4162459380d2))) (q (q (w 0xd561aa876c858b 0x1db2406c80d0ed9 0x1a449a466b8cd6 0x1ece03487b2926b) (w 0x19ea466c0691199 0x1a42e4467b80d2 0xd601a876c8b93 0x1db249ec0691279)) (q (w 0x4743b6419d833a 0x1a4443411d80d2 0xa36034828c910f 0x1db23f6c0690fd9) (w 0x1a40ff43e387c6 0x17462e8876c83ff 0x25ba36ec6dd0ed9 0x1a436f495d80d2)))))) (q (q (q (q (q (w 0x236e03488da8dbf 0x1b92477c06911dd 0x1a41cd46e580d2 0x152e034854a8737) (w 0x231a06fc06901bd 0x11cc3b648c78a06 0xdd61ba876c88e7 0x241a448c0691121)) (q (w 0x1a44a6490780d2 0x12ce259876c929b 0x1db24afc9770ed9 0xac3b6435186a2) (w 0x1e76034879c8057 0x2b2295c0690a55 0x2ee43b640ad80d2 0x1566034855892cb))) (q (q (w 0x1d6a4b4c9690ed9 0x22cc3b6475b80d2 0x25be03489a29167 0x167206ec06901b9) (w 0x140c2c8406980d2 0x8e011876c8a07 0x1db2166c2cd0ed9 0x9cc3b642e385c6)) (q (w 0x1646615868684e7 0x1c2a2cec6d9178d 0x17404946d98f4e 0x17651881a503b6) (w 0x1d720d2c5a90ead 0x7c4466416f82de 0x1c4c19f85a883b7 0x1e9e53b87088edb)))) (q (q (q (w 0x25c63ae883f0da5 0x11a22c6c0cf0b19 0x116a48ec705123a 0xef430c87cd08ae) (w 0x116e21f8a1488af 0xe1a4bac0bb0f51 0x1b8a209c4130732 0x25ee0028977807e)) (q (w 0x264e515860d0b95 0x1524d1c61d0819 0x25a046c2a9011a 0xfec112847900a2) (w 0xea41784051925e 0x2c6c23a42f18562 0x11041a78b1c8753 0x15ea1a7c3a90fa2))) (q (q (w 0x243c61b43a98622 0x1c8434c892b053a 0x11a42f683cd0da6 0x110622f85e30a9a) (w 0x1dbc3ab887701d5 0x4ac2f185770a3e 0x1054267817702ea 0x1232075c4310872)) (q (w 0x167c31983310852 0x2ae420a82b90b96 0x133c26d86e301b6 0x20f43ab872d0ec2) (w 0x3ac26c84d70ede 0x2dba075c4310e7a 0x3ae21b80eb06f6 0x22da214c3310b3d))))) (q (q (q (q (w 0x12740d0448d8626 0x183439e857f03e6 0xd140d0cab90b96 0xf142d743458e7a) (w 0xdec3b781a1068a 0x136447a848d06ca 0x245c28f82770c76 0x3ac2bd81cd16aa)) (q (w 0x304c14d40eb899e 0x6862dd85f70e3a 0x1402075c4d701d5 0x4ac4c684b7146a) (w 0x15146108981086e 0x241a075c4cf01d6 0x4b42b0868703ce 0xcfc28081770f86))) (q (q (w 0x33406885a90662 0xd162dd85f7096e 0x133c2808c3b0fd9 0x191c371448d896e) (w 0x217a0b5c15102d6 0x136c2b086e303ce 0x1c642468aeb0d1e 0x12dc21a88ab068a)) (q (w 0x133c20a84311026 0x12ec55c85bb0bee 0x7c43f6443581d6 0x90428086ad0e32) (w 0x10d41e2877f07ea 0x10c440984b7086e 0x153430e84cf082a 0x10d607584bb1572)))) (q (q (q (w 0x10d21afc35f1381 0x204c25b835f0bc6 0x12ec21c8431099e 0x1e4c384443581d6) (w 0x2d54267857b048a 0x1c1221ac0eb086a 0x19cc46680c105f6 0x1c7224ec6fd0d7e)) (q (w 0x12740c5876f0d8a 0x136c37185bb0bba 0x91425d8ab9039a 0x10d443a827d04de) (w 0x15fa075c4d701d6 0x11bc0c5870f0576 0x3441158092886b 0x10aa24ec0cd039a))) (q (q (w 0x1754307865b1456 0x2c0443f81d50bb6 0x53e39e849d029e 0x53a215c27d10cd) (w 0x53e3ea883d01d6 0x133c43a842b0b81 0x10ae07582af855e 0x178c1ac817705b9)) (q (w 0x34429c82b315ea 0x127641e84cf019a 0x536390814d0da5 0xaec1d8818b1191) (w 0x2bd40a6857f086a 0x53c215849d0756 0x20f455c873d099e 0x167c3ab414f8faa))))))))) (q (q (q (q (q (q (q (q (w 0xb741988917082a 0x2bd42f1814d02ee 0x2ae439e84cf019a 0x53c28f87d5107a) (w 0x53e07587d5055e 0x21d2157c27d10e9 0xacc17785010256 0x133c3bf83a108b6)) (q (w 0xe86083871c8577 0x53c2b882bb122d 0x9bc29f414f81a2 0x133c0a782bb81a2) (w 0x7060e08720829f 0x15fc1e6816b0ea9 0x5d455c81c109ae 0x133c2bb851f0e7a))) (q (q (w 0x1d5c1e6857e82d7 0x5ac1538ab90382 0x133c2bb851f0e7a 0x4dc04d811682d7) (w 0xd6416e43ab805a 0xeaa215c44b10ce 0x10ac0bb84cf09b6 0x15ec2bb853702ee)) (q (w 0x5ac06684cf01d6 0xbbc23c416b829e 0xaca177c2dd0a02 0x2c5438643ab887e) (w 0x20f40b584430756 0x133c2bd85770a6e 0x239c177416b829e 0xbbe26780cd0b0e)))) (q (q (q (w 0xbcc41a801d05b9 0x13f200ec12b019a 0x14dc2ba82f11602 0xbbc2f1801d15d6) (w 0x9dc0958ab90456 0x7340a7816b04fa 0x3ac26780cd01a2 0xf7405c8718829f)) (q (w 0x5ae35884fd0326 0x1e1c049839f077d 0xd640a6816b15d6 0x9f426785e3003a) (w 0x33406882770456 0x73413b8ab90a6a 0x1364006416b81d6 0x64e26788750af6))) (q (q (w 0x53e075814f02d6 0x4dc01688770299 0x133c0bb84db022e 0xb641e814f0142) (w 0x20f401680990bc5 0x160c19f859e805b 0x704417841509b2 0x1cf455c85910bc6)) (q (w 0x20f440c80eb0326 0x1401b814f039a 0x20f435084f7005a 0xaf4214402d829e) (w 0x20642f181f3003a 0x3ac26784f7029a 0x9dc3508ab904fa 0xb40b5873d029e))))) (q (q (q (q (w 0x304382401d839a 0x372016c6fd0d7e 0x1b2c19080dd92de 0x20fa0a7cab90182) (w 0x53c360871b01ba 0x179a06ecab910e6 0x1b243aa811d08f6 0x1cf406e87190e8e)) (q (w 0x18cc2a282e3082a 0x20ac2c286050b96 0x1e4c55c82e70be2 0x136426d86e3005a) (w 0x91451780eb099e 0x74137827d09ae 0x27144148a36805b 0xb600e802d023b))) (q (q (w 0x37439e8787013d 0xb9c20a88670eae 0x45c09b802f0af6 0x181426d86e30bd2) (w 0x2ae42f8882b0b0a 0x5dc26c84d70e7e 0x74517802d0bc6 0xd7a016c4cf01d6)) (q (w 0x2684417402f896e 0xb433884cf005e 0x74517871d003a 0x15ea00ec01d023a) (w 0xb613e84cf0886 0x133c24683450e31 0x744d088ab145e 0x10540168a2f1572)))) (q (q (q (w 0x10540d2402f905e 0x2ae400e802f0662 0xbe417802d145e 0x172c234860d0a05) (w 0xf141f083f50e7a 0x20bc20a8447005e 0x28bc4c08ab9005a 0x9f400e80eb099e)) (q (w 0x8a017c2af005b 0xf1439e800d057e 0x1c646148469028e 0x110c2a6861d07c6) (w 0x133c017857b082a 0x2ae4075801d04fa 0xcc420487568047 0x153c3f684a10a02))) (q (q (w 0x1e1430e802303e6 0x105400e85cb0a9a 0x15dc28f857b0886 0x8e55c84cf04fa) (w 0xd7c399800d0749 0x8c3b7402f89b2 0x1982011c83d005a 0x110438c402d8bda)) (q (w 0x1d4204fcab9106e 0x5bc36940dd92e2 0x233208bc5a90ab2 0x1c4c36186ff0496) (w 0x19841258bca826f 0x53e366871d0e12 0x12dc2aa8383077d 0x42c39e813d0336)))))) (q (q (q (q (q (w 0x22ac18e8109105a 0x105429d86e301b6 0x9bc2bd857709b6 0x133c0e687090e96) (w 0x1c74075883d1572 0x233437e4109907a 0x21d415d8673048a 0x4243b0416b899e)) (q (w 0x2ae400e81cd02d6 0x92c4474109907a 0x42455c85bb0b56 0x1b3441e871d107a) (w 0x12ca084c4d70046 0x5ae47a8469078a 0x64e2a284151842 0x20f455c801d0341))) (q (q (w 0x8c40b587568337 0x66c2a284151842 0x20f455c801d039a 0x544059416b8212) (w 0x188c25f844b1626 0x23320d0cab910ce 0x1c740d08b550ce6 0x3340e684d711ea)) (q (w 0x2ae4011801d01d6 0x6860b58109107a 0x260413781930e09 0x133c0e6816b0342) (w 0x42441e8ab9003a 0x66c268854482d7 0x1a620b5c10902d6 0x1c843b3802f068e)))) (q (q (q (w 0xbe55c85cb0c66 0x128428087ed0e39 0x172c3c2802f0a9e 0x147c55c801d01d6) (w 0x1fcc26b84db0dc6 0x15ec2bb83a711ce 0x133c0b582451302 0x1a82017c83d0212)) (q (w 0x1fcc473802f0f8a 0xe9c0848981107a 0x5ac122857b0aee 0x20f443c402f899e) (w 0x133c0b582451302 0x27c39e41938212 0x5dc0c984d9001a 0xbf418782dd02a2))) (q (q (w 0xe9c01788670896 0x15ec2bb8981082a 0x20f4084816b048a 0x133c075801d0046) (w 0x1c0a00ec0cd0232 0x8e23789930316 0x26245d086970e09 0x2482017c0290512)) (q (w 0xf3c382409f83ce 0x177404f802303aa 0x1bd403a802f0b76 0x1ac401482790296) (w 0x1cfc22184390e7a 0x2664002402f8886 0x10e422280990712 0xa542cc402f805e))))) (q (q (q (q (w 0x31e063860a813f 0x1ac40638b390e31 0x1aec561882c818f 0x1a7c41640eb8076) (w 0x1cf401d80eb0172 0x1cec43488b1020e 0x10c421f871d020e 0x3ae0178415018e)) (q (w 0xec39e89891059 0xa420a88691162 0x4d2084c43f01d6 0x4d603a8615010a) (w 0x7dc4c480750045 0x1d4401d873d0296 0x21a411183c51162 0xa437a81090d56))) (q (q (w 0x8e21f843101d6 0x1a3436380b70d55 0x52c09a86848213 0x2dc01486f50e7a) (w 0x5ae3da8b1c826b 0x3ac20a87f3026a 0xbc2188109087e 0x1fcc21f816a826b)) (q (w 0x11bc042899282d7 0x1afc144818b00ea 0x4d40b5873d0296 0x42407580290dea) (w 0x1ac401784310046 0x1fc4d387aa8047 0x1b843b1894d048a 0xf4144818b0076)))) (q (q (q (w 0x1405d80a10d7e 0x105401486f5006e 0x1d5c075802f0046 0x18dc03fc6b10046) (w 0x1b32011c02f0046 0x1eda017c757190e 0x8a042c83d04ee 0x14e404280d3092a)) (q (w 0xbc028843b1912 0xba43e240858046 0x8c050843b0756 0x14e432540eb805e) (w 0x8404b80eb044e 0x34c1d583f9162a 0x214017843b0046 0x1f1417680908043))) (q (q (w 0x8421d83ab07f2 0x203a010c023005e 0xfe43e282ed01a2 0x10ec01180210756) (w 0xc4c3ec4021805e 0x10640648722805f 0x268a042c5f9185e 0x7dc23640eb8662)) (q (w 0x1d44c987530ea2 0x44e08985be8213 0x1dc49341359912 0xe420bbc50d00f2) (w 0x6404741938492 0x66e0ad88ca8033 0xa6a0d0c203068d 0xdb446441a583e6))))))) (q (q (q (q (q (q (w 0x16ec2fb8298844f 0xa940e487e68457 0xa2620e883884fb 0xefa088c11f0221) (w 0x60c3b1429987d2 0xaee20a8016855f 0xafe40188d108f1 0x146a16ec81911b5)) (q (w 0xe2400642e78902 0xbbe52e85ba85d3 0xa9447a81b910a1 0xab43e889bc85e3) (w 0x1d42dc42ad8562 0xbf621b85d08563 0xdbc18f8079076d 0x119419c84930766))) (q (q (w 0xc3e1de86190c1e 0x11ca189c4870649 0x78a18ec3c5082a 0x346068820d16d6) (w 0xf82106c24d0349 0xc7e610847313a2 0x34a190c3c50eb5 0x2762068c0d10426)) (q (w 0x232423789930a3e 0xc7e006831e8427 0x68a19cc3330811 0xf7423443458936) (w 0x10045e1888c86b3 0x1a54064876486bf 0xe0e3ba871f0dee 0x19821c4c90d1161)))) (q (q (q (w 0x30c42f43918172 0x1dd4106870a873f 0x8363bb871f0dee 0x17b41f586e91199) (w 0x23ba1d2cac30a9a 0x1bd21d3c72f1172 0x1fec0a08b8b0eca 0x90a1d5c15d0b0a)) (q (w 0x42c119870b048a 0x1ba40e981830286 0x16941d586f7060e 0xe942c287fb0b96) (w 0x2ad43714143851e 0xc1e2518550851f 0x14f2193c913064d 0x156439943a5879a))) (q (q (w 0x23941de43ab91ca 0xf8647285ba877b 0x2332200c3cf045d 0x1076472871f0db2) (w 0x27a0edc8e503b5 0x23c4022409f852e 0x90214bc0030fe2 0xe7a214c6591976)) (q (w 0x7c41c8439f83e2 0x1d6427d84288857 0x239406d82b08853 0x2c7421f8476886b) (w 0x2ba440083628873 0x11e44748b750a66 0x10ee1fd822517d2 0x4fa0a0c8e50281))))) (q (q (q (q (w 0x239414f413f91ca 0xa76472829c853f 0xa6a0ebc8e503ad 0x23940e9429b91ca) (w 0x76647281d883a7 0x11aa220c8e508d1 0x2394236444591ca 0x116e47286268897)) (q (w 0x120a232c8e508dd 0x23942a6446991ca 0x11b6472857e88d7 0x267a237c8e50b59) (w 0x23942e5447b91ca 0x121e47285f08907 0x19e2246c8e50b09 0x239437d449591ca))) (q (q (w 0x12ee472865e893b 0x16a225fc8e50cb9 0x239439444cf91ca 0x206472808089a3) (w 0x2ca27dc8e50f05 0x239409e40b391ca 0x4864728120827b 0x1e8a1b9c8e506e5)) (q (w 0x23943d444fd91ca 0x143647287aa8a07 0x163a28dc8e50b2d 0x23943d0453791ca) (w 0x10e47280428a73 0x20b2249c8e50925 0x239441b453b91ca 0x14fe47288968a7b)))) (q (q (q (w 0x7aa2a6c8e51251 0x23940b141eb91ca 0x154647287d682c7 0x83a2b8c8e51261) (w 0x23942c9420f91ca 0xb1647282c48aef 0x1eca2bfc8e51269 0x2394466458591ca)) (q (w 0x163e472867a8b0f 0xd4a2c9c8e50b91 0x2394443435391ca 0x7fe47281fe8b2f) (w 0x23ba2ccc8e512b9 0x2394372459f91ca 0xe6e472839a8b4b 0xffa06fc8e501bd))) (q (q (w 0x23944a643ff91ca 0x16b6472879c8b53 0x265a056c8e50159 0x239420345af91ca) (w 0x15664728558880f 0x13fa160c8e50581 0x239408b44ff91ca 0xbbe47282ee822f)) (q (w 0x69209bc8e5026d 0x23943b641a591ca 0x16ee472899c8b73 0x264a2dfc8e512e9) (w 0x239448e45c191ca 0x162e472858a8b93 0x8aa22bc8e508ad 0x2394084422b91ca)))))) (q (q (q (q (q (w 0xac647282b08213 0x84a187c8e5061d 0x23941ac421391ca 0x836472820c86b3) (w 0x50a1d3c8e5074d 0x2394113414391ca 0x172e01485fa844f 0x2a7a2eaca2f12d9)) (q (w 0xa447142e985d2 0xae014802a8be3 0x7a2cac5951389 0xa41ad401f819a) (w 0x17ee07487f686b7 0x30aa305c481005d 0x17dc059829b02ce 0x1e543b7461587c2))) (q (q (w 0x1dc437a871d0e12 0x25aa31bc5f70c4f 0x4fa289c4810a26 0x14143fe463b82b6) (w 0x1d42c98465077a 0x67404a450583ee 0x676375869a812b 0xa8e12982a30aa5)) (q (w 0xb96419803505c9 0x154e39981f70d4d 0x30144e5847b0ee9 0x79c06281f71286) (w 0x97405680b288f7 0xae435e83bc815b 0x6bc16d804c8c97 0x187414e829f1182)))) (q (q (q (w 0x1054021404d8bda 0xc8c18084ce85b7 0xc061de86070666 0x13c427781250099) (w 0x285c47a8c06809b 0x496014809904e2 0x5fe5c2817f06b5 0x5fc09282f10be1)) (q (w 0x11ec06d81d2824b 0x32dc55786cb0306 0x1b8c04d8197180e 0x49426b8ab50902) (w 0x1bd41f085dd0176 0x216c28641258052 0x22520bfc45f155e 0xbc604c840d128a))) (q (q (w 0x11ee04c8945185d 0xbc41ee8ce30d31 0x314092817f08f6 0x496235861d0176) (w 0x28c04e89451709 0x24cc4514125824a 0x2e1401b800506fe 0xba20bfc12508be)) (q (w 0x14740948519013a 0x9e432285cb07c6 0x5fc04c89210136 0x269c26a4125824a) (w 0x2d42be83190066 0x191442e81c3038a 0xa4011892104f2 0x21b41ee85928067))))) (q (q (q (q (w 0x1bd40198ce30d32 0xce09280c50052 0x1e4c11d811b14f9 0x1bc079803b0dc6) (w 0x1afc0ea8a7700e6 0x147c2928023113a 0x11b427e86d50bba 0x1b4c0fb844b07c2)) (q (w 0x4940198b85155e 0x8e01486f50176 0xce011803d1709 0x8c019809910c5) (w 0x32bc3a08c628047 0x2ec36680230067 0x8e35880c50d26 0x3ce0e281b90a31))) (q (q (w 0xe22011c0230ead 0x112a092c86904be 0x29fc387871103ee 0x4fc0a080d901ae) (w 0x69c00683c50b9a 0x34c23b847907c2 0x5440bc817300a6 0x18448a812506b6)) (q (w 0x252c053803d00ae 0x1ac401486f5100a 0x14e2f480370046 0x4a62a680db03f9) (w 0x1a4a0bcc1f706e5 0x14c05bc6cd016e 0x149c50c417f8d62 0x1c440d3c70b0a52)))) (q (q (q (w 0xaa40a881410dbe 0xf842e6846b0c82 0x8dc076878e8387 0x69a076c3e10b56) (w 0x1c076871114e2 0x70c11680ef000a 0x130412280290b26 0x69e23586410272)) (q (w 0x34c00380ef01d9 0x9d40d380050e1e 0x1304122827904e2 0x22c433a82ad0662) (w 0x4e41e283e507ce 0xba439c40ef8132 0x11e421e87d10866 0x2641a780ef08ea))) (q (q (w 0x1ac401486f502fe 0x202011c0530046 0x26c0bf405391e6 0x147c2ba40238046) (w 0x2da077c3c50b26 0x8c37186b10516 0x8e01186e30076 0xca205bc38908e9)) (q (w 0x11e423a88b3057e 0xbfc225417f87d2 0x70e1f78c22834f 0x7160fa8be10a11) (w 0x663e0801901a5 0xf0a0fac7cd0819 0x104197800506fe 0x1144b2800c83fb)))))))) (q (q (q (q (q (q (q (w 0x29446c802e845b 0xa40fe800d045a 0x1f04490806c84bf 0x11213cc0030032) (w 0xd54404827903fa 0x8c1ba825f0fea 0x29441108ade83fb 0x21c202dc05b01a6)) (q (w 0x1143e080d31242 0x15f212fc05b10c6 0x13c153891b14aa 0x97c0668277107a) (w 0x842238b6e809f 0x8c644804f103a 0x16c002404f83fa 0x3224089804e83fb))) (q (q (w 0x328c0fe404f8046 0x8c644804f006e 0x2340758756809f 0x250442d846b078a) (w 0x4c452b80050146 0x9cc3a78ba702e6 0x10343a340eb806e 0x22c018885b0926)) (q (w 0x3341e284af130e 0x29a018c46b0c3a 0x5fc018883b1316 0x4c48189650006) (w 0xfc02080eb045a 0xc6310899906ca 0x1f0403680b10549 0xdd400180310032)))) (q (q (q (w 0x3e424b82e68033 0x25041e183ef0746 0x64002837f00be 0x286a00cc023009e) (w 0x24c04783ed0016 0x33c46a82a5038e 0x64018c0230436 0xaa409581fc8033)) (q (w 0xcac18d403f854a 0x11ac4d1405f865a 0x11404683310eae 0x228c26f83c510b6) (w 0xa84099813100be 0xc401f822101a6 0x215415983c3077e 0x18414c844d1212))) (q (q (w 0x28c02780230132 0x5a402f80448117 0xa9c5d3812f025a 0xf0c159844d0116) (w 0x18442a82991212 0x884051809901a6 0x8c0278031007e 0xf14225403f800a)) (q (w 0x1e4a02fc1e70c42 0x17c38786d304aa 0xfa4407405f8fce 0x23602787708117) (w 0x2743f3822500bd 0xfc046817d014a 0x8c02780190062 0x124a00cc0290dea))))) (q (q (q (q (w 0x1d5c1b285f9010a 0xdc2f1809d1332 0x6437340238032 0xc600580370116) (w 0x235c05a83190af9 0x24fc13d89a1011e 0xfa42f1802300ce 0x33c04883ed0f0e)) (q (w 0x2c01b80190062 0xf044a983c28047 0x1a4406487548063 0x30c349403f8e36) (w 0xdc027c6b10e3a 0x2014011c0230032 0x19e00c864c80bf 0x1d5a042c61f0f25))) (q (q (w 0x2424159406780ce 0x23601187e28117 0x30c37e406780ce 0x641d040918d0a) (w 0x29c03082988127 0x17c04680930163 0xddc1df408d80ce 0xfa4049c02315d2)) (q (w 0x11da05ac3e908f2 0x14c39140c9801a 0x1b3405c87170e42 0x10e400c80990c3e) (w 0x11e4064800507ce 0xf405a86b10046 0xd5c45880928033 0x234033805f0032)))) (q (q (q (w 0x14e1f784728033 0x119202fc9730d25 0x170c00c40678306 0x26c419240198046) (w 0x1c4c49285370047 0xef430380190e32 0x30467186cc811b 0x24e22f871d0ce2)) (q (w 0x27463240b5854a 0x5ec3b5834b081a 0x2d4138827501a6 0x1ac449083bd0f9a) (w 0x338c3498093018a 0x40c501856e816b 0x276c1528a29048a 0xf141e684630ede))) (q (q (w 0x1cf44908771016a 0x121c40a80c50d62 0x24c67186930032 0x3062948798816b) (w 0x1dc4408866f0af9 0x12b420684150182 0x147c3b5834b0956 0x13f408c82751076)) (q (w 0x1dbc06983cd0a82 0x79c11282210436 0x1ac43e6865b016a 0x1a4c06283bd08d6) (w 0x64049873d19c6 0xef418781f4816b 0x1bd439e803d0e5a 0x1d2c20d80190052)))))) (q (q (q (q (q (w 0x24c05f86930f16 0x87a060c0b50d9a 0xffc06984a10392 0x5440b982a50ed6) (w 0x8944ed8caf1396 0xf1423383cd0ede 0x2ec34986b10182 0x24c05a86cd017e)) (q (w 0x133c049c0190e7a 0x1cf205ac74b0836 0x244c2d483bf00f2 0xf401d872d0dc6) (w 0xd941c6800500ae 0xef430c890b107e 0xa437a80b505ae 0x17a438483c5006e))) (q (q (w 0x338c366878b0e96 0x338c366841b0882 0x15e049878b0e96 0x1043ed880518c9) (w 0xcfc1a5872d0ed6 0x1a4c04984bf0882 0x205c4ed405780ae 0x188445340bb844a)) (q (w 0x1dbc1e6873d077e 0x15e02b83c50176 0x24ac1db82d3045d 0xc9205dc4231752) (w 0xefa05fc3c1056a 0x181c05f40c186fa 0x1dac396833d077a 0x2c0c1e284db09c2)))) (q (q (q (w 0x1daa05fc05708be 0x2fc049853709b6 0xb2205fc4e10e5a 0x3161df83c106fa) (w 0x24c229803d0d25 0x11ac30e84d90ed6 0x33665187448193 0x13bc384810d0bf9)) (q (w 0x1a41eb83db027a 0xd2c14087dd02be 0x1dc42ea80cd0d26 0x15c35880930192) (w 0x1d8406d84d90ed6 0x187437a80bf0dc6 0xa426e846b0c82 0xf140628b0280d3))) (q (q (w 0x1a4c2ea80cc818b 0x1a43a580c5089e 0x1dac049845f00ae 0x326235861d09b2) (w 0x1dc42df80330d99 0x31422786930192 0x11ac30e80690e96 0x15c358809308be)) (q (w 0x1daa019c4d90ed6 0x154429b876109ae 0x117c39e8b0300ea 0x1ac401486f50126) (w 0x1a6019872d00ae 0x429b893d18e5 0x764039806f0106 0x36c146818b14ee))))) (q (q (q (q (w 0x24c2408761005e 0x15c35880290dea 0x1c24034872d0a8e 0x1774235861d014a) (w 0x2fc371803307c2 0xf1406087968107 0x20c26b876b1182 0x1cb4049846b0c3a)) (q (w 0x1daa041c0690066 0x110400b83c50972 0x11ac30e872d0126 0x263c2b540c18066) (w 0xb5c1e283d718e6 0x106c05a8441002e 0x151c10e87410d9a 0x1d2c23586670c3a))) (q (q (w 0x1cb402b86b10106 0x2e9a062c0930066 0x34c349817505e6 0x304198833f0ed6) (w 0x187420d80b5002e 0x15c041874b08d6 0x31404980330e5a 0xcfc01185ac8107)) (q (w 0x20c3668ce30d26 0x1cb403483bd0c0e 0x8e02b86b10066 0x1402085ad0e59) (w 0x1b3404c8ce30d26 0x1ac4011876f07ba 0x43c11c403380ae 0x227427f8709048a)))) (q (q (q (w 0x30d43b885e50002 0x121c16c851f082a 0x164c27e84410a06 0x2fc371809309f6) (w 0x8c3b783dd03ee 0x1bd403780730066 0x1a602b86b10052 0x195429681ad08c9)) (q (w 0x16d404440738556 0x1cc16c82df045e 0x1a41ee81f709fa 0x15c35880230ede) (w 0x108404980290dea 0x164c0198427084a 0x1ac4011876f07ba 0x110401486f500ae))) (q (q (w 0x1ac4011876f07ba 0x1dba039c09300ae 0x15c358802306b2 0x2ac44740838126) (w 0x175c2db85e5010e 0x13fa043c1d50bb6 0x1dc4043870904d6 0x1a40398083084e)) (q (w 0x1dbc0fb83dd0066 0x1bd402b86b10046 0xa9a011c0930052 0x126441940338366) (w 0x9340ed405788e6 0x1bbc24a86f280d3 0xb6c22040738dda 0x18342e086d08107))))))) (q (q (q (q (q (q (w 0x1ce039848300ea 0x223a019c2770065 0x9143c940878522 0x2ae24a8c1c8113) (w 0x17b414180870dd5 0x21e24385e508d6 0x50205ac63707c1 0x80c1c840bf98aa)) (q (w 0x31646786b88183 0x1cf2064c54b0edd 0x3361e283cd199e 0x62c3c9829308c9) (w 0xccc211840881d7 0x40e405893c81f3 0x43e07c81f90b46 0x24f2089c1e70a79))) (q (q (w 0x22fc0c641199256 0x4ae21882fb058e 0x632096c7890ee1 0x6043ab412f86a2) (w 0x30d419c41318e96 0x95c06585a30556 0x247c1ea81228267 0x48e19e8537002e)) (q (w 0x4f623884f10ed5 0xd94427887b10f9 0x1cf41e083bf056a 0x131426380cb0c5a) (w 0x12ec0f386730402 0x18cc328854f08de 0x128c1e285ed0cb6 0x1c2c268846b0906)))) (q (q (q (w 0x2cf2065c5210e0e 0x23c44a58ae911ee 0x59c28d41698886 0x195c47d41758696) (w 0xf1402141818b46 0x6b6316862e8087 0x1a1435188f10e21 0x71e0b2829e8367)) (q (w 0xc92029c00d00a5 0x7bc0e341c985aa 0x19ac10b8bf8838f 0x766186805683ab) (w 0x14520f7c92b0881 0xc341df41f58902 0x2fc42ad41f986f6 0x167c3c881e7048a))) (q (q (w 0x21e043877083fb 0x11ac320804d0165 0x11d441888ba809b 0x8e01187568437) (w 0x10ea10ec533128d 0x1cca10fc2250962 0x24c3ab422d8d6a 0x1fac45d8a888127)) (q (w 0x128415a8948845f 0x86c5e888ae8473 0x11dc47b836284af 0x154c116830684bf) (w 0x8b6397872b0e66 0x1c1c38183b90dfd 0x1a8c158870e84e3 0x1f4342427581b6))))) (q (q (q (q (w 0xd6a03ec7070dfe 0x5e4387417182e2 0x5e6383870b0d46 0x29dc0f380890549) (w 0x4a6094845c8113 0x208c28a80630b95 0x9ee2a686e284f3 0x1a1438884530e15)) (q (w 0xcf434042818e06 0xa7e1e685368533 0x11f43188bad034d 0x142412983650e7a) (w 0x14843c9887d044e 0x120c328818b090a 0x89e2408278834f 0x89c24880331489))) (q (q (w 0x133a019c2791842 0x502113c537063a 0x19fc365815f01b6 0x275c2b742798d9e) (w 0x199c21382550a06 0x168428a42a188d6 0x326c2d642a99046 0xab635186850dfe)) (q (w 0x29a158c33f099d 0xf4c282405b80b6 0x4be095812e8567 0xf842ee889f0111) (w 0x5e41e287ee856b 0x138437187f1056a 0x10e42b987ac82f3 0x1fc41a885f108ee)))) (q (q (q (w 0x4bc0bc8589059a 0x204414b412f8902 0x16e64480a700b6 0x16a03ec2b500f9) (w 0x5260958c890292 0x3be18880ef0edd 0x1ac4097847504be 0x5ac21c81250292)) (q (w 0x5e615a870882d7 0xf1423a84150a75 0x8b43a5836d1092 0x4ac0a4816b0e7a) (w 0x11ac32d83bd0c1e 0x138a0a4c12f0052 0x11d447b8403026a 0xa42408431005e))) (q (q (w 0x3bc458416b8b12 0x16c23a84770d62 0x5240b580e3001a 0x17342a6405b825e) (w 0x1b8c44f80ef87c2 0x1ac209ac8f1026a 0x52615c876f12f2 0x1d8200fc01f01a5)) (q (w 0x1cf409a822d0292 0x183c32d812f00b6 0x16e01183bd08d6 0x494097c77b08e9) (w 0x1aaa09ac99107ce 0xf1403986a30c2e 0x9c20b5c02908ea 0x28d2138c6a300ea)))))) (q (q (q (q (w 0x10fc3f984d505d6 0x1b8c408848702d6 0x37c28f876b00fa 0x14439e82710316) (w 0xcc095860f0446 0xef451b8957026a 0xd8a02dc02300b6 0x23a423c83c105c2)) (q (w 0x18fc3a8407d87d2 0x4a209ac70f0efa 0x1b8c1f085cd007a 0x3ba094c02909c2) (w 0x22640b5c6e301b6 0x9c62ce87610146 0xbc051817912f5 0x8b214bc0290902))) (q (q (w 0x183c14b873d0292 0x4a4235865b077a 0xefa138c76104e2 0xfa405b8273103a) (w 0x1cc43a5407d80fa 0x1cf4384876f0ee2 0x25fc0d6848884e7 0x1cb419a83410572)) (q (w 0x1dac3b884710d26 0x11ac01d86410ede 0x1f439e84830c66 0x11c462b872c835b) (w 0x18cc13981ad0dc6 0x1cf413884830ca2 0x6b63b0812900fa 0x9ce474836308f1)))) (q (q (q (w 0x4d40fb8121078a 0xec1458ae50d9a 0x16ac1de86190d62 0x1b8c235866707c2) (w 0x6b4138812902f2 0xd6c0a8813c8243 0x6b423586410516 0x48400684770662)) (q (w 0x2dc0b5812904e2 0x4a41388121001a 0x183c0a441218ec2 0x48439e822d077a) (w 0x11ac32d8129035a 0x48602d80230ec2 0x4a61f3812f1321 0xfec112827d0ac5))) (q (q (w 0xf9c0068474825f 0x1fac1fb822e827b 0xfc43cf84128293 0x2f720b5c47508ee) (w 0x5ac45d842f0ef2 0x52612b81490252 0x9f42ab838508e9 0x28c2e588b70a2e)) (w 0x5242408029005e 0x149813a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(4,370242004494155684002153376734995881852945),(6,995415378846400626),(7,534855084482549830733255573648),(11,12987016787981905813536),(12,1761313),(13,5030634340138847922045896944132233),(14,139104395567159),(15,524949448326762073043483459729),(16,9335047882586253582369),(17,1835201),(18,1139534413333717165),(20,1581239),(21,76473745587108477003858034),(22,15200409883151800991773),(23,8338914727845095194738),(24,981902929555505267),(25,9335174029558597238898),(26,1139547609419292786),(28,1117024664621424808),(31,8486511185785705512993),(33,76472675635365371458289696),(36,9150666050926625734753),(37,8892375591353576726673),(38,2434168957718266375670546225823776),(39,105563317993505),(40,136904298733721),(41,76473745551076932749303922),(43,9335174024612539990130),(45,9335133491664392765495),(46,5132066189152294008878099034480755),(47,1504281447962894406),(50,126034796605192810220724249),(51,98410049232918),(52,4611978784842451255321),(53,1008911879848984609),(56,614090803336724210853124178064),(57,569518312129322200471960215577),(62,1080987620057137305),(63,9335047880387297435681),(64,563016481593065532),(65,76469022639588679740751904),(66,76169411023201242790191159),(67,9297676962844849397792),(68,11437850583653882978342),(69,118211728785612),(70,72543814286609954829639744),(72,7084387473003888517145),(73,1835041),(74,1035946124077326450),(79,6369444173129997105282663248683041),(85,4421921855087796122036992874258511),(86,563003284097597469),(87,1116998272919207993),(88,8302016736098048508057),(89,35738154827808),(90,9298276011422801903648),(91,123709823836305),(93,8276094731445308140653526317793302),(95,1360219033223684134),(96,11806461178467112427545),(98,9298244504365405536280),(99,1008911880117485601),(100,74957570217160815872958496),(101,337599989490874137266487351415016740306976),(102,1040445321497026649),(104,1121499123834781831),(110,104581233990652157318070354),(111,981848498159411250),(113,139103321989277),(114,101167351873582),(115,127005875298350),(117,4243043903368260231190),(118,2213875031462885261318),(119,131951059394598),(120,1819518574713471015),(121,115461137539186),(124,12987070831176561827872),(125,12550856818),(126,9187577558970179969070),(128,9150593984536695742522),(129,1010265462141119302712112185369),(131,702645114417717281),(132,623996741243946144036853047321),(135,58488567355921001171205125268318715929),(136,1342132616232787978),(137,101709188038688),(139,614085967374930066595136536608),(140,1010265462141119307110360383520),(142,139104932995297),(144,9150666050927297249335),(145,7464798281412636652808848835993632),(146,139103322169489),(147,1121523313090437255),(148,9187559536327413842064),(149,139103322202227),(150,9297667955645594591264),(151,623997043992405335448029986969),(152,1558368631003512914),(153,479133691218048271657400916156215307010077),(154,63145348291008883589319002928257589277),(155,62266764097633004798017568),(158,9187491978484712587378),(159,166029477404714),(160,166029477404710),(161,74962256289190363632361504),(162,8486322008206566809616),(163,12987052816778924843040),(164,623997044287575776219920605370),(165,139102583791803),(166,9335169499568207233057),(167,58035302232922387886039072),(170,1892398),(172,106114617548957),(177,11806461178465904492561),(180,9335169517713907490961),(182,136902151102633),(183,9150593986731289845789),(184,623996742092847706080403488920),(186,34155991763765507513384977),(187,7504776310391119793763775733227530),(189,132504104542361),(190,119861196939379),(191,123709487784050),(192,7626493056676983223108830841110568),(195,93696215650149293718151206),(198,139103322202320),(199,34456525915544702910005266),(201,503638508511097501599067267999990800597032),(202,1080969473349263407),(203,132503701987442),(204,4169401059854355226653),(205,292766414526455825),(206,792357792782234157216927318032),(207,102816350888050),(208,4464404825654161514513),(209,819754100241612915),(210,11806461178467179749408),(211,69820078313762045165002807),(212,1017933924591100018),(213,34456636623030742931537938),(216,309514329630138468605683433504),(217,8301872570873602572304),(219,9298086840439994327101),(224,9150593972439249518625),(225,1139547609352282265),(226,503669413082284390307216468482192503595052),(227,11806425149669825126432),(228,1504251209178538057),(229,75264524637605818315497672),(231,1085491220087234717),(233,1396146674501828646),(234,76473745560066538073350258),(235,1396146674501730326),(236,9335174024612539981938),(237,292766964819165209),(239,229262804877394),(245,563016481593196636),(247,15052980063894223028256),(250,1139547610359152754),(252,1139547609620996210),(254,344407131724010312317364101568494544740384),(255,292759817054060569),(258,117657945710681),(260,9150422813657874776121),(262,6490995069910590485377454237941792),(263,508963388580814865),(264,824256599686324359),(265,616528899539132577154924429334),(269,123709756735633),(270,1121513417552896114),(271,9187519003929290678386),(273,139104932864145),(275,626472919717040038660436254752),(277,35738154893360),(282,1414163272303001642),(283,172627352576050),(284,1040422781106069575),(285,63225878470698),(288,1585320401323098144),(299,136904298946705),(303,8855450586256848289936),(304,126456119541907),(305,37478951172067865624117276),(308,1035928528602734689),(313,8855450584057825001616),(314,6288161051612162266237256459542575),(316,747788327763751478406345515036),(317,1360219040539344934),(319,76473561092630749182853276),(320,7140032174808780615930571496308768),(321,562985691509030944),(322,130868618315755808209887250),(323,15975704562301630013472),(324,12765709912188457246749),(326,463903200903553035),(327,1531950),(332,12322934004627232448591),(333,1441187618913452064),(334,1441187618913386528),(335,4464621025927757422624),(336,75262421235833074935398429),(337,14020939695027904798765),(340,76473745587089785239273586),(341,222656742391880),(342,74961001712418480406143034),(343,12012978235),(344,436899746691678225),(345,544998782669348889),(346,8486371531860354719791),(349,12987503185538090393632),(350,8043645193034236928064),(352,11806425149670160793647),(354,65894057930196371574030368),(358,1139542660073562226),(359,14832820437),(366,5030592236878368720418231051214880),(369,76473745632143375913828466),(370,76473745650164371560259698),(372,8154442781860782784658),(375,3221610538),(382,76473745564589931191795826),(384,53331616178208),(388,15200626076826045120544),(389,6862891440529069260833),(393,100948663637102303665315858),(399,76473745654661374050680946),(400,7708108006273021775885082789634080),(401,183623811194954),(403,826971452404439084787222855686),(417,8486470661088258408595),(418,9335043393282626437235),(419,292764765259038737),(420,9335133488915277914257),(422,9335169526510873321587),(425,11437373171306787553299),(429,76171477090079192420417688),(430,136904298438801),(431,626472923775778646273631125618),(436,34759974995184208725999622),(437,37783396502006285545832488),(439,27506272503543844001349638),(440,1845914700889494800026899499376646),(444,1013430877135446130),(445,120410953375858),(448,69521278376644494291419251),(449,614090802119094952709451423792),(451,8117553798412569755763),(453,13691846741),(458,14020088505352482938909),(461,37783101264017565820608544),(462,1103501769634365555),(463,11806208971389616201745),(464,864776900563828769),(466,12987052816778589241376),(467,5030631855191235327246594361122848),(468,1139531666031222972),(469,74961001311562375147143200),(473,190221686366282),(474,1540279456911474710),(476,103367400792108542871592982),(477,1558296054712647754),(478,428),(496,432),(497,1139527816330846322),(501,11806425149670160719904),(506,136903761952921),(511,62129386946608),(512,12986944724889504055321),(514,1414199006430904349),(515,76472675203001115532853273),(516,1585320401323032608),(517,190221686366290),(519,1558308699096408138),(521,8117553800061971415155),(523,792357796324418850233786949664),(526,72542633564357355064721440),(532,871582331471207838678326116464),(533,11806208973589176360985),(534,136349642858551),(538,93696215596118192817561625),(544,53332488683552),(546,29319845722916825407553568),(548,100617260425262),(549,563016481593032760),(554,7140032177226189398194071995605024),(555,36574249231379233229103110),(556,12323460986806127427663),(557,563003285842886688),(558,11142869350701659979823),(562,30790016974870),(564,544983387359035417),(565,413),(566,66528238829624),(568,136355549855849),(569,1139547609688113266),(577,420),(579,416),(581,13209463093723271061542),(582,424),(583,136902151200949),(585,6174761042),(586,4243215057748501389391),(589,139102986346675),(590,114859759342597481028821024),(599,1080987069696835665),(601,75264635300050911911919730),(607,53332220182560),(608,74962256122560483270262928),(612,277331515386208960439967612972),(613,7383589410300383460056998363881504),(615,53332488618016),(617,9298023790046486437952),(629,132506252443863),(630,1657386792527921200),(631,1657386792527724592),(635,139104395993241),(636,9187564039927108395208),(637,544988887132012576),(638,66527433523256),(639,76471494611385895008600089),(641,563003285641101341),(642,4464630028179209642009),(643,15503655095),(645,856682315837033566918966566918),(647,134705409581170),(648,134704335839346),(649,1022435324926681202),(650,1139547610090717298),(651,134155586650226),(652,134154512908402),(653,34155991687204313848217632),(661,2535598340524442603861469882122289),(663,1666466566462398514),(664,1581110),(665,136905641074802),(666,139104395993303),(667,508960090113040416),(668,544997684231667760),(669,63228093358167),(670,35737886392352),(671,792349332072929274772731658272),(673,9298280536463375671411),(674,1139547609687761010),(677,36574175444396339576037408),(679,1693419988130267192),(680,463919145969901590),(684,544988887064903712),(685,7600923335263932358715),(694,279807093454649707523289243680),(695,1711436585662906428),(696,563003285104230429),(699,1035947775424593999),(703,8855220860884947009568),(704,1139547610761887858),(705,8265069192107898028065),(706,508942496047562769),(707,35738154893344),(708,1139542662221308018),(709,563003285842821152),(710,9335174029561080242357),(711,34156139261156903793066016),(712,9150449851753615007760),(713,544999332492271641),(714,136905372737693),(715,11807033205447031390240),(716,7121235878425588523030),(717,123709622419609),(718,123709756219537),(719,508942495779250208),(721,224853617901608),(722,8855220860884946976800),(723,3023169),(724,869227167366897686),(725,3547451),(727,4612194978516896579613),(728,3514641),(729,563012631691485213),(732,62266763696777452650233873),(733,4612231017210392829981),(734,36269877760486248263516184),(736,517963990832963606),(737,1532038),(738,164380478373928),(739,1139534964968824946),(740,67707889516590669651984416),(742,3547439),(743,37783396483989687744757812),(744,76473745564587181741637746),(745,3285347),(748,100059920670745),(750,3547447),(751,136901480038553),(752,3350841),(753,1008911880117420065),(755,108202661326189092844003375),(757,9335169510015715663987),(760,1116998823077904536),(761,139104597278781),(763,3547457),(765,8523233532199616700531),(767,101167351881842),(768,224306009833544),(769,2892111),(770,3481935),(771,3514703),(772,3383639),(773,8486488680434771607666),(775,3514711),(777,3383643),(778,74960116079530312219459616),(780,3514715),(781,1139543211977154769),(783,1135012671697158205),(785,124259646742642),(786,279807093454708262015361998880),(787,96723363845181756778397728),(789,1017931725567844466),(793,3449191),(794,3481959),(796,11806425149669892284448),(797,1360122824748253201),(801,1035948325248549011),(803,56628540211247),(804,1121520566459342962),(805,56630687948874),(807,79172421165135),(808,3449203),(809,14757935755252007075892),(812,8855419025868775497821),(816,11806208973589243494429),(817,5111736710019457214804648511569964),(818,1040433780785995891),(820,414381198463688751),(821,9335174018562608398450),(822,132506252443801),(825,9150449853955188408377),(827,13577452218725958279233),(832,1504258906229702735),(875,436884901674221593),(877,8486511180284925698087),(878,869297544567799922),(879,270248416926621735),(883,123158188392481),(884,9150666030035837517881),(885,11806479192865622130720),(892,9150404799263056519191),(896,85772108046369),(902,105563586494497),(927,123158188458017),(928,136902151151773),(945,4027015218),(946,544971292731113504),(953,1121528812863414441),(960,76473745654661923538010226),(965,1794193),(966,31133049948876931300982831),(968,508942496047685664),(969,63225945612343),(973,12281389107),(978,9150287688076867641403),(979,11437819058456290058278),(982,9003029041347177382002),(983,11437526296992653131814),(984,9335169523761758806131),(988,2629947),(989,3383355),(990,9298194926832661831741),(991,1121528812796190873),(992,106115288629401),(995,13577312602188029632529),(996,132506252411087),(997,11806208973588706598929),(998,3514721),(999,279803768576604373966018437152),(1001,9298140911124588765262),(1002,139104395993304),(1005,139104395731097),(1007,12323460989013405073487),(1008,8043618171438351753274),(1009,1286278),(1010,69520097640890996618215539),(1012,29319735037954830299922472),(1016,139103322103961),(1017,139103322218696),(1019,837770147146121331),(1020,12987070831177367224352),(1022,1932092624492707862),(1023,1121530462734590009),(1024,123709286916303),(1026,1794182),(1027,8486340044054076735603),(1030,1139531664151781490),(1031,1013428675495010440),(1034,3416445),(1036,9150593972441799458873),(1037,9187496480434736799858),(1039,96718677764131256539545629),(1040,13577312602188029493265),(1041,1139547610090455154),(1042,2398346971951317434400),(1043,9334894775044209459368),(1045,3416411),(1047,1139543211641249949),(1049,1139547610493419634),(1052,1558308699163549783),(1056,139103322177693),(1057,6936818046562150465651),(1058,123709823811729),(1059,14497275987),(1060,846820506821127387566534443087),(1061,8486340029205837258813),(1062,138548934615101),(1065,116560246309013),(1067,104580127104908852632109134),(1068,3481969),(1069,1135030266030686301),(1071,11806208971939372072977),(1072,6936818044912748806259),(1073,1695890),(1074,1116998273120706712),(1076,139103322177681),(1077,8043428983966091452445),(1079,215418191484335433024773636102),(1084,136352327213111),(1086,13651153631026661179442),(1087,83568722632727),(1088,1139547611030315221),(1089,1121523863517569138),(1090,76473708756653131980701811),(1092,13872496542762007986201),(1093,2398346976349431128102),(1094,1139547610493157490),(1096,13577312604387119996975),(1097,1103481976277581939),(1101,292764765258981393),(1103,126447528566823),(1104,83567246254135),(1106,1035946125889749126),(1108,76473561110659443088392348),(1110,623984649108152517628323569711),(1112,123709622509772),(1113,8302030246898474532978),(1114,136902151209131),(1116,9150512907648506642489),(1117,123709890977992),(1118,134152969150578),(1120,12987016787981637378080),(1121,1139544862251253964),(1122,136903694032953),(1123,837770147750010995),(1127,132506251927705),(1129,9335169517714377220211),(1132,1859759),(1134,792356585258722879859044245536),(1135,8338910223695174844530),(1136,1139547609687883890),(1141,1117016417008984216),(1142,8486186851289478258712),(1144,139103321661585),(1146,1974499),(1147,15101296841),(1148,139104060407869),(1150,1842040971433844776),(1151,1044959371652808806),(1152,34456525915544702910005271),(1154,1695790),(1160,1139547611030061237),(1161,27506161805062804009533446),(1162,136904298914002),(1163,139104597278893),(1164,569508639911113083534869594227),(1169,846779546229653676),(1170,8855365002463449587776),(1173,1837521980254511180),(1174,12349530226),(1179,139103322112157),(1180,75264487699076176057335889),(1181,138548934844507),(1189,123709487816849),(1191,76473745587107379573063794),(1192,15101239504),(1194,1139544861982859464),(1196,136901480063090),(1197,28724166703),(1199,9298276030116445962354),(1200,8265006121920630620221),(1201,119859250954375),(1203,5756032738067560767504),(1204,9335174024612942643314),(1205,127008023134343),(1209,1504264403250888721),(1211,1105966),(1213,1196078),(1214,132506252435609),(1216,1139547610761625714),(1217,105562780868657),(1218,12618090910408166268998),(1221,132504104689837),(1224,136904298914000),(1226,136905372737755),(1229,1819489987075645487),(1250,136905372737756),(1254,118761685852295),(1279,9187564044322335940742),(1282,14020088512500852293692),(1284,1842034374364004401),(1298,279803768724178326555694850080),(1302,96718677547955175890878481),(1303,139104932995265),(1305,1121520016770400409),(1307,139104932864208),(1316,981904030141407378),(1321,106115490029721),(1337,111829918476942290041921591),(1339,11437499272096421175334),(1349,1859699),(1359,995415378779332754),(1360,12282282131),(1362,1135026963334570077),(1375,9298172442927037055132),(1393,1135028616763613340),(1394,1135030815786868892),(1396,123709286916241),(1403,12322888965331752706065),(1405,869293695874433181),(1408,1117015867252736089),(1409,123159664853081),(1412,136904298659993),(1424,9150688559029829476539),(1431,13208337187767973437478),(1435,1974318),(1437,9298276032309361516649),(1438,9150598488137800417432),(1439,12349530246),(1442,136354877808745),(1450,1139543211641364653),(1461,6899911046515666509959),(1467,1040432131317530791),(1472,136905372475561),(1477,9150620988537844391975),(1486,11807051219837286547504),(1490,9150688561780017922200),(1501,123709555376273),(1518,136904298856652),(1522,132506252443793),(1528,9335174000970690699378),(1537,9150404801458388541468),(1544,8486150848334338334799),(1545,136343804387383),(1548,75264635291046463315312792),(1549,6715299469142836846608),(1552,139104933027954),(1564,138542827675707),(1567,85766269542459),(1568,79169199677487),(1579,108202698242195238399959087),(1580,121510330310792),(1582,1121530463137374361),(1586,138553095626845),(1591,8486470663288825249975),(1605,7896044216647773003834),(1608,106115422855313),(1612,7895909108658951888924),(1620,9298086840441269624910),(1623,136902151053457),(1638,131956832059439),(1648,127005942538386),(1649,1286289),(1650,12349530257),(1651,1507511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13841f085cd04f5 0x138401e86e3113e 0x5cc03a859882d7 0x220c35880d30e7a) (w 0xec37182b5027a 0x2b9425e812f0e12 0x5ac0a4835d195e 0x5b43a08afa825f)) (q (w 0x1dc420286cc82e7 0x62c371817302f3 0x1c241f085ab056a 0x6b6107869282e7) (w 0x4f439e872d0ed6 0x5ac0a4812f02e6 0x16c090812f8ec2 0x10d4358405b8046))) (q (q (w 0x17743ed81218ede 0x1d8426d86e307c2 0x16c01185350e7a 0xd6c0a8845c8293) (w 0x136c04e816b8dc6 0xa41f085cd12fa 0xa8c17b84c882e7 0x1d2c334840b072a)) (q (w 0x129c38487710d9a 0x1dbc058873d18ae 0x105426d872d0dc6 0x1864272866d119e) (w 0x199c1f085ab077a 0x1364241863308d6 0x73c27540b182e6 0x5cc0b8816a82e7)))) (q (q (q (w 0x5ae01483e10b9a 0x2cdc1f085dd0241 0x1d84058816b0e7a 0x2c60a4805b0046) (w 0x174c2b783670ca5 0x11fc12a840b030a 0x1dc4366874b02f2 0x1c243b082b50bce)) (q (w 0x16ac33386330e5a 0x120c30c86e30e7a 0x136c0e583e108d6 0x265420a8ae3077a) (w 0x151c2ca89c509b2 0x16c0588121945e 0x4e4022405b8046 0x2c609c8114808b))) (q (q (w 0x1b8a01dc03b0dc5 0x4e43f2411591b2 0x5ae09c88068293 0x24620b8c13913fd) (w 0x56437141738272 0x61609c826082b3 0x248a0e5c1390685 0x4e42bf41cf8272)) (q (w 0x89609c85a483ef 0x1b8a09cc1390981 0x231c37141d583aa 0x5b60b686e2845b) (w 0x84a117c0190e79 0x564069421386da 0x8d20acc16d0e82 0x7b40e2810d04a6))))) (q (q (q (q (w 0x112c2ee85ab0ca2 0x4360c583e10906 0x7a0b6c4dd00b5 0x1b7a00fcae911d6) (w 0x97c077831111f2 0x10c40c6815506f2 0x8c02d816d0256 0x55402d418d8e12)) (q (w 0x57c11c8820838b 0x1cf202fc69300be 0x4941e286b10a0a 0x1dac02f886911e2) (w 0x3540e2872d0ede 0x11ac320816d0112 0xf842ee83bd0c0e 0x8d6384802300b6))) (q (q (w 0x94412782f910dd 0xd0436f83230b52 0x1dac3a586cd0d26 0x35c06c83bd0c0e) (w 0x23c439e80ef0e5a 0x634384816d00fa 0x8c02d80e302aa 0x9dc092801e81af)) (q (w 0x1b7c077401f8be2 0x17c4122801f031b 0xb342c480e301ae 0x8c384823502aa) (w 0x7e02d84d700b6 0x112c20a83c508e9 0xebc08640d783d6 0x1a4c4b9887d0a42)))) (q (q (q (w 0x1cb43b7876b0ee2 0x1f42ce873d02aa 0x120c32883bd0c0e 0x173a071c18b090a) (w 0x35c1c7854f00ca 0x1b34358842d0b76 0x196c24380e3013a 0x62c43e876b08d6)) (q (w 0x1dc429084830ca2 0x69c3a540658ede 0x5b43b7877100ca 0x1c24011805b003e) (w 0x1dc412a818c80cb 0xdaa06bc6cd003e 0x11b41ca82d1095a 0x10b420a88bb09fa))) (q (q (w 0x86c2ce8379078a 0x1dac3b886cd01ae 0x7c23586670ede 0x16c0aa809d0e12) (w 0x1b7a06bc0650046 0x12ac1b784930ad2 0xd041ff832309de 0x3bc34980d902be)) (q (w 0xef4303846b0c82 0x3663b5816d0e5a 0x36467185b30d99 0x8c0b6807d0e7a) (w 0x1dbc0e280650e12 0x7c3b880d70e96 0xed41b2851880fb 0x222403a81830a3e)))))) (q (q (q (q (q (w 0x196c39e820508d2 0x1ac41de860f08d6 0x4e412286de81b3 0x714384894b01de) (w 0x1dbc03e842d01b2 0xe52071c02300ca 0x12b4366893b06d6 0x13f42c980e30956)) (q (w 0x3640068475078a 0x1dc403e86b1085a 0x5b43b7876b0e96 0x7c011846b0cce) (w 0x7e06b80650e12 0x7a032c00d09d5 0x84a00fc05b09ae 0x62c3a586b100ea))) (q (q (w 0x4ac094873d0e12 0x5b411180510066 0x552019c01f0046 0x1dc43668255031a) (w 0x2743848033025e 0x16e011801f04ae 0x5e406a835d00bd 0x181c2ee85ab0112)) (q (w 0xef41f081550c82 0xcc09787bb0316 0x1cb43848023003e 0xea02fc76b02da) (w 0x1ac403a87090b52 0x1cf4019812f043e 0x5b400f805f027a 0xc4a03ec02300b6)))) (q (q (q (w 0x5e4205818906ce 0x1d2c0b6872d1276 0xef430c86070e7a 0x562044c3e10b56) (w 0x1a4c1a080890b52 0x1ac439e807500fa 0x1dac02f821f027a 0xcc097816d0e5a)) (q (w 0x16c3848023003e 0xcc26b81208067 0xa437a801f0046 0x5841238180803f) (w 0x1d942c3865b02ca 0x892019c1f308d6 0x338c348405b807a 0x96c0a9822a80bf))) (q (q (w 0x1ebc0eb8059031e 0x11b42ee84a90a52 0x36c1f084fd0896 0x3b202cc1f30e0e) (w 0x177406d81d700f2 0x1f6115815707c2 0xd0428d408983e6 0x2104221804281af)) (q (w 0x128c0b380d68087 0x1c1c38586ff0d0a 0x244c3f083ba81af 0x233c1e483d10762) (w 0x1a8c02c86ff0e06 0x1a62071c0790e22 0x59c49b83e315d2 0x161c29e86d3048a))))) (q (q (q (q (w 0x3b623585ed0cc2 0x3be2af852f077d 0x43620a824511c1 0x1f8a090c15d0c8d) (w 0x162c38b412f92ee 0x116a0acc723124a 0x199c2f684190642 0x16e4343416188d6)) (q (w 0x1e4000811882cb 0x76a000c0f906a6 0xd1c0ce41198c3e 0x5e60b3853c82db) (w 0x1c6438f829f0e25 0xec08341818e42 0x1b5405e869a8313 0x63e43586c6831b))) (q (q (w 0x1dc3b182950509 0x62c11783e108ca 0x69e0ae84ec833b 0x64a0acc1590e31) (w 0x167c3c881c703d2 0x7160e486008327 0x21c0e3c01f0e39 0x1cb40918760810f)) (q (w 0x18743ab876b0ede 0x24142b2846b0c82 0x198404e86cc8247 0xa6439e80ef03ce) (w 0x1cb43b088c1078a 0x18742f687570ed6 0x19441de860708d6 0x7c38e81230906)))) (q (q (q (w 0x72638489050316 0x1d2c0cc812f0d99 0x72438e87570ed6 0x2120ccc709003e) (w 0x21a042c01f013a 0x25ea0ccc7090332 0x12bc3ef40a38146 0xef4303872d0076)) (q (w 0x66448280a30032 0x1ac421586cc8147 0x7260f886ae8333 0x1c24043812b0145) (w 0x260c122834883d7 0x21e42cb8587029e 0x11ac2f681cd003e 0x21040f3814e840b))) (q (q (w 0x3be00f83e701de 0xc9c23a82d10fe5 0x1dc03c83c50726 0xae41dc8a73092a) (w 0x1d2c10280ef0e7a 0x183c303872d0ec2 0x120c328818b077a 0x1c24482801f0e3a)) (q (w 0x21c3b580a303d6 0x193c22c40798e12 0x181c077c74b0076 0x24143968019077a) (w 0x1e4051812b0ed6 0x1cb40d687608147 0x28c0428708829f 0x1dac077872c810b))))))) (q (q (q (q (q (q (w 0x1e400c8905010a 0x1d8203cc3bd0c0e 0x71c03c876b0242 0x216126823680f3) (w 0x5da051cb090d61 0x8ec075840f004e 0x194411783bd0c32 0x55403c40eb8906)) (q (w 0x1dac0ae859681df 0x11ac2f681cd0243 0x17b40c9876a82ef 0x120c328818b08d6) (w 0x159424281770a8e 0x3bc03c801f038e 0x21e38480870e12 0x24c09580eb0e95))) (q (q (w 0x1e424281c70e12 0x24c0434079810e 0x28e0f880a281d7 0x7c5ce81e71826) (w 0x71c03c846b0bda 0x1c2404f80eb0e12 0x17742d58087038e 0x244203cc0ef07c2)) (q (w 0x73441182a90376 0xaec2c0408780f2 0x15b42fa84c30f9a 0x130c312409f87d6) (w 0x9144708981082a 0x128c019409f813e 0x11c4019876e81d7 0x59c075869081df)))) (q (q (q (w 0x3bc38e41778eca 0x7c2b2870900f2 0x3bc0a1871e81df 0x24c00f81cd0246) (w 0x4840e340ef82aa 0x3bc091c46b0bda 0x3be049801f039a 0x64e3898925044d)) (q (w 0x3bc0d6c115010d 0x21c26e848083d7 0x64c38c420581de 0x1e407782050e3e) (w 0x2fc43644193803e 0x79c122824b013e 0x1dac2cf879103fa 0x1c2400f82050326))) (q (q (w 0x24c0f580ef00f2 0x1bac59d803281df 0x83403c8c130ede 0x1c240e6846b0bda) (w 0x73405a4033803e 0x2d6049801f01de 0x122a077c0ef0ee1 0x139c318876103a2)) (q (w 0x16ac2958a09046e 0xa0c241863307c2 0x17b437581e9049a 0x1e4077876b08d6) (w 0x71c05a85470e12 0x13740e2872c8327 0x107c21184e9097e 0x151c1cd852b1412))))) (q (q (q (q (w 0x1dac1de86070506 0x2d403c858703d2 0x1c24077824d0326 0x1daa05ac757038e) (w 0x24c05a40ef825a 0x5dc3d28614816b 0x1ba420e412d839a 0x159409788f1025a)) (q (w 0x73438481c702aa 0x4b603c80b5003e 0x212a076c0ed0ee9 0x3b4021841d01d6) (w 0x55409680af0b0e 0x15940e38709003e 0x3ae05a81cd00f2 0x3aa076c7fd0779))) (q (q (w 0x55401940eb835a 0x1ac2019c0eb038e 0x79c519412d80d2 0xfec097861f0b0e) (w 0x5e434d4177803e 0x1ddc35c835d03e2 0x5dc09686b90232 0x71c05a8709003e)) (q (w 0x48a019c03301d6 0x3ae01981cd003e 0x46612281f70e39 0xfdc3f988e1108a) (w 0x1624043848112d2 0x3ac05a8079003e 0x8745dd40eb8066 0x3ac07781c68247)))) (q (q (q (w 0x1d2a019c0330e12 0x5a40c440eb9276 0x2f436640ef91e2 0x5de097812d8d26) (w 0x41c038844311ed 0x3bc0bb41798032 0x2d40d681c70b12 0x260a077c03300f2)) (q (w 0x11ac2f68b9d0076 0x71c384801f1826 0x48a0bbc76b01de 0x260c5ce412387f6) (w 0x636097818c8313 0x15bc0c4851f0ffd 0x11d420a818d049a 0x63633385ed07f6))) (q (q (w 0x228423585ed0311 0x1c2400f803b031a 0x11ac0e38177016a 0x3be3b580ef0066) (w 0x17b447881690331 0x166a0b4c58908d6 0x24dc42082450752 0x4b416080d90886)) (q (w 0x17b400c88790ede 0x1e4384816908d6 0x71c01980b5003e 0x130c4aa403381de) (w 0xcc44b4889107ee 0x21c6108a370902 0x19040e380790066 0xce07780b508d6)))))) (q (q (q (q (q (w 0x1e635980b90d9d 0x2e72019c0330ed5 0x17b4384801f02ba 0x71c077803308d6) (w 0x71c609876b0067 0xcc0f380a2810f 0x1dac04381c7016a 0xb601686cc8067)) (q (w 0x61a043cb370065 0x28e383826301b6 0x29dc05ac13b0475 0x7cc2c385650146) (w 0x55c0a983e10bba 0x2a40e380870eca 0x1e9a051c03309ae 0x7cc2c3884b01b6))) (q (q (w 0x1afa054c3e10bba 0x135c05440d98266 0x71c04380330146 0x2a667186928147) (w 0x2a2077c3cd0105 0x71c0f98087068e 0xefc1b281308153 0x21c4ad86190c16)) (q (w 0x3bc39e8083078a 0x17b400f80a90a7e 0x7340e381f308d6 0x30fc06c40a38146) (w 0xf6405180cd026e 0x2a429f808307aa 0x1f342f6815302ae 0x256c23587650b0e)))) (q (q (q (w 0x71c0f98087003e 0x1cf2041c0930ede 0x1a1421a80a3824a 0x21c2b287070366) (w 0x10c36640a98106 0x7cc1a380a90cc2 0xf842ee846b0bda 0x135c0e380870106)) (q (w 0x15d2021c76f0066 0xf14236851f09ea 0x7cc22189371082 0x4b447881988153) (w 0x71c02187090152 0xcc041846b0bda 0x2f9404886a28087 0x20e00f8443119e))) (q (q (w 0x1afc05c80bd0365 0x1dba041c5650106 0x7e418f40438086 0x29dc05a853c8123) (w 0x21c38e83e10bba 0x8da054c01f0e12 0xf842d586470522 0x1c7405487610316)) (q (w 0x2a60438709003e 0x6e44c084f31119 0x2a441182a90376 0x10c01981cd0902) (w 0x24c054c03309ae 0x20c0ce8b36816b 0x2a401980b5038e 0x2f41498792817b))))) (q (q (q (q (w 0xcc05a81c70106 0xbf44a740838152 0x12cc1cc81b90936 0x308428a88230552) (w 0x10c0e684810106 0xcc26b80a90032 0x73400f86268087 0x20e021846b0bda)) (q (w 0x1dc2054c5950259 0x1c240c5871d010a 0x10c00f83e10b56 0x9640ab8900810b) (w 0xa6c29e81d303ae 0xf842ee846b0bda 0x2f60218770816b 0x7ba066c1610e95))) (q (q (w 0x3e414680010176 0x1d8439685a301b6 0xf842ee861d0eae 0x55c0a983bd0c1e) (w 0x17b437581e90506 0xbc39e84d908d6 0x2140198481039a 0x71c38480bd010e)) (q (w 0xbe06687568003 0x1c2404180bd0002 0x48c3584001838e 0x28b40f380bb8d26) (w 0x20c05e80690dd6 0x1c2404381c70002 0x623585ed010a 0x2034c07d045d)))) (q (q (q (w 0x1f24071407d8126 0x1640eb83c500ee 0x19cc06d807b12fa 0x1c1c38882750e1e) (w 0x177401981cd003e 0x10c1de861907c2 0x21c03e8001045e 0x9340444059838e)) (q (w 0x1d8411787710ede 0x402181c700b2 0x79c0914059810e 0x1d84054819900d2) (w 0x165430f87090b2a 0x17b40428033003e 0x1640e3804308d6 0x135c000807d010e))) (q (q (w 0x30c35840018066 0x437a40338d26 0x1dc44c182828087 0xf43f1812c80b3) (w 0xffc18284ca80d3 0x11f42848549034e 0x168c11986310c7a 0x19042e68651027e)) (q (w 0x91c12482010bda 0x167c23583e10906 0x71a03bc15d0f22 0x11ca034c04100d2) (w 0x1dc203eca49153e 0x35405f402f805e 0x20e2cf81e703c6 0xf842e680430ed6)))))))) (q (q (q (q (q (q (q (w 0x20c0214085920a 0x71a041c3e10b9a 0x2c22042c4d9010a 0x1a404240878432) (w 0x554116804880d3 0x27465440858086 0x4bc36540898fa6 0x2243b885710532)) (q (w 0x2261de8607099e 0x2a6034803b095d 0x201405ec0610701 0x10c1168069114a) (w 0x1740f140bf82aa 0x1cb2061c2190bbe 0x30c58140cd80d2 0xcf429b8089078a))) (q (q (w 0x2fc39e8155019a 0x216021808500d2 0x1fdc07388050701 0x1daa05fc069045a) (w 0x232042c757010a 0xf82046c069003e 0x2340ae8043050e 0xd9442b408d810a)) (q (w 0x184c3e683bf002e 0x11142f685f5078a 0x7c42d861f07d6 0x134a061c15d00d2) (w 0x78c02e8159013a 0xf3c35282190bbe 0x14dc0c084cf078a 0x1a400f8713124a)))) (q (q (q (w 0x176046873d0086 0x1a41d58037095d 0x10c024808d0e7a 0xf3c12485bc81b3) (w 0xffc07b81af0202 0x167c3c885370a96 0x1cf400080d9067a 0x21402e815d011a)) (q (w 0x1bfc03b873281b3 0x152c026407780d2 0x1dc071c33d02ba 0x17404280d9090a) (w 0x12942f0820680ef 0xffc200804d1256 0x6bc184833d0a6e 0x574235859f0f22))) (q (q (w 0x256c3e680cd009b 0x1cf402e80770a8e 0x214000801f011a 0x12202ec7570ed6) (w 0x75203bc15512ee 0x144c22440858b1a 0xdec63788a51036 0x8dc3dc829a811b)) (q (w 0x3940c1824d03ce 0x1c2400284490ee2 0x254046800d010a 0x10c03b81c700d2) (w 0x1a4a03bc15500ba 0x1dbc25181750076 0xc07281e70ec2 0x55402181c70092))))) (q (q (q (q (w 0x85c208866a8007 0x19aa024cc2101fa 0x1f2042c35f1832 0x120428b80630092) (w 0x126610858d03ea 0x1a439e80a90111 0x1dc02180030092 0x3332001c15500ba)) (q (w 0x18e001804980d2 0x7c4ad87cd0099 0x25ac402404d8002 0xcf4064407786f6) (w 0x22600181c7019a 0x1dc414081b10e95 0x30c67182870c52 0x1dc066833d013e))) (q (q (w 0x2240e3815d0086 0x17602e80630006 0x22406685470099 0xc02e873d038e) (w 0x2fa001c7570ed6 0x822026c0690c86 0x32c06b871111a6 0x1a4001801f0e1e)) (q (w 0x174095805880bb 0xec001801f038e 0x8b405e88a480bb 0x176034805d0086) (w 0x216425186770199 0x83c34c4063891a 0xec03480630e66 0x2cc097884a80c7)))) (q (q (q (w 0xec031869102ce 0x1dac02e873d038e 0x402686f480bb 0xa0c0958734809b) (w 0x18e034868902ce 0x22041c382f50c95 0x18c02c873d0862 0x7c38481c70076)) (q (w 0x13602e804d0006 0x2740b3884b0165 0x13438d803b0d22 0x18448a404d803e) (w 0x231429e4059817e 0x12540b387c7078a 0x1bf437f87030d0a 0x11ac3208069003e))) (q (q (w 0x1a242ad858480c7 0x1d8a03bc069003e 0x92c33080898f36 0x11ac2f6820f0cfe) (w 0x8b43f1806300ee 0xec02c873d038e 0x134001805d0086 0xaa026c76b0ec2)) (q (w 0x30435840598862 0x18e2c4894e80bb 0x260c3e385a70f95 0x1a4c39686cd168a) (w 0x71c3848069003e 0x1dac04e80778076 0x161c0f380e4811b 0x27402c861f038e)))))) (q (q (q (q (q (w 0x10c08a81a9003e 0x1660268003011a 0x1de3b5812f00ed 0xac031862b05d1) (w 0x18e24081f50b12 0x161c0f385ff01c9 0x4bc031871d0c3e 0x1640268003003e)) (q (w 0x12403b80690086 0xe0400a87f68007 0x5603481cb0062 0x71a001c1550005) (w 0xe3b580030106 0x80c5ce40498126 0xea026c76f0d62 0x1a40a78069199a))) (q (q (w 0x8aa01dc003045e 0x141c47881e70c3e 0x2e944614059803e 0x21a403f88eb11ee) (w 0x164185804d0032 0x11ac2f681c702ba 0x55401b87e3003e 0xc37a803b0092)) (q (w 0x35455040598002 0x187c002815d1116 0x141c47881e70e3a 0x55401b87e3003e) (w 0x437a803b0092 0x21940798b7680c7 0x142838aa100c2 0x17b40264061806e)))) (q (q (q (w 0x18c030404d88d6 0x1bd401d801f00b2 0x143c48b40598002 0xe41fc849f0fe6) (w 0x30e43844061901e 0x7940e380610456 0x3a4009800b01a6 0x79c10a820b0cca)) (q (w 0x6540348507008a 0x1bd401d804902aa 0x18600f80590002 0x5e400f804d0e11) (w 0x5540ca8061038e 0x7c01d80590092 0xee3b5800300d2 0x31a024c219167d))) (q (q (w 0x13601b804919c6 0x394496850702d5 0x178c03580990432 0x437a801f009a) (w 0x16603c871e809b 0x18629985571775 0xdc1ae80490e19 0x13400086f5003e)) (q (w 0x71a024c0030076 0x13404380638066 0x400186f50076 0x2cbc38340038092) (w 0x40a01dc0690dfe 0x2cdc001404981f2 0x1de19f855880d7 0x1e63b7872d0d26))))) (q (q (q (q (w 0x17436640838e7a 0xdc134405d8e12 0x7ec00440878ede 0x58c31d814109f6) (w 0x1a140ad833f068e 0x256c2d880690dfe 0x173423585ed003e 0x66c366400987c2)) (q (w 0x1ec004408d8d26 0x2740e3808d055a 0x10c3ab808700d2 0x10a004c06b0ede) (w 0x684344407b810e 0x2ac60840958d4e 0x1d5c03d8078813f 0x10c00480150e7a))) (q (q (w 0xc26b806900d6 0x2a626b800280f7 0x17b40e388f100b9 0x6c35c40ab88d6) (w 0x2814456820302a2 0xc5418b85870166 0x2ac2288ae50c3e 0x254420a8b37003e)) (q (w 0x71c2358ce30cce 0xc1b08be50f16 0x28c09a401b80f6 0x6c3a886d31072) (w 0x199c2d5861919c6 0x105423583e1077a 0x1ec0018be50f16 0x71c04e805c8037)))) (q (q (q (w 0x17b403d800312fa 0x125202ec76f08d6 0x1c5c38d86a507a6 0x28e034801f0e26) (w 0x2ae342820910bd 0x2f623585ed02d9 0x80c0628a2d0cf9 0x2fe23585ed017a)) (q (w 0x2fc49b83310aed 0x233c05180950156 0x17b400d800300d2 0x10c00a873d08d6) (w 0x17602e806b00f6 0x71c03dc08d0e11 0x176035801b00ba 0x10c02e86650fc5))) (q (q (w 0x1a140ad828680bb 0x71c060c08d012b 0x1ac00d83e100ba 0x11200dc76f0086) (w 0x1c6457b871b0bf6 0x1a43898099045e 0x437a8ce30d0e 0x1994002405d803e)) (q (w 0x17446780a30187 0x1c844ad8607013a 0x2641178003003e 0x400d86f500d6) (w 0x1d5c1e6809e80bb 0xdc2c1803f0d02 0x26404e822f000a 0x7c4ad860700d2))))))) (q (q (q (q (q (q (w 0x406186f4813f 0x1f8c01b81c08147 0x26400f80a3013e 0xca04fc01b00d6) (w 0x233c02e87e3006e 0xce00d809f0006 0x1d4a02ec0930035 0x105430f853b0102)) (q (w 0x25f40228be511e2 0x8bc0018069003e 0x174019806b0036 0x2cf44028ae48103) (w 0x645f2836100fe 0x7c04083a10006 0x1fe02e80330036 0x258c040c97d0741))) (q (q (w 0x27e001801f006e 0x16ac35b897d0269 0xf8405c86670c32 0x53436987bb12b6) (w 0x27c03f870f0e42 0x6c035803300ba 0x1f8a00dc003003e 0x522019c043045a)) (q (w 0x10c04c800309ae 0x19940b5405d8066 0xcc021809900ba 0x17615086cc8067) (w 0x1fe00d89950005 0x5ca016c46b0059 0x1dcc2af81e1037e 0x72c0b540a38006)))) (q (q (q (w 0x2e6034806b0086 0x104c17a864b0ec1 0xf1439e8441082a 0xb40f380a30eae) (w 0x2e40e380cd0e12 0x6c019806b0086 0x1724645853e8173 0x7c0f38219005a)) (q (w 0x782061c46b0bda 0x1724366824b055e 0x5406180a3078a 0x1ac01981c70172) (w 0x1fc05cc0430036 0x1fcc5f2807a80ff 0xc0e380b907ee 0x1ee00d803300d6))) (q (q (w 0x28c0f3802d0e11 0x1ac02181c700f6 0x232016c01b0066 0x12840b8803b006e) (w 0x60c06f851f0aba 0x79c0f180d503c2 0x71c016861f0b0e 0x18d403f80150e7a)) (q (w 0xcc001801f091a 0x56021801b00d6 0x1340c2809f0009 0xcc00d8043002a) (w 0x5600184d700d6 0x78c0f3885f0d25 0x1dbc13480d301c2 0xc4068b37105e))))) (q (q (q (q (w 0x24006846b0bda 0x10c0e38069002a 0x79c05e401b99c6 0xf84097809519ce) (w 0x6c3ab402d99c6 0x6e02181c7005a 0xd9406e896304d1 0x21c16283c5077e)) (q (w 0xb61de861900d2 0x1b2429f824b0111 0x71c00d802d0e0a 0x11ac2f68009003e) (w 0xdc03c40098086 0x10c034873d04d2 0x263ab876f0012 0x2fc49b861b1081))) (q (q (w 0x338c0e3876f0156 0x11ac2f688cf025e 0xf82004c0030012 0x614002401b8182) (w 0x71c035801b006e 0x2605480430012 0x7c04e878b0bc5 0x1e2c040401b8012)) (q (w 0xc00f801b013a 0x24c004401b8012 0x233c6718062805b 0x260018009005a) (w 0x1ac26b8185014d 0xc00086f50012 0x43412040018036 0x206c63740098536)))) (q (q (q (w 0x104428a401b86f6 0x10c00188f50056 0xb604e80150002 0x3d40a9849d0fd1) (w 0x2cc213850301f2 0xb430f87110b0e 0x7c38286ff0d7e 0x1cf459b81c7009a)) (q (w 0x1a426b88f50036 0x11ac333861d0bda 0x400180150086 0x3264220402d813a) (w 0x79c10c853f0cc2 0xac20a84370ba2 0x6c0e3804d003e 0x17b403484d711ea))) (q (q (w 0xc00a804308d6 0x6e016809d0002 0x79c3b8805d0ead 0xb400d861f0b0e) (w 0x71c026801f013a 0x244017401b8002 0xc00d81c7009a 0xae000801500d2)) (q (w 0xbc016c07d0a29 0x13424087090056 0x54000801b038e 0xae00184d70132) (w 0x9fc47a8623129d 0x1a400f80911842 0xc000801512b2 0x1c2401780338086)))))) (q (q (q (q (q (w 0x71c000804d0056 0x44ca801b8036 0x79c672402b8006 0x1eb2017c587011a) (w 0xd84672895100c2 0xbc00c809f008a 0x71c03484810e12 0x187c00a806b0086)) (q (w 0x6c2ca802b0066 0x135c00f80030002 0xe11880018006 0x200ac1910001) (w 0x9b4000401b84ca 0xae0528000803f 0x2017c23d0001 0x28400040338136))) (q (q (w 0x10e12180008077 0x2026c26b0001 0x67c000405d84ce 0x18e137800080c3) (w 0x2034c23f0001 0x262c000406b8b86 0x1ee590800080f3 0x203ecb6b0001)) (q (w 0x3244000407f917a 0x21e42180008103 0x2044c8610001 0x65c000408d839e) (w 0x26607d8000812b 0x2012c0250001 0x2d54000409b8dba 0x27e0a58000813b)))) (q (q (q (w 0x442050c48f0001 0xa3c00040a38006 0x29e0688000814b 0x6aa000c8270001) (w 0xc05a40a98006 0x1b342d7872c8007 0x2b436740ab8ee2 0x2ce38f87590eee)) (q (w 0x1d7a05ac37b12bd 0x1dc39b40b992c2 0x14ea03bc7270d1a 0x2f639386c30836) (w 0x2fe19f80370d19 0x14ea00dc01b14a5 0xda439240c19276 0x20e41d9849305a2))) (q (q (w 0xef430c84150fe6 0x1dc449d8a048187 0x6942f788150e96 0x19a062c84d0e3a) (w 0x1714051406783ce 0x1f40f140a3823e 0x7e00f891080fb 0x55c08788fd0535)) (q (w 0xa6a024c04902a6 0x79c1ce87f30be6 0xe0403e83bf139a 0x221203ec0251162) (w 0x56012808d002a 0x1d743a887f90ef9 0x32601b806a818f 0x1c4c38c82bd002d))))) (q (q (q (q (w 0x33666680a48197 0xec03582cb0061 0xc6066873d0056 0x224068c10b05dd) (w 0x65438e81f7048a 0x10a206ac0a50192 0x338409381e70c72 0xac01d806b0e3a)) (q (w 0x3541d680a50066 0xef41f087cd0bee 0x1c7a018c031003e 0xc466640cb8196) (w 0x5c05c4031814a 0x2cc3e68791036e 0xcc42d8159077a 0x5e05280310056))) (q (q (w 0x1ae4359881f0d39 0x1aa018c41703e2 0x24c00b80b38082 0x167c0718818802f) (w 0x2e60a18485074e 0x1d3432c800708ad 0xe9c3ac8775000a 0xef43e680cb0172)) (q (w 0x10242a5816e8173 0x1f342cf88191806 0x196420440cb877a 0xef43e680cb0eb2) (w 0xdc1a585908197 0x16a06ac59f1032 0x1c7406580d50dd2 0xcc01d80b900d6)))) (q (q (q (w 0x16e00b80a50056 0x1c6449282bd099d 0x5740898ce68173 0xcc05c805b014a) (w 0x196422b405b8056 0x1cbc3ac87750e9a 0x1c019802b00b6 0x10400b803b000a)) (q (w 0x5e049803b000a 0x5a020cc4105dd 0x2b4363405b89ae 0x1d5c03b8750815b) (w 0x2341a284150a76 0x7401b88dd048a 0x1bd438e83e10bee 0xb3c45440778e7a))) (q (q (w 0x9140468893068a 0x2e600e86b103b6 0x2e43df81c301a5 0x2e2c0e940b9803a) (w 0x91404684ff0306 0x177405786b10b0e 0x6f400740d587c2 0x22404385eb019e)) (q (w 0xb1412283c5011a 0xcc06a803711ba 0x2c401583e10bee 0xec05c801d0eae) (w 0xcc37a871d00d6 0x124c056400f8056 0x1d5c22083c5108e 0x1c74007885b0ee2))))))))) (q (q (q (q (q (q (q (w 0xaaa007c02b0066 0xa740f4899b0602 0x2e61f085f70b0e 0x105462b853b0e91) (w 0x21c2b083450942 0xf1c05c8245011a 0xdc16283c50796 0x742418633017a)) (q (w 0x10408586f500ee 0x1c7439e8757006e 0x1dc406080ac8083 0x3c39e87570082) (w 0x294035805b0e3a 0xac01d8033002e 0x14015817c801f 0x2fc05e40418076))) (q (q (w 0x1d5c204873d0a76 0xb1202dc3bd0f9a 0x1cf408b8461006e 0x1d5c552809d014e) (w 0x104035805b082a 0xac0198017001e 0x8c049801709b2 0x32bc04080d2801f)) (q (w 0x1060a281d6802f 0xd1c2c389670d35 0x1de38e81e700b7 0x206057805b0e39) (w 0x56c37a86470391 0x21e38e805b1836 0x1aa2056c1190029 0x1c543a1868b0342)))) (q (q (q (w 0x1aac15987508173 0x34402140bd8dde 0x68c38e81f7048a 0xe8401d8195003e) (w 0x2fe05280330192 0xf9c1e082c309f1 0x1d402040cf801e 0x1bd4358839f03e2)) (q (w 0x135c00280cf0e7a 0x17742fb80c9017e 0x29401d871d07c2 0x1bd41cf86b0800b) (w 0x1c74002805b1836 0xe8405283e10bee 0x1aa002c0330192 0x140078025014e))) (q (q (w 0x16c0f38ce68083 0x10401980a78e3a 0xcc06483a1000a 0xd1c3494005814a) (w 0x1405280af0e3a 0x10601980c90742 0x1a6434680c3080d 0x2fe015800f0cfa)) (q (w 0x30c15585230ea1 0x15e4078833b066e 0x147c0a087df0236 0x60c39680df0c76) (w 0xa740f3824503ba 0x2e405f815b068e 0x17dc2e6871d00fa 0xd344ad83e10c0e))))) (q (q (q (q (w 0x407080ad09ae 0x94058806b000e 0xac01d800f0082 0x3241d08005014a) (w 0xe8404040418066 0x1f41d080a680fb 0x1406480410066 0x2c62c4005814a)) (q (w 0x7741f988528083 0x1c7203ec097011e 0x65417680970226 0x11d43ea87f30042) (w 0x29401983fb146e 0x206007800511e2 0x25e1f085f70241 0x3c3ea834d0b35))) (q (q (w 0x1ec4188825e814f 0x25c010847508ee 0x23c405280330e3a 0x1404080a7001e) (w 0x11410880008043 0x54012802f00d2 0x23c404080a70042 0x60078005014a)) (q (w 0x11d455f804100d5 0x14015803307f6 0x1df200ac001001e 0x300c12e86f5018a) (w 0xf842fb88dd00b6 0x8bc060818e8043 0x1ac01b8021004b 0x8601580330e3a)))) (q (q (q (w 0x1c740f3802500b5 0x114005801100fa 0x400a80210192 0xcc00780a5000a) (w 0x4a409c40018056 0x27c02681250a6a 0x160078001014a 0x9e435582890d71)) (q (w 0x1cf41e286f500e6 0x2b94014812904e6 0xf842e683bd0c32 0x8603c80d2802b) (w 0x28400b40259702 0x17445a8088802f 0x29400a854301a6 0xa400b80a10066))) (q (q (w 0x4007802b000a 0x5600080a1004a 0x17044c283710d4d 0x11d41e286f50212) (w 0x2f4207853b082a 0x1cf41de860f0c32 0x2b94475838b0052 0x1c00a8033001e)) (q (w 0xac002800100d6 0x16015806b02fa 0xe40a8864711fd 0x1f0402e8079054e) (w 0x1bd4036808f0442 0x2c008880f07e6 0x2a2c03580510026 0x401480050036)))))) (q (q (q (q (q (w 0xec019800f014a 0x1a445a40018166 0x2e0248768800b 0x762007cc210109) (w 0x96c00140118002 0x3fc02a400383b6 0x12d449c888d020a 0x34c18c83110b1e)) (q (w 0x15e42a288c3048a 0x44171800d0986 0x57400c8c21003e 0x4605280010ed6) (w 0x4e00c8c651449 0xac00985d90d61 0x1d5c008876b014a 0x294666872d0e3a))) (q (q (w 0xf3c2ec87ce8023 0x1dac3ab872d0d62 0x1cf4052871d0e7e 0x167c3b540118022) (w 0x44057873f0027 0x1ef2008c71d014a 0x1bc054401580be 0x5406d81d703a6)) (q (w 0x226c0ff81db02a6 0x405281f10dae 0x1ac41f085dd0032 0x24426b86f5002b) (w 0x7c400140258002 0x1ab437886db0ebe 0x94001c001014a 0x426b80190122)))) (q (q (q (w 0x17dc30e8008804b 0xf1442486110c12 0x79c1148365006a 0x2639e800f0a2a) (w 0x15442f6861d0015 0xf3c03a846b0dae 0x2437a80a50d62 0x1cfc39e809511ea)) (q (w 0x426b871d004a 0x263ab872d0022 0x22a005c4d70021 0x3e04684cd0a22) (w 0x742e3857b0af2 0x54012c001014a 0x914015800d0902 0x1bd400080190b0e))) (q (q (w 0x1bc40128002802b 0x914015800d002a 0x6400584810b0e 0x2bc008871d0002) (w 0x6d4331400b8012 0x54c18183970ace 0x156423684fd028e 0x31c2c3853d0006)) (q (w 0xe052846b0c3a 0x74c37c80ef0db5 0x914046818308ca 0x741f085870bba) (w 0xa00ac0a509ae 0xac37a801509ae 0x2c39e8b010e7e 0x1c740088009015e))))) (q (q (q (q (w 0x2604b871c8007 0x2384422824503ed 0x16244b483f70fe6 0x2e00080a5199a) (w 0x11ac2f680330061 0x294001871d0016 0x46111804e8017 0x8ac0f381f10175)) (q (w 0xd7402c815d109a 0x4438e8001008e 0x13c052800b0006 0x1402005c6f50016) (w 0x1eb418a85550096 0x1943118bdd08f2 0x25447a8be506c2 0xe8404340118002))) (q (q (w 0x165426b811d0022 0xac00180a50016 0x5604b80a48017 0xc600580198e3a) (w 0xd638e80330e01 0xcc42640318062 0x1a0c12280248073 0x34092889b0b0e)) (q (w 0xac052871d0d62 0x135c240800b015e 0xe00180310002 0x11940e9807511d9) (w 0x29400e808d0306 0x91437a83e10bba 0x1c74001873d0b0e 0x2c01884d7015e)))) (q (q (q (w 0xc01c85868007 0xd400580af0e3a 0xc00080988007 0x4a005c4d90007) (w 0x1bd435880a503e2 0x2c38e80010132 0xcc01e81068017 0xe001800b0e3a)) (q (w 0xac09e400b8046 0x3b2009c00109ba 0x1d449d89730a16 0x1ac43a5876b0d26) (w 0x1814243882b0e5a 0x19c021401d891a 0xf1400e4025854a 0x1ac003801704e6))) (q (q (w 0x27c39e802b15ca 0xcc26b84dd0026 0x200445940078006 0xf9c4c8864908ea) (w 0x21fc01240138002 0xec00288df005e 0x1204009873d0056 0x160018001000e)) (q (w 0x14641b280eb03bd 0x4e4026807b005e 0x3423a80b707be 0x29426b84dd0056) (w 0xc00084870066 0xac0324007800a 0x218c00080a5199a 0x1c2003c03b000e))))))) (q (q (q (q (q (w 0xac0358ae5006e 0x27c01984d709ba 0x54406840138006 0x2942f882a70136) (w 0x237a00bc0030002 0x4c2408017005e 0x1c000802b0076 0xa437a800b000a)) (q (w 0x10dc33540038006 0x15c61083f518ba 0x160018001003e 0x1e041fe84b71065) (w 0x1e00180010a2a 0x18401683ef05c9 0x2e00180011046 0xc00083fb12d1))) (q (q (w 0xc541fa88328027 0x18c01689810922 0x137406980530a8a 0x308400f8c5d00fe) (w 0x160008003000a 0x143ab80330155 0x643b5803b10c6 0x2a002c09309ae)) (q (w 0x2e00284810056 0x1c7c343834b0a71 0x65438c871b0e42 0x16441a58382802f) (w 0x5c11280cb1032 0xcc06481950056 0x2e00280a50016 0xcc052884d03ed)))) (q (q (q (w 0x2e064800b0e3a 0x6542c184af0f19 0x1bd405980c9007e 0x14052800b045e) (w 0x4003802c8017 0x5e2c8805a800f 0x244610807f000d 0x59438c40078002)) (q (w 0x21340ad88248033 0x1d8437a869301b6 0x120400380a50e3a 0xcc06480050016) (w 0x6401582bc800f 0x15ea00cc0c90e32 0x22a4006809d001e 0x6446e82450056))) (q (q (w 0x42e383e10bee 0x1c24080a50192 0x36019800b000a 0xcfc57b86030749) (w 0x1c6c34387130e42 0x20c16e400f8e32 0x324006873d001e 0x360028007014a)) (q (w 0x5c40c82b11171 0x2d400c805b10b6 0x3424080a50066 0x400280c9000e) (w 0xcc22a86c8802f 0x1dc400788dd04ba 0x17dc30e80170e7a 0x1c00683e108d6))))) (q (q (q (q (w 0x13640648005014a 0x1606486e70016 0x294009811d1999 0x29426b8008800f) (w 0x1400187f1000e 0x1c7427b81428013 0x2943f880070012 0x14f2003c003000a)) (q (w 0x79c38e80c9032a 0xc0028b0909ae 0x135c38e8015014a 0x4403b4009819a) (w 0x25f446780a51612 0x213446e400b8006 0x17dc005871d0192 0x29400488cf07c2))) (q (q (w 0x218c0038003000a 0xcc09640058076 0x26438e80050192 0x1e01180058002) (w 0x82004c5310009 0x324349400b82f6 0x28c0f6846c801b 0x12b43b8802706d6)) (q (w 0xc8c3b782ef056e 0xd044b9882109de 0xef4303873d013e 0x40bf848d10b2) (w 0x14001800700a2 0xf1439680a502be 0xcc04f8ae504e6 0x14064817f0056)))) (q (w 0x340018001000e 0x6c005876b0012 0xec43180050006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h59 h61 h75 h79 h80 h95 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2574513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1412,Z2271,Z3641⟩,⟨Z573,Z1551,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3900⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),(R Z2911 u128 128),Z4054⟩,⟨Z1231,Z2109,(R u63 Z3236 63),Z1231⟩⟩,⟨⟨Z187,Z1437,Z2342,Z3760⟩,⟨(R u79 (R u77 Z656 77) 79),Z1643,Z2647,Z3923⟩,⟨(R u18 Z1088 18),(R Z1979 u55 55),Z2966,Z4077⟩,⟨(R Z1282 u81 81),(R u98 Z2154 98),Z3327,(R Z1282 u81 81)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R u77 Z1490 77),Z2370,Z3826⟩,⟨Z793,Z1780,(R Z2699 u114 114),Z3946⟩,⟨(R (R Z1154 u7 7) u55 55),Z2021,(R Z3015 u114 114),Z4121⟩,⟨(R u82 Z1325 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3495,(R u82 Z1325 82)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z1520,Z2446,Z3861⟩,⟨Z951,(R u98 Z1826 98),(R u127 (R u119 Z2852 119) 127),Z4025⟩,⟨Z1197,Z2057,(R (R Z3122 u123 123) u128 128),(R (R Z4153 u53 53) u117 117)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2252,Z3587,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1421,(R Z2297 u61 61),Z3716⟩,⟨Z590,(R u63 Z1566 63),(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨(R u82 Z1012 82),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),(R (R Z4060 u53 53) u117 117)⟩,⟨Z1247,(R Z2115 u97 97),(R u63 Z3266 63),Z1247⟩⟩,⟨⟨Z249,Z1441,Z2348,Z3764⟩,⟨Z671,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2656,Z3929⟩,⟨(R u82 Z1109 82),(R u119 Z1990 119),Z2978,Z4105⟩,⟨(R u18 Z1290 18),(R u98 Z2161 98),Z3337,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z377 u7 7),Z1502,Z2376,Z3831⟩,⟨Z797,Z1790,(R (R Z2776 u50 50) u53 53),Z3952⟩,⟨(R u119 Z1162 119),Z2030,Z3086,Z4127⟩,⟨(R u82 Z1332 82),Z2226,Z3540,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z507 u66 66),Z1529,Z2456,Z3874⟩,⟨Z963,(R u98 Z1836 98),Z2875,Z4034⟩,⟨Z1210,Z2070,Z3197,Z4157⟩,⟨Z1395,Z2256,Z3602,Z1395⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1426,(R u77 Z2309 77),Z3724⟩,⟨(R (R Z613 u75 75) u80 80),Z1617,(R u119 Z2621 119),Z3912⟩,⟨(R (R Z1048 u17 17) u53 53),(R u98 Z1943 98),Z2948,Z4064⟩,⟨Z1262,(R u34 Z2125 34),(R u63 Z3270 63),Z1262⟩⟩,⟨⟨Z293,Z1447,Z2358,Z3774⟩,⟨(R u77 Z703 77),(R u98 Z1739 98),Z2678,(R (R Z3935 u53 53) u117 117)⟩,⟨(R u82 Z1119 82),Z2011,Z2992,Z4111⟩,⟨(R u18 Z1302 18),Z2174,Z3397,(R u18 Z1302 18)⟩⟩,⟨⟨(R u71 Z386 71),Z1508,Z2380,Z3837⟩,⟨(R u82 Z910 82),Z1799,Z2795,Z3958⟩,⟨Z1182,Z2045,(R Z3094 u59 59),Z4131⟩,⟨Z1343,Z2231,Z3559,Z1343⟩⟩,⟨⟨Z516,Z1538,Z2472,Z3881⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),(R Z2884 u55 55),Z4041⟩,⟨Z1217,Z2083,(R Z3201 u61 61),(R (R Z4161 u53 53) u117 117)⟩,⟨Z1400,Z2261,Z3616,Z1400⟩⟩⟩,⟨⟨⟨Z175,Z1430,Z2332,Z3739⟩,⟨(R u79 (R u77 Z645 77) 79),Z1628,(R u119 Z2633 119),Z3916⟩,⟨Z1076,(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),Z4070⟩,⟨Z1273,(R u98 Z2145 98),(R u63 Z3274 63),Z1273⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1471 u13 13) u61 61),Z2365,Z3813⟩,⟨Z789,Z1763,Z2691,Z3939⟩,⟨Z1129,Z2016,Z2998,Z4115⟩,⟨(R u82 Z1316 82),(R Z2196 u59 59),Z3456,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1513,(R u63 Z2394 63),Z3854⟩,⟨Z934,(R u34 Z1811 34),(R u127 (R u119 Z2840 119) 127),Z4018⟩,⟨Z1189,Z2053,Z3117,Z4137⟩,⟨(R Z1367 u59 59),Z2240,Z3575,(R Z1367 u59 59)⟩⟩,⟨⟨Z532,Z1542,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3885⟩,⟨(R u82 Z997 82),Z1867,(R u119 Z2891 119),Z4048⟩,⟨Z1225,Z2096,(R (R Z3226 u125 125) u128 128),Z4165⟩,⟨Z1406,Z2267,Z3620,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1413,Z2273,Z3680⟩,⟨Z575,(R u63 Z1557 63),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3901⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),Z2912,Z4055⟩,⟨Z1235,(R Z2111 u97 97),(R u63 Z3246 63),Z1235⟩⟩,⟨⟨(R Z190 u66 66),Z1438,Z2343,Z3761⟩,⟨(R u79 (R u77 Z657 77) 79),(R (R Z1654 u95 95) u128 128),Z2652,Z3924⟩,⟨(R u18 Z1089 18),(R (R Z1982 u7 7) u55 55),Z2968,Z4078⟩,⟨(R Z1285 u81 81),(R u98 Z2157 98),Z3328,(R Z1285 u81 81)⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R (R Z1495 u95 95) u125 125),Z2371,Z3828⟩,⟨Z794,Z1781,Z2753,Z3949⟩,⟨(R (R Z1155 u7 7) u55 55),Z2025,(R Z3016 u114 114),Z4122⟩,⟨(R u82 Z1328 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3496,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z452 65),Z1525,Z2448,Z3866⟩,⟨Z952,(R u98 Z1827 98),(R u119 (R Z2855 u117 117) 119),(R (R Z4029 u53 53) u117 117)⟩,⟨Z1199,Z2060,(R Z3123 u128 128),Z4154⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2253,Z3589,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1423,(R (R Z2299 u13 13) u61 61),Z3718⟩,⟨Z607,(R u63 Z1568 63),(R (R Z2616 u55 55) u59 59),Z3907⟩,⟨Z1023,(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),Z4061⟩,⟨Z1248,Z2117,(R u63 Z3267 63),Z1248⟩⟩,⟨⟨Z261,Z1442,Z2349,Z3765⟩,⟨Z690,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2664,Z3930⟩,⟨(R u82 Z1113 82),(R u71 Z1991 71),(R Z2989 u50 50),Z4108⟩,⟨(R u18 Z1293 18),(R u98 Z2163 98),Z3339,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z378 u7 7),Z1503,Z2377,Z3832⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1792,(R (R Z2778 u50 50) u53 53),Z3955⟩,⟨(R u119 (R u71 Z1165 71) 119),Z2031,Z3091,(R (R Z4128 u53 53) u117 117)⟩,⟨Z1337,Z2228,Z3542,Z1337⟩⟩,⟨⟨(R Z509 u66 66),Z1530,Z2458,Z3875⟩,⟨(R Z964 u81 81),(R u98 Z1837 98),(R Z2880 u55 55),Z4035⟩,⟨Z1212,Z2074,(R Z3198 u61 61),(R (R Z4158 u53 53) u117 117)⟩,⟨Z1397,Z2257,Z3613,Z1397⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1427,(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨(R (R Z614 u75 75) u80 80),Z1618,Z2623,(R (R Z3913 u53 53) u117 117)⟩,⟨Z1051,(R u98 Z1944 98),Z2958,Z4067⟩,⟨Z1264,(R u34 Z2131 34),(R u63 Z3271 63),Z1264⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1452,Z2359,Z3787⟩,⟨(R u77 Z704 77),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2681,Z3936⟩,⟨(R u82 Z1120 82),Z2013,Z2994,Z4112⟩,⟨(R u18 Z1303 18),(R Z2191 u59 59),Z3399,(R u18 Z1303 18)⟩⟩,⟨⟨(R u71 Z389 71),Z1509,(R u63 Z2385 63),Z3847⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1800 34),Z2799,Z3959⟩,⟨Z1184,Z2046,(R Z3096 u59 59),Z4132⟩,⟨(R Z1363 u59 59),Z2233,Z3564,(R Z1363 u59 59)⟩⟩,⟨⟨Z520,Z1539,(R (R Z2482 u111 111) u128 128),Z3882⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),(R u119 Z2886 119),Z4044⟩,⟨Z1222,Z2091,Z3222,Z4162⟩,⟨Z1401,Z2262,Z3617,Z1401⟩⟩⟩,⟨⟨⟨Z184,Z1432,Z2333,Z3756⟩,⟨(R u79 (R u77 Z647 77) 79),Z1629,Z2636,Z3917⟩,⟨(R u18 Z1081 18),Z1955,(R Z2962 u123 123),Z4073⟩,⟨Z1274,(R u98 Z2148 98),Z3317,Z1274⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R (R Z1473 u13 13) u61 61),Z2367,Z3816⟩,⟨Z790,Z1764,Z2693,Z3943⟩,⟨Z1130,Z2018,Z3003,Z4118⟩,⟨(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3488,(R u82 Z1319 82)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z1515,(R u63 Z2396 63),Z3858⟩,⟨Z935,(R u34 Z1813 34),(R u127 (R u119 Z2841 119) 127),Z4019⟩,⟨Z1190,Z2054,(R (R Z3118 u123 123) u128 128),Z4138⟩,⟨Z1369,Z2241,Z3578,Z1369⟩⟩,⟨⟨Z565,Z1545,Z2488,Z3886⟩,⟨(R u82 Z998 82),(R (R (R Z1901 u69 69) u97 97) u117 117),(R u119 Z2892 119),Z4049⟩,⟨Z1226,Z2102,(R (R Z3227 u125 125) u128 128),Z4166⟩,⟨Z1407,Z2268,Z3632,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z1414,Z2275,Z3684⟩,⟨Z584,(R u63 Z1560 63),Z2594,Z3902⟩,⟨(R u82 Z1010 82),(R u34 Z1917 34),Z2922,Z4056⟩,⟨Z1236,(R Z2112 u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1236⟩⟩,⟨⟨(R Z191 u66 66),Z1439,Z2344,Z3762⟩,⟨(R u79 (R u77 Z660 77) 79),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2654,Z3925⟩,⟨(R u18 Z1094 18),(R (R Z1983 u7 7) u55 55),Z2969,Z4103⟩,⟨(R Z1286 u81 81),(R u98 Z2158 98),Z3333,(R Z1286 u81 81)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z1500,Z2374,Z3829⟩,⟨Z795,Z1782,Z2767,Z3950⟩,⟨Z1156,Z2027,(R Z3017 u114 114),Z4123⟩,⟨(R u82 Z1329 82),Z2223,Z3517,(R u82 Z1329 82)⟩⟩,⟨⟨Z471,Z1527,Z2450,Z3868⟩,⟨Z960,(R u98 Z1828 98),Z2859,Z4030⟩,⟨Z1200,Z2064,Z3177,Z4155⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2254,Z3591,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1424,(R (R Z2300 u13 13) u61 61),Z3719⟩,⟨Z611,(R u63 Z1571 63),(R (R Z2619 u55 55) u59 59),Z3908⟩,⟨Z1025,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z4062⟩,⟨(R Z1256 u17 17),(R u34 Z2119 34),(R u63 Z3268 63),(R Z1256 u17 17)⟩⟩,⟨⟨Z287,Z1444,Z2356,Z3771⟩,⟨(R Z694 u13 13),(R u98 Z1735 98),Z2665,Z3931⟩,⟨(R u82 Z1114 82),(R u71 Z1997 71),(R Z2990 u50 50),(R (R Z4109 u53 53) u117 117)⟩,⟨(R u18 Z1297 18),Z2170,Z3341,(R u18 Z1297 18)⟩⟩,⟨⟨Z379,Z1504,Z2378,Z3833⟩,⟨(R u82 Z906 82),(R Z1794 u97 97),Z2793,(R (R Z3956 u53 53) u117 117)⟩,⟨(R u119 Z1168 119),Z2039,(R Z3092 u59 59),Z4129⟩,⟨Z1341,Z2229,Z3543,Z1341⟩⟩,⟨⟨(R Z510 u66 66),Z1533,Z2459,Z3876⟩,⟨(R Z966 u81 81),(R u98 Z1838 98),(R Z2881 u55 55),Z4038⟩,⟨Z1213,Z2076,(R Z3199 u61 61),(R (R Z4159 u53 53) u117 117)⟩,⟨Z1398,Z2258,Z3614,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1428,Z2329,Z3735⟩,⟨(R Z615 u75 75),Z1620,(R u119 Z2627 119),Z3914⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z4068⟩,⟨Z1265,(R u34 Z2132 34),(R u63 Z3272 63),Z1265⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1469 u61 61),Z2361,Z3789⟩,⟨(R Z723 u80 80),Z1746,Z2682,Z3937⟩,⟨(R u82 Z1121 82),Z2014,Z2995,Z4113⟩,⟨(R u18 Z1306 18),(R Z2193 u59 59),Z3434,(R u18 Z1306 18)⟩⟩,⟨⟨(R Z405 u80 80),Z1510,(R u63 Z2388 63),Z3848⟩,⟨Z917,(R u34 Z1801 34),(R (R Z2802 u114 114) u117 117),Z3960⟩,⟨Z1186,Z2051,Z3111,Z4135⟩,⟨(R Z1364 u59 59),Z2235,Z3572,(R Z1364 u59 59)⟩⟩,⟨⟨Z522,Z1540,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3883⟩,⟨(R u18 Z981 18),Z1852,(R u119 Z2888 119),(R (R Z4045 u53 53) u117 117)⟩,⟨Z1223,Z2093,(R (R Z3224 u125 125) u128 128),Z4163⟩,⟨Z1403,Z2265,Z3618,Z1403⟩⟩⟩,⟨⟨⟨Z185,Z1433,Z2339,Z3758⟩,⟨(R u79 (R u77 Z648 77) 79),Z1630,(R u119 Z2639 119),Z3918⟩,⟨(R u18 Z1082 18),Z1958,(R (R Z2964 u123 123) u125 125),(R (R Z4074 u53 53) u117 117)⟩,⟨Z1277,(R u98 Z2151 98),Z3324,Z1277⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u77 Z1479 77),Z2368,Z3817⟩,⟨Z791,Z1766,(R Z2696 u114 114),Z3944⟩,⟨(R Z1151 u55 55),Z2019,Z3004,(R (R Z4119 u53 53) u117 117)⟩,⟨(R u82 Z1322 82),(R (R Z2218 u75 75) u111 111),Z3489,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1516,(R u63 Z2399 63),Z3859⟩,⟨Z936,(R u34 Z1814 34),(R u127 (R u119 Z2849 119) 127),Z4022⟩,⟨Z1191,Z2055,(R (R Z3119 u123 123) u128 128),Z4139⟩,⟨(R (R Z1388 u75 75) u95 95),Z2242,Z3579,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨Z571,Z1546,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3895⟩,⟨(R u82 Z1000 82),Z1905,Z2901,Z4050⟩,⟨Z1227,Z2103,(R Z3229 u128 128),Z4167⟩,⟨Z1410,Z2269,Z3635,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z1418,Z2281,Z3686⟩,⟨Z588,(R u63 Z1562 63),Z2597,Z3903⟩,⟨(R u82 Z1011 82),(R u34 Z1918 34),(R (R Z2933 u59 59) u61 61),Z4059⟩,⟨Z1239,(R Z2114 u97 97),(R u63 Z3265 63),Z1239⟩⟩,⟨⟨(R u1 Z213 1),Z1440,Z2345,Z3763⟩,⟨(R u77 (R Z669 u69 69) 77),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2655,Z3928⟩,⟨(R u82 Z1103 82),(R (R Z1984 u7 7) u55 55),Z2977,Z4104⟩,⟨Z1288,(R u98 Z2160 98),Z3335,Z1288⟩⟩,⟨⟨Z353,Z1501,Z2375,Z3830⟩,⟨Z796,Z1789,Z2768,Z3951⟩,⟨(R u71 Z1161 71),Z2028,Z3071,Z4124⟩,⟨(R u82 Z1331 82),Z2224,Z3539,(R u82 Z1331 82)⟩⟩,⟨⟨Z497,Z1528,Z2453,Z3873⟩,⟨Z961,(R u98 Z1829 98),Z2872,Z4033⟩,⟨Z1202,Z2065,Z3196,Z4156⟩,⟨Z1394,Z2255,Z3596,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1425,(R (R Z2302 u13 13) u61 61),Z3722⟩,⟨(R (R Z612 u75 75) u80 80),Z1606,(R (R Z2620 u55 55) u59 59),Z3909⟩,⟨Z1037,(R u98 Z1942 98),Z2947,Z4063⟩,⟨(R Z1260 u17 17),(R u34 Z2122 34),(R u63 Z3269 63),(R Z1260 u17 17)⟩⟩,⟨⟨Z289,Z1446,Z2357,Z3773⟩,⟨(R Z695 u13 13),(R u98 Z1736 98),(R Z2671 u50 50),Z3934⟩,⟨(R u82 Z1115 82),(R u119 (R u71 Z2003 71) 119),(R Z2991 u50 50),Z4110⟩,⟨(R u18 Z1299 18),Z2172,Z3357,(R u18 Z1299 18)⟩⟩,⟨⟨(R u71 Z385 71),Z1506,Z2379,Z3835⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),Z2794,Z3957⟩,⟨(R u119 (R u71 Z1174 71) 119),Z2042,(R Z3093 u59 59),Z4130⟩,⟨Z1342,Z2230,Z3553,Z1342⟩⟩,⟨⟨Z515,Z1535,Z2460,Z3880⟩,⟨Z970,(R u98 Z1839 98),(R Z2883 u55 55),Z4040⟩,⟨Z1216,Z2077,(R Z3200 u61 61),(R (R Z4160 u53 53) u117 117)⟩,⟨Z1399,Z2259,Z3615,Z1399⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1429,Z2331,Z3737⟩,⟨(R (R Z616 u75 75) u80 80),Z1623,(R u119 Z2632 119),Z3915⟩,⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125),Z4069⟩,⟨Z1268,(R u34 Z2134 34),(R u63 Z3273 63),Z1268⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R (R Z1470 u13 13) u61 61),Z2363,Z3800⟩,⟨Z788,Z1751,Z2690,Z3938⟩,⟨Z1126,Z2015,Z2997,Z4114⟩,⟨Z1311,(R Z2195 u59 59),Z3437,Z1311⟩⟩,⟨⟨Z406,Z1512,(R u63 Z2390 63),Z3849⟩,⟨Z922,(R u34 Z1810 34),(R u127 (R u119 Z2837 119) 127),Z4017⟩,⟨Z1187,Z2052,Z3113,(R (R Z4136 u53 53) u117 117)⟩,⟨(R Z1366 u59 59),Z2236,Z3574,(R Z1366 u59 59)⟩⟩,⟨⟨Z528,Z1541,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3884⟩,⟨(R u18 Z985 18),Z1854,(R u119 Z2889 119),Z4046⟩,⟨Z1224,Z2094,(R (R Z3225 u125 125) u128 128),Z4164⟩,⟨Z1404,Z2266,Z3619,Z1404⟩⟩⟩,⟨⟨⟨Z186,Z1436,Z2341,Z3759⟩,⟨(R u77 Z650 77),Z1631,(R Z2644 u123 123),Z3922⟩,⟨(R u18 Z1083 18),Z1959,Z2965,Z4075⟩,⟨Z1280,(R u98 Z2152 98),Z3325,Z1280⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R u77 Z1481 77),Z2369,Z3823⟩,⟨Z792,Z1777,(R Z2697 u114 114),Z3945⟩,⟨(R (R Z1153 u7 7) u55 55),Z2020,(R Z3013 u114 114),Z4120⟩,⟨(R u82 Z1323 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3493,(R u82 Z1323 82)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z1519,Z2435,Z3860⟩,⟨Z948,(R u34 Z1815 34),(R u127 (R u119 Z2850 119) 127),Z4024⟩,⟨Z1192,Z2056,(R (R Z3120 u123 123) u128 128),Z4140⟩,⟨(R (R Z1389 u95 95) u123 123),Z2250,Z3582,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z572,Z1547,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3896⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),Z2904,Z4053⟩,⟨Z1228,Z2106,(R u63 Z3235 63),Z1228⟩,⟨Z1411,Z2270,Z3639,Z1411⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
