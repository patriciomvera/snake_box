import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117660227125306) (lf 90119) (lf 90119)) (lf 1400875) (lf 15906480331) (lf 1117027414004367540)) (node (lf 114910844559497) (lf 32439284441139) (lf 1744981) (lf 3375389)) (node (lf 50031738740763) (lf 3825541145) (lf 990912328639266970) (lf 3342675)) (node (lf 2214846481) (lf 1441185969377509408) (lf 66527500754985) (lf 95667175669776))) (node (node (node (lf 13355786375) (lf 119861129461846) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 114363102478534) (lf 16712016057)) (node (lf 12013707411) (lf 102816619585683) (lf 16443482325) (lf 3309863)) (node (lf 120409073901723) (lf 33539064487963) (lf 139103053766869) (lf 3514795)) (node (lf 88521156264080) (lf 127007486189767) (lf 1639378441399271468) (lf 102264782405656))) (node (node (node (lf 5033385995) (lf 138553901154406) (lf 5033385995) (lf 5033385995)) (lf 11142112670088899674126) (lf 132505178595533) (lf 25636356158)) (node (lf 47832447000599) (lf 12416622771) (lf 1777753) (lf 3391803)) (node (lf 103914386186381) (lf 1548349) (lf 6376087639) (lf 3375473)) (node (lf 100617059377319) (lf 5973286921) (lf 132506789224625) (lf 126454307012636))) (node (node (lf 43432789811215) (lf 7583703085) (lf 12470512451469814947858) (lf 3449251)) (node (lf 119309428072601) (lf 11437260579666835849238) (lf 119311441666201) (lf 3342661)) (node (lf 18144022421519) (lf 139100906021021) (lf 57731273482279) (lf 3539321)) (node (lf 2751782921) (lf 113813212455051) (lf 134156727763122) (lf 102266258800686)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 15906611405) (lf 66528306077785)) (node (lf 936845489248239752) (lf 63225878470707) (lf 6241853525) (lf 3408159)) (node (lf 87421711769739) (lf 101717107974297) (lf 1810525) (lf 3539287)) (node (lf 2214830097) (lf 1679561) (lf 136905372803303) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 136353804124246) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 13893189830) (lf 68727329235005)) (node (lf 14161436819) (lf 837769598330101906) (lf 1761367) (lf 3457327)) (node (lf 8043492070650799079562) (lf 11584834534455804051482) (lf 139103053766813) (lf 3342691)) (node (lf 1482921) (lf 127008023109831) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 2064508) (lf 11476885643) (lf 11476885643)) (lf 96768768688294) (lf 132505178595473) (lf 16913465584)) (node (lf 30238650327047) (lf 12685090997) (lf 5973401625) (lf 3350935)) (node (lf 121508719763613) (lf 8389107771) (lf 6375989279) (lf 3506545)) (node (lf 127005875314855) (lf 13490512009) (lf 64329148424243) (lf 138548935098396))) (node (node (lf 43433863536651) (lf 97318524526737) (lf 118211795902611) (lf 3383707)) (node (lf 972878684850651272) (lf 12349530290) (lf 1117012018962530504) (lf 3162443)) (node (lf 86441664369572614550765582) (lf 516143) (lf 1612345298024710182) (lf 3391869)) (node (lf 7046897705) (lf 119860459298954) (lf 68727597867123) (lf 131953073193006)))) (node (node (node (node (lf 2617319431) (lf 117661569302606) (lf 2617319431) (lf 2617319431)) (lf 102266125508746) (lf 1695823) (lf 1693419988130267224)) (node (lf 1812111379) (lf 11289920813158069854226) (lf 7852433429) (lf 3178789)) (node (lf 120407060603027) (lf 136901614297241) (lf 6241869853) (lf 3490139)) (node (lf 270361) (lf 1630279) (lf 136904835915945) (lf 131951059927056))) (node (node (node (lf 110511187435657) (lf 131956025983066) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 7583965263) (lf 1711436585662906428)) (node (lf 99516339658901) (lf 3825639475) (lf 12617996333166656897046) (lf 3309875)) (node (lf 8043618172539877081226) (lf 103916399648923) (lf 995415378645057692) (lf 3211625)) (node (lf 30239724216359) (lf 963883583378350214) (lf 1657386792527921232) (lf 136349643374616))) (node (node (node (lf 86321394720907) (lf 136355683172466) (lf 86321394720907) (lf 86321394720907)) (lf 11745444006) (lf 50033618231379) (lf 3219847)) (node (lf 84023517546404981246148614) (lf 16443220149) (lf 8120901705) (lf 3473729)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 1585318752055656480) (lf 3539315)) (node (lf 127005338427527) (lf 14564270217) (lf 1666395641519685682) (lf 113260301500446))) (node (node (lf 43433863667727) (lf 132503030849681) (lf 133605361377491) (lf 3244303)) (node (lf 17044376608779) (lf 3825655861) (lf 51133398212635) (lf 3457359)) (node (lf 1310879) (lf 4228309023) (lf 127558852821190) (lf 3408255)) (node (lf 15637749927) (lf 6241755211) (lf 13724918087124272185396) (lf 117659958689846)))) (node (node (node (node (lf 2617434119) (lf 131955220676686) (lf 2617434119) (lf 2617434119)) (lf 3020251149) (lf 12322848423588720623630) (lf 16712114393)) (node (lf 3422773267) (lf 133602945179827) (lf 14295916693) (lf 3309861)) (node (lf 102815008776339) (lf 1116994424628740264) (lf 8389369933) (lf 3375457)) (node (lf 88521357598865) (lf 56630687948871) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 1884262) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 7583965257) (lf 16980353213)) (node (lf 17044108140563) (lf 3825639445) (lf 14497276114) (lf 3522871)) (node (lf 88521223397525) (lf 103366643826858) (lf 778331) (lf 3244397)) (node (lf 56628003266567) (lf 5973286983) (lf 16175177961) (lf 102265050841116))) (node (node (lf 774704907479523466) (lf 3288719377) (lf 50033618214931) (lf 3293443)) (node (lf 84628054252200188107210772) (lf 31339772796951) (lf 103972048106303450790821912) (lf 3178821)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 23757471843) (lf 3375481)) (node (lf 1035927981128999046) (lf 50033081278475) (lf 134706483585203) (lf 131951999451166))) (node (node (lf 82209907429036952849072140) (lf 1080961229026328720) (lf 1089990970954121427) (lf 3211543)) (node (lf 32437673615379) (lf 66524279136297) (lf 12765570287405265141786) (lf 3342673)) (node (lf 2214846493) (lf 4094042145) (lf 1908841) (lf 3539327)) (node (lf 12416524425) (lf 7315628109) (lf 136905641320661) (lf 131953610063926))))) (node (node (node (node (node (lf 141838208024582) (lf 119859250413626) (lf 141838208024582) (lf 141838208024582)) (lf 1342097980676988938) (lf 13758980237) (lf 1135041812513849524)) (node (lf 114910844690577) (lf 63225610018867) (lf 5973385299) (lf 3391773)) (node (lf 50031738707979) (lf 8120639529) (lf 120960977617050) (lf 3359063)) (node (lf 2214846481) (lf 630857) (lf 66528037642313) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 114363102478534) (lf 136904835801273)) (node (lf 14161191059) (lf 133603213631667) (lf 14832803989) (lf 3162411)) (node (lf 120409073868947) (lf 33539064422427) (lf 121510733455517) (lf 3539297)) (node (lf 368681) (lf 113812943986823) (lf 138554573168844) (lf 113259898847256))) (node (node (node (lf 10403029131) (lf 1966192) (lf 10403029131) (lf 10403029131)) (lf 11142112670088899641358) (lf 114912858316945) (lf 2072825)) (node (lf 30238650327059) (lf 12685058227) (lf 5973401685) (lf 3506491)) (node (lf 121506572230797) (lf 4094124085) (lf 6376087631) (lf 3441009)) (node (lf 96218610196615) (lf 14027399367) (lf 16174948529) (lf 1277980))) (node (node (lf 43433863553039) (lf 3288670225) (lf 12470512453668838203410) (lf 3482023)) (node (lf 828750302635262088) (lf 11437260579116744491030) (lf 136903762043033) (lf 3162439)) (node (lf 17044242358287) (lf 1135011022027194524) (lf 1612345848116297798) (lf 3187075)) (node (lf 3825606697) (lf 120410416439435) (lf 1099011914909499570) (lf 117659421818926)))) (node (node (node (node (lf 9799024774) (lf 133053390143546) (lf 9799024774) (lf 9799024774)) (lf 102815948431499) (lf 14832738445) (lf 66528306077753)) (node (lf 936845490254913676) (lf 63225610002451) (lf 7852466261) (lf 3440927)) (node (lf 102815008792731) (lf 136901614297269) (lf 6241869909) (lf 3211609)) (node (lf 270365) (lf 1745097) (lf 132506789404873) (lf 119856431841296))) (node (node (node (lf 92919001325703) (lf 138552827412566) (lf 92919001325703) (lf 92919001325703)) (lf 11611234445) (lf 1712209) (lf 68726792364093)) (node (lf 945853788618653843) (lf 1089971177462849682) (lf 48934106587159) (lf 3522863)) (node (lf 8043618172539944263826) (lf 11584834534455803985946) (lf 139103053717661) (lf 3359079)) (node (lf 1482925) (lf 118211393151111) (lf 62129722695729) (lf 1245208))) (node (node (node (lf 13624369291) (lf 133057014022256) (lf 13624369291) (lf 13624369291)) (lf 96768768688294) (lf 941365585509941392) (lf 3162371)) (node (lf 47830836371463) (lf 12416622741) (lf 66526426882073) (lf 3375425)) (node (lf 121506572181645) (lf 68723570860061) (lf 6241853521) (lf 3539313)) (node (lf 127004935774343) (lf 14564335817) (lf 63228563054643) (lf 95668115193886))) (node (node (lf 25840603750407) (lf 132503030849709) (lf 133605361361107) (lf 3178761)) (node (lf 972878685320454280) (lf 12349530278) (lf 1117012018828214424) (lf 3293515)) (node (lf 10738720922) (lf 516127) (lf 128108608643271) (lf 3416479)) (node (lf 11879653543) (lf 119860593516682) (lf 66528306159701) (lf 136351119769646)))) (node (node (node (node (lf 1543626759) (lf 119860592590926) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 44535523139599) (lf 1693419988130267192)) (node (lf 1812127763) (lf 11289920815357093109778) (lf 14564368595) (lf 3195173)) (node (lf 102814874558603) (lf 136901614280857) (lf 68725718605853) (lf 3539291)) (node (lf 270353) (lf 56630151028807) (lf 1080992019110232232) (lf 133050571571216))) (node (node (node (lf 900803498022609030) (lf 133055537627226) (lf 900803498022609030) (lf 900803498022609030)) (lf 15906250925) (lf 5436465169) (lf 1711436585126035516)) (node (lf 117108525703317) (lf 4094074931) (lf 12617996333166656798742) (lf 3326259)) (node (lf 1286173) (lf 103916399583387) (lf 1135028616763703452) (lf 3309929)) (node (lf 56628003282983) (lf 1035941177416278150) (lf 1657386792527921200) (lf 138548666662936))) (node (node (node (lf 112709673787531) (lf 138554706460786) (lf 112709673787531) (lf 112709673787531)) (lf 1450033) (lf 63227757764691) (lf 3227907)) (node (lf 1253401) (lf 9002857885867424759956) (lf 5973286937) (lf 3506497)) (node (lf 8117288054694580748428) (lf 8389107757) (lf 1585318752055590944) (lf 3309941)) (node (lf 127005875298439) (lf 15638012041) (lf 1666395090623021106) (lf 119857371365406))) (node (node (lf 81605370723237347941498886) (lf 132503030833297) (lf 120410953375891) (lf 3490065)) (node (lf 32437673631771) (lf 3825655849) (lf 12765570287955625001034) (lf 3490127)) (node (lf 1302682) (lf 4228243487) (lf 127558852821158) (lf 3441023)) (node (lf 12416589993) (lf 6241787981) (lf 13724936101522781667380) (lf 119858981978166)))) (node (node (node (node (lf 4764917767) (lf 133054732320846) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 12322848423588720590862) (lf 16712114361)) (node (lf 5570256915) (lf 102816485367955) (lf 14832836821) (lf 3326245)) (node (lf 120407194820755) (lf 1116994424494424216) (lf 6241755165) (lf 3408225)) (node (lf 88521223381137) (lf 56630687883271) (lf 68727060930637) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 26941189349391) (lf 5436416017) (lf 139104664395965)) (node (lf 30238247673875) (lf 7852204085) (lf 118761685926086) (lf 3211577)) (node (lf 103914654638235) (lf 103366643826842) (lf 778327) (lf 3309933)) (node (lf 56628540137479) (lf 5973352521) (lf 132507057660081) (lf 113260167282716))) (node (node (lf 918828892453707914) (lf 7583703087) (lf 63227757748243) (lf 3318163)) (node (lf 84628054252200188107210760) (lf 31339772698647) (lf 136903762043093) (lf 3195205)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 1884387) (lf 3424633)) (node (lf 1384489) (lf 1486230763086635018) (lf 133605898215603) (lf 136350046027806))) (node (node (lf 82209907429036952849072136) (lf 1080961229026295952) (lf 981902380739747986) (lf 3375385)) (node (lf 50029859659795) (lf 66524279136281) (lf 121510733439179) (lf 3162451)) (node (lf 18144022437905) (lf 1441185969646010416) (lf 66528037642343) (lf 83572547584016)) (node (lf 15637881001) (lf 7315496973) (lf 136905641320629) (lf 136351656640566))))) (node (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 1342104577746755594) (lf 14832771277) (lf 1135043461982617780)) (node (lf 792721505079361672) (lf 63225878454323) (lf 6241820755) (lf 3490077)) (node (lf 85232590957988797898440714) (lf 8120639513) (lf 120960977551514) (lf 3424599)) (node (lf 270367) (lf 696397) (lf 13282160193960348811304) (lf 102264245534736))) (node (node (node (lf 108862792335495) (lf 1753174) (lf 108862792335495) (lf 108862792335495)) (lf 7315234829) (lf 13960339658) (lf 1121530463204868280)) (node (lf 12013756563) (lf 133602945163411) (lf 16443416725) (lf 3309867)) (node (lf 120409073868939) (lf 32439015923739) (lf 139103053766861) (lf 3162467)) (node (lf 160532187676712) (lf 127008023060679) (lf 131957301805228) (lf 117657945423896))) (node (node (node (lf 11476770955) (lf 1982578) (lf 11476770955) (lf 11476770955)) (lf 11142112669538808283150) (lf 132505178595529) (lf 2072817)) (node (lf 47830836371475) (lf 12148170901) (lf 5973401673) (lf 3522875)) (node (lf 121508719730843) (lf 4094124077) (lf 6376087583) (lf 3457393)) (node (lf 127005338443943) (lf 14564270279) (lf 1085497268139327664) (lf 131951865233436))) (node (node (lf 25840603750411) (lf 7583703081) (lf 120410953392339) (lf 3514795)) (node (lf 972865490711117960) (lf 101167352135846) (lf 136903762026649) (lf 3293511)) (node (lf 86441664369572614550798358) (lf 516155) (lf 1612345848116297766) (lf 3219847)) (node (lf 3288670217) (lf 119860593524939) (lf 133605831098546) (lf 119858445107246)))) (node (node (node (node (lf 1105927) (lf 136351925076026) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 15906480269) (lf 66528305946681)) (node (lf 936845490254913672) (lf 63225878437907) (lf 5973385237) (lf 3490079)) (node (lf 120407194837147) (lf 101717107875993) (lf 6241869901) (lf 3359067)) (node (lf 2214797329) (lf 1745101) (lf 132506789404841) (lf 126453501706256))) (node (node (node (lf 110511187370119) (lf 126458467762266) (lf 110511187370119) (lf 110511187370119)) (lf 15906218155) (lf 5436465229) (lf 1711436585663037532)) (node (lf 86321931657363) (lf 1089973376486105234) (lf 48934106488855) (lf 3162419)) (node (lf 8043618172539944263818) (lf 11584834533905444192282) (lf 139103053652125) (lf 3424615)) (node (lf 12081004712) (lf 127007486173319) (lf 62129722499121) (lf 131951596797976))) (node (node (node (lf 13624500363) (lf 136355548954736) (lf 13624500363) (lf 13624500363)) (lf 11812593834) (lf 1080978823225868432) (lf 3187075)) (node (lf 47832447049751) (lf 16443187381) (lf 8120901717) (lf 3408193)) (node (lf 121508719730837) (lf 4094074909) (lf 6241853473) (lf 3391859)) (node (lf 100617059360903) (lf 15638077641) (lf 1666395641519816786) (lf 100066161770526))) (node (node (lf 43432789794823) (lf 97318524493969) (lf 120410819158163) (lf 3293449)) (node (lf 7969822190145161560200) (lf 12282380454) (lf 1794139) (lf 3342667)) (node (lf 10738720922) (lf 4228341791) (lf 128108608413863) (lf 3359103)) (node (lf 12416524455) (lf 1679437) (lf 66528306159669) (lf 102266795671606)))) (node (node (node (node (lf 2617368583) (lf 126457662455886) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 44535523106831) (lf 1693419988130136120)) (node (lf 3422740499) (lf 102816619602099) (lf 14832804051) (lf 3227941)) (node (lf 120407060603019) (lf 136901614182553) (lf 8389369941) (lf 3244381)) (node (lf 88521357631641) (lf 56630687899719) (lf 1117020816129196200) (lf 136349106503696))) (node (node (node (lf 900812294115631238) (lf 136354072559706) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992653) (lf 7583965261) (lf 16980549853)) (node (lf 954862087250813074) (lf 7852171315) (lf 12617996332616565440534) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 102816351084699) (lf 1135028616763637916) (lf 3342697)) (node (lf 56628540153895) (lf 1035945575462789254) (lf 1657386792527724592) (lf 86871887822876))) (node (node (node (lf 95118293082253) (lf 138555109113976) (lf 95118293082253) (lf 95118293082253)) (lf 3288719405) (lf 63228026200147) (lf 3260675)) (node (lf 48929945346057) (lf 1499191) (lf 8120901657) (lf 3522881)) (node (lf 8117414157133615939732) (lf 8389107741) (lf 1585318751787155488) (lf 3342709)) (node (lf 819750800968704134) (lf 1663051) (lf 134706483716307) (lf 126454441230366))) (node (node (lf 1187857) (lf 132503030800529) (lf 133605092909203) (lf 3522833)) (node (lf 50029859676187) (lf 3825655833) (lf 12765570287955625000986) (lf 3539279)) (node (lf 1318945) (lf 4228358201) (lf 127558852591782) (lf 3473791)) (node (lf 11879653513) (lf 7315529805) (lf 13724936103172250435636) (lf 126456051843126)))) (node (node (node (node (lf 4765048839) (lf 136353267253326) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 12322848423038629232654) (lf 136905641107641)) (node (lf 5570453523) (lf 133603213615283) (lf 16443449557) (lf 3162407)) (node (lf 102815008776331) (lf 1531963) (lf 8389369885) (lf 3440993)) (node (lf 88521290514584) (lf 12027736546106405347334) (lf 68727060930605) (lf 95667712540696))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 26941189316623) (lf 7583965201) (lf 1139544861982818492)) (node (lf 30238650343447) (lf 4094074901) (lf 14497276102) (lf 3326265)) (node (lf 121506840682651) (lf 103366643761306) (lf 778319) (lf 3342701)) (node (lf 10847144907794660253702) (lf 7047094345) (lf 16175145169) (lf 117658213859356))) (node (node (lf 17043571204107) (lf 62125695688721) (lf 63228026183699) (lf 3326211)) (node (lf 119307817394325) (lf 11437260579666835947558) (lf 119311441764505) (lf 3227973)) (node (lf 1302559) (lf 103916399599773) (lf 1982691) (lf 3449251)) (node (lf 3288670247) (lf 1486237360156401674) (lf 134156727894226) (lf 138549069316126))) (node (node (lf 114910844559501) (lf 1080961228892078224) (lf 1089988771796639890) (lf 3244315)) (node (lf 32437673615371) (lf 3825639449) (lf 120410684874907) (lf 3277139)) (node (lf 2214846489) (lf 1441185969646010400) (lf 62129454243881) (lf 85771570872336)) (node (lf 15637749897) (lf 14027432139) (lf 139104664576213) (lf 138550679928886))))) (node (node (node (node (node (lf 1204359) (lf 1523770) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 15906513101) (lf 2039929)) (node (lf 936836693155217544) (lf 32439284424723) (lf 7852433491) (lf 3359007)) (node (lf 87421711769747) (lf 94300641405253634983526424) (lf 120410617757850) (lf 3490135)) (node (lf 2214830105) (lf 178126521466952) (lf 13282196222757367775272) (lf 113259361976336))) (node (node (node (lf 9740205152083657170950) (lf 131955757547606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686315) (lf 13960339654) (lf 2072701)) (node (lf 14161240211) (lf 133603213598867) (lf 9003002018649834406036) (lf 3359023)) (node (lf 6862900449933387776138) (lf 11584834534455804051498) (lf 121510733389981) (lf 3309923)) (node (lf 1417385) (lf 118210990497927) (lf 138554371571884) (lf 119856968712216))) (node (node (node (lf 13624254603) (lf 2031736) (lf 13624254603) (lf 13624254603)) (lf 97318524510375) (lf 114912858284177) (lf 2040049)) (node (lf 47832446984211) (lf 16443154611) (lf 8120901719) (lf 3277117)) (node (lf 121506840682645) (lf 4094124061) (lf 6376054815) (lf 3482023)) (node (lf 100616656707719) (lf 15638012103) (lf 1990771) (lf 136349911810076))) (node (node (lf 43432789794827) (lf 7583703057) (lf 133605092925651) (lf 3547567)) (node (lf 972878685320454292) (lf 101167352135846) (lf 136903761928345) (lf 3342663)) (node (lf 86441664369572614550798350) (lf 516151) (lf 1612345848116068390) (lf 3375485)) (node (lf 7046832169) (lf 113263389532298) (lf 2007157) (lf 1425454)))) (node (node (node (node (lf 1006706695) (lf 138550948364346) (lf 1006706695) (lf 1006706695)) (lf 95669055742090) (lf 8707854109071898132620) (lf 66527500640313)) (node (lf 1204243) (lf 11289668611578937106450) (lf 7852499029) (lf 3522847)) (node (lf 102814874558611) (lf 136901614297257) (lf 8389369947) (lf 3391835)) (node (lf 2214797329) (lf 14228750536) (lf 136904835915977) (lf 1179664))) (node (node (node (lf 92919001391241) (lf 1785946) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 5436465225) (lf 1711436585663037500)) (node (lf 117108257235091) (lf 1482805) (lf 12617996333166656897094) (lf 3277107)) (node (lf 8043618171440365453450) (lf 103916399648939) (lf 1135028616763703500) (lf 3457383)) (node (lf 1368103) (lf 127008023044231) (lf 62129454063665) (lf 133051108442136))) (node (node (node (lf 909820593553113227) (lf 138554572243056) (lf 909820593553113227) (lf 909820593553113227)) (lf 11812593830) (lf 1728595) (lf 3195139)) (node (lf 47832446984199) (lf 12685058197) (lf 5973385241) (lf 3440961)) (node (lf 121508719730829) (lf 8389107765) (lf 1585318752055656528) (lf 3424627)) (node (lf 127005875364007) (lf 15638143177) (lf 1666395641519816754) (lf 102265185058846))) (node (node (lf 43433863536647) (lf 132503030849705) (lf 133604958691475) (lf 3162383)) (node (lf 1269787) (lf 1515577) (lf 51133398278171) (lf 3359055)) (node (lf 10738720922) (lf 4228309039) (lf 127008828350631) (lf 3383707)) (node (lf 11342766217) (lf 5436448843) (lf 68727597867061) (lf 113261912113206)))) (node (node (node (node (lf 4764852231) (lf 1687630) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 12322848423588720623686) (lf 1693419987324829752)) (node (lf 5570224147) (lf 100617462112403) (lf 16443416787) (lf 3260709)) (node (lf 120409073885339) (lf 833265998702641304) (lf 6241820701) (lf 3318163)) (node (lf 88521357631633) (lf 56629748359175) (lf 1117024664621220008) (lf 138548129792016))) (node (node (node (lf 1138699) (lf 138553095848026) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 5436448785) (lf 16980549821)) (node (lf 954862087519248530) (lf 4094107701) (lf 118761685926086) (lf 3424567)) (node (lf 85837127663781805736280076) (lf 846779546229620890) (lf 1135028616360984732) (lf 3178861)) (node (lf 56628540203047) (lf 5436416071) (lf 1657386792259289136) (lf 100066027552796))) (node (node (lf 112710479126669) (lf 3288719401) (lf 63228026216531) (lf 3285391)) (node (lf 48932092846103) (lf 31339772796967) (lf 66526426767385) (lf 3547567)) (node (lf 8117414157133615939724) (lf 95509714816837451367415836) (lf 23757373539) (lf 3252619)) (node (lf 1035923583082487942) (lf 50033081294923) (lf 134706483716275) (lf 1294366))) (node (node (lf 44533509398543) (lf 1080961229026328744) (lf 133605361344659) (lf 3162391)) (node (lf 50031738724379) (lf 8120639543) (lf 12765570287955624935450) (lf 3244369)) (node (lf 2214846493) (lf 4094107697) (lf 127008761233574) (lf 3506559)) (node (lf 15637815465) (lf 5436448781) (lf 139104933028083) (lf 1490998)))) (node (node (node (node (lf 11208302727) (lf 138552290541646) (lf 11208302727) (lf 11208302727)) (lf 3288702989) (lf 114912858300615) (lf 16712016089)) (node (lf 10403094675) (lf 133602810945683) (lf 14564368533) (lf 3211559)) (node (lf 120407194820747) (lf 33539064487979) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 88521290514576) (lf 118211393167559) (lf 1639371844329504812) (lf 100065759117336))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 11142112670088899674150) (lf 101553901283135817486237712) (lf 778303)) (node (lf 47830836387863) (lf 7852236853) (lf 14430126278) (lf 3359035)) (node (lf 121506572230805) (lf 102816283967642) (lf 778271) (lf 3285391)) (node (lf 10847144912192706764806) (lf 7047159881) (lf 16175145137) (lf 119857237147676))) (node (node (lf 25840603766799) (lf 3288702993) (lf 12470404365078758055954) (lf 3350935)) (node (lf 119309428007061) (lf 11437260579666835947542) (lf 136903762043081) (lf 3293509)) (node (lf 18144022454287) (lf 139100906021037) (lf 1892455) (lf 3506553)) (node (lf 3825541159) (lf 120410416455883) (lf 134156727894194) (lf 100067235512366))) (node (node (lf 97317584773257) (lf 1466419) (lf 1089990970819895442) (lf 3326235)) (node (lf 50029859659787) (lf 8120639541) (lf 120960977617098) (lf 3293523)) (node (lf 2214846489) (lf 1441185969645944864) (lf 66527500755017) (lf 86871082516496)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 139104664576181) (lf 113262180548666))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e06133825b0f01 0x16c42db82210b41 0x216629e841690af 0xf2c1c7485b8862) (w 0x10a41e1842490bb 0x21863b7872a90bf 0x1b2c343c76f0d0d 0x219626a87a890c7)) (q (w 0xdfa433c76f0d95 0x13543d6486990c6 0x110c212486b909a 0x1b5633386d490db) (w 0x1b4a432c865107d 0x21be34683810cca 0x1b3c438c75d0eb5 0x21ce270838e8d9f))) (q (q (w 0x1f7a43ac76f0d4d 0x1c723efc36906ce 0x155443bc75b0eba 0x61429f855490f3) (w 0x21f62bd861090f7 0x5a443fc6870e31 0x220e3b686409103 0x1dbc3ac48858cd2)) (q (w 0x22263b78718910f 0x1c64445c76f0ed9 0x1554447c641111b 0x218643087589123) (w 0x224e2bd887d0ac6 0x1dfa35fc76f0d7d 0x1cba44ac7d9087a 0xd9c320472f8cc6)))) (q (q (q (w 0x222e4458758912f 0x1ad2353c8670d4d 0xe442144887910e 0x15ec17681af0ace) (w 0xbbc17448998e56 0x19a43ac86131137 0x165a44cc57b1132 0x10840e4889d879a)) (q (w 0x20e41d485770ae2 0x191442185e71132 0x165a44cc643108e 0x10841e6889f83e2) (w 0x190c1d485770ae2 0x22143ac48a18c8a 0xd9c17b86131147 0x15ec2f388990fee))) (q (q (w 0x228441c8643108e 0x14e43228843104a 0x21f426084b89133 0x215c2158424914b) (w 0x1564392864d0e6e 0x198439587430ac6 0x22943ac875b0cd2 0xe441cf838f07da)) (q (w 0x179c44c85d90852 0x15ec2fe86270b8e 0x228441c8643108e 0x1cae3228843104a) (w 0x20bc39bc47109fd 0x1cae41286350e56 0xe7c25b83cb084d 0x21723a1c3df071e))))) (q (q (q (q (w 0x2266213885787fa 0x225c3fb48a1896e 0x19a4152876d112f 0x22941f087590016) (w 0xe7c1d58839071e 0x20bc29c88a10752 0x17f42f385e50e86 0x190c42386451086)) (q (w 0x2a3a1c72b104a 0xeac452c38f07c2 0xff421348a7873e 0x1db43b787409153) (w 0x22ae2bd86410b6e 0x15c41b282671072 0x111c1e688070f1e 0x12c213833b0856))) (q (q (w 0x229c45483e9071e 0x11d42ec882f0a72 0x18dc395874308e2 0x211c32288430bfa) (w 0x10a2395c8250c86 0x156c2ea83a91142 0x1cae2fe88250e56 0x1d0e2218447071d)) (q (w 0x1a640d682130349 0x1b7c175865b0392 0xbfc2c183870fee 0x20e40f482ef05ee) (w 0x21f430a861108a2 0x1984381875b095e 0x155438c871d0cd2 0xfb4221878f0326)))) (q (q (q (w 0x179c21583c3071e 0x84e1c8853b098e 0xba22c1c40f071d 0xbdc3fb865b854a) (w 0x84c21248a185de 0x18d427f882f0852 0x191442185ff0bfa 0x84e3958643108e)) (q (w 0x100c00580ad02b5 0x1eac0cd838f07c2 0x1e3c3e183a1075a 0x10f42888839060a) (w 0x15542a8887d0c2a 0x229e2f387190eb2 0xa942f2856f05d9 0xe3c1f0800b112e))) (q (q (w 0x224c41c83a1075a 0x1b6432687250ab2 0x179c21c8435070e 0x2292449c3910b8e) (w 0x20e445083a1075a 0x19843ad887d0c2a 0x114444985550e3a 0x19a4381876d095e)) (q (w 0x18dc31a85e7114e 0x131c32288430bfa 0x1cac29d8643108e 0x1792449c3910426) (w 0xe8c2ad800b014a 0xf8c1ef838f0742 0x12c00548978a06 0x229e0b887d6914b)))))) (q (q (q (q (q (w 0x224c456c175030a 0x17f431a8897105e 0x74c3fb48938426 0x185441c82f70aea) (w 0x1c74330875b10fa 0xf343c781930aaa 0x10ac1fe838f088e 0x22423adc5e7084e)) (q (w 0x201c3c783650326 0xe3c19e842b088e 0xf84025804d084e 0x21ec43b8614912f) (w 0x140c08d87d71142 0x109c21583fd07d2 0x224c3ad88970016 0x18dc31a85e70426))) (q (q (w 0x131c32288430bfa 0x1cac29d8643108e 0x19a41b288828427 0x185419d8759100e) (w 0x18dc2f388a1014e 0x14ec3218847098e 0x220e10985d90e56 0x1d7a3adc75b0851)) (q (w 0x20e4383887d0cca 0x1d6c1c883ad095e 0x1d6e29d84c70bce 0x10ac33487190aa9) (w 0x1f5c2128703030a 0x14141c8811f095e 0x1d6c00583e30852 0x84c227888308f6)))) (q (q (q (w 0x210c42384c70a76 0x17f431a86450c86 0x1a3a109c72b0952 0x1d5c39c46698cce) (w 0x1d6e2d086950e57 0xe1c2d0872b0db9 0x19ce39086728e57 0xe023afc1b7047d)) (q (w 0x14443e2488384b6 0x1ddc32048939062 0x19043338778912f 0xd1c3e2468f8d1e) (w 0x22be1c884269143 0x22c61be83470f7d 0x22ce15381190675 0x59a45ac11b0a05))) (q (q (w 0x22e60c288b78202 0x10a244cc8990851 0xd943f048bb87c6 0x183c2db47e186d2) (w 0x1d041c08555117b 0x15d245fc6cb0e32 0xa9c00548c183a2 0x20841d4882c9187)) (q (w 0x1ab63b186ac918b 0xa460d282910d22 0x1772463c2f705b9 0x232623384b9093a) (w 0x232e1e3856d0b29 0x12f2466c2cd0c09 0xe3a467c3c30796 0x23461e183b30882))))) (q (q (q (q (w 0x692469c6bf0d95 0x215a46ac6570d2e 0x1d5c36e48578926 0x23660e7857291af) (w 0x80e32686a30405 0xa8446dc20d0015 0x1c6a46ec33b067a 0x39246fc7690ed6)) (q (w 0xc3407148e189c2 0x23961b2837e91c7 0x1b4c473c7210e3d 0x1bc2475c55311d3) (w 0x1c8437946f18e8e 0x198633086b68de7 0x1b3235bc87f0aa5 0xdfc476c7690ed6))) (q (q (w 0x44408a800a91df 0x43c089800a91e3 0x23d63b7870c91e7 0x1dac36048f78e32) (w 0x23cc47888028d83 0x694101869091e3 0xe1c32f86e08407 0xea421048f98d36)) (q (w 0x23f6239800a91f7 0x14123b9c7730c81 0x21ca47fc52507be 0x11c425b487389ba) (w 0x240e33186a89203 0x4ae09680090255 0x4b608d811f0015 0x185235ac76f0d69)))) (q (q (q (w 0x1ad436549058d9e 0x1c163ae8704920f 0x242e25989098d16 0x1a2a381c76f0e05) (w 0x1d1c3ba490d8cc2 0x90c354c6410d52 0x1aae33386aa8e8f 0xe3a487c1cf05d9)) (q (w 0x131c3fd49118a4a 0x1c0c38c49138fe2 0x245e3b58768922b 0x1a4a346c6650d19) (w 0x1aee0d286bb0eca 0x1996332871f0aa5 0x1a5c14986570d5d 0x1a5e36c83868caf))) (q (q (w 0x197e0d2865f0d35 0xae61c382b90dc2 0x47434dc1190015 0x246e1b387cc9233) (w 0x69248ec11902d9 0xce2328c6510d26 0x1c62349c33b0092 0xdfa43ac24310ea)) (q (w 0x4840b9491f91d2 0x248e23984b89243 0x5ca492c3ff07cd 0x24640b94927823a) (w 0x1aee35d83069253 0x692495c0a50015 0xf8c005475b8eb6 0x24be2fb85de925b))))))) (q (q (q (q (q (q (w 0x5b2498c2a10015 0x1dbc37749338236 0x1dac38746ef8e32 0x1dbe1cf84268e1f) (w 0x6b22b4c5cb0ad1 0x16342ba45cb8382 0x7c44654935838a 0x24de0e785749197)) (q (w 0x1f2249cc1cf04a1 0x1db249dc349068e 0x24f6320837f10ce 0x24fe40283470f81) (w 0x25063e183551091 0x1f2e1b583690f95 0x1f5a4a1c57b0acd 0xb1405b49458a7e))) (q (q (w 0x2526106824c928f 0x252e26e84690971 0x5a23bbc7210eed 0xa84174468f8d1e) (w 0x253e3318744929b 0x1f8e3f184c70fd5 0x1fae1c5838d0899 0xe024a8c3ad084d)) (q (w 0x294155495384b2 0x1d3a4aac339067a 0xff41f4474f8eba 0x25660ca816c92af) (w 0x249628189250a0d 0xdf24adc3ab0049 0x1d6430b495d91da 0x258629e881692bf)))) (q (q (q (w 0xcea4b1c42b084d 0xca24b2c2c10592 0x6b24b3c37d11a6 0x93c128820703e6) (w 0xcfc114820e92d3 0x1d8c325496b8676 0x694001869112db 0x1d363b5874c92df)) (q (w 0x211a1e8c3d10069 0x1a9c1bf497185ee 0x9fc17246a78482 0x1934325800292e7) (w 0x19361e183b48c97 0x10924bac5e90ba1 0x842326c4290c9a 0x25de128824f044e))) (q (q (w 0x25e617a82f70f61 0xe3a4bdc539105d 0x199c362497d888a 0x1b1617b83808ccf) (w 0x256a331c6630da1 0x1d12368c1eb03ea 0x148448846638cc6 0x141a3a2c4ff0a43)) (q (w 0x1802488c12308e6 0x48c281497f893a 0x260e1d5800a9303 0x2616114822f0499) (w 0x18024c3c1eb0499 0xa241944989858e 0x263612687e69317 0x109a4c7c49708f9))))) (q (q (q (q (w 0xb1c1554991888a 0x16ee2dd85a49327 0x1b6437dc7630df5 0x1ba63b186e8932b) (w 0x7fa4cbc5e9103d 0x1e424ccc3c9078e 0x96c3f4c7e904b2 0x1e043f4499b8472)) (q (w 0x12e41e283b28f03 0x29c00547e9897e 0x267e1cf84bc933b 0x1cb24d0c4710a0d) (w 0xab4174472d8eba 0x268e1d484288ebb 0xe3a4d2c023097d 0xe7c21049a78936))) (q (q (w 0x26ae0d5827c9353 0x12fa42bc8570979 0x69c18d49ad8756 0x26c62658614935f) (w 0x9e613d81a704f1 0x75a13dc04b0849 0x26d617489b383da 0x25b436c49b785da)) (q (w 0x25ba4b6c3870006 0x1812140c281050e 0x26ee31d89b985a2 0xcfa4dec2a305d9) (w 0x23e40d249bf8546 0x247e48f855091f3 0x14ce299838d0a69 0x1d2229ac43d0aa9)))) (q (q (q (w 0x11c425c47498e42 0x270e43984bc9383 0x12e24e2c4a10bb9 0x6924e3c4bf078a) (w 0x89447c46578cae 0xbfc181849107f6 0x4d409b86310c66 0x1b2c340876706fa)) (q (w 0x141c1ff8502844b 0x151c05f816487f7 0x272615185e48923 0x185214bc29705d1) (w 0x17a4445c6411116 0x273644785509397 0x13cc4e7c70f0ee1 0x274629c850f0c82))) (q (q (w 0xf5e1eb83d912d9 0x5dc1aa80f50449 0x13fc02583e6844b 0xd541be43d98a06) (w 0xb1c2ec860093a7 0x2416482837c93ab 0xcea4ebc4090b4d 0x235c37b49d98242)) (q (w 0x11444b646f7870e 0x8240d6445188b2 0x11660e881c50016 0x235e16382d10671) (w 0x5924edc87f0aa9 0x185a4eec36d01e6 0x21e62bd84d510f2 0x12fa4efc19702e1)))))) (q (q (q (q (q (w 0x84c2f049e18752 0x261e4c382508427 0xf6c32e86c90dd9 0x6640b849e38006) (w 0x1c7e3a4871e93cb 0x5ba3a4c2a30bbd 0x243416f49e7821a 0x276e4ed816493d3)) (q (w 0x5924f5c4310b61 0x242e1b880cd1216 0x27b60e4858d0ae5 0x15424f7c42f0aa9) (w 0x1ddc38349f189aa 0x27ce25987778c82 0x27324fac7710c81 0xc3417549f78a3a))) (q (q (w 0x143c4e649f9838e 0x1da43b5877093f7 0x1dc631687698c82 0x153a370c6e1070d) (w 0x1c1a3b6c76d1112 0xdc44f947078e42 0x199c3bc4889819a 0xcb6320832d13e7)) (q (w 0x27f639186d513a5 0x1ae24ffc17502dd 0xb7c3bc86b98dae 0x30417d8a018c82) (w 0x28160c889cc9407 0x1b62503c0cd02c9 0x1b661c387250ec6 0x17cc36f87170ea5)))) (q (q (q (w 0x15ec2b14a09870e 0x282e0f982ea8ac7 0xec236ec6dd070d 0x28362b885730046) (w 0x15da507c3ad0aed 0xba244fc571113e 0x7c42c94a118c3a 0x1b7e36f83869427)) (q (w 0x181250ac5450c81 0x285e2ee85e5058e 0x184250cc2210e55 0x1db43204a1b90ee) (w 0x26564ca83868edb 0x141a388c7210e21 0x27cc3204a1d824a 0x1c36433870c93e7))) (q (q (w 0x129a433c0cd05bd 0x27f42a844a78166 0x27ce4f9832893fb 0x154a50fc6cf06f9) (w 0x22362878a15111a 0x273e32089cf09e9 0x12da50ac39910b5 0x1840b34a218752)) (q (w 0x289617a83809447 0x26ea4a3c0a1128d 0xd9c46349bb8942 0x281e1b88a06918f) (w 0x27ea45cc53f1171 0x14fc4ed49fb8a72 0x223629f888c93b7 0xa112c36b0449))))) (q (q (q (q (w 0x197400146598cb2 0x193e32780028cbb 0xa329c6530005 0x1a440d240038caa) (w 0x1a4634a81a48cab 0xe1a0d2c6990349 0x1de432043878db6 0x19063ba86408d2b)) (q (w 0x1a12341c76b0d05 0x1b5c33a46858e42 0x1a663b187248ceb 0x19ba36bc7630dc5) (w 0x1d8c33b466f8ec6 0x1a763b1869c8cef 0x193a351c7630d45 0x1d941c3464f8eca))) (q (q (w 0x194e3ab8652870f 0x1b72348c7570d21 0x1cfc00146db8eae 0x19b638b866c8007) (w 0x1baa36ec7170dc9 0x1c5c37f46e38e2e 0x196638b86588dcb 0x19fa36fc7170dbd)) (q (w 0x1b24359467f8d92 0x1af636486bc8d67 0x275232ec6c90cb9 0x101c2dd46c9892e) (w 0x16ee2a38a06880f 0x2222375c36d1171 0xb4c0d646ff8a8e 0x1c861a3837c8e2f)))) (q (q (q (w 0x23e2392c3bb11f1 0x26da39fc57f0b02 0x29c4b54757800e 0x221436547638012) (w 0x1ac632c86b08ecb 0x27123b5c3df0849 0x125c2f24775892a 0x31432e47798bbe)) (q (w 0x22e60b488898196 0x5ba4e2c3530cbd 0x2a423d49d58212 0x289e3b28380940f) (w 0x1b3e1c086cf0c2d 0x1782514c65d0e01 0x1c0974a2b889e 0x28be13f889a945b))) (q (q (w 0x12fa518c3af0015 0x1a340b24a33875e 0x11741eb4a35912e 0x28e636a837c946f) (w 0xdf251dc7670c61 0x17243184a3d8eca 0xd544778630947f 0xba2477c5e90a26)) (q (w 0x1b7c39d4a4184fe 0x290e111873b8b3e 0x194632887310b09 0x166e2ce859b11f1) (w 0x167632e86e70739 0x16da398c44f0971 0x1d5a331c3810cc6 0x265423047578152)))))))) (q (q (q (q (q (q (q (w 0x2916218876c932b 0xe3a523c1e90b09 0x6b2295c52b0a5a 0xdf2524c27504e6) (w 0x1ce42cf4a4b8322 0xe942c585708b3f 0x29361a981a48e73 0x293e30b82bb0be5)) (q (w 0x17f62fe84670bb9 0x177a527ca4f0c21 0xfc420b45ff8bfe 0x4c32e4a5187e6) (w 0x294e20d8417007a 0x118a52ac3030349 0x295e25784b3012e 0x185252cc40107cd))) (q (q (w 0x147a523c611148e 0x117a28fc6db0e2a 0x17362e785cd013a 0x106c20b803d07b9) (w 0x1b6e2018086882f 0x16c42db83f91431 0xe4425e47158af6 0x296e32f87349433)) (q (w 0x18c452ec8df0aa1 0x2986474855094bf 0x251c0744a6386fa 0x15dc1e3857294cb) (w 0x29a646682e894cf 0x12f2535c1170675 0xb0c1554a6d875e 0x592537c33f067a)))) (q (q (q (w 0x7b40d64a718d6e 0x29d6365838094e7 0x2aa53bc1130679 0x29c23e4a79815a) (w 0x2941744a7b8a0a 0x29fe1c8857094fb 0x2a061a4876511c9 0x18c2541c399095d)) (q (w 0x144c1124a858c1a 0x1d8e0548762844b 0x1412543c3a50979 0xf9c2824a8987aa) (w 0x11f400480a71517 0xb245394a8d87b2 0x2a4615182e6951f 0xe3a549c35f0359))) (q (q (w 0x1a5a54ac5270a46 0x174254bc4170dd2 0x199444b4a99851a 0xbac16082ac8ccb) (w 0x2a760e98a9b85da 0x12d254fc2ef0701 0xe3a550c45b018a 0x15c226dc4df09b6)) (q (w 0xf145064aa38b1e 0x13941c74aa58ae2 0x101442e44e789ce 0x29ec27f485d8936) (w 0x1ec06a816894f7 0x2a9e1a4837c81ab 0x2392554c1110a05 0x16b43194aab8692))))) (q (q (q (q (w 0x1b432e86ec955b 0x2a8420d841700ce 0x15e42b84aaf8732 0x2ace15082ec9563) (w 0x3aa55ac30f0359 0x115451b4ab7805e 0x2ae61a4891e946f 0x1dde3bb84571505)) (q (w 0x18c2508ca110bbd 0x11dc2f2495d92ba 0x2aee38f85529507 0xcea55ec405071d) (w 0xa742f04abf8546 0x1b642ac4ac18bf6 0x2b0e02a80848db3 0x281e2ee8a070bbd))) (q (q (w 0x5ba562c2a305d1 0xea42b84ac7832e 0x29ee1ef8a7a9593 0x542565c3ab084d) (w 0x29ea566c19b00aa 0xb4419d4a7b871a 0xed401080e8959f 0x12bc00d839c95a3)) (q (w 0x1b2431e4ad38962 0x2b5e2f4863095ab 0x197a43bc8770aa1 0x5a256cc26104ca) (w 0xac41484adb819a 0x1b7c3a985f095bb 0x2b861ff89a695bf 0x2b7a571c5790ae9)))) (q (q (q (w 0x11d425c4ae58916 0x2ba62fc85dc95cf 0x26a24bec44112f9 0xea42134445888a) (w 0xe241c684e89353 0x18cc2cc85c495d7 0x2bbe153833e95db 0x1d4a357c6af051d)) (q (w 0x1c7c2aa4af18dbe 0x2bd6263855495e7 0x140a57bc39112c5 0x74c5074af988da) (w 0x2aa623b8aa895f7 0x11fa57ec3ad0ae9 0x29c4f04aff8926 0x15c41e7889e9603))) (q (q (w 0x286e50d85549607 0xe02551c3a11545 0x1b2c2aa86170b5e 0x1dcc44288e710e2) (w 0x1c7c2db4b05912e 0x2c1e21e85350e3f 0x12ba584c4570961 0x17a44824b0b88ae)) (q (w 0x2c36461833a920b 0x11c425bc39f096d 0x2c46333832a961f 0x83a589c51d14bd) (w 0x3dc27a4b15844e 0x93c0e8855a962f 0x2c6e1d584bc9633 0x2c7632a86a30409)))))) (q (q (q (q (q (w 0x2c7e3db851d0ff9 0x14443fe83610f6d 0x143c55c4b218a1e 0xfdc24682b89573) (w 0x4dc09a81e3043e 0x4de28e89fc826b 0x87e1aa851d123d 0x2aaa15cc3050ff5)) (q (w 0xfa21fbc50f11d6 0x10a2221c4290886 0x12364d683ab09fa 0x23ae25e84931131) (w 0x298a4fec9ad0756 0x23e2531c4d5060a 0xd640d64b23899a 0x3e407e865c964b))) (q (q (w 0xbfc1a7837c964f 0xdf415d86309653 0x95c32a42bb869e 0x3fc32c4b2b84aa) (w 0xbf41be4b2d81f6 0x95c0d24b2f8686 0xb0c19f4b3184aa 0x45c19e42c3867a)) (q (w 0x2cd6135824c9667 0x2cde4c381d904a1 0x2ce628280a709fd 0x13ca59dc1c50ae5) (w 0x293a47bc55111ee 0xa9c19d4af195e2 0x2cfe1b58896967b 0x1b3e12d857b0d9d)))) (q (q (q (w 0x15ec30b88610acd 0x27c0ad4861860a 0x7c40ec4b4182ae 0xa742fd85de83b3) (w 0x2d160e2824a9687 0x2d1e19e80a50671 0x2d2607a854502cd 0x108a5a5c3a1071d)) (q (w 0x15e42e244238756 0x14842814b4d84a6 0x2d460d78242969f 0x2d425a9c5e70c49) (w 0x156c2f24b518d56 0x2d5e08d817296ab 0x2af25accaff0979 0x2af62838505092a))) (q (q (w 0x255e2148957084d 0x1fa242bc857084d 0x11c42f24b5b88e6 0x177416385e496bb) (w 0x85c4b74b5f88e2 0x2d7c15485e496c3 0x83453742a988e2 0x2d7e0e6897694df)) (q (w 0x2af25b1c1cf05d5 0x7c40ea43c38786 0x12fa0eac5710aee 0x62447248eb91d6) (w 0x124c25e4abd868e 0x15da5b2c3ab135a 0xf0c2124b678752 0x47c0b743c38852))))) (q (q (q (q (w 0x2dae1d2838e96d3 0x1d720eac3a903a9 0x2a6c0eb81a903da 0x2514096897a8ebb) (w 0x6e40d9896e96db 0x2db4246897a8367 0x123635186548373 0x8fa4bdc74d0ba1)) (q (w 0xa2416e4b6d8d56 0x289612d8a2496df 0xea44d1885713c1 0x25140dc817290af) (w 0x25164cf838e8373 0x28620dcc1b912c1 0x17a430949618982 0x2dc613f8974933f))) (q (q (w 0x1dba5b9c8ff071d 0xd241bf4b75919e 0x6e44124b7784b2 0x125428241b98a76) (w 0x11f250eca1d08fa 0xf8c1e14b79892a 0x26461d1899096f7 0x10a22c4c5890ae5)) (q (w 0x171c2ae4b7d87d2 0x18c038877e96ff 0x1f4402f87869703 0x1c43474b819702) (w 0x2e1606684b09707 0x1ffc3e880f30f75 0x1f6407987c4970f 0xe6420e4b899012)))) (q (q (q (w 0x18925c5c8191076 0x1a921e5c3cb079a 0x81c0d643cd8cb2 0x2e3e46d833c971b) (w 0x246a5c8c2070499 0xdac3eb491b86d6 0x2e560e682ec9727 0x2e5e2ef87791199)) (q (w 0x5c25ccc11902e5 0x18525cdc4b901c2 0x2a4283487790ee 0x2e7e1d68024973b) (w 0xce25d0ca670761 0x7b41254ba38592 0x144455d4ba583e6 0x25561af8954974f))) (q (q (w 0x2e4a5d4c0a505d9 0xd944034bab82e6 0x81c4c2833c975b 0x2ec61b387f6975f) (w 0x2e8a5d9c3150359 0x10f440c4ba38582 0x14443e44bb58866 0x7341284bb78a1e)) (q (w 0x201a5ddcbb11773 0x4644034bbd823a 0x16da5decbbd0016 0x10f40c985111576) (w 0x1e143dc88030af6 0x46c4068809100a 0xd9431f8119020e 0x1ee45d388029577))))))) (q (q (q (q (q (q (w 0x64c084811f0b6e 0x1e14005857b087a 0x18fc4068809100a 0x2ef255dcabb06ca) (w 0x2e4c5d583651776 0x2eee1b487e6974f 0x81c3f34ba7974e 0x2e9c0d68369177f)) (q (w 0x201c5d88309061a 0x11c40974ba786ca 0x5c415681951736 0x4be1848007172a) (w 0x2f063e384d50f31 0x2f0e41a84d50f4d 0x2f160c7843d10f1 0x2f1e25c861d0bb9))) (q (q (w 0x5b25e4c5110f71 0x11d43f44bcb820e 0x26940118b58979b 0x2f3e2f4887696b3) (w 0x83434d8b951761 0x1a6e5d68173066a 0xc5a5e8c10b02e5 0x2eb434d8ba51746)) (q (w 0x2ee40054317974e 0x2eb434d8927062e 0xc5c5cc8bac862f 0x48419e43179776) (w 0x1efc28e88368d37 0x265c40d4bb9976e 0x2f4e39f8840932f 0x2f563cb85e90f25)))) (q (q (q (w 0x1eaa31fc63f10ed 0x89c0d64bd789aa 0x1fba5edc1f317b3 0x25945394bdd8732) (w 0x2f7e085816e94e7 0x1782515c5e71455 0x93a5f0cb3d014e 0x70c1274be383a2)) (q (w 0x2f9e13581ac97cb 0xfcc3924be984de 0x16c410e81e3056e 0x1c962d9862f0c5a) (w 0x461e08011004d 0x864008866d0349 0x112a013c07900f6 0x10c42a94079871a))) (q (q (w 0xf062bd85b28433 0xd84599444b84b6 0x2cce02581268cdb 0x2ae25f5c1170a05) (w 0xf3c2cb4ab98372 0x2fbe28787d297db 0x17125f8c5910ae5 0x1ab432a4bf38b1a)) (q (w 0x2fde3aa85f297eb 0x289a5fcc04b0261 0x1e7a5fdc19105ea 0x1ec25fec7fb0996) (w 0x1e925ffc4c70992 0x2ea40b64c0189aa 0x2ffc60088289807 0x1e8c26488109803))))) (q (q (q (q (w 0x209426487aa980b 0x7dc0f8824e980f 0x1242e1824c83e3 0xfa442f4c0984f6) (w 0x140c5dc4c0b8712 0xf2401a4c0d8a12 0x6140c9877e806b 0x21f6451887c981f)) (q (w 0x228e3fc84310fdd 0x1972608c04700b5 0x101a609c6e100ca 0x78400844078466) (w 0x7862a38b848023 0x288a584c5411611 0x151445b4a238a92 0x22de2a38aa08a8b))) (q (q (w 0x2b6a550c365165d 0x14fc59f4adb8a8e 0x2a760038a9c965f 0x2dda3bbc5430eed) (w 0xd9c5124b3f86d2 0x87e0c5821e944b 0x1a9a1fbc53907ed 0xd9454046a786d2)) (q (w 0x2dde1b38bfa9503 0x1b3a45cc5471171 0x152455746cf86d2 0xdb61b68544955f) (w 0x2b6a2a0c5411615 0x14f410c454586e2 0x2b6e1538be08433 0x2912537c00914dd)))) (q (q (q (w 0x6445314a458a7a 0x4be002812e94c7 0x1692585c3471279 0x19c4039422d845a) (w 0x18142ef4b858ca6 0x73454d46058ef2 0x2fee1aa895c97c3 0x23e260ac5090a05)) (q (w 0x7c40d64c178446 0x306e02682109833 0x762516c0051459 0x1e5a0ecc0230ada) (w 0x1eea60ec81f0866 0x5ca60fc77d0866 0xe644204c21825a 0xecc25e4c23903e))) (q (q (w 0x2ad61858ab48767 0xed64ab8c0b0769 0x932612c04d0c99 0x299c2cb4c278092) (w 0x29f40b64a678ae6 0x296e52d85869853 0x2a615c39508a1 0x2a616c2eb039a)) (q (w 0x15ec4234c2f96be 0xb92619c8391863 0x2e842bb4c35839a 0x30de53e81729743) (w 0x176c2834c39985a 0x17a44154c3b8aba 0x30fe18b82e8987b 0x2bc055849301d1)))))) (q (q (q (q (q (w 0x310624b84b8815f 0x93a2d3c4010b4d 0x103402d4c438382 0x311e087800a988b) (w 0x6b2624c2a3172d 0x125c3014c4b852a 0x1b1e46a86c68c07 0x313624c849705a5)) (q (w 0x2d1c19e804b0251 0x2ff65fe87f0989f 0xcea628c57b0c25 0x17725cec123173a) (w 0x45c2824c5388e2 0x315e138824c98ab 0xcde1ac8295066d 0xba262cc2a30671))) (q (q (w 0x1b8262dc1c71896 0xf144d34c5d95b2 0x15d24d3c4b9097e 0xcda62fc55b075e) (w 0x261419c43378226 0x2a4e1ad8a9298c3 0xb9a631c2a10671 0x113c60a4c65839e)) (q (w 0x1da63b48ad6982b 0x28ae27a8a2b0c61 0x28ea633c3990fa1 0x2e940d64a3b910a) (w 0xd6c19d4ba39746 0x2b3e567874898d3 0x2686024804d1341 0x2d1a635c7630bc1)))) (q (q (q (w 0x2f43d24c6d840e 0x13544e64c6f819a 0x2dba638c1b90f5e 0x2fc3f84b6f86ca) (w 0x1fc63eb8c6f0f3e 0x31be0db80bd0f51 0x31ce3fd81b7107d 0x11c41fd89a70a05)) (q (w 0x864038888098eb 0x31de12c837e9103 0x2d8263cc0cd05c1 0x31ee121823f0076) (w 0x17fa4f9c36513e5 0x186c3a44c7d853a 0x96c1bf4c7f9892 0x316e62d82ea9903))) (q (q (w 0x20e2143c28705c5 0x7d413b4c83836e 0x289a642c08b010e 0xc4c5d94a2785ee) (w 0x321e15185e09767 0x26ba644c0a90971 0x261c3f349af8356 0x3236110862e9917)) (q (w 0x292a647c5150dbd 0xd3c4e24a4b860a 0x324656c8754938b 0x812649c2a71505) (w 0x9b40d64c958076 0x14543704c9784d2 0x32541214c998a32 0x13444f74c95847e))))) (q (q (q (q (w 0x323e28c8c8e93df 0x283a64dc1d305d5 0x73c1274a0f83a2 0x296e0f48a5a993b) (w 0x6fa64fc1250015 0x328611f8241002a 0xcea59dc58d1675 0x3272651c10f0536)) (q (w 0x23640e78a6703ee 0x6f600c81bc994b 0x299e2b981f114cd 0x3182653c10b158d) (w 0x1a746504c61841a 0x11dc4c04ca18caa 0x1cae1fc872a9953 0x166a655c50f0aa5))) (q (q (w 0x93a656c4cd09a2 0x2a144e64caf839a 0x197c64c88850ece 0x1c64594837d13de) (w 0x32c644286cb110a 0x1cea659c3e30849 0x3f4325473b8442 0x2fc60e28bf0996b)) (q (w 0x1a522cfc6910b3d 0x61451e46919622 0x1de423d4a3d8a7e 0x1c3c5154b118bca) (w 0x6bc1244a2b922e 0x32ae21e8caa8493 0x192a65bc1af118d 0x143c5384cb98192)))) (q (q (q (w 0x32ee29f83650202 0x2c5a62ec43518b9 0x121c2fa4cbd8a22 0x32fe34e86548beb) (w 0x262a660c2150405 0x3e465a498b86ca 0x32e2661c655196b 0x15642b24cb98186)) (q (w 0x1596268854e8ab3 0x155c2e785f50ba5 0x195432f86990eaa 0x173a0d8c1b10ba7) (w 0x1c9c0d285570bda 0x1ac03286588beb 0x16cc1de85868e4f 0x331610e82230b6a))) (q (q (w 0x2fde32f848b17ed 0x1952663c7270349 0x2e5c1744cc99972 0x33366478b309997) (w 0xe1e1c3870b09b1 0x2b7226cc29905d1 0xd9419583270132 0x2b7602a808a8e17)) (q (w 0x17ca667c2990bfd 0x17ce30986170916 0x2a02668c19b02ad 0x1c9c5984cd384b6) (w 0x335e0e082ea99ab 0x1eda544c5091511 0x131c4234cd985ee 0x1ac6358829299b7))))))))) (q (q (q (q (q (q (q (q (w 0x337642a850f1069 0x185266fc6051089 0x33863ac837d0c52 0x1742671c2590d89) (w 0x83453b4ce588ae 0xcde19b81ac94ef 0x154c26384331039 0x48c0054ce78aa2)) (q (w 0x33ae17b87f699d3 0x19f6329867d0209 0x2cc436f83f50c65 0x236c19f4ced85e2) (w 0x33c6151884499df 0x1f9a679c6591661 0x30643f34cf5972a 0x41433f87009833))) (q (q (w 0x1f9a380c09b08c6 0x6bc11e8cf7849e 0x2643584cf984a6 0x33ee06687f68d63) (w 0xe0267ec24b0fcd 0x34061798cff84c6 0x27a606689e90b75 0x1f9a1abc6c706ad)) (q (w 0x143c31846c79292 0x34161aa87ba9a07 0x1f9a683c3ed08a1 0xbc432a4d0991b6) (w 0x34365d787e69a17 0x19f2687c071102d 0x78233ec06700da 0x1a941024d118e06)))) (q (q (q (w 0x131c3ca46a58cb2 0x339e67385511a27 0x34563e38c1f15e9 0x147442a8c1d15e9) (w 0x1e3a57acce71a2a 0x14744244bb5976a 0x15143fb4ce78f86 0x15d268bc68d1a2b)) (q (w 0x1ac5964d198b22 0x347621988129a37 0x347e2a885550a1e 0x93251dc50f1475) (w 0x1e7a690c20704d2 0x1e7215cc9790572 0x1c40b4479d86d2 0x34961368c429a47))) (q (q (w 0x278a693c25b1279 0x145c47c4d2987e2 0x1d1e0db87469a57 0x120c1f7806b1825) (w 0x13d427b8b4908ba 0x273438783bb0cd2 0x14444fa86650d2a 0x193c33c445d81ea)) (q (w 0x2cb4598467981a2 0x211422e87c29827 0x1c1c27784b088bb 0x34b644b89cd146a) (w 0x1a9a697c431102d 0x1e0a698c25900c6 0x964699c79505ee 0x296269ac37f06fa))))) (q (q (q (q (w 0x1c7c10c4a59809a 0x143c3c5471f8862 0x2fbc3ee4d378f2e 0x1f141aa884e97df) (w 0x86447488829a73 0x146c28b86e09a77 0x146e26686968a2f 0x1da25a8cb5105d5)) (q (w 0x143c4244d3d86aa 0x35060808a349a7f 0x145a6a1cc1d0cc9 0xc0c17f82550cbe) (w 0x351e45c86e09a8b 0x295a5a8cb510d29 0x1c9c52a4d49876e 0x1a3411d836c94ab))) (q (q (w 0xd2444b8a810d22 0x32d45954d4b8202 0xc0c1a281a49a9b 0xbaa6a7c6df05fe) (w 0x90c1c081af05de 0x354e06688249aa3 0x355641080cd0fe5 0x18b431883f51485)) (q (w 0x9ce1398adc8c5b 0x1f0a521c3b90739 0xfbc27b4add81ea 0x27d4332870f1aaf) (w 0x74c0054d598a1a 0x9ce13981ac9ab7 0x2e7e01481d3173d 0x357600280070251)))) (q (q (q (w 0x357e1be88831a71 0x33a25b6c25b16d9 0x271464c4ce9824a 0x1bde37b843e9ac3) (w 0x54a6b1c1010fd9 0x2d045fc415380ae 0x2c4071440f881e 0x1a6634c85589683)) (q (w 0x136255bc30d156d 0x96c51344d98612 0x2cb40628a3497f3 0x352a6b2c06b0e4e) (w 0x7b42b94d4b86d6 0x103e20781569acf 0x1df26b4c28913e5 0x156a6b5c18b0326))) (q (q (w 0x10bc2b24d5b9ab6 0x13dc51b84f48acb 0x35b612d8842946f 0x35be17b84c70c2d) (w 0x210a6b8c03b0cb1 0x35d640b8d738862 0x1f1a6bbcb250f75 0xbdc40e4cd999b2)) (q (w 0x2cc0734d798fde 0x10bc4484d7b89ca 0x62c3dd4d7d898a 0x2c2e0c58b0a9aff) (w 0x3606424850f105d 0x27aa6c1c5411089 0x25b2558c3911562 0x30ac2594d8588a6)))))) (q (q (q (q (q (w 0x15fc5274c2b8962 0x197428587530dc2 0x3144fd89cd1aca 0x1ac0328c2b02c2) (w 0x1c144428759098e 0x57c6ab41618ee6 0x58428689cd0a9e 0x22144fa87190e1e)) (q (w 0x1914421415f898e 0x153e263888a82c3 0x20144048c511019 0x144435b8b488ea7) (w 0x203c1b687dc949f 0x30ae66d88249693 0x1f3a532ca6505d1 0x7fa6abc7ff00e2))) (q (q (w 0x6443d641ff835e 0x6140c8879a9acb 0x132405f8d2c9b0f 0x36261cc883a9a5b) (w 0x362e3d184d51039 0x1dea6c6c4d51019 0x362c219879509aa 0x3526c7c5510aa6)) (q (w 0x215206ac6690cea 0x1e826c8c7b309aa 0x14743e34d8d9b1a 0x1eec28e881e9b27) (w 0x15442878c1c9b2b 0x143c6c84d978aaa 0x13244154d999b1e 0x364c42a4d9b8f66)))) (q (q (q (w 0x36666cc8d969b27 0x154c6c5843110d5 0x13243d4486b8aa2 0x55c25180b49b3b) (w 0x123c578415182a2 0x12fc01187e895e3 0x10c44484d9f85d6 0x23264648a169b43)) (q (w 0x34dc41b8bc31a3d 0x20da68fcd8f1b32 0x22742134b499692 0x366658184bc913b) (w 0x13aa6d1c4050a5d 0x4542804da5871a 0x36661d48d989b4f 0x1d5c54d80230eb9))) (q (q (w 0x36ae1d484bc9b53 0x13aa4afc88512bd 0x36b625c84bf078a 0x1e126d7c57b12bd) (w 0x20344028809178a 0x36c61d48898978b 0x18025e4cbc91005 0x2bc2300c97f1882)) (q (w 0x21f43ac84350872 0x15ec4428891139a 0x2bc667389cc92ff 0x251a620c4c71049) (w 0xba425c80e70932 0x36ce01181d699cf 0x36d660e851d183d 0x36de3d684c9104d))))) (q (q (q (q (w 0x36e63cc84c90f79 0x2a64dcc9b0015 0x2f143d04bcb9796 0x36ee08f8c74978b) (w 0x24ce5b489330015 0x2da63ca80631039 0x328a622c2371889 0xd941944ca386b2)) (q (w 0xcae1b2832a8653 0x32f2193c365064d 0x65c4ea4cbd8a72 0x2b3e14a8ace93ab) (w 0x32aa4f7c53d13dd 0xda44a94cab8a72 0x34061b38d0092a7 0x31aa55cc3651571))) (q (q (w 0xdc44f44c6b854e 0x151e2a3890a93d3 0x1d1a485c36919c5 0xdbc5fc474786de) (w 0xcb61b2832c97f3 0x289a29fc53f14e1 0x14f44404a2786ce 0x68e0d18cc49103)) (q (w 0x1a422a4c5491705 0x14e4527469186ca 0x29c61b28bbc949f 0x35229dc53b15e9) (w 0xdc463c40d582f6 0x220e1b4888282f7 0x219a29ec53d0ac9 0xdcc440437186e2)))) (q (q (q (w 0x219e1b58a3c8acb 0x34ea29cc5391475 0x62c09b488186d2 0xdce1b98548826f) (w 0x28da0bcc179149d 0x10cc20c45438a86 0x1e61c580788a93 0x11f424a838d1515)) (q (w 0x2d64494447d924a 0x14443be4a378242 0x15ec5834a3b8f16 0x293e2f48848947b) (w 0x1f52545c4cb0f55 0xa945994af598ce 0x2c1e2f2850309fe 0x326a5acc27f0651))) (q (q (w 0x3dc3e44b839852 0x2a2e5458824977b 0x20244028a3d0f09 0x131c4004a3d86ca) (w 0xe00186ae9003 0x20aa357cc9d0fcd 0x17c5a84c29898e 0xbac0e6892896a3)) (q (w 0x166c3924c67862e 0x31e607983288e4b 0x1c3c662c4f5105d 0x34ee260873099c7) (w 0x11c45838775142d 0x10de21b88f8960f 0x36f642684c7104d 0x20322e5c5cb05d5))))))) (q (q (q (q (q (q (w 0x144441a4dbf9002 0x370e2f6873e9b83 0x37161c881af1285 0x1b3a6e3c1830a69) (w 0x7bc0eb46cf860a 0x27540cb8bca83af 0x2f2e0c887a083df 0xa8c2ad8acf0c09)) (q (w 0xa8c4da89bc9b93 0x372e15089b6936b 0x229628188a509fd 0x33426e6c17502e1) (w 0x2cc449e4cd180a2 0x273464c8c8f138a 0x37462ad8b109b9f 0x29762878a5d1a05))) (q (q (w 0x17a41be83491015 0x2a454d4dd38c1a 0x99c51e4dd585da 0x18ec2824a3d8f0a) (w 0x156c02687491622 0x2e3231dc33b067e 0x2a6ebc33f18d2 0x24a43eb4dd99732)) (q (w 0x2e945484ddb86d6 0xd6c1af81ad0382 0x306a548c20d18b2 0x6bc127825104d2) (w 0x109c212839110c2 0x21e421584310ffe 0x20143d08305178a 0x279451e486186ca)))) (q (q (q (w 0xdac3eb87e110c2 0x2aea430c3651bb6 0x5cc4f2878504ce 0xdac3eb83651b1a) (w 0x28f46e68860947b 0x21866ed836b0fae 0xd944308ddb1011 0x24151863a90c3)) (q (w 0x28f61f188148c77 0x2aee22585990c79 0x1a9a5b9c39f16e5 0xcfc19d82010682) (w 0x306e498833a978b 0x37426edcdcb0015 0x142455d4dd18546 0x21f44e687410bce))) (q (q (w 0x20b255dc341110a 0x377640287d51a82 0x16da55dcabb1a4d 0xbfc60b4af395e6) (w 0x112c21a8c178606 0x1b2c3a088bf1106 0x134412d88851a4e 0x2aee41c8abb099a)) (q (w 0x133427a854b0e29 0x12e44124ddf89a2 0x1f9a6f0c4c1098e 0x2aee32488611576) (w 0x229a6f1c99d1bc1 0x22b455d48a782ea 0x144410c4abb9086 0x1ef640888210f7a))))) (q (q (q (q (w 0x1b2c1be82ef0b95 0x94c12745cb910a 0xd6c1af85ca9023 0x172e106833d0682) (w 0x10e4285866f0d2d 0x22444e6853500e6 0x208644287191b42 0x197c49e82230781)) (q (w 0xbfc24786e115b2 0x1d046d7887d0606 0x4c6ee487d910a 0x1f54416836d1042) (w 0x10d421c887d100a 0x225c3468891139a 0xafc64885f29043 0xbbc309837d0702))) (q (q (w 0x6bc54d82eb0b8e 0xca22f9c57b1286 0x22fc04a8ad90686 0x1a5c370854b0c96) (w 0x4040098d5909ea 0x1f544168ddd06da 0x113c1c885f3100a 0x13444128de1097a)) (q (w 0x208426084c7099a 0x1d6436580370012 0x225c388868d110a 0x1dcc39686950cce) (w 0x21f451e85049287 0x273421a84390a12 0x17ca51ecda11122 0x2431384bd0722)))) (q (q (q (w 0x1cb444287590d96 0x131c41284c10ee6 0x864544885a9923 0x11941c88b73102a) (w 0x20946488de1097a 0x250c51e84c1098e 0x221444b87190de6 0x5cc2e582390c4e)) (q (w 0x250e55d88610c92 0x1b2c3ac872d0be5 0x21f22f9c8850ee6 0x22444e684350872) (w 0x1ef632687bc90fb 0x12e42278ddf105d 0x21f426084c70f7a 0x225c38c87410e22))) (q (q (w 0x9ec40a47bd910a 0x1444332842b0862 0x4943de87c1105a 0x12c07786270226) (w 0x12f41c885f28f7b 0x21f426084c7104a 0x192431387bd1072 0x17ce4a1800910c2)) (q (w 0xa846eb81c11565 0x37146ea47bd8016 0x2c5738de1097a 0x21f426084c7104a) (w 0x24fa43ec7730e5a 0xcb4195827f14f2 0x32d432e81670076 0x1f5405f80cb0f52)))))) (q (q (q (q (q (w 0x12140b986970dc2 0xe4425984af089e 0x10d421c8815084e 0x1a3438386670856) (w 0x1a5444889cd1b42 0x23c4028825112e 0x1724182888a817f 0x265433b832d01a2)) (q (w 0x1bac27c86970076 0x377400081030a16 0x27344028821105a 0x10d444b87110d1a) (w 0x3463ea88910872 0xe7c0688473169d 0x5cc212842707aa 0x22446d0842b102a))) (q (q (w 0x2fc254808f0472 0x2b343c640bf85aa 0x6b43e082670682 0xc2465e838106fa) (w 0x20b4365871105de 0x221444b81c105d2 0x113c05180a908e6 0x20945738de11baa)) (q (w 0x2fc26084c710ca 0x1ef443e800b100a 0x17cc55d88610c92 0xba41778b048147) (w 0x2c05280a71bc2 0x28e05185f310c2 0x2fe0c581850f69 0x140a068c1850fad)))) (q (q (q (w 0x6143ea41038a52 0x39c1e880e28be7 0x19de6e680a287a3 0x342375cc47017d) (w 0x28e42180a30cee 0x19c46be843b00e5 0x31432e86530dc2 0xd1439f46778026)) (q (w 0xc145258aa112be 0xe023dec8850d96 0x1dc21d893d1a9e 0x35c203bc8850d96) (w 0x211a21dc1a50026 0x15f435d40a38146 0x21861528a829043 0x1c444e68d3b09e9))) (q (q (w 0x37c18d487d912e 0xbb405581c10596 0xa9423a865b15ce 0xb2e31d8dc881bf) (w 0x18ee4338a2f13e5 0x25244c3826b066d 0x1d944a94337841a 0x5cc3eb476586d2)) (q (w 0xe2c24983b2927f 0x172c5dc43b388fe 0x3141ca896c9287 0x254e58485410196) (w 0x14342858707108a 0x28f644b88e70aa2 0x32c06283b712d9 0x28f441e8b090a82))))) (q (q (q (q (w 0x143428588910e0e 0x209444b88e70aa2 0x57401b87cb1882 0xdac2e58852947b) (w 0xdac2e588409507 0x254c2e5882a9513 0x142c2868a831512 0x1c1c01b89cd13f6)) (q (w 0x28f4620836b112e 0xb2e417893f0596 0x5743e5845d0fcd 0x250c56e887c88bb) (w 0xb2c49f845d06d6 0x250e02684248b97 0x9643b282ef16a1 0x27343228d80947b))) (q (q (w 0x2a260ae87cb1507 0x212433285e90c59 0x22143b385a91b02 0x2aee32284d1099a) (w 0x12641ae849502b1 0x12e455b8c4b08fe 0x1ebc028819b136e 0x28f455d80090f26)) (q (w 0x1f9c54484c109aa 0x24fc0ae80a30f96 0x28a165c5cb0596 0xb2e2e582cb066e) (w 0x372219bc02f0111 0x28c16585cb8c8a 0x2ee469e42cb905e 0x273249fc8370f7e)))) (q (q (q (w 0x319c5c94a899b02 0x21142878bce9577 0xd0460d4acd9092 0x18b42a94add86fa) (w 0x2124422850f0bd2 0x1b34369891711ce 0x2b3426684d115ba 0x19144a682ef0b52)) (q (w 0xb2c0518bab0016 0x373a165c0a30b96 0x2ca430883030afe 0x1dcc43885e91396) (w 0x20ba2bfc8850d96 0x2a0c05142cb8596 0x2b76004875c9507 0xedc2284b518596))) (q (q (w 0x20f425984b10736 0xecc3f4439b9612 0x114633b836c8767 0x1c1c34689531016) (w 0x2734286850b112e 0x19de11c80370fae 0x19dc3ea84511009 0x142c286839b02e6)) (q (w 0x2734448868d0e0e 0x131c11c8037112e 0x1f5c4ac87aa8737 0x19de322884888a3) (w 0xe6c41249538a1e 0x2f3e322880e8737 0xab416281590f85 0xe041a082ef05d2)))))))) (q (q (q (q (q (q (q (w 0x9340238253127a 0x10ac1d98943084a 0x273444885090a22 0x2214365839b0012) (w 0x1994286873e9837 0x250c0d6842b055e 0x94c10e824d0412 0x1f5c30788670702)) (q (w 0x1b2c3b9872d0ace 0x33fa104c4cd110a 0x197c0398c418606 0x1b841a283430cde) (w 0x356431d80130d2e 0x1f546ee810106da 0x6bc0e08209100a 0xecc54d83910822))) (q (q (w 0x130426684d1097a 0x221434686cb1836 0x8e401b8009112e 0xb2c5d6839b02e6) (w 0x143403b420996a2 0x203c3cb8b490a16 0x27ec4e688910d1a 0x57c5a44077912e)) (q (w 0x1ecc4ac815f8fba 0x131c4078bb90f7a 0x171c322850d0a16 0x225c4e689fb0d1a) (w 0x1f9c41284c70fc2 0x27ec33b439b9072 0x18ee16587e10146 0x21f408084510f85)))) (q (q (q (w 0x114644b8711197a 0x113c40386451a7e 0x8241cd84d51bc2 0x18ec16587e10146) (w 0x884101870a8737 0xdf43198b290606 0xd2436a8667122e 0x1544391871b1572)) (q (w 0x212431dc3650a1e 0x1c2e16a84c70cdf 0x19be11c80370cdd 0xd946f0844f08a1) (w 0x19bc424850f09aa 0xb54403870b104a 0x191411c85c7006e 0x82416580a30736))) (q (q (w 0x183459883808413 0x19941f7862d0dbe 0x1b2c2878b2913a2 0x134426688850ece) (w 0xfbe1378c428737 0x114616587e11505 0x209425e8da91bc1 0xb2c22884c1098e)) (q (w 0xa943ab85e488a3 0x824228855b0016 0x17a41a48a5c88a3 0x29741ba863e8cdf) (w 0x202c40785e90a1e 0x19bc424437586ca 0x131c1ba8a888c7f 0xb2c0518645104a))))) (q (q (q (q (w 0x18fc4fd880e8cdf 0x19141bac84506ea 0x257231fc2cb0146 0x212428785e90692) (w 0x2bb2385c2ef06ca 0x6b4366826b122e 0x143c1a4830906fa 0x1c2c42987af11a2)) (q (w 0x130425e84d50146 0x201c322836505de 0x375417481c11196 0x378425e84690152) (w 0x19bc005863f0982 0x28c22882090596 0xc340cd827288d3 0x256417480770612))) (q (q (w 0x2ee421587bd0f66 0x2244420850b0a1a 0xa941b289fb139a 0xb2c10488070016) (w 0x1de05184690c8a 0x1da06fc0df0015 0x11a406f8825098e 0x92a03bc20908a2)) (q (w 0x20ba06fc26f0382 0x1344666407780ee 0x15fc5408b290ed2 0xd9444286cb0692) (w 0x373c3728d488383 0x145459482571662 0x131c44889cd1502 0x225c38388850d96)))) (q (q (q (w 0x323c318420986ca 0x2ca41be8b310c1a 0x1d9c36583491502 0x9ce2688365110a) (w 0x373a165ccb1132d 0x22441658611077a 0x24f412b82550eb2 0x2214365837d05fe)) (q (w 0x20ac61184ae8597 0x13419e83410596 0x2c44b870707c6 0x140c282844f0ec6) (w 0x11463f389cd0a12 0x11a65d78c4b067d 0x287431fc04d07de 0x226c482466f8012))) (q (q (w 0xd0400588450542 0x1144337884911ba 0xa8603b80a31756 0xdac3eb8c671775) (w 0xd04165884888a3 0x14141f1804d067a 0x376c3f389cd0a12 0x297a165c45100ee)) (q (w 0x211442484518bd2 0x11cc31f800a8cdf 0x19bc28485030a0a 0x28c16588dd0682) (w 0x2992150c2a100ee 0x12e4175846503ae 0x1e743f1831712b2 0x75e26083690f96)))))) (q (q (q (q (q (w 0x31c413ac275066d 0x3642165c1ad0f26 0x25d40d68bd504ea 0x10ac51e82cb0ba2) (w 0x113c28486650fae 0xa54283850502e6 0x82c026804504fe 0x1d3c051833d0676)) (q (w 0x9d603b82a10ee6 0x9fc2e88cb11035 0x113c496804d067e 0x18c428485030a0a) (w 0x22143b9874f0ece 0x95412b860d1092 0x9d41a0893d06fa 0x22143658dcb1bb6))) (q (q (w 0x135403b81d70fce 0x83423441d78542 0x2094491800b07de 0x130403b80a303ae) (w 0x28c32282a1098e 0x212213acadd03af 0x2ca466642a18afe 0xb2e40288411556)) (q (w 0xa84405820910a5 0x209425783b70596 0x1c1c3658891139a 0x9d447e8885112e) (w 0x27342848503089e 0x75c3f087e709da 0xd24403427580ee 0x201a150cdd30c62)))) (q (q (q (w 0x9cc40541c18382 0x9cc0e082ca84e7 0x1d9c36584d10542 0x9d40e0c849110a) (w 0x9ce0eb87e10fce 0x271432f8c8d1279 0xc0c30883bd1932 0x272c3ac876705fe)) (q (w 0x17a444289cd1122 0xcde05482e884eb 0x21244228bad04e9 0x1094232897c84eb) (w 0x75c13a44698c9a 0x1e14030854884eb 0x94c54087cf0ffe 0x1341f18c57049a))) (q (q (w 0x286420b454987aa 0x1bcc34b86e9102e 0x14642808469112e 0x152415085090a96) (w 0x1b2c26884cd09da 0x225c37988850ece 0x248c00581731726 0x9d426388250982)) (q (w 0x28c03b81d704e6 0x1d5c3ae41d79092 0x28c32281d684e7 0x20941cc82ca83af) (w 0x308c10487fe84eb 0x12bc1db8275125a 0x273444886cb0e0e 0x131c2768885112e))))) (q (q (q (q (w 0x8263f087e7104a 0xf8c0b985491845 0x1c1c257800b104a 0x20945d588970de6) (w 0x131c10480a31b92 0x11dc2388dc9104a 0x171c2818505089e 0x2092104c07703ae)) (q (w 0x9d626084c71382 0x142403b81d7139a 0x128446640778412 0x75e152865b0bc2) (w 0x28c3228bab00ed 0x82632280a280ef 0x20ca150c97d0841 0x1f2c3eb845d127e))) (q (q (w 0x1dc6ed811d0226 0x2a241398de08597 0x19ba139c2cb0fc2 0x1dc0898bb91282) (w 0xbbc566882e8597 0x3784165800b129a 0x212447787c28597 0x94c55d882f108a)) (q (w 0x2c0248113049a 0x9cc03b82cb014e 0xb2c1ba882e8597 0x209460483b28597) (w 0x1dc00482cb098e 0xb2a139c0a304e6 0x9ce03b82731bc6 0x47c08a8b9315e1)))) (q (q (q (w 0x17a449d8b128597 0x211442488070f86 0x33a4165800b0222 0x94c54f8ce686eb) (w 0x1f9c62b824d033e 0x22143658bd70382 0x12426388250982 0x2c08f81151726)) (q (w 0x130426388251246 0x28c1398ce906ea 0x85414841c180ee 0x70610481c084e7) (w 0x1932104cd1d0f15 0x191430242918096 0x29c005804911ae 0x28c15189c90e92))) (q (q (w 0xdd62ad81c100ee 0x2ee4420810902bd 0x27ec2e386450016 0x20bc4e686950cd2) (w 0x209426387e10fce 0x179c44d854e82bf 0x57c05280a70bc6 0x57e412855b0fc2)) (q (w 0x365a22eca711725 0x12462b8291111e 0x332a22ec45d0016 0x57c322845d014a) (w 0x28c4178825098e 0xdd42ad81c100ee 0x28c4a9887c82bf 0x1f840af807701de))))))) (q (q (q (q (q (q (w 0x30fa22ec375105e 0x11a65c981ad0532 0x20bc424863b100d 0x13646c84549806e) (w 0x143c43e454f835a 0x15fc54088028aff 0x94c23485490a9e 0x1241f7824d166a)) (q (w 0x1dc07782d50016 0x191411c815f0b8e 0xdd405181c108ba 0x29405385e482bf) (w 0x70403b815f06eb 0xb2c005415f8ab6 0x156c1ba8825098e 0x57c0e0864500ee))) (q (q (w 0x45458342cb8146 0x327c165812d0016 0x156c0af83750c8a 0x1de0e080770146) (w 0x57e05f81130dd5 0x1dc6e680d100ed 0x36120e0c84700ef 0x112465942cb88b6)) (q (w 0xdf4517832887df 0x2d7a22ec6d30d86 0x31245624469800a 0x153e01184bc8a93) (w 0x1c5b2847f1359 0x178e08f81728aff 0x179231dc20d067d 0x287231fc2a508ea)))) (q (q (q (w 0x2a326c009024a 0x11cc4c0466f96ae 0x25dc02485008d87 0x1c2e05e87aa8dd7) (w 0x2a326c3e30c99 0x11dc45a476392a2 0xd542f4895c8f27 0x234118805a8f3b)) (q (w 0x2dac48047bd810e 0x1f8e17a87f68fc3 0x2cda405c2670f1d 0x23d4662481b841a) (w 0x20da429c1b90d96 0xffc1f2488f977a 0x22d60dc8ce287cb 0x85437e81e311a9))) (q (q (w 0x121c2308aab0576 0xca404e837d0c62 0x1df204ec32b116a 0x13d2195c18102ee) (w 0x298a230c1b90202 0xd9442387ab0692 0x1e46d144878372 0x6e40ba855280f3)) (q (w 0x232e0c9878a8dfb 0x2a9a468c1930f1d 0x6143e948d586ca 0x1f4c0bb87be91af) (w 0x23f64f2878e91df 0x1e12482c1910f55 0x2f2c0c9892d93ca 0x1c363868380927f))))) (q (q (q (q (w 0x2a024a9cb591455 0xe2c2974a198372 0x6540b84a1d8712 0x14242438533145f) (w 0x2a12243c8490c8e 0x27d44e68867122e 0x1aa41224a3d8372 0x254a52fc1b9036e)) (q (w 0x254e36586cd0d7e 0x10b421782bb15bd 0x199436a89170916 0x1a544fa853913f6) (w 0x1adc511448b8372 0x211a35bc1b90866 0xd241b287d7147a 0x121c323850901a2))) (q (q (w 0x11843eb44879092 0x254e0dc895288c3 0xb82511c71b0431 0x27217cc2f9036a) (w 0x864391871b0cce 0x27610c88df06ca 0x171c4a988431b9a 0x99c563878e91bf)) (q (w 0x298c6e683f694c7 0x237c07788430862 0x237e1a488170952 0x4040c289530139) (w 0x205c2e388430fae 0x12a4299834911be 0x159204ec4870a12 0x20ba243c17f017a)))) (q (q (q (w 0x1f5a04ec849013a 0x210c3d587f7090e 0x204c2188830890f 0x1eb40bf87d88acb) (w 0x237e0dc89cd148a 0x1c3c0dc8b170f85 0x1cc40dc836513ea 0xe9e1d389c292a7)) (q (w 0x239c42389f10f55 0x1e8a4f8c1b9112e 0x14244f84a63940a 0x1e9c5e18a0494cb) (w 0x24145324a058372 0x13d4077816a94cb 0x6e428489f50e1e 0x29c6322809c82d7))) (q (q (w 0x20c4540c4310cc9 0x6e440b836512a6 0x254c0c587be9507 0x32f43dd49539506) (w 0x14244a94a839026 0x6540b5495394e2 0x113c4a9836514ca 0x52c043416b8972)) (q (w 0xf2433288e11196 0x270c2188195119e 0x204c4188a050a56 0x29c44a9852d02d6) (w 0x6e404e83650a12 0x1c3c39884608297 0x14240dc836513ea 0x235c540416b8296)))))) (q (q (q (q (q (w 0x29c40b588131062 0x6e41b285090296 0x5ae138824e8297 0xf263e884310fb1) (w 0xdea230c2ff0ca9 0x190c0a548cb84b6 0x62c3e2414b813a 0x6e44e68d7f148a)) (q (w 0x29c428484c106ca 0x291453148e18296 0x13044e688731aca 0x52c1b285090372) (w 0x274470852d14e2 0x1d241518a68813b 0x2386682881e8297 0x153e4de854f1369))) (q (q (w 0x201a4a9c3691901 0x24a44034a45813a 0x191c2754a6394da 0x6545318a1d0936) (w 0x2e32531c533013a 0x29b44614a69853a 0x2a0653b833b14e3 0x29dc5864a85900e)) (q (w 0x52404e8a849513 0x6b2542c533027a 0x81c14e83af126a 0x24d619e833b1512) (w 0x1f9c12986a90481 0x2fcc0d646a98372 0x1aa4538820b13ae 0xcf419d8201053a)))) (q (q (q (w 0x27403c8b81100e 0x1f9c299813d0292 0x27c2354ca630f96 0x5d428486a90336) (w 0x298c3e585330c8e 0x24d440346a9950a 0x14cc09e8149013a 0x4f43e589cc827b)) (q (w 0x5d428486a90982 0x10da09ec1b914c6 0xd4c13184cd09a2 0x289c4fd8665069e) (w 0x1f443f78787147a 0x2232131c1b9103a 0x98c3eb878f0866 0x94c38642639236))) (q (q (w 0x12ec227824f09ea 0x43c00583af03a2 0x6e428480ef0226 0xcf4534833a886f) (w 0x12ec1ae8d768977 0x1636099858d086e 0xb841c08cf902d1 0x2f436a86690d72)) (q (w 0x6e468f87a30e46 0x6b413785c48d53 0x2a041ac835d13ae 0x1e46bc858d086e) (w 0x97c66444378a66 0xaec680838102d2 0x1c6c36a8669122e 0x1adc2a980ff0e46))))) (q (q (q (q (w 0x1fdc17b843300c2 0x97e0dc88470f1e 0x21c41c08b4d0c2d 0x1024391871d0daa) (w 0x1aa426088731b2e 0x20746bc87ef086e 0x142448d87d704be 0x1e409e8a4517be)) (q (w 0x243a03cc1b90a66 0x1e4424425f8546 0x1e63238a4504be 0x10265448be50975) (w 0x122a0a1c1430115 0x50c2048341147a 0x171c332842b0fae 0x21240dc85091236))) (q (q (w 0x6b40e2824e8287 0x23cc544835d06b2 0x1e4204c27117c6 0x303a03cc533148a) (w 0x29145ef80790812 0x1e64178533027a 0x98e0dc82631a85 0x2652204c8c312d5)) (q (w 0x3ec423839b099a 0xeec216868d02ce 0x12a44e68665112e 0xe6e0dc80710b8e) (w 0x1f9c2d488170fae 0x291409e8bdf0f96 0x2124284853300f2 0x10de0e989bc80f3)))) (q (q (q (w 0x316455f8049188d 0x20bc32380788917 0x14cc09e8bde80f3 0x1e404e880701a2) (w 0x12ec1378be480f3 0x42c5ef81491512 0xa745248be4827b 0xcec54484bb04c6)) (q (w 0x28f407783410b96 0x20743e88b9310fa 0x50a2c6c1b9103e 0x98c4f8819b04e2) (w 0x14cc403813d0b1a 0x246c2848079013a 0x14cc403813d0a92 0x50e03c855b013a))) (q (q (w 0x98e0c2893f0f9d 0x50c131813d01a1 0x27c20a1c533013a 0x42c0a587df12b2) (w 0xe6c42442638ab6 0x1f2c3f387d7102e 0x2564532426384c6 0x13d4077826301a2)) (q (w 0x52c3ef89f50e1e 0x285c2278143100e 0x16a4299809d0a12 0x6e403c855b0eea) (w 0x9c404541438c8e 0x1994219878b0336 0x2814202840b11ae 0x142409e8b930a5e)))))))))) (q (q (q (q (q (w 0x88c5fa413d8372 0x1dc431882930b02 0x18142f382af0c26 0xb8413f80950bbe) (w 0x245c3ac8661118e 0x22143b982f7036e 0x52c1b487f313ea 0x142441a813d0fca)) (q (w 0x200c41b87750b8e 0x256209ec1b9105a 0x191c09e414b8216 0x1e42ad81431026) (w 0x2a2203cc533013a 0x192209eca77188e 0x164438b414380f2 0x230409f82070c42))) (q (q (w 0x4f419d8339075e 0x2a09fc5d50bb6 0x83422c859118be 0xd641ae833f035a) (w 0x11d42ed813f028a 0x98e40384b9027f 0x13a1cdc3af1181 0x4f4005832f028a)) (q (w 0x102c2f082a70736 0x98c26d86190c3e 0x346209fc807027e 0x7442bb4263838a) (w 0x2fc40d64459875e 0x2d0c22c813d06ba 0xf9404e8807027e 0x289209fc5330286)))) (q (q (q (w 0x1fbc3d1819114c2 0x1eaa2c0c1b91032 0x1b543fb8843144a 0x5440ba85510e46) (w 0x6e4260800b0226 0x5440878b3c82a3 0x2b04284848b0fce 0x28cc26d840b09c6)) (q (w 0x50c09f88070972 0x54604e80790a66 0x15422c6c8f30675 0x23d438c81b9120a) (w 0xcec0dc80ef09ea 0x163453684c109c6 0x201c0a8844f0bb6 0x142404e85330286))) (q (q (w 0x266c5c086a682a3 0xcfc2028201190a 0x12e424a85db0a5e 0x361c3f3809d100e) (w 0x303c5c08bc4892b 0x3b42eb802f1336 0x5bc24a83150c4a 0x27440385910fce)) (q (w 0x2ad40e482e681db 0x2ed43b641c98546 0x6e448e800b13aa 0x1b544a9884285cf) (w 0xb9c6c385510e46 0x130427181b90682 0x53c0a2834101da 0x1f7c3f38149029a))))) (q (q (q (q (w 0xd741ac81ad0392 0x1e4299880702a2 0x4fc0a18509013a 0xebc0e5857481db) (w 0xd740d6859101da 0x274403815106b2 0x7fa076c5330286 0x1aac1c0823f05de)) (q (w 0x2ed437e87230daa 0x80410581ad0b22 0x9e44cd80331186 0x65c19d833d02ea) (w 0x1f9c085814b02de 0x17646b386248067 0x82c0d685910972 0x23cc19d833d1186))) (q (q (w 0x53653688071686 0x8046988c850f1d 0x10240278c85181e 0xd741a0816f0fce) (w 0x5340a2814914da 0x201c2058405102e 0x1eb405e8d22829b 0x53e0dc87f90fb2)) (q (w 0x1f7c3f388df0b01 0xcc271848b0982 0xce5a1848b0fbe 0x13042c0810b090d) (w 0x5440b988de82a3 0x10dc3ef87e70b02 0x138c26085090066 0x19a44a9814e8067)))) (w 0x361c2a887230daa 0x13043ef87e702de 0x53e0dc881709c6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(8,1188999232510689289),(19,3033022500816123363345640462213086264139325454),(25,186346119972562996609905145318501561328275967326929053),(26,896308694488260742),(59,9150620989088540336222),(60,76171292838830481711227086),(78,8966113035201688485947),(81,9150666050926625734750),(87,64382089098023535004246152),(95,10604478497),(104,1294369),(106,71946372038738822674740844661039046670),(111,1085468127255675049),(118,5111768928803155541617986120564827),(129,1139531116342124698),(149,981886983952629915),(150,120407194820742),(151,4361178634399294756335854894129287),(154,386576056749472643801173466243810168381466),(155,4612109405175033561117),(158,8965964399368870273158),(159,623995230566764424704181256367),(161,76171477315278418061484238),(165,102815008792729),(166,186346119972562996609905142842621482780041111374372922),(167,338961118694943517561408527439148903792700),(169,66498483964537087903039633),(175,842260002139848737),(176,2072688),(181,132502896558225),(188,3357667743472269107214),(189,11437373169657520111647),(209,111234457600773039487164461),(210,222104838832168),(216,503638508511097501598698292581171825311783),(217,31131758528153741401669642),(220,95),(222,10847144907794660253719),(224,1117019163707097182),(234,69823804979453883109982342),(235,76171477315278417524351123),(236,128106460790951),(240,12617969311018801094687),(247,87421711687814),(248,15637799081),(257,1918668573440794230794),(260,981897978128842833),(265,1139544310482067634),(268,1585329197416046624),(271,4612109405175033495581),(274,124523971651310819905626141),(278,131957301805227),(292,96768768688167),(303,1094501715594895535),(305,1121523314097250473),(313,282266651374322594358569009170),(314,133605360607321),(316,131953275027600),(317,114363102093451),(320,17833685210871661313736710),(323,93694038682141518159069203),(328,8486466158036507517062),(331,101167352160403),(336,1085484072322023622),(340,73450582456316567458594962),(348,136351656902713),(349,114859759342597480827494432),(353,102816485294234),(357,34759827421229969580310534),(380,93696215596104448922165270),(395,12416442431),(403,1414163272303001642),(404,1414163272303001626),(405,85771570913311),(406,423370803921633306),(411,116010826260627),(427,37478951172067865624117276),(438,10551947470165694996494),(440,11437373169657520209951),(441,355810211233259542),(442,133605830647955),(451,36271058496239748084465688),(461,1044962121572802695),(467,968386083560824967),(473,73148498570861901555843206),(474,8486484176286797348998),(480,13577348635934797389872),(481,120410416431258),(484,1080977170870444062),(485,1121530461661241528),(486,164378196393990),(488,55616786528941771397922950),(491,27506161805062804009533446),(492,990912328639299788),(498,121510666289355),(503,1085487920612253835),(507,4612095889977903546400),(509,120410617782426),(515,15906513073),(519,321263112565330333312722423503567937839244),(523,827043686091145484349154623558),(529,968388282987135111),(539,1094501715594895495),(541,15717659162145441464860687),(545,8043721782272227156106),(546,1085485721589465289),(549,13577348635934797389871),(552,309521584070562937158926565408),(556,1040455773166362759),(558,129361814486352465594941466),(560,1747463179698798632),(564,102266863739015),(574,73148092724472930144239754),(581,8965964399369407144070),(582,164380478373928),(584,86441406115155582617075737),(595,73752592536779443454320793),(603,972895731106570441),(605,8965964399368870363290),(620,133602945179801),(621,136903762043084),(627,136903761952921),(651,224306613780509),(653,1747463181846544456),(655,37480131907821365445066780),(656,139103053766856),(661,139103053611165),(665,138553297944732),(666,12987016786332369551377),(668,563013731203137596),(669,871585959134056323021737222176),(670,1585333595462557769),(671,27808245609429035710103574),(672,12618090910408166268998),(673,856689267197407851383156326406),(674,10551929453568162258958),(675,26599578080272879938953242),(676,9298276039463032807607),(679,73450730016758358320013486),(684,13209463093723271061542),(689,13208413754460270772294),(690,1080983771161509969),(692,108203104070562660382826534),(703,1089990971021189255),(705,71334740879533037279838348),(708,1121528813870399654),(717,37783101318056363772248104),(718,30830486416546749686562822),(719,4132561606655254822952),(723,138554371563692),(733,10551929453568162258970),(742,916177787583101432530488442964),(745,7504798598752878630140239046606888),(753,14698143883),(761,126454441230369),(762,1000367381845531651190460612648),(766,1139544311555875029),(767,1139544311555596466),(768,1117027414004392116),(769,1135041812513841332),(790,940872213068901044927098134600),(797,842270998598467723),(799,1094498968694874259),(800,28454928446),(805,213856219643910),(806,8929210537655454359691),(807,216055242899462),(808,33853797224871843798024232),(809,218254266155014),(810,213308745809960),(811,34456525915544702910005266),(812,222652312666118),(813,133603012305043),(814,224851335921670),(815,224853617901608),(816,3449143),(817,34155991687202664580775968),(818,423388947876921376),(819,3547451),(820,3547423),(822,1139531114798727325),(823,120407194681478),(825,3514641),(826,3547409),(827,1974396),(828,25993897478173524536410118),(830,222853085496267777941774155791),(831,3350811),(833,3416349),(834,3514653),(835,3383583),(838,3514655),(839,3468267126628559273998),(840,423371354281426970),(841,103366643826827),(842,28991799358),(843,213310893555784),(844,14353179240691772743718),(845,986391685037899935),(846,3186983),(849,3186987),(850,2140020494574620327942),(853,3547439),(854,3186995),(855,127005875372078),(856,34456525915544701768908806),(857,3350835),(858,3383607),(860,3547447),(861,36269877760486248263516184),(862,3350841),(863,3383611),(864,3416379),(865,990912328974688403),(866,11806461176817576706080),(867,102816149495854),(868,136355885244595),(871,36574175471422334178689049),(872,968387731217784967),(874,3547457),(875,3187015),(876,513464788983578696),(877,7674768884197953249416),(878,3318087),(879,222656742391880),(880,224306009833544),(881,3318091),(882,3318099),(884,3187019),(885,544759813722733562251997175974),(887,2892111),(888,3481935),(889,3514703),(891,33853022367048455967801360),(893,3187027),(895,396364600662482975),(896,282277532887434866873424109578),(897,3383639),(898,3449175),(899,3514711),(901,83566574952471),(903,3416411),(904,3514715),(906,7464233779847732961745848897241160),(911,4169432585602442068000),(912,11806195462790361382941),(914,4237642504136466491769222900821201007961079848),(915,1823983689688825871),(917,4575283473772280610860),(918,3449191),(919,3481959),(920,14497275987),(923,1094495670428688586),(924,1085494518957662409),(925,4132561611054912176177),(927,36573880323514957748928556),(929,116562259992721),(930,1139531116342493384),(931,3800452647788931833870),(932,1099011914909311159),(934,3416435),(935,3449203),(937,931005871798895159290219675704),(939,1035943925054292115),(941,4575283464424284061736),(942,73148498426729119146459270),(943,91277699689437103546294314),(945,1040445877024604298),(946,423369154452783121),(948,37783396492988639789695036),(949,120410483581133),(951,118211460325577),(952,4612208495364099768382),(953,28186492990),(954,133605831188693),(955,34760417753075723381891134),(956,133605831123122),(960,131953073455153),(969,1094495670428229779),(974,309521584070553913464849694749),(990,62871669612204502599942280),(1008,73450766923757856256327884),(1009,12214280217),(1012,1035946125889749126),(1013,131955691233424),(1016,963870386419859479),(1024,963872582959571002),(1029,9664602161),(1032,11745411121),(1037,8486344547104015343750),(1040,2434168958625181997713866424156184),(1065,1445775333328044058),(1067,15503909071),(1068,1504246261309063238),(1069,1504264403250921542),(1070,14832836817),(1071,13893189833),(1072,1094498968963309715),(1073,2629919),(1074,1117019161626460249),(1075,4026990623),(1076,1292567181942718496),(1077,871584749913088801010831032352),(1078,113813212446865),(1079,1292567181674283040),(1080,3449209),(1081,119311441690777),(1082,13023680565607273906190),(1083,36574286111356581564579872),(1084,299615645461918801333137440793),(1085,193519952723999),(1087,2892063),(1088,4169378535258544529440),(1089,1441214006924009504),(1090,27716730942),(1091,3088695),(1092,1842020078430904330),(1093,4464634535077439062072),(1094,4612095889978104741919),(1095,9298140883638609731611),(1096,423386748853665824),(1097,1080983767806247005),(1098,1080950781651853342),(1099,28723363902),(1100,119311240388806),(1101,12282380345),(1102,9150666052577504313512),(1103,9150666051479267770566),(1104,1080949679992578107),(1105,1080977172481056822),(1106,990912328638808198),(1107,270366),(1108,113813212455110),(1109,36574175471425634928410672),(1110,33),(1111,13960339527),(1112,792347517355601882278124781600),(1113,1094478076094701715),(1114,1878120897555611674),(1115,12618090908207934595091),(1116,1012721393541556220450100592650),(1117,120410416398475),(1118,111225640025567413313937456),(1119,1020099166546584232057370968096),(1120,1044962120431952007),(1121,1094477525801844870),(1122,8043712770668483002454),(1123,1396182408629731366),(1124,9298276039463033037010),(1125,11806425148020893351983),(1126,1135043461982617785),(1127,14430118089),(1128,1179681),(1129,2629947),(1130,1441220604195176480),(1131,119857371365409),(1132,1044962122311065775),(1133,842269349062525062),(1134,6936818045462168944774),(1136,1135020366264647741),(1137,6752269527285920596104),(1138,1441184870067208224),(1139,3514721),(1140,2892097),(1141,14430101702),(1142,3121473),(1143,981871590655082529),(1144,707150362641645626),(1145,102814874558598),(1146,3383643),(1147,28413151371729298268962848),(1148,3099395317540793450536),(1149,1040449725382910154),(1150,10671562768),(1151,1139531116141191322),(1152,1094495120471548102),(1153,3481903),(1154,1245217),(1155,2629943),(1156,2810143),(1157,11806461172968749006865),(1158,2547999),(1159,127005875388591),(1160,986406529451647123),(1161,1117010367546597430),(1162,2892119),(1163,3416445),(1164,102815008776326),(1165,12215107647),(1167,28413151358204204259082272),(1168,14698373279),(1169,120411020517523),(1170,986403780940742794),(1171,12550660235),(1172,12550660230),(1173,98416693690502),(1174,837756952133451792),(1175,1139547611231699122),(1176,842273747645841542),(1177,120407261962374),(1179,1044962120432017583),(1180,127005875364010),(1181,138548934582331),(1182,423372453860212768),(1184,16912711741),(1185,114363102224523),(1186,972895731240788172),(1187,116560246309013),(1188,102816149790859),(1189,118211795427475),(1190,102816686727315),(1191,3481969),(1192,127007553347719),(1193,1441214007192444960),(1194,76473487157030168680571050),(1195,119860660584586),(1196,87421711761561),(1197,968387730479317127),(1198,37783211921947516931080224),(1199,4464580491881910616120),(1200,14429134919),(1201,13893156945),(1202,102816753819802),(1203,18740564079058765050282010),(1204,842274847224881318),(1205,842270998531358858),(1206,3099395317538511470598),(1207,1918659564040838266886),(1208,16643465271),(1209,101167352037427),(1210,13651153631026661179442),(1211,102266326794378),(1212,136349642858551),(1213,1878064824006098994),(1214,132505379938511),(1215,2515318406800869481696019157073952),(1216,990912328639144083),(1217,968387732693991562),(1218,12685009069),(1219,11745444009),(1220,1117027414004367539),(1221,11585073225236054728730),(1222,11812552750),(1223,1103514963975757970),(1224,132505044328583),(1225,1103514961828012178),(1227,9298248997517256466510),(1228,7416487435123968778406),(1229,131951059410991),(1230,116008879734918),(1231,13872514559911175979064),(1232,1094495120404078731),(1233,127008023109834),(1234,118211594215559),(1235,121510464995532),(1236,127008023118031),(1237,1080963428250878096),(1238,118211594543239),(1239,136351858401432),(1240,13872496542762007986201),(1241,1035929630799093894),(1242,8966153550553756844166),(1243,1035928531555958918),(1244,1135043461982617789),(1245,136355885326525),(1246,133603213631654),(1247,1094477526070542490),(1248,133605361385687),(1249,118211191816345),(1250,224858516987944),(1251,14430126281),(1252,1094498968359362743),(1253,37783396492988639521259576),(1254,423388948413792288),(1255,3468402267056396288026),(1256,562999986703908926),(1257,11806479191216153165853),(1260,986391685037965471),(1261,26599319789814406535397398),(1262,86441664356061815668711446),(1263,10671595665),(1264,127008023134415),(1265,2878034390303264292870),(1266,10671562897),(1267,120407261962397),(1268,26296202859679909463449626),(1269,1657386792527921231),(1270,1085494518957400233),(1271,1585333594590093344),(1273,423371354281492506),(1274,27918057534),(1275,4612109405175033364509),(1276,100616656593031),(1277,562999987106463776),(1278,14430101639),(1279,10671570977),(1280,3468267139824309649430),(1281,36573474423075646063656985),(1283,9003105606939157643476),(1284,37481017459623294560436276),(1285,100617193595046),(1286,8560329705974331457736),(1287,1040455772629491847),(1288,9187573047676185796786),(1289,1080992019110232231),(1290,12322934004626561294410),(1291,9298276039463033012434),(1292,68723436552224),(1293,36574286156393677350109216),(1294,138553297944777),(1295,1697891148406128672),(1296,1040450275608510671),(1297,1873559573567758368),(1298,11806425144171730042905),(1299,544987235649716256),(1300,186368428949510),(1301,8458366497383650343857979038072858),(1302,981886983818403975),(1303,10671595673),(1304,1040449724778430602),(1305,127008023134343),(1306,3468267126628559306774),(1307,73147945028901710387699858),(1308,1950092727538876448),(1309,981870490338172944),(1310,37783396389388254026399775),(1311,114852565067372739238002739),(1312,12349530163),(1313,12027736552154121953286),(1314,8966113035201688486074),(1315,931039717331005828323848421448),(1317,1441218405373280281),(1318,1819522973028483112),(1319,138546586230899),(1320,12322848430735546228806),(1321,1012735900909727103666564030482),(1322,299598718618664612030943739919),(1323,6937420966373282454330931436748870),(1324,130305953980587),(1325,36271648864101102483046444),(1326,37783211930970660983504928),(1327,3800308532600788828174),(1331,9150666051479267565734),(1333,986391685037965469),(1334,127008090284167),(1335,8929066404873044705419),(1337,842274846687944858),(1338,1855517135095595040),(1340,7748434238013682426003),(1341,8929215044004330725581),(1342,101167351947411),(1343,127558852821063),(1345,104580127104908851625443387),(1347,127008090284233),(1349,117657945710681),(1350,73148129640483477639512268),(1351,103916265373863),(1352,9335146978823103701131),(1353,139100906021032),(1354,121510733349021),(1355,6774557567550973927755008600244294),(1356,13651113095329265180691),(1357,1089973376687325330),(1358,1089998115900416135),(1360,1441184319908610073),(1361,1121523315976560841),(1362,8560329705974532849870),(1364,1094495670428213395),(1365,1441220604195110944),(1366,114852565058365539849044017),(1367,56831271429370115420857680558029373471),(1368,111229698818183583326920775),(1369,102816619479187),(1370,136901614297260),(1371,7969817691493806317713),(1373,102816619552831),(1374,1441184319573041169),(1375,1094478076094898330),(1376,1121529911972421813),(1377,6494033124652764766344),(1378,133603213639863),(1380,1044962122311327951),(1381,118211460325511),(1383,8966135536155247419546),(1384,569517707961641409315949715604),(1385,6937391252185562137352696987500616),(1386,76473708738656327737770163),(1387,14020088512500852293692),(1388,224857711607857),(1389,1099011912359174291),(1392,121510599155912),(1393,127006881923177),(1394,36272091640011414164799540),(1395,133605160050835),(1396,1121529913046376658),(1397,136354006221005),(1399,1094477525197996179),(1401,34155991750267354625736736),(1402,8486430102296889712670),(1403,13892198471),(1404,990912328840200339),(1405,1040455772629557383),(1406,1044962121035858055),(1407,1089990971155439762),(1408,1040449725315375251),(1409,9150666051479267909830),(1410,36574175430889938539184160),(1412,12618090910408166268950),(1413,423372453793103901),(1415,8966104026902922125513),(1416,8966135553199758000274),(1418,97318457401482),(1420,124806382346375),(1421,118761685901447),(1422,2140056523923073073162),(1423,1135007172125237302),(1424,6973711533054328791094),(1425,36573289906100810423828520),(1426,851283145454321821),(1427,1842004685268148230),(1428,11806479223652149010464),(1429,213308745850927),(1430,1824007878944710662),(1431,3506207),(1432,222104838873135),(1433,7490215850328657715346),(1435,1035927981598785670),(1436,120960977551507),(1437,1085494518957334697),(1438,1094478076094660755),(1439,11806479189566281744401),(1440,6789217058629136621704),(1441,1121529913046163637),(1442,1040428282691272873),(1443,103366643761299),(1445,1040448076048335047),(1447,1139531116342476954),(1449,1121523865061097589),(1450,133606099534002),(1453,8486488680436113498246),(1454,1094498968963571890),(1456,18438037404183536125165574),(1457,127005942538415),(1458,118211795869831),(1459,1040455773166624934),(1460,9150512881256066572303),(1462,15975389308678379487270),(1463,11437499272096421175334),(1464,13651396827605965365330),(1465,76472638732920062094139546),(1466,14430101705),(1467,51680737886233),(1468,1089992620221554834),(1469,120410416038027),(1470,981898531912073354),(1471,1859699),(1473,8523224525001301680266),(1474,23575750664013640577925126),(1475,7600896314770914394139),(1476,8855274911783164182555),(1477,6774919088359350094984720541106190),(1479,6936818041062713081990),(1480,102816149790893),(1481,1294399),(1482,100617260753031),(1483,9298276039463032791218),(1484,12550660243),(1485,968389381022015641),(1486,986399381686542483),(1487,8523328107792261324935),(1488,8523413693231168536710),(1489,842274846889312426),(1490,101716571013289),(1491,12416393279),(1492,100616455282835),(1494,1523775),(1495,102816082665626),(1496,1491007),(1497,136901614207129),(1498,131955220938833),(1499,138548934844507),(1500,138553096110173),(1501,1425471),(1503,102815948431406),(1504,1116978479696125980),(1505,1117012564556595289),(1507,9187573047676051800249),(1508,981886983817895994),(1510,8966153565948462915718),(1511,132503634411578),(1512,12550660253),(1513,5111736710019457214804648511569964),(1516,98967926169768),(1517,101716906614955),(1518,7600878270131204579382),(1519,102815075917981),(1520,8929061901823173083271),(1521,127005405601927),(1522,96768768680071),(1523,1085466478122492072),(1524,132503232192687),(1525,990912328639144093),(1526,1117024664621359272),(1527,1135026963468754974),(1528,1121523315976298665),(1531,37481017459626041728663592),(1532,4464621024276342235168),(1533,37783211921947516662448157),(1534,9150548930945954291766),(1535,136349643120727),(1536,136353804386393),(1537,824250002012627091),(1538,963883580156223566),(1539,14362542169),(1541,119860660609162),(1542,1135022565288525917),(1543,10604380193),(1544,918845935957803149),(1545,27504981078318701862936582),(1546,120406858768467),(1547,36574027811894756190429241),(1548,128105185640494),(1550,1135020365459718225),(1551,927827294809628700),(1552,14698143878),(1554,8486466158037581258886),(1555,96768768565387),(1556,1135024762164027481),(1557,16644751449),(1558,828762948495360138),(1559,837770147750101130),(1560,136347026006119),(1561,136354877808745),(1562,828762948696924295),(1563,101167351980179),(1564,828762948495466634),(1565,1022437525493801114),(1566,9298122849998177460310),(1567,100617260621887),(1568,11806461176816637050897),(1570,130302598029450),(1573,842273747646120104),(1574,7859263338288086687922),(1575,65893947393870761792094364),(1576,13872496542763753201720),(1577,1099011914909573335),(1578,990912328102273181),(1579,132502896590993),(1580,1094478076094898346),(1581,842274297670369415),(1582,4169342507562110976049),(1584,842270998598623371),(1585,846779546565165203),(1586,1040432681274720431),(1588,1139513522210095258),(1589,1099011912291958931),(1590,846779546028318867),(1591,69518842685763405895426071),(1593,9150620988537844391975),(1594,133605361377434),(1595,11806195463339513217041),(1596,11584825526706189361181),(1597,50179614501320403205255507223513284614),(1598,1139544311555645621),(1599,9298253512116429856951),(1601,126447528566823),(1603,1099011913835569335),(1604,118761685672083),(1605,11409891374),(1607,222659493994568),(1609,1094498968963342483),(1610,747805850989588476222392074278),(1611,98967926202513),(1612,224308761436232),(1613,1040432681274458250),(1614,127005875372207),(1616,50180425800181033961131493015947657256),(1617,102816485187731),(1618,9150666051479267631279),(1619,102815008792721),(1620,1094495670428459155),(1621,12987070839973459787793),(1622,37783396483989686670753832),(1623,100617126535303),(1626,1751932692720738310),(1627,1396207701826396210),(1628,1751930493697449994),(1629,37782289530698984778358806),(1630,1558295504352665629),(1631,162181455118376),(1632,1918682085339187970058),(1633,17833574498879822037737478),(1635,15717769847113483886411791),(1636,16624648679265192862998538),(1639,1139544311555612853),(1640,66497856761726133561598091),(1641,4612194976866287083552),(1642,1918682085888138297359),(1643,101167352111273),(1644,1116992773615460380),(1645,16643727447),(1646,1135043460169924701),(1647,9298276030114096889970),(1648,8357145076113027251948350408687648),(1650,13651113095329869389874),(1653,12214804537),(1654,517249968773450285720801596761107111223343),(1655,6899884020518647644294),(1656,102816619585650),(1657,1918682085887265816582),(1658,100617260425262),(1659,11812519982),(1660,3288653839),(1661,100061396852759),(1662,96768433111086),(1665,1711436585662898236),(1667,61960805954529962487791622),(1668,842267148361449518),(1669,1747427995192492072),(1670,102815948292142),(1671,113252852031503),(1672,15237406969485557424159),(1673,1116971878398484496),(1674,10552357313124948500494),(1675,15828126118205880262670),(1677,14942272553111431372815),(1679,7140032177226632345236223594053664),(1680,102816082665617),(1682,100617059377297),(1683,4169387533112218869792),(1684,3431445719713805582342),(1685,28110329535427095589879837),(1686,28413114460212455333421081),(1687,13825351761),(1688,2914855805465093472273),(1689,1116992772810154000),(1690,792356585258722878209776803872),(1691,1135026962529230864),(1692,1135039057962598461),(1696,28413114347620815381717014),(1698,36573437462030755052249117),(1699,47521665626943158998764937338595426314),(1701,37782400260703023943385119),(1702,17833574521401668465287174),(1703,36573105438660073932415033),(1704,792372905793811860984156127246),(1705,117651435413527),(1706,8043744286519219970071),(1707,7600896314764337471503),(1708,3468397755758845100058),(1709,1022417731935420554),(1710,981871590655615111),(1711,792357796324418848584519508000),(1712,563001085544341544),(1713,6863008500583537827867),(1716,4243174508307478405146),(1717,10470162465),(1718,16106528815),(1719,1693419987324821559),(1721,16106790991),(1722,16107814993),(1724,1117005969499996217),(1725,9187437916593795080345),(1728,16913219677),(1729,12618662867560842321990),(1731,10604445729),(1732,8855473044873370263623),(1733,1117005967486820430),(1734,1116994972370542650),(1735,871584748658467005220657004576),(1736,1135043455740772441),(1737,1135043456009175133),(1738,1135020366264770638),(1740,9150666051479267893455),(1741,1135024764043100249),(1742,1035911484024758359),(1743,8486470663288825249975),(1744,4169387547407145222176),(1746,1117012018358452376),(1747,8117553796212875042955),(1749,127008090284239),(1750,1117010919316668568),(1751,36574175471425635465281592),(1752,1040450825364340943),(1753,1035937327380496551),(1754,9298086840444423741521),(1755,1080981568514555993),(1756,963856092365529116),(1757,1094495120403980427),(1758,1117024663345430617),(1759,1117010367815032890),(1760,1117012562409136157),(1761,299616854830509825973505589292),(1763,12987016786332369543185),(1765,8486344547653704114310),(1766,1302561),(1768,73450730025765007818940562),(1770,1089987120784138406),(1772,102815008637062),(1776,14093852761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c0a8c2a31421 0xcc1a081450292 0x1dd42978807029a 0x50c50e813f01da) (w 0xf94299809d0a12 0x2232019c82f00f2 0x1f5c42181850862 0x205c5e8891b1092)) (q (w 0x14cc03c809d100e 0x122c0a28cee80f3 0x18fc2a782a3172a 0x201c03c81510ab6) (w 0x156c04e85330286 0x932019c82f0066 0x31bc3ea407984a6 0x6dc3fc40ed836e))) (q (q (w 0x1914019413f9076 0xbdc44088428287 0x25245f1800a828b 0x1c8c36a838104a6) (w 0x18e445988430432 0xbdc28481450fce 0x5360c587c28293 0x205c01988470292)) (q (w 0x19520a4c143148a 0xdf41308265069a 0x19c36a8cb90702 0x86429f81790e46) (w 0x1f5c42180f50862 0x2fc42382f70f86 0x231c67c8166829f 0x23c59e829301de)))) (q (q (q (w 0x2f8c10686ad0016 0xd041a6824d0caa 0xdf4129826104ca 0x1b5433486b90702) (w 0x220410c87e50e46 0x20d43e9883105ee 0x6e405f85c70f7e 0x50c0a48817029e)) (q (w 0x1fdc522809d0a12 0x99c47e87aa813b 0xbdc218871f10f2 0x211c41c88430af6) (w 0x2c8a0a4c1b9029e 0xdf430b834d09a2 0x98413286d510e2 0x86438f87230e3a))) (q (q (w 0x20b4418857b05ee 0x5340a487bf106a 0x156c2fe853107da 0x2740a188170066) (w 0x2765d887f70a12 0x50e3da81890efd 0x1eaa03cc0790701 0x10c40dc883910f2)) (q (w 0x5264bc88471086 0x21d20a6c5090289 0x1f6c12d821900e2 0x1f6a0a7c84d18e6) (w 0x2f7c0684151830a 0x29b20b7ca4502ea 0x5e609e839b079e 0x1f9c4238145102d))))) (q (q (q (q (w 0xd84284852b02f2 0x29143fb80330c8a 0x5340a74145813a 0x52c1d3813d0fce) (w 0x191429588170292 0xcc2968361028a 0x1fdc2848a45013a 0x246a0a2c09d02de)) (q (w 0x291404e814517a2 0x5160dc89ce813b 0x27601986430139 0x52655f804918b1) (w 0x156c23a84370015 0x18d43498749190e 0xcc52282a30c72 0xcac0a14033813a))) (q (q (w 0x50e4cb881c813b 0x259a0a5c1b910ed 0x2d8c17682ef04fe 0x6e40b2414d839e) (w 0x5960dc8168829f 0x15520b4c1b9095d 0x6e42a8416f8372 0x59e0dc816682f3)) (q (w 0x13d20e4c1b909ed 0x6e427941cb8372 0x82e0dc855283ff 0x12d2173c1b90965) (w 0x6e425843158372 0xe9e0dc84f88657 0x10621f2c1b9117d 0x6e420d44098372)))) (q (q (q (w 0x10660dc841c8817 0x273220dc1b90d1d 0x6e448f441d8372 0x121e0dc8534886f) (w 0x277224ac1b91395 0x6e443c44af8372 0x12ce0dc8a008963 0x221225ac1b91405)) (q (w 0x6e444544f38372 0x13de0dc869489eb 0x27d227cc1b90ee5 0x6e444b452d8372) (w 0x14c60dc86408a5f 0x294a20bc1b9082d 0x6e419645338372 0x14d60dc8a56865b))) (q (q (w 0x29422a7c1b91469 0x6e454b45518372 0x15560dc8ad28aa7 0x22422c0c1b91715) (w 0x6e410f458d8372 0x172e0dc8a1a843f 0x19922eac1b916ed 0x6e43b845d78372)) (q (w 0x18d60dc87688c0b 0x289a31cc1b913e5 0x6e4669463f8372 0x19960dc893c8c83) (w 0x1d1a347c1b91455 0x6e409b46958372 0x1a9e0dc8d58826f 0x363a348c1b90d21)))))) (q (q (q (q (q (w 0x6e443546a98372 0x1bf60dc8b0a8d6f 0x352a06ac1b901a9 0x6e4696470d8372) (w 0x1c7e0dc8bf88e2f 0x35a23a3c1b91a4d 0x6e44bf47698372 0x1dc60dc8dae8edb)) (q (w 0x257a3b9c1b91a3d 0x6e44fb47cb8372 0x1f960dc8af28fbf 0x1da228c1b908a1) (w 0x6e43b240778372 0x21ae0dc8a5c8ecb 0x3682051c1b90145 0x6e458248758372))) (q (q (w 0x21e60dc88aa90ef 0x371a43ec1b91a81 0x6e447b48858372 0x6e60dc81c09117) (w 0xbaa0e0c70705cd 0x242418a48918046 0x22ae1cc8314912f 0x22ce344870f0395)) (q (w 0x23ea45fc06102c9 0x134c37048df87be 0x65c4f344cf899e 0x23de474816e832f) (w 0xdfc4a982530d5d 0x82c1fc85b48d5f 0x242621a87190e82 0x82a48dc0710815)))) (q (q (q (w 0x1ea48ec42d0a1a 0xb1c301407b887a 0xb1e32182e90972 0x25b2301c0f302cd) (w 0x8fa48fc4850136 0x77c5b0493583be 0x904049803f0032 0x1aac0b281670486)) (q (w 0x27820efc2b70cd2 0x1bbc105493d88e6 0x1c3ab87e88ddf 0x24fe17781368eaf) (w 0x32822d0caab0b41 0x77c1bf4935926a 0x53a0efc6d50702 0x24605c80d90122))) (q (q (w 0x2e636a86ab1aa1 0x56a163c2c70c49 0x19a427b407d80fa 0x259e48b852c92bf) (w 0x25b631e86431311 0x83a4bfc43111ed 0xda43a3420f8456 0xb1406e80b48e8f)) (q (w 0x1140ac8157093e 0x44c004833d0676 0x2d61aa8952808b 0xbac17481cd1261) (w 0x262630d85e081bb 0x8345d789870359 0xba41148a8e930f 0xa8c4de89bf157e))))) (q (q (q (q (w 0x2b1451b82ea932b 0x115c0a249978232 0x273638385409397 0x1f9a4e7c457074d) (w 0x19a40b349d584de 0x11c62249d78dea 0x3092023c4250112 0x72a4eec211000a)) (q (w 0xa2440449e781de 0x13e4a1804e93e3 0x27ce3d880c10ff5 0x1f9a4fac8d90fcd) (w 0x275c20449f797d2 0x28062798a7493af 0x72a501c05f02cd 0x6343b24a0588ae))) (q (q (w 0x286e284820a9423 0x1e8a50ec90702f5 0x253c2984a27860a 0x28d613385b49457) (w 0x14c4500894f1179 0x28de289868e917b 0xc52248c17d0921 0x25ec2964a458e0e)) (q (w 0x13da524c45712f7 0xac4714a399472 0x238e28781788057 0x53a528cbe50fcd) (w 0x2674560486390c6 0x109c1ef8b4a933b 0xaaa529c743084a 0x10f41054a578152)))) (q (q (q (w 0x298604a865694bb 0x5ba531c2b30cad 0x7441284a658862 0x19460f3865094d3) (w 0x18ca082c0990209 0x1314370496792ce 0x8743284a718986 0x29de28e85d694eb)) (q (w 0x6260c483470cc9 0xe640e0c1c10a5d 0x2a161b284f29503 0x25ba544c3650b19) (w 0x794007821d057a 0x36c1c0809101b2 0xd244b3400f82ca 0x3662f486048123))) (q (q (w 0x109421383c515c1 0x13fc599850281b7 0x2e4c0bb872083cb 0x73405142bd82ba) (w 0xdf21e2cb6305d6 0x218c1be400f801e 0x218e5c9852c8c0b 0x1f4a14fc29f1089)) (q (w 0x259e2a082e71aaa 0x22c2547c2f71019 0x22c65c9880311de 0x8fa477c2890659) (w 0x9bc5a2423f84b6 0x2a7e1a18ad8952f 0x244317848f0be1 0x17c627987670692))))))) (q (q (q (q (q (q (w 0xbcc1a28cc302cd 0x199433480c905e2 0x2a9e27b841b1402 0x32e419483430ca9) (w 0x32d46854ab982c6 0xa0455c854f0966 0x19c03684f70cce 0xe04553834505e6)) (q (w 0x2a9e27986cb06fe 0x3a21fec3fd0db5 0x9443f346db805a 0x23de47b8a4a9573) (w 0x18f2563cd8d14c9 0x14a45f5896d092e 0x20c03e449786c2 0x2b36038841880fb))) (q (q (w 0xba23a5c74b0b6d 0x33da569c309052a 0x92a56ec25304b6 0x37e14a80df17ce) (w 0x1c1420e8c150655 0x115c4174adf89f2 0x2bc62018c1095db 0x14ba107c20f0111)) (q (w 0x14442eb4af386d2 0x2c1e69c837e960b 0x303a585c25b1031 0x2ee2586c175010a) (w 0x1df2589c1250226 0x10c46024b1786aa 0x180c3ee4b339b6e 0xdb259ac80f0f92)))) (q (q (q (w 0x53c3ec436d92be 0x257e36a86691106 0x25da5a2c2690fcd 0x3041734b49800a) (w 0x2d4619a82ec969b 0x30fa495c92b121d 0x30ba5abc00b014a 0xa425acc109020e)) (q (w 0x2d8c61c8b5f800a 0x6825b0c173174e 0x5c40b98b6116b2 0x138c22083c496b3) (w 0x72c22784b910e6 0x10ac105871911ea 0x9ec4018bc90342 0x27f461c812d0212))) (q (q (w 0x3bc1b28b59062e 0x72e0b8817502e6 0x9445d383351869 0x42c00581a1039a) (w 0x5c40e589270232 0x2eec3eb8bb102e6 0x12449c82908397 0x309c041827a8523)) (q (w 0xf160e68b56862f 0x2772220cba90015 0x5cc1e2825116a2 0x5cc1e284410756) (w 0x11044a8892a8883 0xc5c1348083084e 0x93a041c17302e2 0x5c418b8083078a))))) (q (q (q (q (w 0x2eec3eb81cb02e6 0x1f9a041c8171762 0x5745c941cb839e 0x22a421440838106) (w 0xc5e6d9842684d3 0x284a1e2ca410c71 0x25f421344418ada 0xea451084671153)) (q (w 0x6b463089b69257 0x1ec426c82e9061a 0x2b9c005892b00ee 0x191c2608c2b0546) (w 0x1de42b789bc89b3 0x1344dbc97d0852 0x26da4eec2a31286 0x277419f827b0096))) (q (q (w 0x52c42349b78546 0x2fc64382ef0bce 0x46405382e91772 0x2c151812311e6) (w 0xa8c12f896a93bb 0xea423a84be84bf 0x26dc4ee825e9427 0x6e426c86470c8a)) (q (w 0x9ec19f425f8c8e 0x124c64344d99286 0x1364495897d093a 0x24ae1518a130016) (w 0x13641a0842b11ed 0x13540c882a30292 0x196c53982ec91ef 0x26fc55f82290cb7)))) (q (q (q (w 0x135447b800b13ba 0xa8c32d48f78546 0x196e55f89bf0452 0x26ec4358ca91069) (w 0x277432d49b78bce 0x1b5463b49dd8016 0x1e544a487230fce 0x10ac22485c302de)) (q (w 0x27740a484d90682 0x191c151819111ee 0x191c4958c010c8a 0x26da47bc25f01a6) (w 0x29c32d492b8682 0xba24a4cc870cb7 0x24ac24587c7127e 0x2b9c600448b8546))) (q (q (w 0x2c4a4848b0982 0x156c3bc448b90aa 0x64424584d912fa 0x97c06988f700ee) (w 0x64632386450546 0xeb42ba85bd12a1 0x8c4de425f83a6 0x152412f855a8917)) (q (w 0x191432388170322 0x18dc55f41918106 0x27242ef8c7f09fa 0x1415183e90ab6) (w 0x74c1348429158a 0x97e24582a305da 0x184c1008b6d0ec1 0x18dc40e8c590af6)))))) (q (q (q (q (q (w 0x177c63f85e70c36 0x74c3f388150ab6 0x20644de81af039a 0x20c56282ef04be) (w 0x1f9a0c8c1910546 0x8a4539425f984e 0x18dc63f4229937e 0x26ca26cc2a30bbe)) (q (w 0x13642b781ad18c2 0xb24114804b0852 0x52417682e903da 0x15bc5be44fd8546) (w 0xb340d68985136a 0xbb4114812303da 0x186c31b88cd071a 0xa8c174800b1292))) (q (q (w 0x15bc4ab422989fa 0x2afc6368123136a 0x252416681ad0452 0xba40f684fd0016) (w 0x2a114c2a305da 0x8a426c8abf06ea 0x205c27e82a305d2 0x35b450041918322)) (q (w 0xc4427386da8453 0xe362928a7a859b 0x255226cc3330499 0x13f611685a50356) (w 0x5ba292c4c702f1 0x11945a74549898e 0xc3c17545758716 0x7343f345a5838e)))) (q (q (q (w 0x224014819c8c6f 0x220c3f346db8116 0x23de0e38316919b 0x29aa495c44f1a21) (w 0x17dc2ee493f86c2 0x17de0038dca8bbb 0x1d7a4a4c00716b5 0xdac248475f86de)) (q (w 0x180e1b286028923 0x8fa390c3650e41 0xd9437e423f86d2 0x21f61b2887c8dfb) (w 0x2420c4c3650311 0x13f42d1409186ca 0x5fe0bf871689fb 0x34d22d1c11d130d))) (q (q (w 0x12a44b3471786d2 0x259e1b48d5e92ab 0x16824afc36912bd 0xd9422e45a18436) (w 0x5361b2814c88bb 0x2e20efc36b03bd 0xddc67640b986d2 0x1de3038076930f)) (q (w 0xa421b7c36f14bd 0xdac51e4291800a 0x964434816686d7 0x138c4e0486980be) (w 0x26d61d1838e9367 0x32624dbc647108d 0x4344ac49dd95b2 0x28f6129898c9443))))) (q (q (q (q (w 0x18ea520c4c70295 0x7dc44e463b824a 0x7de1d688c117c6 0x1f3205bc139016d) (w 0x954328413985ee 0x227647485248f9b 0x3344554a5f86fa 0xe400a86b09157)) (q (w 0x16ec0bd8371069a 0x19a435c837d0a8a 0x241c46340158daa 0x29ce67c817a94d7) (w 0x31d425f811b1461 0x23ea08dc4711b76 0x115c4ba485d90ba 0xf1e1e3844091f7))) (q (q (w 0x16346cd8a771b71 0x16346da841c8883 0x4ac021815a9463 0xc1440640438262) (w 0xd8409e412b8f42 0x56e69087e68263 0x1e143cb83f70f15 0x1f3c1fb87dc94f7)) (q (w 0x4043ff43f78fa6 0x201a3e7c7d11026 0x2b9e41787d18202 0x179249dc93b100d) (w 0x282a5a8c475054e 0x10cc2eb4a0b83d6 0xac435841838306 0x360410c881696af)))) (q (q (q (w 0x2d6e13388bc96b3 0x1fb209cc1390fb5 0xbdc4264a8f951e 0xc142584b618ff2) (w 0x2dae43a884c8963 0x23525b6c68d02cd 0x2ed453d4b7785ee 0x1f64133877e96fb)) (q (w 0x99c33243f787ee 0x20746c586ce9703 0x2e2e40a88190f46 0x20625c6c50f103d) (w 0x5525cac7d900e2 0x2e3440940438086 0x2e9e1cc8168971b 0x141a5d4cd2f0b6d))) (q (q (w 0x20625bcc50516f2 0x3343ea4bab9b12 0x10c440447d58fea 0xb405b80ea975f) (w 0x154a016c2cd0622 0x12ba05bc85907e2 0x2f743ea42cd819a 0x2bd4195816903c2)) (q (w 0x1e0433244af82d2 0x5bc2178c988aa7 0x88432a47d582f2 0xdf40f186330576) (w 0xfc660463386fe 0x4d257ac329064e 0xe7c45441358776 0x11d45098b54873f)))))))) (q (q (q (q (q (q (q (w 0x144ab43bb854a 0x1fdc36288469153 0x284e61885b68d8b 0x53a5aacc2d0fcd) (w 0x16ec3eb48b39166 0x1eea5dec7f7104a 0x358c3f94bc5868e 0x7c60f887e69797)) (q (w 0x5de3ec81770f89 0x9e25eac25b0b69 0x2072118c231010e 0x4d40bc427996d6) (w 0x23941be820b16d7 0x1a1c34186cb0e32 0x1a0e1a383650d12 0x82c43d84c50a2d))) (q (q (w 0x2f360038bcc91cb 0x163460f85110411 0xc143cc4209883a 0x31e063828697af) (w 0x4400c8cb50cd5 0x90c0b2816700f6 0x1aac334867501aa 0x12e2008c05f04ba)) (q (w 0x163203dc46709ba 0x8c45440d5898e 0x106212ec251166e 0x312c17642878de6) (w 0x15c430f8b028833 0x10cc0c7858c8cd7 0x14340b18d46831f 0xc542a684c501fe)))) (q (q (q (w 0x115c2a083a703fe 0x19d651585b68a9b 0x1b2c34384910f55 0x45c04e83810fae) (w 0x25a44b2830901de 0x276127825305de 0x734128820718b5 0x7344908083013a)) (q (w 0x77a04ec8250822 0x604454c25900be 0x248427b878f0fae 0x1044041809d0fce) (w 0x36f44b488cc813b 0xbac0b4829505de 0x113c05f882505da 0x1d1462a83910046))) (q (q (w 0x14bc38389210852 0x104404184f70daa 0xc6a515c5210c86 0xbac01481f9052a) (w 0x1632581c02505da 0x1044041890517fe 0x2f7e6de858c97bb 0x101c11b8b0d17aa)) (q (w 0xd7c3f3863d0b32 0x2b4c58181ad039a 0x20945ee802913f2 0x20c27987410856) (w 0x8de22486430822 0x9417781cd1199 0x1634600802901d2 0x12945f580bf17be))))) (q (q (q (q (w 0x248411b898f093a 0x64427b86d50856 0x190c3a184110106 0x8de22384490a42) (w 0x112411b841f1455 0xc446c94237888e 0x209401484c701d2 0x13fc62a84990882)) (q (w 0x239c0b784c10bae 0x1294312435f8a5e 0x101e014831101d2 0x13042d28593180e) (w 0x1f9c12d8a12894b 0x30040148025039a 0x13cc3a084a517be 0x20e429788e702de))) (q (q (w 0x1d0c223835f083e 0x157457d842b0892 0xd7e20880830322 0x2fac059849301c9) (w 0x5d448280bf0052 0xd7e490874306be 0x142454a80bf0bad 0x10ac223823706be)) (q (w 0x8de20889210106 0x109a1afc92101a1 0x2c5410744478042 0x94c1a0824f067a) (w 0xbac1778a011472 0x20c21380230042 0x27411b81170822 0x11c2e2420f86be)))) (q (q (q (w 0xbbc2ca8a0104a6 0x8c0ce82eb13f2 0x191c3b584270f7a 0x2bec49080831322) (w 0x10440c884470aba 0x21041aa87c0808f 0x111e1778890833b 0x1c04e8237084e)) (q (w 0x165665787e6894b 0x280436a825312ce 0xd7c107804709ee 0x104411b84a50106) (w 0x3352023c007000a 0x1f140628167069a 0x220c4af87d9104e 0x94419e87e701de))) (q (q (w 0xd0436d805b0456 0x2fc5008a3904a6 0x1411b84a51242 0x14bc3468047071a) (w 0x1c04184f70daa 0x125a107c4110322 0x83c49f866d045a 0x10440c88047071a)) (q (w 0x23da023c0470c8a 0x2bec11b8047039a 0x10440c880070aba 0x23ec3cb4047813a) (w 0x255a04ec78b0f2a 0x83e02380051122 0x7344b4829505d9 0x27ec3b28d12845b)))))) (q (q (q (q (q (w 0xa563b28796846f 0xa5411b87650f15 0x191c11687e711a2 0xbbc20880830c8a) (w 0x266c4688a00846f 0x8b43f384110106 0x209410782ef046e 0x152441f422d808e)) (q (w 0x7ec62542379046 0x28020fdc2eb05da 0x1c6e842958f02 0x30042c6435f808e) (w 0x1044041842b120a 0x8742478dc2871b 0x292c50086151096 0x1b5418286170d9e))) (q (q (w 0xfcc279875909ee 0x1f1a24bc58d083a 0x5fc28887db13be 0x125c414883502ff) (w 0x20c023841d045a 0x10e460b44978822 0x142c3a3844b10ee 0x125c3d387b10f5a)) (q (w 0x1d042c6841d07e6 0x11c208808309e6 0x21da24bcc01120a 0x20fc41d87a9060a) (w 0x20c4828c01092e 0x125e1af87e70822 0xe541f9850b0ded 0x30042a0858d083a)))) (q (q (q (w 0x1ebc5798707120a 0x20c3d387a50f52 0x11c11680750822 0x22bc2a040758b52) (w 0x1526383852e894b 0x12962088083094a 0x142c10e82bf0e7d 0x280427a87cb0a1a)) (q (w 0x129441e841d1472 0x129618284110106 0x87412b85ed11f1 0x1f2c24783bd07e6) (w 0x163451c8a0109ea 0x20922aec833083a 0x2414600855d094a 0xc1402384110106))) (q (q (w 0x5fc20e44a580ea 0x30042528829106a 0xe3424b8075120a 0x104404187e7045a) (w 0x153203ac35f008e 0x1c1c38885410986 0x20d43ed8b2f0d1a 0x360a0bfc82910a2)) (q (w 0x5fc5798707098e 0x1124213839107aa 0x112421284110106 0xe36023822d13ca) (w 0x235c26384470ab9 0x10941ea817f071a 0x279422484270722 0x10440418047045a))))) (q (q (q (q (w 0x1d41af87e7104a 0x2bac24f89b482ff 0x7ac0158ab7004a 0xa4046823104ee) (w 0x5fc5058276811b 0x7ac1138c4e83d7 0x94c3328341084a 0x27942088083008e)) (q (w 0x5fc046819b02ea 0x10920f5c075045a 0x8ac19e423195e2 0x7ac0448231046a) (w 0x11c046819b1aba 0x8b4014817f13ca 0xadc410404780ea 0x1d1c44188790cea))) (q (q (w 0xb5411b8bdf04b6 0x13dc36a8af311ce 0x96c43c85f2811b 0x6143ec415182a2) (w 0x88c5ea415182a2 0x2f7c046874703d7 0x2794023842b02a2 0x34c0bf84f30e82)) (q (w 0x20c3f3822d00ea 0x74c58140478822 0x11e1168047075a 0x34840e68d250831) (w 0xb92023c047045a 0x1d65ec8c4b0612 0x9a43a184e7080d 0x164a046cb9f062e)))) (q (q (q (w 0x66c4a3838b0c8e 0x2262069c0eb01d2 0x169404680d309ca 0xbac1168029173e) (w 0x2244174800501ba 0x8a20a8c0470622 0x1f9c10782ef0c8e 0x54448284110106)) (q (w 0xc2c64b4151808e 0x5440e6824f05d6 0x25dc023c22d008e 0x13da0a8c005039a) (w 0xc44175417f9152 0x51c3218536841f 0x139c07480eb0946 0x8c134801f0622))) (q (q (w 0x34c0464147841e 0x8c0e381d30622 0x44427408d803e 0x4627b8a190b1a) (w 0x44401888d101d 0x176428183f714f6 0x251c01689590796 0x2343f5844d0f02)) (q (w 0x191c17482c5055a 0x3a40a383170856 0x71c27380eb02ea 0x104404187e703a6) (w 0x8c1348007008e 0xc44107801f02a2 0x32d424840118c86 0x2a844ef8b2b0fb2))))))) (q (q (q (q (q (q (w 0x96c3d688091142 0x28e4500868d0daa 0x3457984f7052a 0x301c2c6401f8fce) (w 0x4444884270856 0x7a016c4110106 0x44412802d05de 0x11c208808302a2)) (q (w 0xb60038be0803f 0x7e32389fd003d 0x241400884e31635 0xff42114011803e) (w 0xa41d589c30e86 0x2d0200fcb6502ea 0x126c03e40838612 0x21c3a180b301ca))) (q (q (w 0x1565618055045e 0x9405983a309d1 0x6b40e3802b156e 0x5c405f808300aa) (w 0x5d44688029003e 0x96c3f2401f8022 0x7e00f89048057 0xa8c4e4865b1621)) (q (w 0x1f6002881a80ab 0x734103826b0495 0xf84029804e8107 0x16b4048404f84f6) (w 0x2632029ca190bae 0x2802043c25304b6 0x6a44d5408d84b6 0xda445e858c8123)))) (q (q (q (w 0x183429c40b384b6 0x15ca069ca39083a 0x74412780e58b7e 0x51e0e88a6681d3) (w 0x5461e981fd0b2d 0x1ae41c08a730a89 0x33820e3c6d50cd2 0x7f638487030daa)) (q (w 0xbfc181860f0e49 0xbb419a8250841f 0x220a114c1cd02e6 0x27f40ea422b92fe) (w 0x2e841148a9c83ab 0x2aec5d8422d839e 0x17c2118cbbb175a 0x8d61b28ad90eaa))) (q (q (w 0x16ac2d68cad0b95 0x92e2948c54846f 0x9de12b83011401 0x3ec2a78097074d) (w 0x102214ac52f0e22 0x140c1ea85090dde 0x286c27f42a38a0e 0x275c34383d50e32)) (q (w 0xa8e15180ef02ce 0x28e4172c6850269 0x147429787df14ee 0xc261fa875a8603) (w 0x29da18bc2fb05c1 0x132c5a6435f8862 0xb4e18982d286cb 0xb4a110c2210b3d))))) (q (q (q (q (w 0x154453840b18162 0x10c4256840a85a7 0xb04487431390ea 0x62e0c58b048583) (w 0xe36214804d12ad 0x2aca1d3c3bd0ca1 0x73c03b43cb839e 0x76421341cd839a)) (q (w 0x2bdc0b741d9849e 0x1a1c382871905ce 0xc8425943d38d16 0x2fa2190c54f1472) (w 0xf866328c9d0532 0x1a5a1a5c34b0c69 0xe3a1fbc50b0a1a 0x1f821fec7430ede))) (q (q (w 0x101e293852309b6 0x1fba20ccb5d1089 0x102a030c78300c2 0x28ec0bc44238dea) (w 0x17944224447890e 0xa061408326889b 0x14ba243c49d1371 0x2bbc422449196da)) (q (w 0x127e5e68844892f 0x1992251cde102f1 0x129640488a102ee 0x18e40a28767147d) (w 0x1c424844cb89e6 0x204c38687fe8923 0x1fda273c491103e 0x5f43bd44e98b76)))) (q (q (q (w 0x6043cd45078efe 0x210a0c6c507031a 0xbc457a45079866 0x369a293c1e30512) (w 0x211229cc3e3152a 0x171c156447188e2 0xa6614c8844855b 0x211214ec29d1089)) (q (w 0x177c422454d8bf6 0x164e2f088448abb 0x21122cbc8c31089 0x171c15545998bb6) (w 0x11fe2e3847e8557 0x2112233c4671089 0x11bc422446b88d6 0x11e62e3847888df))) (q (q (w 0x211223bc4771089 0x17e4422447588ea 0xa9e15388448b97 0x2112152c2a51089) (w 0x285c42245d99392 0x177e4de88448bb7 0x2112109c2131089 0x1dd442245e18bfa)) (q (w 0x17c63bc88448bcb 0x2a322f9c9011089 0x171c54e45f98b8e 0x17f650388448bf7) (w 0x211232dcb0f1089 0xaa442246cf9552 0x1b6e2e3875c8553 0x2112377c5c71535)))))) (q (q (q (q (q (w 0x171c53746f79686 0x1c265e388448e07 0x2112392cb3d1089 0x2e5c422473f95b6) (w 0x1d6e49788448eab 0x21123aec9c11089 0x2b14422476f98a6 0x1d263a488448eeb)) (q (w 0x21123bccc591089 0x2b0442245ff8bfe 0x1e064d088448eff 0x21123cdcacf1089) (w 0x31f442247a598ea 0x1ebe63588448f4f 0x21123decc931089 0x2c4442247e5999e))) (q (q (w 0x1a3e34788449037 0x1802410cca91089 0x75c42246018b8e 0x208e430884483af) (w 0x15fa419c5c71ba9 0x171c1d9457f8b8e 0x20f654888448767 0x2112326c5c70c99)) (q (w 0xcc422437586ea 0x4f609e88448067 0x211239bc7371089 0x12ec42241498292) (w 0x1f863f088448977 0x21120a1c5c70285 0x26fc42247938f26 0x11f62e3847c9097)))) (q (q (q (w 0x2112163c5c7058d 0x177442248519312 0x21862e3896c8bbb 0x211243cc5c71325) (w 0x2afc422488d933a 0x13f62e384fc9133 0x21120c8c1911089 0x265442248a9946e)) (q (w 0x230e2e38afe915f 0x2112466c9b31089 0x122c422411b8236 0x235e57488448917) (w 0x211247bc5c716f1 0x9d442241318262 0xeee1dd884484eb 0xb247ccb511089))) (q (q (w 0x171c116402d8b8e 0x1ee03d8844845b 0x21122e3c5c714ad 0x15442248c99192) (w 0xf861f0884480ab 0x1d7a203c4071089 0x1ccc0d285870436 0x16dc1fc83bf0dbe)) (q (w 0x96c4a7890317aa 0x161e45088088437 0x159425c844f0289 0x211620e85d70982) (w 0x5d413e807f12b6 0x1b44422407f8462 0x944127820700fe 0x191c0b8817501de))))) (q (q (q (q (w 0x190c1188bd11772 0x107203fc1730242 0x12f4260823102ea 0x190c5dc807f0046) (w 0x5c40b9812117a2 0x81c3d381ac80ff 0xce2103c24d0ab6 0xd9c20e424d9526)) (q (w 0x130411487f702ea 0xd9e01184bd02e2 0x1b240d682330c79 0x91c1268331053a) (w 0xd9c2848bb9040e 0x70c25e89a51186 0x2f4400381d10046 0x81e03f81730242))) (q (q (w 0x94c119c63f108d 0x1fdc03f8207049e 0x1fe114817102ea 0x81e25e88c31349) (w 0x1c6c48b8ad71091 0x9363928b8e8453 0x249203fc07f1231 0x1fc0b9436788e2)) (q (w 0x1b4617b879c80ff 0x5ca38dc2f51471 0xae4500479d8212 0x211626388348f4f) (w 0x1f1a450c90f1aa9 0x10e462e48fb997a 0x10741a1850b1203 0x24be5008a390b1a)))) (q (q (q (w 0x1ffa4a3cbc90839 0x150a4a7c80910ea 0x14bc38888e70a7a 0x150e1c48da48a7b) (w 0x2c221a5c51d0695 0xf44e745498a92 0x192c07f816712b7 0x163420e83b707ee)) (q (w 0x1a342a480c50196 0xc624afc52f0e22 0x143c2eb42c98592 0x7642d385c48633) (w 0x1f9a0ecc449084a 0x23ec41a45a784d6 0x3546e087c68b8b 0x287c30948fb8bae))) (q (q (w 0x6f416e496785ee 0x27946b541bd85be 0x5b60ba816d0216 0xaa615483750f49) (w 0xfdc36b84570aa9 0x1b5e1de851e8aab 0x55416280a10555 0x124c23c41558676)) (q (w 0x175c599841c88f3 0x25a608e87028927 0x6224b6c3450ba5 0x18c05c497f84b2) (w 0x124e5dc84929313 0x190c4c7cb7f1949 0x2dfc53349938c8a 0x26563f386430c8a))))))))) (q (q (q (q (q (q (q (q (w 0x25a44ca81d11bb1 0xdf24c9c7e71326 0x25a4005499585ee 0x25a65bf8a0f1732) (w 0x11c49c83cb11b5 0x74449443cb92d2 0xdea494c24f11b7 0xae21bdc4f70daa)) (q (w 0x5b61bd866502da 0x2ec40b682531251 0x5b45e8894082db 0x484249416d9326) (w 0x27946538173120a 0xf2c127858904fa 0x236c5bf8bf11762 0x8b20b6c99302da))) (q (q (w 0x1f9c1e5816d16fe 0x9f62898a0482db 0x26521bdc3d510b1 0x23a41c043cb913a) (w 0x162623480768927 0x227617b84c710ed 0x28d246dc9010bad 0x190c4274929887a)) (q (w 0x191c0dc49698692 0x2676522852e9327 0x1f9a4d0cc2910a9 0x171440649a5966e) (w 0xc5e06083168b8b 0x120c04d8a2908c5 0x1b41cc8a81133a 0x118e20d854f0072)))) (q (q (q (w 0x316a241c55b0831 0x28020d5c1ab0616 0x136c6d549ab85b6 0x2f8c2e189509367) (w 0x26d64dd85928b87 0x14924ddc2171639 0x9bc1274915922a 0x26f61a38c7884df)) (q (w 0xe0242ec85d1b55 0x6b2408c6d51022 0x59a0d5c1ab0b4a 0x9ba2d2c06701fe) (w 0x21fc471426f838a 0x26fe59284ba90ff 0x7e4042818d1471 0x6b4177830d03e6))) (q (q (w 0x5041ac835d0eea 0x2e4c3bc83410276 0x5f43d540858216 0x50643781668277) (w 0x5f612a82570cbd 0x49e2828b39024d 0x2b2a0c6c4fb134d 0x126c6d641f98892)) (q (w 0x247c195430d8972 0x5ec01c8b5689f7 0x1ae42dd854505c6 0x124c52e417b8cd2) (w 0xde446d41938326 0x9941ab851106f3 0x142c504449384c2 0x1bfc41247758a1a))))) (q (q (q (q (w 0x2b223bcc3910752 0x5ca1e7cdab079e 0x61c3904107820e 0x16342888564830f) (w 0x166425f486f883a 0x19ae53683af0cd6 0x1b2c4a98b611471 0x23246dc36909e6)) (q (w 0x77a4e0c8191af2 0x86a4e1c4f700e2 0x9e421882190912 0xadc3fb871f05e6) (w 0x14bc4738531011a 0x192a10dc9c111b6 0xce2034c06f00d2 0x80418f88090682))) (q (q (w 0xacc5958069048a 0xb7431f827f012a 0x4fc4268b6105c2 0x19844e0821b0ff2) (w 0x236c298890309f2 0x1be42b882480d3 0x2804035823d02f5 0x3341b4841b09ee)) (q (w 0x59468d814e827f 0xacc15f8a488437 0x3ec00b859c8567 0x153c4ce84c50072) (w 0xda622b85490836 0x1f9a2a4cc650fcd 0x35440e49c980fe 0x8c427b49d78462)))) (q (q (q (w 0x27e6264816e89ef 0x1694502ccb907ed 0x163420e868d085e 0x53a503c2310a5e) (w 0x243611882df121a 0x282648d86f315e5 0x282e11885871471 0x1a44346823b0c05)) (q (w 0x20243ec852f094a 0x8c40bb85870f8a 0x78c21d86029427 0x12943468285042a) (w 0x153c31c86911416 0x1f1440487d90a5e 0x5de11881770b0e 0x18e2142c0a50905))) (q (q (w 0x20242a78a0b05b2 0x161221dc2310b0e 0x2e240bb44838e6a 0x12960e7897682ef) (w 0xc6a301c2310e35 0x1b322ffc75b0bfe 0x5fc3f3471b8d1e 0xad43ba4a0b8462)) (q (w 0x1c6430a817911c6 0x1a2c34383b710e2 0x16ec2a389db13d2 0x61415ac231019a) (w 0x1dd642687f916c2 0x902121c2310485 0x8c412242418462 0xe061188380848b)))))) (q (q (q (q (q (w 0x53a1bfc23106fd 0x8c40b2414f8462 0x59e118816682cb 0xb8216fc23105bd) (w 0x8c41be42e18462 0xf9611883e486fb 0xb8a16ec23105b9 0x8c420d42e38462)) (q (w 0x1076118841c8837 0x274221bc231086d 0x8c44e949d18462 0x1256118849493a7) (w 0x12ca4f4c23113f5 0x8c425a44b38462 0x276e11889da896b 0x13d2279c23109e5))) (q (q (w 0x8c427c44f58462 0x14b6118852c89f3 0x14c2297c2310a5d 0x8c445c45318462) (w 0x153e118854e9173 0x1dda4aec23112b9 0x8c415d47778462 0x27ee1188b288577)) (q (w 0x87a2c6c2310b19 0x8c42eb421f8462 0x14fe118853e8baf 0x31ea50bc2311929) (w 0x8c431a4a1b8462 0x199611886648c6b 0x1a9a09bc231026d 0x8c43b646a78462)))) (q (q (q (w 0x1dc611887708edb 0x1f2a50fc2311941 0x8c43ef47cb8462 0x198e11886628fbf) (w 0x21da43ac23110e9 0x8c403c48778462 0x28a61188bfa80f3 0xbe20a2c2310289)) (q (w 0x8c44e542f98462 0x24d611889349397 0x1aba45fc231117d 0x8c450046af8462) (w 0x3e118800e9403 0x22f206cc23101b1 0x8c462048bd8462 0x28d61188a809457))) (q (q (w 0x29da51bc231154d 0x8c456f4a3b8462 0x70611881c0947f 0x297a522c2311669) (w 0x8c400a4a4b8462 0x11061188440802b 0x25ea518c2311461 0x8c4434497b8462)) (q (w 0x295e1188b0690d3 0x9e2104c2310411 0x8c42a942798462 0x297e1188b808aa7) (w 0x2d6a51cc2311471 0x8c44594a6f8462 0x31e11880c69167 0x18ca1b6c23106d9))))) (q (q (q (q (w 0x8c436246338462 0x9de11882768d8b 0x2320bfc23102fd 0x8c4029408d8462) (w 0x60e118818280a7 0x34a501c2311405 0x8c433a40d38462 0x63e118818e8ceb)) (q (w 0x71a180c2310601 0x8c40fe41c78462 0xa8e11882a283fb 0xd7a14ac2310529) (w 0x8c4273435f8462 0x62e118818a89cf 0x1242265c2310995 0x8c419044918462))) (q (q (w 0xc4e11883128643 0x232a06ac23101a9 0x8c447d48cb8462 0x1e9e11887a691f7) (w 0xd2a1e5c2310795 0x8c444e434b8462 0x259e1188966913b 0x1b424cac2311329)) (q (w 0x8c44ce46d18462 0x251e1188946933b 0xc624a7c231129d 0x8c429e43198462) (w 0x6f611881bc8a7b 0x24ba4afc23112bd 0x8c418b492f8462 0x118e1188462862f)))) (q (q (q (w 0x20424d5c2311355 0x8c42d248118462 0x181611886048b4b 0x5ea0a0c2310281) (w 0x8c40c9417b8462 0xde611883788327 0x21ba249c2310925 0x8c44e0486f8462)) (q (w 0x270e11889c29383 0x2922034c23100d1 0x8c410d4a498462 0xace11882b28437) (w 0x212a118c23106d1 0x9fc16f4085810a 0x29ce5ca87e686d3 0x4ba392c1190e49))) (q (q (w 0xaec598407f80fe 0x36ac46189e0825f 0x1e443a1827a94ef 0x3bc3ec858710d2) (w 0x1aea2c3c2910fce 0xadc06b81e90446 0x16d40468747098e 0x266c18a81690cea)) (q (w 0x109452983910856 0x113c16a83e30852 0x1c142798741104a 0x45405f858709f2) (w 0x10440c885e308d6 0x2d7c23882910fce 0x25f421240d788e2 0x35e23583e301ae))))))) (q (q (q (q (q (q (w 0xa461bf83230481 0x1a3436a86ab02ce 0x217a191caf309ee 0x101413d458787c6) (w 0x35c2f1800903ca 0x2dec08a84110322 0xe3c2ad85e48f23 0x4540f285870f22)) (q (w 0x6445bd80d70012 0x1aba2f2c5e30822 0x201c19486bf0d96 0x24ec05f80ef1086) (w 0x12842c9827f0e8a 0x17942128405071e 0x4540f2858707c6 0x178c20881910012))) (q (q (w 0x1e3a0f2cb7b01ae 0x7941f787d710d2 0x24ec2f289390fce 0x35c05f85870e8a) (w 0x2dec0778049022a 0xf8c20881910bc6 0x93c2e0842481af 0x26da0f2c1cf11b2)) (q (w 0x1b4c473816f098e 0x23442158825167e 0xfbc42484251346 0x35c5bf81e50fce) (w 0xfbc3c7880707c6 0x161e1d488ba83cb 0x35c2c3864d03c9 0x12a45af88f683cb)))) (q (q (q (w 0x12a606b83e30012 0x239c25c84c102dd 0x14e46b584650a5e 0x1094215897d08ca) (w 0x12a4412844507de 0x19920f2c3e303ca 0x111661383ef84a6 0x3bc0f287471425)) (q (w 0x24ec22287e7023e 0x7965bd811f017e 0x7960f2811516f5 0x2dea210c8cf0841) (w 0x28a0f2c1e5024a 0x21741cf84bd09b6 0x15d4282838f16e6 0x14326812511fe))) (q (q (w 0xe7e0f280d707c6 0x15d42908b730841 0xf8c00488f70a0a 0x1b6a210c1e501ae) (w 0xf8c00480051346 0x211a004c39f01ae 0x23433a81690c1e 0x210c29780870e0e)) (q (w 0x10ac3228643017e 0x45402487e70bc6 0x10a41c8844f104a 0xf8c00481e509fe) (w 0x26210827b0842 0xf8c004885f0a41 0xd1c332400983ca 0x2fc12988070f86))))) (q (q (q (q (w 0x241e18115184e 0x261f185e3073e 0x34ca06bc55b0551 0x796332837d04ce) (w 0x16ea1cfc4f70daa 0x1f6a210c0cd112e 0x1f5a222c1391496 0x29743c144a999f6)) (q (w 0x2ddc42344ff8ff2 0x14e642487f7100e 0x1c1c29745878daa 0x179668b852e8b83) (w 0x183e3da8a3b0fb9 0x153a154c2a916bd 0x156c154464d99f6 0xaa60048b7b024a))) (q (q (w 0x1da235fc0090fed 0x201c36dc7c3068e 0x45407782a90d7e 0x2fa154cb7b024a) (w 0x1afe5bd811f022a 0x47e5bd811f0fad 0x153a3b4c4c70a8d 0x3bc3264791819a)) (q (w 0x268c412811f0d7e 0x245bd83e30552 0x1314261851e8013 0x1bc42eb887b0aa2) (w 0x47e27987190a62 0x29d2154c41505cd 0x219c500842f057e 0x61406a84f50f96)))) (q (q (q (w 0x1056238850287c7 0x28ca205c9610815 0x90235fc55b0b32 0xb7a120c25900c6) (w 0xb7e17b86150b92 0x172608e81091275 0x19521ddc3bb093d 0x199450083530606)) (q (w 0x1ed627986cb13f6 0x25ca42ec8d50f2d 0x217e1be832905de 0xc9e193803f0651) (w 0xb6631c82d90a9d 0x1c4434c4310545 0xd54180866490f7 0xe64143852e8603))) (q (q (w 0x1eb45d58364850f 0x225e4f887f88f5b 0x299415b83bf14b5 0x1b2c38c837f0702) (w 0xbec05e890c9177 0xb061608b62919f 0x2652467c289119d 0x2812468c98b11a6)) (q (w 0x1a3447385a513de 0x219c172866491ef 0xb96597841d0bae 0x10b420483f10bad) (w 0x22ea4b9c52f0de6 0x16d62db85b50446 0x1d2e12d81df0e95 0x5c1dc864b07ed)))))) (q (q (q (q (q (w 0x3ec27888590812 0x146c50343f78b4a 0x14bc34685a51972 0x13c62878ad68813) (w 0xa7e14f854d0b25 0x12fa0fbc1f70fcd 0x176a28dc4bd1186 0x2f6c12845a58ab6)) (q (w 0x1d0c2124251849e 0x21662608daa8bb7 0x1f9a461cc570fcd 0x325c12742498492) (w 0x54a4cdc2c1039e 0x252c25c838f014e 0xf1c37740ad815a 0x54e25e8311058e))) (q (q (w 0x4e2163c2710fcd 0x2b920c0cd330302 0x132c06982bb085e 0x143c18c89e91a06) (w 0x14b448b86a70692 0x21d2069c4f30d96 0x77c27b43118816 0x110a205c25b078f)) (q (w 0x110e0028951075a 0x512265c0090015 0x2474204494b8e62 0x268e279871910fa) (w 0x14341fb84090a9d 0x13442eb868d0de6 0x205c43a84310a5e 0x175a4dbc843115a)))) (q (q (q (w 0x17a452049f18862 0x28ce0778a3e9427 0x164a49ec93d0015 0x1c8c2f386b906d2) (w 0x19da1b4c1791482 0x16c40b04a4b8bd2 0x18242f488490e56 0x133426884f30e82)) (q (w 0x15842ab41618a96 0x14341ab85cd16de 0x1b9436f87290a2e 0x1742286c1a50cbe) (w 0x358428682830e62 0x1d640b0861303ce 0x1ae4296874d09e6 0x133426884c109ee))) (q (q (w 0x58610e84c7104a 0x16bc421862d0ced 0x292c421450d8c26 0x175c28685ed06f2) (w 0x13343628a3902c2 0x1d6436582d509a2 0x58630384f30ece 0x20da1bcc0fb0a9d)) (q (w 0x14ca10fc7bf043e 0x1f9a256c0c5095a 0xbbc51c40838106 0x98e13187e68a1b) (w 0x20d22a5c3490c05 0x51c3f345af9612 0x16c647486ae828f 0xaa203cc0790fcd))))) (q (q (q (q (w 0x1634297841b0e0e 0x26fc1ae84ba8553 0x1c1416f832a8b9b 0x273216fc8710cc2) (w 0x13ea2e8cb2f12be 0xedc00b803907e6 0x153c20d841d0e0e 0x7062c6852f0382)) (q (w 0x180a27dc46b11ad 0xedc2aa48d79ac2 0x10742c687070a82 0x10414345558a5e) (w 0x2e9c165806702ce 0x1c143788551085e 0x10742c680cb0cd2 0x28d427b84f90a62))) (q (q (w 0xddc29340418732 0x149e07a88b2850f 0x16be38282df0b5d 0x2dba382c89d1061) (w 0x185e2bc8617110e 0x86421883f1155d 0x131c4f443f1942a 0x4e443b87d8910f)) (q (w 0x222453847d98fb6 0x22262aa82310d4e 0x20ea135c26b1721 0x862459c81510ea) (w 0xb2a169c4ad05a6 0x10e42c642cb9212 0x286414388d4895b 0x14b436084f30d96)))) (q (q (q (w 0x1842296c641050f 0x256c1b646c18af2 0x1c443f68bcb1112 0x33411848e98a5e) (w 0x2d8a474c82511d2 0x131c3b6495b84a2 0x26fe6c0805292bf 0xda61b4892b0e31)) (q (w 0x24ae3fe82f70569 0x5bc1db801d123d 0x239c17381e105c2 0x7f428c80fd0d6a) (w 0xf2c30286cb0da6 0x7617b834916ee 0x7f63fa876d0ff5 0x13da173c3c90c1d))) (q (q (w 0x33400e45878b0e 0x336c42387f7100e 0x44453c401d8fae 0x2072088c477054a) (w 0x2072152c2190a4a 0x6f2302c83f08c6 0x27ec595491f997e 0x73c160895a939b)) (q (w 0x175c20981c892b7 0x61e18281868827 0x20343f689ef0811 0x102629788e7123a) (w 0x337428788f70ff9 0x1a340b3854f0826 0x259c0df44138a5e 0x1a7c2c285eb0686)))))))) (q (q (q (q (q (q (q (w 0x193c39a86e11656 0x95c00c865d0c96 0xf7400d8acc8b0b 0xc942fa86e30cb2) (w 0x104a00dc585048a 0x218c38787d112b6 0x1242192c64502ba 0x34419287e70fa2)) (q (w 0x1942192c82f02ba 0x1254309835309ae 0x1e840958a391402 0x20342f484f30eb2) (w 0x21541a4898a87bb 0x20cc6f044958ff6 0x16160ee891e89af 0x5322fac34911a1))) (q (q (w 0x3272327c1010692 0x34a44e7427184e2 0x215c41289cb018a 0xdb4388806500d6) (w 0x1a7e080852f10fa 0x1f9a39ac325102d 0x5743e7895b09ce 0x216441244e7864a)) (q (w 0x1f9c34f88068fa3 0x1914273832512b6 0x1fbc5bb881e89cf 0x23a242cc7ff103a) (w 0x1b5442c88e990ae 0x157c32284e709ee 0x1b541bf4325864a 0x1c3432787e689cf)))) (q (q (q (w 0x193e32288071092 0xe4442387690fed 0x1da61c689388e1b 0x278242ccdbf11c5) (w 0xc944d4897d08ce 0x79c32b48f78e6a 0xd4c1c083711ade 0x17bc36a86b910e2)) (q (w 0x1c8c38e83cb01f6 0x216428782b51482 0x2a3c40688251b7e 0x1914192880f0fda) (w 0x268449541e78c9e 0x1c3421342b590aa 0x79c32788250202 0x32ea2f7c73511ee))) (q (q (w 0x40415a87f7019a 0x20940f385ef0856 0x193c322832511ee 0xea43b441e7905e) (w 0x13040d78616856b 0xc966d58b671592 0x79e0f3815d01a1 0x2cc2f7c95b0fcd)) (q (w 0x1ffc40688090862 0x193e05988468c2f 0x4044c784910fcd 0xa561ed82948caf) (w 0x222432a86790dd2 0xc1417f8303068a 0x21f4353806500d6 0x1f9c205808d0e8e))))) (q (q (q (q (w 0x195c40c881d131e 0xf6e08082d50abe 0x135a32bc4910bdd 0x21d405987e7039e) (w 0x204c41a88310862 0xf6e0f3861707b6 0x12cc18c82830925 0x10c431f84091472)) (q (w 0x1fb45478809099a 0x10264a787ff101a 0xd0c01d82651991 0x28dc1b6887d068a) (w 0x21341448639065a 0x281a249c1010ff6 0x10a26bc9a309a2 0x2a1c056847f0932))) (q (q (w 0x210a021c19b0972 0x2a641eb40ad83ce 0x216c39589eb0c12 0x12f425c8391089e) (w 0x1d34036882504c2 0x133445e86f30e82 0x175c06a84c109a2 0x14bc279886306da)) (q (w 0x189c056843110ea 0xf5e0f3849302ba 0xf5c29787110825 0x17450243d78202) (w 0x1e1c13381410326 0x1344543852b0086 0x2f14412881f0982 0x21dc48687a30682)))) (q (q (q (w 0x233c468889d0bea 0x20743f78d790512 0x4040ae83d71032 0x1760f383db0812) (w 0x1e2c28483410085 0x2f0c51c88b1104a 0x1b5413385d70982 0x10c443a82f7113a)) (q (w 0x20c43f984f70c7e 0xf6c02e8813106a 0x195a021c1e702ba 0x10f41f2405d8202) (w 0x36ac6df414184ce 0xbbc5b141938982 0x256c34f87e687af 0x36ac41243db8822))) (q (q (w 0x1f9a204c4c1098e 0xf6c0214413931e 0x21da1edc82f100e 0x23a223fc80d151e) (w 0xf6c02184110abe 0x11fe0c9847e8927 0x227417b87d110ed 0x124c41a88310fe6)) (q (w 0x6141ed804303ce 0xf6e26b887c8087 0x124e21888bb0b6d 0x203224cca9f0dc1) (w 0xfda02ec81d00ba 0x21d42eb86690de6 0x10c432b84f70a5e 0x1b8c14a872687ef)))))) (q (q (q (q (q (w 0xbfc1818345034a 0x1f9c046874700ca 0x1f3c1b6895b0d4e 0x57402e83f70ffe) (w 0x1f9c4cd878a80bb 0x204c43a80b314de 0x17602e8565106a 0x17442389b70fed)) (q (w 0x154214ac1e7015a 0xd1c25e851f0722 0x134426688250692 0x175c51c86f30982) (w 0x200c2978875113a 0x20d43f9856505ee 0x79c02e82951026 0xf5c43b405d815a))) (q (q (w 0x2b615a882519b6 0x215c41280c512dd 0x21f417f8303068a 0x96c191806b00ca) (w 0x2b43f3808d0e8e 0x79c4218807108e 0x21da056c82f00ba 0x36f43ba42959226)) (q (w 0x10c0f38857104a 0x201c08080ad00ba 0x130467588768087 0x227414a41e79b56) (w 0x211c0f3882519d6 0x20bc056805d0086 0x3e400d4043830a 0x106c29786f301fa)))) (q (q (q (w 0x95412b84f70d56 0x6e4f789730922 0x17621685190415 0x197c056c4cf0fa9) (w 0x18d20f3c05d05fa 0x203c3dc893b0a3a 0x1c6400d881e856b 0x14642cf401b89e6)) (q (w 0x17a44fd86350c5e 0x95c12a801b0692 0x13dc35586d50522 0x286200dc4f30ece) (w 0x1ac40f8cb5139a 0x13dc36a801b00e2 0x13044918dbe8037 0x286431f87fc85fb))) (q (q (w 0x218c3a6801a86db 0x124a00dc15d0922 0x17ac54c43d78e82 0x192c370854f012e) (w 0x1d3432a865f196a 0x10e40358065068a 0x218c17f8303086a 0x234059840b0e8e)) (q (w 0x10c405943f782ba 0x183410787fc8927 0x99448f420f85ee 0x912267c3450686) (w 0x11822f5c1bf007e 0x95c12a83e3196a 0xaa424883230196 0x29c21f1c4c700e2))))) (q (q (q (q (w 0x1b438c8b2700ba 0x106c15484f30a9e 0x131c43a83e28553 0x323c1db853487c7) (w 0x14545958b310df6 0x28641b582ff0e0e 0xd2406a8867165e 0xf2c3fe4461898e)) (q (w 0xb7a29ac4c708a2 0x23b431842df819a 0x182617b83208beb 0x18d440f80711489) (w 0x94c64e87e7108e 0x57429786650d1a 0x1424322893b0c1b 0x1ffc4f888088c2f))) (q (q (w 0x195c10c8b888c63 0x2f14172467982ba 0x1c6433c87bb170e 0x185c318815d150a) (w 0xb343e346178a12 0x1a3420e85251226 0x2094542852f0e32 0x125431a87fc859b)) (q (w 0x199c66c80f31316 0x257224ac4f71472 0x211c42482f70bd2 0x1ce4290893b0fee) (w 0x14245bf8807059a 0x125233cc6170086 0x12f41d285211276 0xb3438c81790982)))) (q (q (q (w 0x185c33c8631150a 0x211a0bcc5090086 0x13cc38c82cd8a4a 0x14865bf8739104a) (w 0xe9435b84e10979 0x1494152884c874b 0x1c641d28825054b 0x5e454a852109e6)) (q (w 0x57406885090086 0x203432282b482f3 0x157c00d8d94874b 0x94c64e87e7108e) (w 0x191449d860d0cca 0x16a402184ed074a 0xe2c39c85f8874b 0x29b4668800a89c3))) (q (q (w 0x130417e87850682 0x3bc20e81830c6a 0x25d20c1c80d0cae 0x2c2278037020a) (w 0x130417e8de114da 0x323c33f8733148e 0x13b42af81831932 0x1d6432b85e90266)) (q (w 0x203427c874f09e6 0x36fc3608a0c806f 0x27ec4f783dd006e 0x13cc36a88e70eb2) (w 0x203c27b8b2f0bd2 0x16a42af87ff101a 0x25da01bcb7f0c8a 0x6a026c939009a))))))) (q (q (q (q (q (q (w 0x211c2f788170abe 0x10c32285a909da 0x41653887d48037 0x5e41d2801b006d) (w 0xe24270401b8086 0x5e45bf80430036 0x1f1c14489bc8037 0x2c7a01bc80d0ff6)) (q (w 0x24ec15a8495132a 0x199c01b84f30d96 0x191429c403789ee 0x6e00d84f30d96) (w 0x60e3ff84931011 0xbf60388d6d0645 0x60c17e83f71031 0x2dfc65287e7108e))) (q (q (w 0xd3456c42fd8036 0x1441f3434d8a2e 0x23c41f681570a0a 0xd343dc851f0336) (w 0x9941a08d6108b2 0x36fc24487e70f0a 0x2b1c0a0863f132a 0x253c318818313de)) (q (w 0x13b43ff88090fda 0x13cc38c86cb16fe 0x32d424881bc80a3 0x3240ee86550d3a) (w 0xc845b783450686 0x2d8444b863f132a 0x13cc36588190ff2 0x21a0abc4f90cc2)))) (q (q (q (w 0xf5409385050092 0x57425e839110b6 0x21d4260852f0de6 0xfe455885508093) (w 0x124099851e810f 0x86424484ed0c4e 0x12627988750e32 0x83c09988d50a3d)) (q (w 0x20940438049006e 0x10c424484c707ca 0x13b44f7821910ea 0x1c643658b7f0086) (w 0x1bcc27987670e82 0xde2af81570a5e 0x219c1c08289099d 0xdc6bc87ef1382))) (q (q (w 0x13e433084f30d96 0x211c028855f02ae 0x5e4021801b05fa 0xd24079814c8037) (w 0x574068801a806f 0x1b8426687d48037 0x331a024c05d13de 0x14633281df06a2)) (q (w 0x1c9c50d86a1037d 0x2449e408780d6 0x21c332412795f6 0xef439d40878646) (w 0x286428a86110c5e 0x1d6442483490bd2 0x5361f984f30ece 0x5320abc0090949))))) (q (q (q (q (w 0x131c06a85250c8a 0x201c27987190b52 0x6c0938825108e 0xe9a0a6c04316fe) (w 0x13d43e5821d0bda 0x2a3c2c6863f132a 0x5e62af81930fda 0x6f63fb82f70649)) (q (w 0x209426382df0fed 0x5e427c8b7f037a 0x211c27b86d5029a 0x5a20a6c01b0b52) (w 0x109c28f839108a6 0x131c484842b0872 0x13cc38c80d50a4a 0xd1c0bcc52f0e0e))) (q (q (w 0x1d1c42388070c82 0x329442187e704b6 0x3664412804309da 0x6f65bf801b029a) (w 0x5e20dfc47f1011 0x12044808aab0dfa 0x13cc36584ed14a6 0x50417f878301aa)) (q (w 0x131c16f87f9052a 0x6fc42384f309f2 0x5346cc8825037a 0x34400d8b7f0086) (w 0x11c44f0401b82ba 0xd1c16c82bc829b 0x6f627986cb01e6 0x1e920dfc6cf1149)))) (q (q (q (w 0x10c32b81dd81de 0x3072107c8170036 0xbbc43380d50692 0x9c61f082710c8a) (w 0x19141f18461103d 0x13b42af82710fce 0x2094403801b0086 0x243a107c847041e)) (q (w 0x35cc15142718b32 0x6fa14ac81700e2 0xa520dfc4710a52 0xf8c40b42a388e2) (w 0x256c3f382a3104a 0x211c00d80430abe 0x574068820f100e 0x130432887ca841f))) (q (q (w 0x239c3ae881f13de 0x2cbc10e83490686 0x1fdc17b836d10ce 0xa8e2d4855f0c8a) (w 0x20943fb80cd0c11 0xbf6107858685b3 0x2094322801d1091 0x10c0ae88070546)) (q (w 0x7610788470036 0x10ea151c7a51049 0x3bc1d78877037e 0x1d743d284bf0982) (w 0xb643fb82f708e2 0x211c00d8043100e 0x34417e801d041e 0x28cc2a7401d82ba)))))) (q (q (q (q (q (w 0x1f9c2308848837f 0x1b5a107c2ef07c2 0x1f2c15e88d5091e 0xfcc322820f09ea) (w 0x13cc06a841d0d96 0x209440384c709da 0x211c00e8043029a 0x1b3c3dc420f8036)) (q (w 0x25443f3800b00a2 0xc0c17f837716c6 0x202443b86af05de 0x35421584f70012) (w 0x107428484f30d96 0x209426381bf018a 0xbfc0434051829a 0x210c43b825b0606))) (q (q (w 0x1f9c043c4f70d56 0x6fc062805102ae 0x157c0a68825098e 0x6c00e82d50086) (w 0x2a028c20f108e 0x361c05f801f0222 0x2400d815d00a2 0x149200fc043003a)) (q (w 0x14606684c706d2 0x44606683d30b75 0x11ac005897d12a1 0x444077850308ee) (w 0x14428484c70012 0x1fdc17b814d104a 0x6c423801f003a 0x7c3fb40518086)))) (q (q (q (w 0x44626381be803f 0x22744214157819a 0x740a68825003e 0x144021801b108e) (w 0xa4200dc15d01a2 0x207a00ec1671a9a 0x1904424401f8c82 0x14601680a28087)) (q (w 0x8644f784cd0e29 0x21da107c43110ea 0x210c3fb82f702c2 0xa341964161908e) (w 0x1cf465a864b0b42 0x20e4225865f0caa 0xc8c484830300ca 0x96c0468343068a))) (q (q (w 0x201c42388430e8e 0x28c00684690fce 0x6c27987410d96 0x18ba146c64502c2) (w 0x134431642218442 0x143c18c89e9099a 0x2122148c4f30ece 0xc0c11042bd851a)) (q (w 0x28e43b3851905fe 0xd242798a1906d6 0xaf442385e90b52 0x8dc4214221900e) (w 0x211c2f489fb0c5e 0xd2450c88d503c6 0x13cc36587671092 0x88614688070442))))) (w 0xf042db82230611 0x15ec17f830306ee 0x447 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17531416866987303042629638),(4,14698537099),(7,53174921293816299727917475598088454154),(8,136903090692231),(10,8782565635006407011434389515264029),(13,136354945515551),(14,53175245827216473766370217946274447366),(15,76169927203229649147912224),(19,3033022500816123363345640462213086264139325454),(21,4169432583403485913120),(22,837770147750010995),(25,995415378846400626),(26,896308694488260742),(27,571983612963016464477643333661),(32,34760417739564374206709791),(33,1134969232464142368),(34,8117544776917985763467),(35,963884132261617799),(36,15054128499943426088992),(38,8523310095045032796326),(39,936862535705043083),(40,74962256289192570575511667),(41,563012082002780192),(42,8338910223695779127410),(46,1585335793613381664),(48,7600878292668978028559),(52,74962256289203565623631904),(55,15503843414),(58,463044889579901707345624088729),(59,126456119214201),(60,1441245343005392928),(61,118211795427442),(62,1035930730847658123),(63,532370136464167243140016840839),(65,8892172917275247042606),(66,842273747042017394),(67,39879294297675884598443628265356910610),(70,62126165450784),(72,131953543487632),(78,7505115550092362133623752429551632),(81,1117024664419754118),(86,123323420671513456575512601),(87,64382089098023535004246152),(88,75264635128894884081279129),(89,544997682687893536),(90,11806479219253095694365),(91,826972057088732343383112613958),(92,15975704552955713945614),(95,10604478497),(99,11437373171306787553299),(104,1294369),(105,4612095889428147601434),(106,66526292607008),(107,8486488680434771607666),(108,563016481593196636),(109,121510599196879),(110,842274297670393994),(111,72844680538322124993282214),(114,1085494518957351078),(116,1085494518957334663),(118,69519064483545852848431127),(129,1139531116342124698),(130,123323420671517854823710752),(131,10671595667),(136,8080218887670598983702),(141,1040451924875534450),(143,2515241646356966912511774696923164),(147,8523413695980551921847),(149,1116994972370288697),(150,120407194820742),(151,1000370411501929859598447403040),(152,9334894770645156020338),(154,47189460052425859396275059923991371802),(155,68725382774813),(156,1116992773749678110),(157,10200817695),(158,6936818041062914310258),(159,282276625233717865230715060255),(160,1855549574513688593),(161,9298276019114752237646),(162,50583642456090),(163,9150666051479267237934),(164,846779546564911218),(165,4464634533977927385120),(166,1040451924875927666),(167,1288047087694594070),(168,136355549880457),(169,5050914267818050115006633964879987),(170,544750443698991235197847158899),(171,8080218887672142495775),(173,102815948218414),(175,842260002139848737),(176,1117024661197971488),(178,1288047087694561294),(179,1288047087694594062),(180,1540279456911474758),(181,132502896558225),(182,69823362131476081516896302),(183,193519952724000),(187,72542412077327681185513490),(188,34396289709341801312264056715073552412),(189,71946777681972486200700469567958466566),(190,224853617942575),(191,25840670990353),(192,9150404802563201769505),(193,72543150073172173854728224),(195,1441218405171699737),(196,32438814482449),(197,6107562013),(198,995415928602198219),(199,48383813427217),(200,102816619053134),(201,9150625505885796638778),(203,120407194837137),(206,1135033560404377661),(209,111234457600773039487164461),(210,222104838832168),(213,1121499123834781831),(216,503638508511097501598698292581171825311783),(217,31131758528153741401669642),(220,136354878382214),(222,265742616732360733),(223,8080070268882895757334),(224,396364598112149526),(227,15975272211790069760031),(228,1558296054712582170),(229,127005875298350),(230,100617059360889),(234,8523413693780991590574),(235,76171477216193176596013170),(236,623994625218235238373639159953),(238,120410952581147),(239,15975096566455256473614),(240,12617969311018801094687),(242,96723215973965198516518944),(243,871547569503612963707502723097),(245,13577312588992681992237),(247,87421711687814),(248,15637749806),(251,9150666051477992169518),(252,1085485721588998279),(253,1049441529796853926),(254,5030607089134385638533765167235104),(255,1558296054712647754),(257,1918668573440794230794),(259,65894390160753530367959155),(260,8043708243432174190624),(261,193520221159456),(263,911230258961503497657330032672),(265,1139526168338645106),(268,1585329197416046624),(269,122414291183444772564230166),(271,9298140883636328267824),(272,1116994969887047711),(273,111225750742073848273281081),(274,124523971651310819905626141),(276,13024536289673212559420),(277,4169360520860035047456),(278,571996610354788219239751999603),(280,284757040001736913736574427158),(281,136343133224992),(282,309521281802300122541280624689),(287,1360149213027319846),(288,1360130521329647633),(289,1360113478899384334),(290,1360112928808026126),(292,96768432128039),(293,1139531115805499549),(294,6936818041062712983666),(296,101716906598566),(302,8486484172436829233322),(303,96767426256942),(305,1121523314097201198),(308,13893214406),(309,132503701938349),(311,132506654728361),(312,8523418195179985035378),(313,282266651374322594358569009170),(314,120404644347993),(315,25841274978329),(316,9150666037728257966112),(317,114363102093451),(318,104576695600647841765367834),(320,6368825186185023938097789209231366),(322,8486488680432690946162),(323,4612203964823819894816),(328,4612231017761491083296),(330,72543629796651209865822239),(331,101167352160403),(332,100617462112370),(334,102816485367922),(335,1121511768084078706),(336,1085484072322023622),(337,120406858940502),(338,106394622792125093753053216),(339,102816350888050),(340,37782141952242795474575382),(341,819754100241612915),(342,837768498751094899),(345,517963990765641781),(346,9297996768450333007930),(348,136351656902713),(349,14020966716625668972576),(352,127005875413167),(353,102816485294234),(355,132503030603822),(356,1116996623853338792),(357,68457574539828333474201179649470447622),(358,1585403414450987040),(361,479173070185638041630845148296501480644631),(366,1396146674501828646),(367,127243907144467899847467039),(368,1396146674501730326),(369,1396146124410372118),(370,3394471143134466383898),(371,76171182000705413717426206),(380,11437526317883373985814),(384,68721624457242),(390,1117014218052878488),(392,100953238546723974855000078),(393,100949475293838794884833294),(394,1540278906820018198),(395,11437526309087280939033),(396,68725584298016),(403,1414163272303001611),(404,1414163272303001626),(405,1540279456911474710),(411,116010826260627),(421,563016481592795165),(427,37478951172067865624117276),(431,563012081130143773),(434,12618117929805699014681),(435,8080642291464701821042),(439,463901001343385614),(440,11437373169657520209951),(441,355810211233259542),(442,124255217016946),(444,409845160357314579),(445,1504313881341321286),(446,175925887434784),(447,175925887369248),(448,175925618933792),(451,36271058496239748084465688),(454,119860660584619),(461,1044962121572802695),(463,9150404794864540024864),(473,69521278376644494291419251),(474,8486484176286797348998),(477,1035946124077326450),(481,120410416431258),(482,828762940777127962),(483,216198622784774158),(484,1080977170870444062),(485,4464526444836212367392),(486,164378196393990),(487,1040455773166624969),(488,55616786528941771397922950),(491,1020098864315165356646400884768),(492,990912328639299788),(493,36573363706580757519794207),(503,11878760480),(504,479174403896110729694646482841624228659231),(509,120410617782426),(510,968390482010407057),(515,75264155662188648540119154),(516,127007485534297),(517,508932598563856398),(519,321263112565330333312722423503567937839244),(521,9150666051476381392942),(522,990912328974418034),(523,100957481194278136622710854),(524,1017933926738837618),(525,17594266599438),(526,6174736416),(528,26297162157928485549760538),(529,1945599024791339022),(539,414379548256632864),(544,9298122869241979469856),(545,1040451374582734983),(546,614073271439926588268133744670),(547,106393515609144219029667872),(550,124258908258418),(552,37783396492987540009615392),(556,1040455773166362759),(558,15791237118816493502490),(560,2535600816403672529815737525862431),(561,282281462117727569246406565910),(563,118211795902578),(564,102266863739015),(565,120410819158130),(567,117112149532786),(568,120410953375858),(570,118211661160562),(571,120410684416114),(572,981904030141407347),(574,66196584758190690435940467),(577,15053047625036465766440),(579,1135043461982658749),(581,896319142465953906),(582,164380478373928),(584,355810211233259546),(587,842266599142613106),(588,34155253799430815583002673),(591,1035946125620830322),(593,1585382525676257312),(595,73752592536779443454320793),(596,100066162040855),(598,62128313147424),(599,846820507706706249576388157522),(600,4464621029225822158873),(601,30790016974870),(602,544983387359035417),(603,972895731106570441),(605,6936818041063652671602),(613,120410415972486),(619,299608995484309565602154143767),(620,851283145722814619),(621,136903762043084),(627,238048294338592),(628,10552357313124948500506),(632,14020088512500852285500),(633,413),(634,66528238829624),(635,432),(636,420),(637,1121520566727778418),(638,8855504620655008465011),(639,106394327382977051152007200),(643,136355549855849),(646,12415631392),(653,981902929555505267),(655,37480131907821365445066780),(658,1585333595462623264),(659,27808651527870649867673622),(661,139103053611165),(662,4612203994510902353952),(663,428),(664,424),(665,123624987840968476690931730),(666,623976790389254154554840678432),(668,11807051250632135983136),(669,871585959134056323021737222176),(670,36574249208860684530696198),(671,3394561215127013769238),(672,12618090910408166268998),(673,136354006147224),(674,10551929453568162258958),(675,26599578080272879938953242),(676,1040432681274720302),(677,562982392705581081),(678,136905640812658),(679,17594266632214),(680,1504253408134668358),(681,1080959577744703520),(682,34760380859587575962779680),(684,13209463093723271061542),(686,134155586650226),(689,13208413754460270772294),(690,1080983771161509969),(692,108203104070562660382826534),(698,1139531116678127770),(703,981902930159394931),(704,827016490278240978391219650574),(705,71334740879533037279838348),(706,51509653781110971594074648733632790567),(707,1135043458022948896),(708,1035930181158953081),(710,5906235424),(713,134154512908402),(714,100617126207534),(715,842271545871089778),(716,124808731189362),(717,37783101318056363772248104),(718,30830486416546749686562822),(719,4132561606655254822952),(720,901317066687058524539715936288),(721,842272098110136459),(722,9298276032315267891314),(723,132503030833198),(727,1042420474522404676952757035030),(728,13024441748165763760160),(730,68462706006797076615653577884627763232),(733,10551929453568162258970),(736,343),(737,1085494517682266247),(738,104581233963612967367802962),(739,950359589014364275),(740,1134994527674785853),(741,136905641074802),(742,6899870505871676227698),(744,4243161012903637942303),(745,7504798598752878630140239046606888),(746,3691380761),(747,6174670880),(748,1017928977057505394),(749,116562125734033),(750,1139547610090717298),(751,102816619479154),(752,1139534964968824946),(753,14698143883),(754,819702963084976142),(757,50184320121860138040179832348880232454),(759,15503646766),(760,124259109585010),(761,986407080079966322),(762,1445724207648047164),(763,1035930730914758803),(765,1040433780785995891),(766,9003029041347177382002),(767,76472896852210410891444338),(768,1117027412192166003),(769,32989040082969),(770,41210733333608800110643659473311490070),(775,9297870667658014490654),(793,117279825469335655615528992),(795,100616522227758),(796,32989308665882),(797,986391134678147211),(799,66524144861216),(800,563012079788089376),(805,213856219643910),(806,819702963084976154),(807,1116954835363946528),(809,218254266155014),(812,222652312666118),(813,8080646800015688802418),(814,224851335921670),(815,224853617901608),(816,3449143),(817,4169432579003828797472),(818,4026925088),(819,3547451),(820,3547423),(821,8855477605104020938866),(822,1139531114798727325),(823,120407194681478),(825,3514641),(826,62129386946608),(827,1974396),(830,222853085496267777941774155791),(833,10588845461912741453850),(834,3514653),(835,3383583),(838,3514655),(839,1032495794575179479632694444058),(840,32989308600346),(841,103366643826827),(842,463901001410535438),(843,213310893555784),(844,14353179240691772743718),(845,986391685037899935),(846,3186983),(849,3186987),(850,2140020494574620327942),(851,50032946708506),(852,106394622638973023098208288),(853,3547439),(854,3186995),(856,34456525915544701768908806),(857,3350835),(858,3383607),(860,3547447),(861,36269877760486248263516184),(862,3350841),(863,1022435324926681202),(865,990912328974688403),(866,1441288232414609440),(867,102816149495854),(868,136355885244595),(871,990912325082046578),(872,37783396492987537794793501),(874,3547457),(876,513464788983578696),(877,702624767748268058),(878,3318087),(879,222656742391880),(880,224306009833544),(882,3318099),(885,544759813722733562251997175974),(887,837770147146121331),(888,3481935),(889,3514703),(891,1121520564580032626),(894,3959816221),(895,396364600662482975),(896,282277532887434866873424109578),(897,6899902034917157068915),(898,72543592502278926620876832),(899,3514711),(900,9187496480434736799858),(901,83566574952471),(903,3416411),(904,3514715),(906,7464233779847732961745848897241160),(907,96723215973965194959642656),(909,794811307032386466852062593050),(911,544997681010171936),(912,1441184320109936669),(914,846779544954364018),(915,1823983689688825871),(918,3449191),(919,3481959),(920,14497275987),(923,990912328974811250),(927,1098981675721973874),(929,116562259992721),(930,1139531116342493384),(931,62126433886240),(932,1099002566443196530),(933,34155991687194416632815630),(935,3449203),(937,931005871798895159290219675704),(938,9298276030114432434290),(939,8486470661088258408595),(941,1139547610090455154),(942,120411020517490),(943,11142297321521979711530),(945,1040445877024604298),(946,30789479956497),(949,120410483581133),(950,37481165033591828967522336),(951,1099002568590942322),(952,544997684231733304),(953,871585959134110393705593700384),(955,4243215057748501389391),(956,8523328116583991533599),(959,1121511768487010418),(960,986406527370879090),(968,391843406298734618),(969,990912325216264306),(973,8338770595064497520754),(974,10671595659),(978,120410952908914),(979,1116992773346951200),(982,6937178365188563638535128731017271),(983,1098981125093744754),(986,1747465383017054240),(990,1017933924859535474),(997,66527433523256),(998,33853797224871843798065199),(1000,127007485272150),(1004,74962256073004388922425374),(1007,68725382578205),(1008,69823546729544850863652978),(1009,12214280217),(1010,1139534962821079154),(1012,1035946125889749126),(1013,131955691233424),(1016,963870386419859479),(1024,963872582959571002),(1029,9664602161),(1032,1950154857059385376),(1037,8338910223695174844530),(1040,990912327095312498),(1041,1017933924591100018),(1049,950361788238839923),(1054,9334894775044410531954),(1058,1117012560395837527),(1061,842273747041992818),(1064,1121511768352768114),(1065,1445775333328044058),(1067,15503909071),(1070,96723363376734269283237904),(1071,792376532571739085830801850394),(1072,76473265944736565080514675),(1073,3408030),(1074,1117019161626460249),(1076,66196436765362096076742670),(1077,4612208486017848016928),(1078,113813212446865),(1079,8855419053354955046941),(1081,119311441690777),(1082,62128313196576),(1083,544997683224838176),(1084,1103481976277581939),(1085,66196436765362097083383839),(1087,1292601818639695904),(1088,4169378535258544529440),(1089,1441214006924009504),(1090,1585329197147217937),(1091,563016479982411808),(1092,2332729671694228797330017707311114),(1093,3394610785512663367712),(1094,75262532168530987465097330),(1095,9298140883638609731611),(1096,109413756493959),(1097,1080983767806247005),(1098,1080950781651853342),(1100,846779546565034098),(1101,12282380345),(1102,544997683157721120),(1103,9150666051479267770566),(1104,571994192503022884788084400151),(1105,1080977172481056822),(1107,270366),(1108,1032495794575179479080858001434),(1109,103366957998188231465033759),(1110,33),(1111,102816619380850),(1113,8855473096551423475744),(1114,1878120897555611674),(1115,12618090908207934595091),(1116,123623216985036756824997898),(1119,10551893412126692392977),(1120,1044962120431952007),(1121,132502560841774),(1122,8043712770668483002454),(1123,1396182408629731366),(1124,9298276030116445962354),(1125,1441214007192518703),(1126,1121516718168154226),(1129,2629947),(1130,1441220604195176480),(1131,37782363281644284111224857),(1132,1044962122311065775),(1133,9150666024530091565088),(1134,6936818045462168944774),(1135,8523382168583667310797),(1136,1135020366264647741),(1137,1585335794418778144),(1138,123323420500377217538449437),(1139,3514721),(1141,14430101702),(1143,517946396431958042),(1145,102814874558598),(1146,3383643),(1148,1017931725836279922),(1149,9150566931046450462752),(1150,10671562768),(1151,1139531116141191322),(1152,508952942817476657),(1153,3481903),(1154,1245217),(1155,2629943),(1156,1855545174051389472),(1157,11806461172968749006865),(1160,986406529451647123),(1161,1117010367546597430),(1162,1544801198816288800),(1163,3416445),(1164,102815008776326),(1165,12322785372643577421855),(1168,14698373279),(1169,120411020517523),(1170,986403780940742794),(1171,12550660235),(1172,202317723697169),(1174,837756952133451792),(1175,4169374036606920884256),(1176,842273747645841542),(1177,120407261962374),(1178,6125540257300004097690147737665578),(1179,1044962120432017583),(1180,127005875364010),(1181,138550948626493),(1183,1139531114798792861),(1184,16912711741),(1185,114363102224523),(1186,972895731240788172),(1187,8043618171435868438560),(1188,1035948325248549011),(1189,972895723186774042),(1190,102816686727315),(1192,127007553347719),(1193,1441214007192444960),(1194,846816880043695580120248672326),(1195,119860660584586),(1196,87421711761561),(1198,4612208486565724749856),(1199,37481165033591828967514144),(1200,14429134919),(1201,13893156945),(1202,102816753819802),(1204,1121528256127279163),(1205,842270998531358858),(1206,61479310120983581738149375614789238824),(1208,16643465271),(1209,43435876941838),(1210,13651153631026661179442),(1211,102266326794378),(1212,136349642858551),(1213,63779392602162),(1214,132505379938511),(1215,32438747373585),(1216,990912328639144083),(1217,968387732693991562),(1218,12685009069),(1219,63140865328790318081152537017725624367),(1220,130872971837425347853549585),(1222,11812552750),(1224,132505044328583),(1225,132506587684998),(1226,1441218405239021600),(1227,7932942225992777457819),(1228,7416487435123968778406),(1230,47834259308566),(1231,13872514559911175979064),(1232,1135043459901522009),(1234,1035927981262946350),(1235,121510464995532),(1237,247724370401951767),(1238,118211594543239),(1239,136351858401432),(1240,13872496542762007986201),(1241,1121523315238363340),(1242,9150580471538992431218),(1243,8855364963430383935519),(1244,1135043461982617789),(1245,2250764014361141116938),(1247,9298140866595441303584),(1248,74962256181103973447884832),(1249,355810761995714591),(1250,224858516987944),(1251,14430126281),(1252,118210050646062),(1253,517964540790104090),(1255,12765664862997775466522),(1256,68725584314442),(1257,1441220603993653277),(1258,132503030800430),(1259,9150512849917301080096),(1260,986391685037965471),(1261,3246987262537337356310),(1262,4612194976317403725873),(1263,10671595665),(1264,127008023134415),(1265,2878034390303264292870),(1266,10671562897),(1267,1558330689396105298),(1268,68725584363552),(1270,1085494518957400233),(1271,1585333594590093344),(1273,9150404799263056519191),(1274,1044962122311065646),(1275,132503232192558),(1276,1585314902959194137),(1277,1441220608355901472),(1278,14430101639),(1279,10671570977),(1280,3758489632),(1281,10551749296938616569873),(1284,360331405596942367),(1285,95659659354129),(1287,1040455772629491847),(1288,30789479899153),(1289,37783396492987539942473760),(1291,91284893901607603404111910),(1292,68723436552224),(1293,6125438744705404038538038238920710),(1294,11843201539279130247199),(1295,6125540256393235927987932551790632),(1296,120407194837145),(1297,1873559573567758368),(1298,11806425144171730042905),(1299,927825094242844729),(1300,4612208486565456117789),(1301,1441218403963764753),(1302,981886983818403975),(1303,10671595673),(1304,9298086840444423700512),(1308,4026990624),(1309,68724845707293),(1310,11408908334),(1311,8080367507011749019670),(1312,4464634533977860276256),(1313,12027736552154121953286),(1316,522480784801194034),(1318,1819522973028483112),(1319,138546586230899),(1320,96768365748270),(1321,1040451924674601105),(1322,299598718618664612030943739919),(1323,96723363809133163582980128),(1324,130305953980587),(1326,1585329197415661585),(1327,62126433763345),(1328,34456525915544702910005271),(1329,34456636623030742931537938),(1331,9150666051479267565734),(1332,127005338452103),(1333,1445722004530806822),(1334,127008090284167),(1336,224306345467980),(1337,8855364992571938832399),(1339,8523377664983972331635),(1342,101167351947411),(1343,127558852821063),(1345,104580127104908851625443387),(1346,3383355),(1348,48383880814624),(1349,117657945710681),(1351,1116994974383554617),(1354,121510733349021),(1355,1085494515534741673),(1360,1441184319908610073),(1361,1121523315976560841),(1362,8560329705974532849870),(1366,114852565058365539849044017),(1370,136901614297260),(1372,11409866798),(1374,1441184319573041169),(1380,1044962122311327951),(1384,569517707961641409315949715604),(1386,76473708738656327737770163),(1387,14020088512500852293692),(1388,224857711607857),(1390,11140997169),(1392,121510599155912),(1393,127006881923177),(1395,119859249930267),(1398,119854485659731),(1401,3506223),(1404,990912328840200339),(1405,1040455772629557383),(1406,1044962121035858055),(1408,1040449725315375251),(1413,1080977165501472815),(1417,1135009920837574749),(1419,702640715096104976),(1420,124806382346375),(1421,118761685901447),(1424,6973711533054328791094),(1425,36573289906100810423828520),(1427,1842004685268148230),(1429,213308745850927),(1430,1824007878944710662),(1432,222104838873135),(1433,8855401038960740999249),(1437,1085494518957334697),(1440,6789217058629136621704),(1442,97318390079534),(1443,103366643761299),(1444,102266326794375),(1445,1040448076048335047),(1447,1139531116342476954),(1449,1121523865061097589),(1450,828762946549137454),(1451,34456525938062699905761286),(1452,12987642854858214481952),(1456,1117024661197946937),(1457,127005942538415),(1460,9150512881256066572303),(1461,58491792246669185672391099458015961114),(1463,11437499272096421175334),(1464,13651396827605965365330),(1465,76472638732920062094139546),(1466,14430101705),(1467,11806479223651947700256),(1470,5111761497233135994671016010055696),(1471,1859699),(1473,8523224525001301680266),(1474,23575750664013640577925126),(1476,8855274911783164182555),(1477,614090803521155593098198638624),(1478,1135026966689980494),(1485,968389381022015641),(1486,986399381686542483),(1488,8523413693231168536710),(1489,842274846889312426),(1490,101716571013289),(1491,12618036865563303231567),(1492,1657437920154157104),(1493,8855473096552094556231),(1495,1080966170586767418),(1497,136901614207129),(1498,131955220938833),(1499,138548934844507),(1500,138553096110173),(1502,10552501480548282400794),(1503,102815948431406),(1504,1116978479696125980),(1505,1117012564556595289),(1506,927827290380279867),(1511,132503634411578),(1513,5111736710019457214804648511569964),(1515,702645112874147868),(1516,98967926169768),(1521,127005405601927),(1526,1117024664621359272),(1527,1135026963468754974),(1528,1121523315976298665),(1531,37481017459626041728663592),(1534,9150548930945954291766),(1536,136353804386393),(1537,824250002012627091),(1538,963883580156223566),(1539,14362542169),(1541,119860660609162),(1542,1135022565288525917),(1543,10604380193),(1545,27504981078318701862936582),(1548,128105185640494),(1552,14698143878),(1563,101167351980179),(1565,1022437525493801114),(1566,9298122849998177460310),(1573,842273747646120104),(1574,7859263338288086687922),(1576,13872496542763753201720),(1578,990912328102273181),(1585,846779546565165203),(1586,1040432681274720431),(1588,1139513522210095258),(1590,846779546028318867),(1601,126447528566823),(1604,118761685672083),(1605,11409891374),(1612,224308761436232),(1613,1040432681274458250),(1614,127005875372207),(1617,102816485187731),(1621,12987070839973459787793),(1626,1751932692720738310),(1627,1396207701826396210),(1628,1751930493697449994),(1643,101167352111273),(1644,1116992773615460380),(1645,16643727447),(1646,1135043460169924701),(1647,9298276030114096889970),(1650,13651113095329869389874),(1653,12214804537),(1656,102816619585650),(1657,1918682085887265816582),(1658,100617260425262),(1659,11812519982),(1662,96768433111086),(1667,61960805954529962487791622),(1668,842267148361449518),(1670,102815948292142),(1671,113252852031503),(1674,10552357313124948500494),(1685,28110329535427095589879837),(1688,2914855805465093472273),(1689,1116992772810154000),(1691,1135026962529230864),(1698,36573437462030755052249117),(1703,36573105438660073932415033),(1705,117651435413527),(1706,8043744286519219970071),(1707,7600896314764337471503),(1709,1022417731935420554),(1717,10470162465),(1718,16106528815),(1722,16107814993),(1724,1117005969499996217),(1725,9187437916593795080345),(1728,16913219677),(1731,10604445729),(1734,1116994972370542650),(1736,1135043455740772441),(1737,1135043456009175133),(1738,1135020366264770638),(1740,9150666051479267893455),(1742,1035911484024758359),(1743,8486470663288825249975),(1749,127008090284239),(1752,1040450825364340943),(1753,1035937327380496551),(1758,1117024663345430617),(1759,1117010367815032890),(1766,1302561),(1776,14093852761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23211bcb1b00ed 0x1ffa146c7470446 0x15d42848b730432 0x13046df84150be6) (w 0x2024407880d0eda 0x201427987190c8a 0xaf6110801b101e 0x11c420a85230b49)) (q (w 0x1624505843e85b3 0x1be45d38169072a 0x140c45c87fd089e 0x14241f98163019a) (w 0x268406a8525147e 0x1c6407782d9104a 0x14bc383868d09e6 0x19143e488410b52))) (q (q (w 0xaf442380fd01e6 0x6c1108ae701de 0x130432d87ba85b3 0x14243e2841d0432) (w 0x11c420a8103169e 0xbaa17ec4f30e32 0x7f45b04309839a 0xbfc00e87e70612)) (q (w 0x147c24784f505de 0x140c2278169076e 0xfcc0b180cd0196 0x3542928a3f0a12) (w 0x13b417e8825098e 0x13cc38c86cb01e6 0x1aac29787070d1a 0x3bc15e884709ee)))) (q (q (q (w 0xb6400d822115ce 0x1db43d289a0803b 0xb6400e884f1082 0x88400d8ae7108e) (w 0xbbc184401d81de 0x5a606682a281e7 0x1ffc402820f1019 0x202427987410e32)) (q (w 0x130411b42a3979e 0x202440282a30eda 0x209211bc80d179e 0x201411b82a392be) (w 0x8de4068bcf1012 0x99413082bf17ed 0x18fc51c87710ea6 0x202411b87ed151e))) (q (q (w 0x8842798759179e 0x8de00d8805101a 0xb6621e82670cc5 0x94217ec491102d) (w 0xf12190c309039a 0x1f94190432385de 0x88417e87e70ab6 0xbf600e88470036)) (q (w 0x734190829905d9 0x20c426b87f885db 0x1fd41ed882c8643 0x1d0438c8321041e) (w 0x134424c432189e6 0x1a9c51c8a01099a 0x20544098d790eda 0xc862a783211032))))) (q (q (q (q (w 0xc82192c4e91049 0x1914110801b05fa 0xbf600e8237108e 0x210a190c9fd00ed) (w 0x31426380870eda 0x16243f38321104a 0x191417e854f05aa 0x6c1108237108e)) (q (w 0xd1452a4087803a 0xc863a3808d0686 0x100c1ff819b081d 0x1f043d483410802) (w 0x2f44ca87430bb6 0x5743fa878d037a 0x1b620dec4f30d96 0x158c3b684cd09a2))) (q (q (w 0xe3c1c883ed037a 0x13e43968b7511d6 0x178442184f30282 0x211c32282210ab6) (w 0x21c2a782fd046e 0x1fe20a0c01d0036 0x20942dd84c703fa 0x211c32282210282)) (q (w 0x21c297868d003a 0x1f9a043c8490036 0x20340ae8d5705da 0x6f64d6800a8283) (w 0xa8c0048471050a 0x59c32288090282 0x201415e852f0d1a 0x7400d880d101e)))) (q (q (q (w 0x13d20a0c221010e 0x179c4238d9f05de 0x1d74260855b0ede 0x1d1402581bd08e2) (w 0x11c43d289c7050a 0x22cc3b68a72837b 0x59c423827505da 0x574322852f0d1a)) (q (w 0x9d623487e6846f 0x11a43f383211085 0x156c41188470996 0x6f441280c5046e) (w 0x14bc2a7868d02ce 0x6c0a088490c8a 0x506043801d0442 0x14bc34680d70649))) (q (q (w 0x8840438141003a 0xc8c51c401d8036 0x3467987e6810f 0xbbc17f80770612) (w 0x3e441a8a191472 0x21c1a4810101fa 0x7400d88070692 0x27a4260894a81f3)) (q (w 0x3e42c340fd8a1e 0x232207cc01d0c4e 0x2cc43da41418ab6 0x27ec03287270c96) (w 0x1f9a0dec4f30d96 0xd2451c846101e6 0x774423882509da 0x7440380f90442)))))) (q (q (q (q (q (w 0x11c4313814081e7 0x31415882728283 0x153c31c869103c6 0x5044128a191472) (w 0xb54403834901e6 0x3e400e82210036 0x106c04c867c81e7 0x6c06b41418966)) (q (w 0x35e079822101f2 0xd4c04c82f914c5 0x13e451c84b30cc2 0x7406b8825019a) (w 0x6c402880d0442 0x3e60798a8f0fda 0x3e406b87911049 0x1fda06bc0f30fda))) (q (q (w 0x13cc365884716ee 0x7600e80f301ae 0x251206bc68302cd 0x61400e40f390e6) (w 0xe0c1f98714803b 0x616323801c81f3 0xe020eec6430039 0x2ebc3ff41e384ca)) (q (w 0x8de1dc84168443 0x40421880d3109d 0x34e2b28221102e 0x2122080c2f303c5) (w 0x20bc32180d30632 0xa5a069c01d030a 0x3f440f41e38616 0x9ce07e884884cb)))) (q (q (q (w 0x14a45c480d70f89 0x16c206bc15d0a12 0x142454a82191276 0xa5e038874a850b) (w 0xa1449c804d0dd5 0x163c0e788331086 0x61442142a3803a 0xac421882968563)) (q (w 0x34c2bc82a30fce 0x246a14bc1dd030a 0x96c0ef86f514fe 0x1f9c03888430862) (w 0x61414b8b7f11b2 0x32c5938104852f 0x41642782a900ba 0x1f9a14bc297102d))) (q (q (w 0x1f1414a884f006e 0x190c2388407050a 0x137c3f04037803a 0x132142c3890716) (w 0x21a403887e7039e 0x191c01b87371086 0xde00e828508e2 0x319414c8bd91271)) (q (w 0xa162c88621193a 0xa1449b8b490761 0x102c4214285839e 0xa8e3f38071052b) (w 0xdc00e8647050a 0xde0698807052e 0x45455a8c3b18c9 0x24e41278977044e))))) (q (q (q (q (w 0x1360e78537009a 0x2364026827107b1 0xa8c2c7838b0712 0x7432381dd006e) (w 0xde40b80d3052e 0xd241548163010d 0x29c4020404d9082 0x4561878cd68083)) (q (w 0x1bcc42184310621 0x32d404341cf8a5e 0x86442783490c66 0x13cc3b387190d96) (w 0x134c4ee8a18844f 0x54c3d588491542 0x1b2c42188750982 0x73c036822709e6))) (q (q (w 0x614403894903ba 0x54e00e80d3006e 0x14bc37983130835 0x73c321804c839f) (w 0x2c9c02041dd9076 0x25cc20d81670196 0x47a113c52f0d1a 0x5dc0208133085a)) (q (w 0x1c1c1cc88b702ba 0x239408f415d8a5e 0x13cc38c815d0862 0x174020411f8732) (w 0x1b4033865d023e 0x1c641cc88b7044e 0x774297870709e6 0x6144038153104a)))) (q (q (q (w 0xdc06984ed003a 0x156c2ee4041902e 0x1b6260875c80cf 0x1b443a411f93b6) (w 0x1e94077808680db 0x1b4404884f0692 0x191c01b847100ce 0x19e00e80d30082)) (q (w 0x1544062853314e1 0x118c169887482a7 0x201440482210732 0x14bc37984f30e32) (w 0xf5406b850482bb 0x59c2c080ef020a 0x1a342798719039e 0x21a06bc52f0de6))) (q (q (w 0x20ec231816312d2 0x54c2314105803a 0x864321804d0732 0x35c082843110ea) (w 0x1bcc033882502ba 0x13b4279852f0e32 0x34c0208647006e 0x153a01bc817003a)) (q (w 0xa1c42440418282 0x1d042da8664809b 0x235c1c3406789e6 0x238c2b240d38912) (w 0x258c2c640d782de 0x242453841058ef2 0x6bc57187ca8283 0x576576899c82a7))))))) (q (q (q (q (q (q (w 0x326410c8a5d00e5 0x1ce329865d0ce2 0x3e621a80f90bad 0x5be41680fd1081) (w 0xb820bbc4d10959 0x6dc03582e316ae 0x85435241858072 0x58c1b78695007e)) (q (w 0x3e20e7c0c30192 0x59207cc4f30e82 0x19a435c814f030a 0x616250859282cb) (w 0x239c20e85250fa1 0x17a414841dd8a5e 0x203c6558808842b 0x1d8a113c8030f0a))) (q (q (w 0x93e21585090f26 0x237c1ef84050e6d 0xa164f28bb484e3 0x10c410c8399016d) (w 0x175a05bc4c50986 0x213a143c3c917de 0x337426380d710ea 0x1a5a06bc2a5171a)) (q (w 0x5dc3b684cd01f2 0xa466c6894681f3 0xa5e2608dab10c9 0x203c3dc8d8d0fbd) (w 0x1ffc6c6818e8547 0x1eea152c7a10f0a 0x1e643be8bc1031e 0x364428e86a8831f)))) (q (q (q (w 0x30020c7ca31031e 0x7443f34297852e 0x70e0e187e683a3 0x1f9a154c8c10fcd) (w 0x7143f3420d841a 0x9b613687e6838b 0x1f9a123c2470fcd 0x2c643f342b1930a)) (q (w 0xb4e38187e6857b 0x1f9a176cba50fcd 0x2d8c3f3407f80fe 0xbf663687e685f3) (w 0x1eba184cba30fcd 0x2cec3f3430f8472 0xc4e11c85f68623 0x1f9a190c8dd0fcd))) (q (q (w 0x12ec3f3413d827a 0xcb65f887e6864b 0x1f9a1a6c23912d5 0x2f8c3f3436988b2) (w 0xdb61cd87e686d7 0x1d5a1bbc2391b65 0x3743f343838472 0xe1e2d187e681bb)) (q (w 0x1f9a1c4ca970fcd 0x18ec3f3439594d2 0xe9626c87e68737 0x154a06fc0df0fcd) (w 0x8e40ea43a78472 0x8e612e87e683ab 0x1f9a116c22d0fcd 0x3a43f3407d80fa))))) (q (q (q (q (w 0x97641e87e681d3 0x1f9a098c1310fcd 0x22843f341cd839a 0xef653387e6876f) (w 0x1f9a1e0ca0f0fcd 0x7643f3426b84d6 0x93612687e683b3 0x1f9a1e2c5c30fcd)) (q (w 0x9bc3f343c99022 0xf4e2e687e684df 0x1f9a128c2510fcd 0xb043f3416b82d6) (w 0x14602887e68583 0x1f9a08ac1150fcd 0x1d8430a402d805a 0x54e1c8815287b7))) (q (q (w 0x164a1eec3950015 0x9fc2f3832b089e 0x2a2c25a89b10182 0x1c1c2798759104a) (w 0x1a62060c7ab0a5e 0x15ec27c80f90e5a 0x1ee03d80f281f3 0x286a1f0c9df0f19)) (q (w 0x6dc17180c7019e 0x1d7c01d89ba818f 0x174a067c8050d2a 0x33c1448345018e) (w 0x1d1c080808d056e 0x1aac27986cb04b6 0x13e43a784f70d72 0x81404a83cc818f)))) (q (q (q (w 0xb8401d8013042e 0x1a543af8b6f05ba 0xd0c0d8403b836e 0x2014144834516de) (w 0xee12d88cb0076 0x159c4bd857916a5 0x12f425c8391089e 0x209427184f90e5a)) (q (w 0x31c3d981b7019f 0x190451282ef1082 0x13cc3658607011a 0x241c1b841b18512) (w 0x1d9442e43cd86fa 0x1f6c26387d887c7 0xfde382883487cb 0x2dbc1a283430b09))) (q (q (w 0x13dc35c8a391402 0x112421343f98512 0xdfc4c3820a87ff 0x101636587190ece) (w 0x1c8a207c25b0b65 0x96c033441789ce 0x10b640487ff0442 0x25b200fc01f1031)) (q (w 0x2343a3810105e2 0x1bb411b86e08877 0x10fe00e87d6846f 0x344403804d0c86) (w 0x3bc08686da8897 0x3bc0b9445382e6 0x114c11c820111de 0x83c41c445385aa)))))) (q (q (q (q (q (w 0x1c644218847102e 0x189c107c4f30e82 0x112c403845308b3 0x3734403804d0c86) (w 0x2654423444b8896 0x229a229c4f30d96 0xbbc0674461803a 0xec3d580c7036e)) (q (w 0x13cc36588431072 0x201c3a782890d72 0x13dc35584f90896 0x1c7c51288470c0e) (w 0x112c27986cb1086 0x14e201dc8ad0c4e 0x1b2c16a88430362 0x201c01d844b09e6))) (q (q (w 0x28bc3e3403b915a 0x114c4bc8139068e 0xfe417b82d50036 0xec40386430abe) (w 0x134403401b915a 0x1b1200dc8ad0036 0xb54026c84304b6 0x210a063c4f30d96)) (q (w 0xa2427986cb0876 0x31c30384f90e9e 0x6c01d86270abe 0x14b4424401b900e) (w 0x22b4403801b1086 0xea413489b28037 0x31e6d88daa8077 0x21da067c0c31435)))) (q (q (q (w 0x28bc4ef877b09aa 0x18fc39082670f86 0x211c27986cb05ee 0x22b4421843f100e) (w 0xa2626088848363 0x6c21fcc4e31b55 0x11ac253443b8c86 0x294c2e5852309ca)) (q (w 0x114e21d88488897 0x20e40dd83970acd 0x80c140859b0b56 0x14c13082350a2a) (w 0x13e439684f70cce 0xbcc17883491432 0x80e27986cb11aa 0x1ca441c82d70ab1))) (q (q (w 0x8d456c83270b56 0x1cb427b86670406 0xbc41a48a1909f2 0x210c27986cb11aa) (w 0x181c403801b08a6 0x8dc40b42038362 0x1eac3c7858d0896 0x14642d68d810f86)) (q (w 0x2b6428e85150a1e 0x181c0298a5f046a 0xd2429786f31432 0x152c51c82f11086) (w 0x80c0d8843b0036 0x6e40384530692 0x10ec40380431085 0x10c403401b8036))))) (q (q (q (q (w 0x6e456801a8087 0x6a0a9c15306c9 0xb5429c41b18c8a 0x6c60d884f30d96) (w 0xb841a7825714c1 0x1b2c1be8a0105ba 0x80e27b86b909e6 0x22b400d86470361)) (q (w 0xbec0a983168037 0x14bc38384f70d72 0x6c64e2848282a7 0x1b3a11ac1d115f9) (w 0x6c3fb4237952a 0x98413a80a284c3 0xb5e2f782608503 0xbee32182818502))) (q (q (w 0xc5e42189bf1091 0xbbc07783370a05 0x14c46a80870a12 0x212427986cb0692) (w 0x4400488430016 0x98417d8807062e 0x50444240878502 0x50638c879704ce)) (q (w 0x6e2043c8ad010d 0x21c323826104ea 0x277c516408785ae 0x1904146426782e6) (w 0x1d0440388431072 0x229c043884709e6 0x2dac0c5401d803a 0x1bf4390851101ee)))) (q (q (q (w 0x14bc4738685068e 0x1f1c0c5c4f30d96 0xa060dc826084eb 0x9640c481950f8d) (w 0x3544fc87950f62 0x14bc473842b0892 0x2124322801c8313 0x109c011885f0692)) (q (w 0x199c0b888250312 0x1b2c0b980ef09ee 0x27f4403808709e6 0xa04130801d087e) (w 0xfd42d0401d88c2 0x173c305840f0cea 0xc7c394873d0aae 0x1aac3a78a1f0cbe))) (q (q (w 0xd1418186cb0e82 0x13cc27b84f90686 0x62612d8747011a 0x24b2140c34908a1) (w 0x2342c6812b087a 0x7404388090326 0x17ec3374193887e 0x984004801d087e)) (q (w 0x20942aa882e851b 0x2dfc2af84111b32 0xbee00e8409051a 0x19146c082811091) (w 0xa3417d8409100e 0x1632140c847003a 0xa0400481dd049e 0x93e00e8409087e)))))))) (q (q (q (q (q (q (q (w 0x75e23b81d70f25 0x353a127c24f108d 0x5dc49787470a16 0x16341f98843105e) (w 0x93c043819303ba 0x7720c9c01d0812 0x740c986451b02 0x762308847049e)) (q (w 0x10c04341938c86 0x8c2021c8430326 0x2d2a043c88902c6 0x13e3a18427009e) (w 0x7432380d10085 0x1fe432087fc8327 0xa7a0eec01b0fda 0x191c021423188ea))) (q (q (w 0x760c98dcd003a 0xda021c4890a3d 0xde3eb8261003a 0x146130841300a1) (w 0x30145c68a211b29 0x1f045178d9c8327 0x212418c8a3b016e 0x1c642c685d70326)) (q (w 0x64e29786f309e6 0x14c5c681971b29 0x10c41108bb5103e 0x5ca029c037003a) (w 0x1fa461083b3014e 0x98401b802d003a 0x20cc31184b8832f 0x65c0e582f913ea)))) (q (q (q (w 0x65e5bf805104c2 0x64a110c01d102d 0x8b411084310c86 0x745bf8197104a) (w 0x1461308051006e 0x1bbc0e58c210765 0x210a0cbc01d005a 0x25d4111405180a2)) (q (w 0x12f426082791166 0x1d1c6cf8377089e 0x226c13f84f90e9e 0xbbc17584f30e82) (w 0x10c45e24223811a 0x42442380b30306 0xab40d482231936 0xbbc44d817314fa))) (q (q (w 0x98400e808d0e8e 0x24ea0c1c051006e 0xddc321851b021a 0x4245e242238352) (w 0x157c64d842d07ae 0x8fc15682170446 0xba40b981af014a 0x2343a382ef05d6)) (q (w 0x13cc27b86ab04b6 0xdc130801d00a2 0x108a052c1830c0e 0x2a0c3ff41838172) (w 0x239c25c8219089e 0x1b2c36984c111ea 0x2ee449d8953086e 0x2e2a111c25b003a))))) (q (q (q (q (w 0x7402889d7050a 0x93e0528825006e 0x36fc26483450d75 0x2cc33a81e9056e) (w 0x10c4046874710ea 0x294412801b049e 0x20720f4c05104b6 0x7400d87ff0312)) (q (w 0x96c05980668313 0x157c0c4824f8862 0xc1a0c4c05103d2 0x19c538857d0d7a) (w 0x10c443a867513f2 0x2343a382b71212 0x884033c25b09e6 0x6243038af311ce))) (q (q (w 0x14400d80a5104a 0x84417640519086 0xa6403f89af0636 0x140b98cf516aa) (w 0x1fe2f783bb0146 0x190c5dc89df044d 0x1443ff821900da 0x742798719006e)) (q (w 0x1c2435f8cf4814b 0x6262388d9f0fd2 0x1fa422789e702e5 0x7a410c881283d3) (w 0x2ee422e871111ce 0x5cc3ce85c901de 0xdf20f4c01d0016 0xd24177832911a6)))) (q (q (q (w 0x21245aa80ef04fe 0x7a4002817319ea 0xeec0c48643100e 0x144130807f003a) (w 0x1fe13085ef006e 0x15ec3d582d911f9 0x20e442384310962 0x2d54177801d102e)) (q (w 0xdc0518005000e 0x21d4513418984c2 0x6220f4ca0104f2 0x14c0c9418985ae) (w 0x624321801d104a 0x9842f7803700fe 0xbbc1158b8a80a7 0x1d746cf8b9b0982))) (q (q (w 0x13040f4407f88e2 0x224451684bd032a 0x234177817302e2 0x14c12d8037003a) (w 0x14413080a300fe 0x1fe00e8053006e 0x11c46cf855b0e11 0x262400f4189803a)) (q (w 0x277c5be80a509ee 0x74052c6430446 0x144130807f0312 0x1fe029825b006e) (w 0x2a240ee86431225 0x7400d87ed1146 0xaa0c4c07f00a6 0x131c2bd89e5176a)))))) (q (q (q (q (q (w 0x64e40e8b8b102a 0x2004402857b0055 0x27945b4402b901a 0x60c54484c71802) (w 0x93c218825b0732 0x14c0c984310056 0x62403f8825003a 0x190c00f402b806e)) (q (w 0x19a00fc01d0ffe 0x19e00d8af311ce 0x20940158607003e 0x193a00fc05300fe) (w 0xae02982210862 0x96c130811b0149 0x7402980370056 0x19a00fc051003e))) (q (q (w 0x209401582210c0e 0x7e4218053003e 0x1c82015c1991265 0x1df41a380f70646) (w 0x61c3d540378f16 0xecc01186ee80a3 0x14e00e83830a36 0x7c6e680d1003d)) (q (w 0x19e0e6816a803f 0x1fe21f8647003d 0x7a052c05d0159 0x18dc61040ad8c8a) (w 0xb40dc40f799ee 0x4360868172805b 0x46e00e87190ee5 0x205c3c7843301a9)))) (q (q (q (w 0x6264128187908e 0x1f0a016c02d04c1 0x1b2c4ef880700a2 0x1464f2884709e6) (w 0x90c2c682ff004d 0x10cc3b28a2b0482 0x1ffc3c2806304b2 0x1b2c5798673003a)) (q (w 0x9e27b86ab09e6 0x64e3c7897f0f85 0x7763c3897f0f75 0x7415a8a210549) (w 0x7a4086819283d3 0xb40288847015a 0x99c0dc405180fe 0x20940c382610327))) (q (q (w 0xb4130805100a6 0xc6a016c07f003a 0x12e41608c0301c2 0x8b40cb82f91066) (w 0x9840e58b7f13da 0x7c016807f003a 0x6642f18b8280a3 0xd2c17783050f66)) (q (w 0x2f5c51c40539472 0xf9c280405380a6 0x248c2398543134e 0x7409685e30016) (w 0x364a096c07f0056 0x3004151841d00a6 0x7bc49d802b025a 0x1fc13085fb0c8a))))) (q (q (q (q (w 0x10a015c01f005a 0x2af42c685d713de 0x1b2c38c89731432 0x2a1403182590866) (w 0x1fb43f787fb0f06 0x308200dc01d0036 0x1fc276801b0bf6 0x6e01680510056)) (q (w 0x2f02015c9e50521 0x4d2021cbc30316 0x1c8420e85d7111e 0x2ee449d86fd0696) (w 0x1b2c00f86450f86 0x7bc01584f30d02 0x6c130802d0bf6 0x9d441a405380fe))) (q (q (w 0x7bc0158053025b 0x6c130807f0bf6 0x191408d4053805a 0x41c005810912b2) (w 0xb413085fb003e 0x6c279805300fe 0x203426a8026805b 0x9642198182804f)) (q (w 0x12f401b839100c6 0x13cc36584c7104a 0x82401381dd0982 0x9c0968037803a) (w 0x14400e802d0412 0x6e02982610036 0x9e27986cb07c5 0x207a00dc8ad0035)))) (q (q (q (w 0x6a016c7bb0fbe 0x107200dc01f0c8e 0xd1c37e8a391a8a 0x14e086807e80a3) (w 0x2e6c186854307b1 0x9843ae84711b3e 0x18e00d801d00fe 0x3da028c05117ad)) (q (w 0x1fc130866504a6 0x3de02980ad1276 0x107421780511b25 0x30040958441005a) (w 0x209400e853b13ca 0x24ec51c84f30e32 0x14c03f80ad01ee 0x28bc08d405180c6))) (q (q (w 0x14405689df09e6 0xdc423406380fe 0x1dc5168172806f 0x130425c844f0b8a) (w 0x1c4400e81930412 0x98402880630a5e 0x99c0c3406380fe 0x1fc00e882500ee)) (q (w 0x211c031826100a2 0x1fc13381ee803b 0xbbc2f18c9a80a3 0x14c49d81d71472) (w 0x7c00e801b0c8a 0x7200dc07f04c2 0x46a029c2610bde 0x9c3c2406389e6))))))) (q (q (q (q (q (q (w 0x4245c182ef0eca 0x14c0318959032a 0x6c00f864500a2 0x76130801d00fe) (w 0x107401589e50085 0x191400e8bb9006e 0x6c03f8261003e 0x7c32388ad00a6)) (q (w 0x18f200ec31d0037 0x40c47f86c909fa 0x45c1b0893f0a52 0x130425e401f8036) (w 0xcec4308509083a 0x3cc15c8a390682 0x6c47f857516e6 0x2bc3a18088804f))) (q (q (w 0xae4528802f1a12 0xe7c0d6825305de 0xd6c19786651472 0xae00d8bbf0682) (w 0x260401bc5090599 0x18f2021c01b0152 0x20940218879006e 0x9c015801b0676)) (q (w 0x1c6447f84fd00b6 0x7c1068bbf09e6 0x13a41f240278036 0x48c00589fd104a) (w 0x19a4106802701de 0x9e421801b09ee 0x14a40818a5915a9 0x45c1b0824b127e)))) (q (q (q (w 0x9c107402b8036 0x7c01540278c4e 0x1e200fc027017e 0x2fc27986cb19d6) (w 0x7c3368027908e 0x25c44cf401f8036 0x1fdc42388490a0e 0x7c015c4f30eb2)) (q (w 0xb4c2e38924803f 0xde00d82c3067e 0x12da021c643003d 0x11cc1ef8a9509b6) (w 0x27f468489110d86 0x66c07540518036 0x18ac49440318062 0x202c3c7866514ba))) (q (q (w 0x14e27987410e32 0x66c0188d7b071d 0x301c1e18bb307be 0x209406681bf0982) (w 0x1fdc5df811700a2 0x2ab2018c01b0fae 0x1f0c3328a3b0a3a 0x212402980311282)) (q (w 0x7c27987671086 0x6a018c8ad0086 0xa7400d40438536 0x16e1ac801a80a3) (w 0x6a031c5970035 0x48c00d407f824a 0x3ce08b801a815b 0x6a07bc1210035))))) (q (q (q (q (w 0xcd400d4103823a 0x426198801a820f 0x6a086c1130035 0x46400d410b8216) (w 0x43e087801a8227 0x6a08bc3390035 0xcec00d4119867a 0x4761b0801a8237)) (q (w 0x812090c33f0035 0x741494123803a 0x4ae00e828e824b 0x6a096ccf10035) (w 0x83400d4135977e 0x61e153801a8307 0x6a0c5c32f0035 0xccc00d419386ba))) (q (q (w 0x65e48c801a832b 0x6a0ccc94d0035 0x176400d41bf8d8e 0x776349801a83af) (w 0x6a0f4c5df0035 0x260400d41ef9642 0x83624b801a840b 0x6a108cb470035)) (q (w 0xb4c00d42218dee 0x89e34d801a8447 0x6a116c73f0035 0x259400d42419a1a) (w 0x966625801a8497 0x6a130c7490035 0x7450b4267973a 0x9e63bf801a84eb)))) (q (q (q (w 0x6a140cc690035 0x318c00d42858f36 0xa3e17e801a851b 0x6a148c3090035) (w 0x328c00d4293861e 0xa6e3de801a8533 0xd5a14ec8210035 0x74358429f803a)) (q (w 0xa9600e87008547 0x6a0adc15b0035 0xc4c00d42a791e6 0xad6190801a855b) (w 0x6a160c9270035 0x4f400d415f82be 0x5260a4801a827b 0x6a166c3250035))) (q (q (w 0x315400d42d3869a 0xb66425801a85af 0x6a06ec0dd0035 0xe1c00d4045808a) (w 0xbe64cb801a85db 0x6a17dc88d0035 0x13f400d42fd9132 0xc1e361801a860b)) (q (w 0x6a0c8c1910035 0xe9400d43098736 0x5600e8014861b 0x6a06fc0df0035) (w 0x2c4c00d430f915e 0xc5e4ec801a8627 0x6a18dc48b0035 0x7ec00d431d91f2)))))) (q (q (q (q (q (w 0x1f603e801a83f7 0x6a001c01d0005 0x15400d407580ea 0x11e023801a80ab) (w 0x6a041c0830035 0x97400d42c38586 0x4c6098801a84bb 0x6a18fcd090035)) (q (w 0x9ac00d415582aa 0x936126801a84d7 0x6a190c9c90035 0x24c400d416d82da) (w 0x6ae0d5801a8647 0x6a192c3d30035 0x244400d4085810a 0xca6490801a864f))) (q (q (w 0x4fa0bdc01d02f5 0x1c9400d413f803a 0x10600e80408037 0x298a0e7c01d039d) (w 0x740b2432f803a 0x7600e820282cb 0x34c16b839306f5 0x212451d805d0f86)) (q (w 0x86421885090c86 0x20e408083f110ea 0x1fdc42187d7102e 0x13cc38c86cb09da) (w 0x14bc38385310de2 0x22b4018801f0c0e 0x17664581ac8063 0x2692069c0c30fed)))) (q (q (q (w 0x90402e420393fa 0x16ec07782418586 0x80c41282d78fee 0x1f5c01884f70cd2) (w 0x1f0c1af88168407 0x3cc32183319092 0xc043e24333806e 0x3cc1998335909e)) (q (w 0x190c101803701de 0x7e456801f0062 0x20e407c81af15b9 0x1b2c31386c5108e) (w 0x192400f884309e6 0xe3c1d180248063 0x3aa01bc3c307be 0x15740cf87f10c32))) (q (q (w 0x3bc08380f30a9e 0x3e444a860e81f3 0x190c27d803701e6 0x70c0fa826d03e6) (w 0xa6c00589fd14a2 0x156c0188221035a 0xc60c18135003e 0xde20c810706cd)) (q (w 0xf9406681110c09 0x3e641284ed0fee 0x205a0e1c26d14a1 0x26745d58839016e) (w 0x7040778925089e 0x1c6427680cd0b76 0x1bc427b866909e6 0x20943fb87d70a62))))) (q (q (q (q (w 0xc42ad8183006e 0x11c44644031803e 0x10644fe8062806f 0xb5c3eb40b78012) (w 0x2dc41284f70cd2 0x2de018801f0ab6 0x205440e8d7918a1 0x179c279875900da)) (q (w 0x156c421876f0c86 0x1b432180f880db 0x47a036c0b7003e 0x205c3eb80bd0862) (w 0x1e9407788cd0f56 0x156c42187f7006e 0x7e03680b7003e 0x1ae4066824905c5))) (q (q (w 0xd04129837e817b 0x1f5c05e87f681f3 0x464090827f01f2 0x1ff418087b6817b) (w 0x3e42dd82e681f3 0x209405e80ef01e6 0x13dc33484f30d96 0xc405b806d003e)) (q (w 0x27f4023401f915a 0x211a036c0a30063 0x33d4227820f16e2 0x1d3c0518183124a) (w 0x3cc19840b789f2 0x2de4218459016e 0x28c05b812d19e9 0xe02036c01f00da)))) (q (q (q (w 0x13cc3658cfd04a6 0x28c31b8ab8816f 0x6b2036c01f00da 0x4d40d5831f03c6) (w 0x2f600f806d022a 0x2a08fc0ad0015 0x48418480ad19ea 0x3720f1c01f017a)) (q (w 0x8bc51c82ef037e 0x45412c81190682 0x18dc17780b6837f 0x6fc03f832301ba) (w 0x7c03681e3017a 0x8a4423401f915a 0x140c21585090416 0x1b61d58465084e))) (q (q (w 0x1f6c41f88ab1039 0x20942578913098e 0x211c4ca87f6816f 0x46c27986cb0682) (w 0x1f0c18087dc817b 0xbdc51440dd8b76 0x21243e185e90a3a 0x7c32287f7108e)) (q (w 0x78e322801e837f 0x2f40dfc0f3037d 0x26443b5838e83e7 0x170405b41f592fa) (w 0x11dc235800b03ea 0x60c00f844d089e 0x2de2ad81f30832 0x211c42482f71425))))))))) (q (q (q (q (q (q (q (q (w 0x2a410285090fee 0xfec0c68645104a 0xc7c0548267040a 0x2dc0c58107003e) (w 0x140c54a89408153 0xf7c1c7846500da 0x71c1ed406d8786 0x212417b84c70bd2)) (q (w 0x20943eb87f7108e 0x2a44c8864500da 0x1b600f80b7020e 0x25ec3228a4f108d) (w 0x7c0368925089e 0x2dc083827f0306 0xb344fb8a5080db 0x62c036806300a2))) (q (q (w 0x7c0c180b7020e 0x9ac161805c80db 0x2a6036801f037e 0x4841a083ef0619) (w 0x27dc4c640b7822e 0x1b405480b700a2 0x19140ec406d803e 0x22b403640a9858e)) (q (w 0x19a406e80f880db 0x191c03640b789ee 0xc44c9406d803e 0x63601881b881bb) (w 0x37603680dd003d 0x6fe4a48595063d 0xad41a0850d066d 0x24940df847d000e)))) (q (q (q (w 0x73467e41bf8306 0x6fe32381bf108e 0x1914096828519bd 0xd0433241cd8c8e) (w 0x9640f9c11b03b3 0x6fc12985a713aa 0x374456855b039a 0x2a06ec06d003e)) (q (w 0x33d418f41bf8062 0x374056898d020e 0x1d40c741cd80da 0x45a0c7c4f30e32) (w 0x78c1f7818f0682 0x169c16389d504b2 0x6fc07980bf039a 0x1fc056800b0c6e))) (q (q (w 0x1b400f864701ba 0x1d0c2018088803f 0xbc05785db07fa 0xdf40f282ef0572) (w 0xa041a08843035a 0x4d427b86d50236 0x5642238842805f 0xc14200840d10da)) (q (w 0x1c6420e85090c7a 0x322430084c109e6 0xbc0c580430142 0x88c1da831f003e) (w 0x8c4ab402f803e 0xba044ccf700db 0x7c1118089115a 0x32241448d32805f))))) (q (q (q (q (w 0xed40218bd904da 0x2862798719063e 0xb144aa84c115a1 0x1c1d582ab104a) (w 0x4e41a0811b0142 0xe0433282ef16c2 0x14bc38386d50f4e 0xe44605825309ee)) (q (w 0x88c00f802f12ae 0x4742958154805f 0x302c0178175017e 0x9a017c01f0446) (w 0x9e0178119023a 0x1c67b8023040d 0x22b401384588047 0x3d417240278056))) (q (q (w 0x1f5c3f987b703de 0x1b541a0811d132a 0x1bfc0fe402f89ee 0xe441d58825098e) (w 0xbc12689570fae 0x211c421807d0c4e 0x4740e182cc8143 0x2be05f8c0f0262)) (q (w 0x9c057801f0141 0x9e32488ad08b2 0x228c3f983190ff9 0xc7c0538de08143) (w 0x18fc43b82530112 0x210c3fb807d05ee 0x9e013801f108e 0x2be18e89fd063d)))) (q (q (q (w 0x2a013c8ad004d 0xbc1088ab900da 0x7c015884700fa 0x1b455c402b804e) (w 0x1922036c11700c6 0x7c015806d005e 0x22b4013884700fa 0x20ba015c459004f)) (q (w 0xa1c0508847136e 0x22b4013801f0056 0x1c444e78d54804f 0xae412852f0a9e) (w 0x267422b82cb1061 0x34044839104a6 0xe426283b512ae 0x13cc06685450382))) (q (q (w 0xbe3fb84f70cd2 0x19743538a711109 0x31406587f9170a 0x16ec0b3803d1aaa) (w 0x19a4412802b029e 0xae279871909ee 0xf643788750f75 0x274206ec643004d)) (q (w 0x130425c844f13c6 0x212418c89e9086a 0x3ec208841b0192 0x15a4171411d81fe) (w 0x1cc1ea81bb13a2 0xc642158439084a 0x58c4ab83911092 0x13dc35c807d023a)))))) (q (q (q (q (q (w 0x14c439784f30e32 0x1ce41780ff01f6 0x1fda08ecc890235 0x9cc421883900e6) (w 0xbc0154073905e 0x1f42088073104a 0xae06e801f0fae 0x340e1865d0281)) (q (w 0x16ec07d80ff076a 0x209403e87fd109e 0x20bc27b866909e6 0xfa4683899c805f) (w 0x255c212800d0722 0x16ec07f80cd076a 0x27a421584c50fee 0x19a4417802f0632))) (q (q (w 0x2bc412807d09ee 0x156c1108135035a 0x4a40c9805c805f 0x884120806d06ea) (w 0x1cc01787d680e7 0x7c03e802b0ab6 0xc62013c0dd004e 0x9c424882f1aea)) (q (w 0x9e068801f01ba 0xafc14f402b8c8a 0x128c6f0850f09ea 0x46c0d685c703b6) (w 0x1c6409982a70532 0x18fc10e82f709e6 0x13dc36a89950682 0x255c14c8982805f)))) (q (q (q (w 0x472039c9d5035a 0x1cc044831f054e 0x2ae435a8cb680e7 0x1e408b86cb04fe) (w 0xd04260807305ee 0x25740a587c3104a 0x143c17b86d11482 0x211c41788490bd2)) (q (w 0x9c039c07d04d6 0x3763fb801f0056 0x156c26380af1049 0x22409e40af908e) (w 0x26541c0834104a6 0x4dc39187c30daa 0x22617b882f11c6 0xd0407781090e35))) (q (q (w 0x2bc036824100f2 0x212428782f70112 0x1f400f8847105e 0x191c3fb80dd0056) (w 0x9ac0548c0f004e 0xbc18f406d804e 0x1e441289410046 0x18fc4ca8253038e)) (q (w 0x13dc36a826b05ee 0x1f5c3fb882f108e 0xbe00f802b004e 0x30c0da8125118d) (w 0x274c02089c50d66 0xbdc4ca804913f6 0x204c41a882d106e 0x1c6427b86b90daa))))) (q (q (q (q (w 0x2944166404189e6 0xc7407e800b01de 0x21244f484c7104a 0x1e412983410306) (w 0x156c17b863f132a 0x10442384f70daa 0xac01787d70fee 0x9c323806d003e)) (q (w 0xae0c68027915a 0x13cc38c845916b1 0x1742017c8ad1086 0x275412c4041898e) (w 0x6240418cf50046 0x19c607807700ce 0x9c00f802f108e 0x9744dc40238056))) (q (q (w 0x33d424f800b0292 0x15413084110be2 0x156c0118191025a 0x1992011c027003e) (w 0x1b84480857d138a 0x27440d784550ace 0xc2c1ea839105d6 0x10e40d68425084e)) (q (w 0xaec0ad842b086a 0x360442480530bae 0x13dc36a81151072 0x14c4417872f0ece) (w 0x191c321884309e6 0x7c0138023115a 0x4d40d5831e8057 0x13cc38c8b58805f)))) (q (q (q (w 0xac00f88430c86 0x22b401186470046 0x2ee445a8a228057 0xbc16c808501de) (w 0x1540eb849f089e 0x4b400f855b0eb6 0x191c42181910822 0x7e01380230056)) (q (w 0x2fc67a82a70649 0x454015812d003e 0xca400fc0270046 0x9e28889ca8047) (w 0x272c417402b87ee 0xac322807280a7 0x1f0c07787f7104a 0xc8401181730216))) (q (q (w 0x1ddc40c402b803e 0x131c44e83f71166 0x209432288470fee 0x85442440678642) (w 0x35c2d4882f108e 0x13cc38c882500ce 0x7c011802b0642 0x41c40d402b915a)) (q (w 0x5cc00380678ab6 0x1f411c8321076a 0x1b600f802b0046 0x1eb2039c173003d) (w 0x82446189e5113a 0x211c2978707098e 0x1cc085811300ce 0xac19088250fee))))))) (q (q (q (q (q (q (w 0x22b400f806d0046 0x204c01387ba8057 0x6844ea807480cf 0x20c0b58ab919ee) (w 0x23ec03384311086 0x18dc0b881e9104a 0x42c08181130016 0x634190817301de)) (q (w 0x3734015801f0046 0x19e321802b803e 0x206c19080531049 0x8e408380671772) (w 0x3bc01183210ab6 0x7c03981130216 0x2ed44f28b3280a7 0x190c5dc85d7083a))) (q (q (w 0x8c190802b0c8e 0x14c00f80730216 0x30dc5aa4023915a 0xbbc51e8a0080a7) (w 0x40c0898053005e 0x7c015802300e6 0x249200fc01f1b9a 0x1b12011c31f08e6)) (q (w 0x26e42ae402b84a6 0x14e2f28824805f 0x182017c18b005d 0x2092033c1670b76) (w 0x6b2036c7d70c9a 0x1ce09a831f0386 0x272a03ac97106e1 0x2743c44077976e)))) (q (q (q (w 0x59c009854e80f3 0x2a009c52f0d1a 0x267203ec0ad00fe 0x21144898457019a) (w 0x14bc383882512aa 0x6b40e283bc8107 0xa7423b89b48113 0x7c0a3831e813b)) (q (w 0x22b405e40af96fe 0x35e23b8924817b 0x7c05780430111 0x22605e8b7f026a) (w 0x14c35c807500c1 0x14e41287d709ee 0x1f5c0c080cd0965 0x19ac41280530fee))) (q (q (w 0x1440c381f700e6 0x7c0c1808900c6 0x28a2029c0bd04fe 0x14c12040618a26) (w 0xc9c570830680a7 0x287203acdab079e 0x211c044c99505ee 0x1f742638136815f)) (q (w 0x6bc05781390fb6 0x6b414c87c319ee 0xd0409a8b7f0622 0x244c28e8450815f) (w 0x2f63fd87fd0f6e 0x37600f824701c9 0x6b414c80af0179 0xd0409a8b7f0622))))) (q (q (q (q (w 0xc7c03a80dd104a 0x7c0298b7f0782 0x2be1d4838c80eb 0x108206ecbb90a69) (w 0x20d43e3845701ea 0x11141c6839101ba 0x6b414c8bb9017a 0x20941a081350622)) (q (w 0x46c03a8b7f015e 0x6b414083c1063e 0x14c5bf801f0622 0x15b41c64075826a) (w 0x10c03a40af99ee 0xc440d683c1063e 0x2dfc09a8053003e 0xc7c1b4847c80eb))) (q (q (w 0x3765bf8183003e 0x2e8442381af0111 0xd043eb80bd16fe 0x2dfc18881ad00b6) (w 0x1c2398825026a 0x7c492864501ba 0x22603a818300a6 0x20bc4248bb715ad)) (q (w 0x211c4ca86cd122e 0xd04044805b0fee 0x191418881ad0236 0x4d400f805316fe) (w 0x20bc27888488113 0x1fdc4ca86cd122e 0x10441b40bd908e 0x39632280528083)))) (q (q (q (w 0xf243a88ce5105d 0x21242f487f705ee 0x209442381d104fe 0x10c06e831f06d2) (w 0x14c5bf8311035a 0x3940448135003e 0x1d612088ad00ea 0x11d46d584870b25)) (q (w 0xa5c48a832a8113 0x164c22783d10fe2 0xb441678bb9033e 0x4d40d682c9064a) (w 0x2a42af826f104a 0x191404483c5026a 0x9340318847013a 0x7c03a83c5063e))) (q (q (w 0xf32044c18300a6 0x38c07882a30572 0xaa41c880210842 0x1f0c00682bd0b7e) (w 0xabc167819f0fee 0x4d40d682c9064a 0x209408d83410fae 0xbc13781d102d6)) (q (w 0x35c227846b063e 0x7c322892506ce 0x46c044818300a6 0x1642c1402180ea) (w 0x5ac2c585b90b7a 0x119c18f81d106da 0x16c168859308ea 0xbe0c18135003e)))))) (q (q (q (q (q (w 0xbc02cc26f0359 0x4d4029801f0066 0x60c1f580750236 0x1fdc1e58846805f) (w 0x16c02c40339772 0x8401788250066 0x7c322811b0682 0x86044813500a6)) (q (w 0x7c0c5826f0599 0xbc4568020805f 0x2652010c05300ea 0x2fc0d787f714d6) (w 0x9fc423819319fa 0x4841a081ad13ee 0x841c481190586 0x36f2010c01f00a6))) (q (q (w 0x16ec34582df113a 0x2dfc6cc88250fee 0x7c01080ef0fae 0x20bc387827c805f) (w 0x1fdc2dd86891092 0x14e3e180338fae 0x1b2017c02f108d 0x7c056831f06d2)) (q (w 0x1b60108b7f01de 0x1f0c25c84c110dd 0xc7c0878075814e 0x2dfc010801f06d2) (w 0x1a345de806d005e 0x22b401080ef0a5e 0x2b4074831e805f 0x7c0178b7f0042)))) (q (q (q (w 0xedc01387b680db 0x9e412854f019a 0x2502044c645005d 0xda405e831f021e) (w 0x1b45bf8021003e 0x336c2d7409d8112 0x1fdc2dd80cd0d16 0x4e45f78a408153)) (q (w 0x211c42485e90152 0x1b4044809d104a 0xc7a036c02101de 0x303c08782c706d6) (w 0x7c017806d017e 0x22a4344402f8042 0x212441785bb06aa 0x1843ee406d8fee))) (q (q (w 0x84c03681390fa6 0x8b43e188250bce 0x4f40568b01014e 0x65407781f7063e) (w 0x7c0178021020e 0x1a1c38c852480c3 0xd54435406d8b76 0x2263fe87f31226)) (q (w 0x215441a83550d1d 0x1b62dd806d0d12 0x1b409c8a290fb9 0x2ee441285e70112) (w 0x2b4580822d0f86 0x19141e2831f027a 0x41c0ca80ef00c2 0x18600f802f0042))))) (q (q (q (q (w 0x1d741b681f117d9 0xf9417b801480db 0x20943fb884709ee 0x2b43e1831f00da) (w 0xbc00f802101e6 0xebc0a88024802b 0x1d2036c1d106da 0x654036831f027a)) (q (w 0xbc00f80610042 0x1e441f24015802a 0x3bc00a88250fee 0x16fc15e40158042) (w 0x4da036c0e906da 0x211c4248cdb05ee 0x1b441280758fee 0x3cc05687c3063e))) (q (q (w 0x7c00a86450042 0x654036813c8113 0x7c01780150042 0x1fdc17b814a80db) (w 0x179c26088471772 0x4a4053822d0972 0x840ca818300da 0x22401780150c8a)) (q (w 0x212466d887e80db 0x5ac3eb8067105e 0x654077813d03a2 0x5432280610042) (w 0x2094044801f005e 0x1d43e1402180da 0x1b44128021005f 0x5645680150c8a)))) (q (q (q (w 0x13dc36a802b1319 0xdfa00ac8ad002a 0x104c00a402190a6 0x540e581e9003e) (w 0x7ec2b9402b803e 0x540e5813516fe 0xa442a44061803e 0x18467e80df0b4e)) (q (w 0x7c00a802b0396 0x7c00a81cb03d2 0x11b460685d6802b 0x109c134842b071e) (w 0xa641408571015e 0x4d419681ad0086 0x2dfc00f80151546 0xe3c06d8af88057))) (q (q (w 0x15b420f83df0c4a 0x92c00f8cf70786 0xc7c021811b05a2 0x2a8c09a832d035a) (w 0x2aa030c01f002a 0x2bc312406788f2 0xac1d4806100ce 0x46c16882cf0496)) (q (w 0xcb40d6831f0086 0x4d400f801516fe 0x58c06680f88057 0xe432e8a7080c3) (w 0x2674195854f002e 0x1c1c3468d1500c2 0xe3c1f687d70a5e 0x5e00a801f0b1e)))))))) (q (q (q (q (q (q (w 0x209400b8aa50c49 0x2494011844f08da 0x92c140808f0306 0x10c08d82d10532) (w 0x2dfc19681ad063e 0xac09a801f002a 0x130407a894a802f 0x1f5c2eb886f0aca)) (q (w 0x175c07a85648047 0x1f5c011802700c3 0x1f0c01580171772 0xc7c02182810532) (w 0x545bf832d035a 0x7ca00bc135003e 0x2dfc19681ad0086 0xc7c09a801f002a))) (q (q (w 0x210a00bc01704a6 0x94c27987411752 0x1fdc066815c804f 0x37441283910fae) (w 0x7441e083690aee 0x1e5bf801f000e 0x1e00380d1002d 0xda400bc0b71049)) (q (w 0x190c07980ad063e 0x7c00380ef16fe 0x15e4013402b802a 0x7441e0836b0ae6) (w 0xcc412402796fe 0xcc58080228067 0xc7c15387c31772 0x3bc321802b004e)))) (q (q (q (w 0x8e00a801f000e 0xa9c5d980291681 0x5d405f8d87181e 0xcb40d680070046) (w 0x5400f813516fe 0xa9c011c241000f 0xa65808a76804f 0x9c01480531049)) (q (w 0x7c00a864300fa 0x1592013c02301de 0x2ee442485d701fa 0x1f5c2dd882501de) (w 0x3bc3fb852f0d1a 0x8c013807d054e 0x172013c0150c86 0x57c011402982b6))) (q (q (w 0x7c0038395004e 0x8e1368cf6800f 0x9e1a083ef19ed 0x94c2f385f506fd) (w 0x113c2778cf70b26 0x33da015c707062a 0xac369837f04a6 0x1a246c0868e8057)) (q (w 0x20bc254802b0b76 0xd043eb87f71092 0xea411b802b904a 0xe440e286430742) (w 0x7c003801504c6 0x164c30c84b88067 0x35c015801508ea 0x93403183630066))))) (q (q (q (q (w 0x60c0038643063e 0x6b41318391038a 0xae00f8015026a 0x9e2cc80270235) (w 0x3345c688bf1a6d 0x14bc05085d70d1a 0x2492019cbb50fae 0xebc4128033004e)) (q (w 0x71401583ad0386 0x60c0d6832d04c6 0x1c00a8643026a 0x151a013c241003e) (w 0x1a1c38c84ff180e 0x2ee407387f1029e 0x67c42886190fae 0x29c04f822d015a))) (q (q (w 0x8c18f813d104a 0x3bc32182350752 0x41c2c881c5032a 0x541318391000e) (w 0x9b44cc4023803e 0x12e441283b10066 0x8b405688510c32 0x654321831f014e)) (q (w 0x71400a8263020e 0xae0038023003e 0x209401980f3016d 0x8c01581c3075e) (w 0x190c09a81ad04c6 0x9c077801f002a 0xae0c9813c8047 0x186c07587f10a7d)))) (q (q (q (w 0x15bc01a85fd0c32 0x1f5c214842b0fd6 0x1fc025827b0626 0xac4147800b1572) (w 0x69c015819f0076 0x190c1ca802900ba 0x3bc00f8007002a 0x105a014c023004e)) (q (w 0xc4c424820b06aa 0x8bc5da828f0016 0x543218253168a 0xa9c3e1805d131a) (w 0xe540148023004e 0x8e456801f0046 0x87c0ff84e70e25 0x33dc31282530982))) (q (q (w 0x176c2b7856b07aa 0xb0c227854d071a 0x11bc16683410496 0xc9413c84771772) (w 0x1c01182210352 0x9e00f80150c86 0x1f5c3f88527105d 0xa65dc819f07a2)) (q (w 0x1f5c0138061016d 0x11dc4128bb90052 0x113c321800b0462 0xb0c0c1824b04f2) (w 0xc943e182cd059e 0x1c00a80230352 0x940408090804f 0x7441d68cf712a2)))))) (q (q (q (q (w 0xa60ec82cc804b 0x9c01482530579 0x5401182210352 0xd040104027800e) (w 0x97c0ee831304a6 0x14432182fb00fa 0x8613c80ef089e 0xa61b6861f14d9)) (q (w 0x13dc05082ef038d 0x209423d8c4d0fae 0x14402d80f30052 0x8401280a70c86) (w 0x540118279004e 0x5a014c007003e 0x14014812908e2 0x9c07780a70042))) (q (q (w 0x54321802304f2 0x16c0584005800e 0x153400280bf1b0e 0x54003802300a2) (w 0x942002c0150c8e 0x72c00a82eb0616 0x5cc002c01f000a 0x561588118800f)) (q (w 0x40c00f813507b9 0x1b1200bc0050226 0xaf4129817102ea 0x2c27986cb028e) (w 0x7c00381030226 0x5c00a4021800a 0x14190816d026a 0x2ed42eb4015803e)))) (w 0x1cc60c8d6b046a 0x42c07b8bb9002e 0xc7c00f80210c86 0x5e00280070226)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1992482575180009390086),(2,1294382),(3,1261614),(4,14698537099),(7,53174921293816299727917475598088454154),(8,136903090692231),(9,17594266632199),(10,942126),(11,1080963978208043054),(13,103364764524658),(14,309519466273487145732711694368),(15,1884206),(16,136355549462574),(18,8855477600706108645422),(22,9298086840440665522208),(23,1135043457754300503),(24,13893034119),(27,9298276030116714438770),(29,136904701567183),(30,72543592885121180576186400),(32,623987670832338184901818056735),(34,990911227650875531),(35,117661637206151),(36,15054128499943426088992),(38,11807033231835310448672),(39,1040448076047851659),(42,1017933376915955826),(44,1085494515870302254),(45,12685058205),(49,98415552807026),(52,74962256289203565623631904),(55,15503843414),(59,9297861637919510028314),(60,7505115550092362448891671143137296),(61,968387733029593202),(62,14698111110),(65,614084153838743819188993310751),(66,100616723734642),(67,2332729671694228797330017707221002),(70,62126165450784),(72,131953543487632),(81,1117024664419754118),(82,15054128499940607131673),(89,544997682687893536),(90,11806479219253095694365),(92,15975704552955713945614),(96,7895891077219152756791),(99,127008023150799),(103,411071235719622812321058979655455657353222),(104,1294369),(105,100057638690835),(106,66526292607008),(108,563016481593196636),(118,69519064483545852848431127),(121,14698127515),(123,14698143899),(126,968342645468561434),(128,1441214006856851488),(129,10671579275),(130,8523328055558881411103),(131,12013887643),(133,10671595675),(134,10537361547),(135,10537361555),(136,8080218887670598983702),(137,10671579283),(140,12617859226),(141,12617924762),(143,120406926246022),(145,163830185680906),(147,8523413695980551921847),(149,1378131176279400466),(150,12282388594),(151,1000370411501929859598447403040),(154,11611234350),(157,10200817695),(159,34457595844717575797997599),(161,9298276019114752237646),(162,50583642456090),(166,1040451924875927666),(169,8522940745993075220505),(171,8080218887672142495775),(176,1117024661197971488),(178,1072090532207275337998464704534),(179,1288047087694594062),(180,8080367521303252688919),(183,76170813119898467512352794),(187,66528037380128),(188,34396289709341801312264056715073552412),(189,8782565635006296249892509514383366),(190,224853617942575),(191,25840670990353),(194,995412629731557490),(195,12013690994),(200,12281856078),(203,10671579270),(204,12349530259),(206,1135033560404377661),(209,111234457600773039487164461),(210,222104838832168),(216,37783064406563713448386600),(217,31131758528153741401669642),(220,136354878382214),(222,309521581561526486417727938566),(224,396364598112149526),(228,1558296054712582170),(231,3800277003004276858903),(234,8523413693780991590447),(238,12617924747),(239,15975096566455256473614),(240,12617969311018801094687),(243,871547569503612963707502723097),(244,12282282098),(245,13577312588992681992237),(252,1085485721588998279),(262,93468824330354),(268,1585329197416046624),(269,122414291183444772564230166),(274,124523971651310819905626141),(275,120409141100703),(277,4169360520860035047456),(281,136343133224992),(287,1360149213027319846),(289,1360113478899384334),(290,1360112928808026126),(295,508962838287867936),(304,134155586691186),(306,76170259663464889365823514),(312,8523382168583600185458),(314,11143175519600959127590),(315,25841274978329),(316,136903292002418),(317,114363102093451),(326,103366375325843),(329,134150284525615),(330,1080889751239909390),(334,120960977100914),(336,1085484072322023622),(338,34457706651298199509360650),(342,126456119320623),(345,517963990765641781),(348,136351656902713),(350,124806382018606),(352,1302667),(358,846769099258085422),(361,97866870767663),(366,1396146674501828646),(368,1396146674501730326),(374,98966717947950),(380,968375087236636827),(382,103366375194738),(384,68721624457242),(391,12282183794),(395,120409141166239),(396,68725584298016),(397,109413688991858),(399,94018043166766),(400,14429708334),(401,100617327558790),(407,4206132396423546994706),(410,9298239962829606354970),(435,8080642291464701821042),(439,463901001343385614),(441,355810211233259542),(444,409845160357314579),(446,175925887434784),(458,127005002620974),(467,1080943079433035808),(483,216198622784774158),(494,1040424982209970222),(496,1035915336006549520),(508,1121523315238363289),(511,132505044304017),(514,68457777311929981240672328736546611232),(515,75264155662188648540119154),(517,508932598563856398),(522,990912328974418034),(524,1017933926738837618),(525,17594266599438),(526,6174736416),(544,9298122869241979469856),(545,1040451374582734983),(563,118211795902578),(568,120410953375858),(571,120410684416114),(582,164380478373928),(584,355810211233259546),(601,30790016974870),(633,413),(634,66528238829624),(635,432),(636,420),(658,1585333595462623264),(663,428),(664,424),(670,36574249208860684530696198),(672,12618090910408166268998),(679,17594266632214),(690,1080983771161509969),(703,981902930159394931),(718,30830486416546749686562822),(719,4132561606655254822952),(733,10551929453568162258970),(746,3691380761),(757,50184320121860138040179832348880232454),(759,15503646766),(767,76472896852210410891444338),(769,32989040082969),(799,66524144861216),(812,222652312666118),(816,3449143),(818,4026925088),(820,3547423),(827,1974396),(838,3514655),(846,3186983),(849,3186987),(853,3547439),(854,3186995),(860,3547447),(866,1441288232414609440),(874,3547457),(878,3318087),(879,222656742391880),(882,3318099),(899,3514711),(901,83566574952471),(904,3514715),(907,96723215973965194959642656),(911,544997681010171936),(915,1823983689688825871),(920,14497275987),(931,62126433886240),(935,3449203),(938,9298276030114432434290),(942,120411020517490),(943,11142297321521979711530),(946,30789479956497),(953,871585959134110393705593700384),(960,986406527370879090),(978,120410952908914),(997,66527433523256),(998,33853797224871843798065199),(1009,12214280217),(1016,963870386419859479),(1037,8338910223695174844530),(1058,1117012560395837527),(1067,15503909071),(1073,3408030),(1081,119311441690777),(1082,62128313196576),(1085,66196436765362097083383839),(1088,4169378535258544529440),(1089,1441214006924009504),(1091,563016479982411808),(1092,2332729671694228797330017707311114),(1093,3394610785512663367712),(1097,1080983767806247005),(1103,9150666051479267770566),(1110,33),(1115,12618090908207934595091),(1122,8043712770668483002454),(1123,1396182408629731366),(1126,1121516718168154226),(1133,9150666024530091565088),(1136,1135020366264647741),(1137,1585335794418778144),(1139,3514721),(1149,9150566931046450462752),(1153,3481903),(1154,1245217),(1156,1855545174051389472),(1157,11806461172968749006865),(1161,1117010367546597430),(1163,3416445),(1178,6125540257300004097690147737665578),(1184,16912711741),(1185,114363102224523),(1192,127007553347719),(1193,1441214007192444960),(1200,14429134919),(1208,16643465271),(1209,43435876941838),(1210,13651153631026661179442),(1213,63779392602162),(1226,1441218405239021600),(1230,47834259308566),(1232,1135043459901522009),(1237,247724370401951767),(1238,118211594543239),(1248,74962256181103973447884832),(1249,355810761995714591),(1250,224858516987944),(1253,517964540790104090),(1263,10671595665),(1264,127008023134415),(1266,10671562897),(1268,68725584363552),(1271,1585333594590093344),(1273,9150404799263056519191),(1277,1441220608355901472),(1278,14430101639),(1279,10671570977),(1280,3758489632),(1281,10551749296938616569873),(1284,360331405596942367),(1288,30789479899153),(1293,6125438744705404038538038238920710),(1303,10671595673),(1308,4026990624),(1311,8080367507011749019670),(1313,12027736552154121953286),(1316,522480784801194034),(1318,1819522973028483112),(1321,1040451924674601105),(1323,96723363809133163582980128),(1339,8523377664983972331635),(1380,1044962122311327951),(1401,3506223),(1405,1040455772629557383),(1413,1080977165501472815),(1419,702640715096104976),(1425,36573289906100810423828520),(1429,213308745850927),(1430,1824007878944710662),(1432,222104838873135),(1456,1117024661197946937),(1466,14430101705),(1471,1859699),(1478,1135026966689980494),(1498,131955220938833),(1500,138553096110173),(1513,5111736710019457214804648511569964),(1534,9150548930945954291766),(1536,136353804386393),(1545,27504981078318701862936582),(1566,9298122849998177460310),(1601,126447528566823),(1613,1040432681274458250),(1628,1751930493697449994),(1644,1116992773615460380),(1671,113252852031503),(1685,28110329535427095589879837),(1688,2914855805465093472273),(1689,1116992772810154000),(1705,117651435413527),(1709,1022417731935420554),(1717,10470162465),(1718,16106528815),(1724,1117005969499996217),(1728,16913219677),(1731,10604445729),(1736,1135043455740772441),(1740,9150666051479267893455),(1749,127008090284239),(1766,1302561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x24140a285650881 0x244227802513ca 0x206c15e801704f2 0x3bc1908107063e) (w 0x5407b8bb90226 0x190c00280070216 0x44c1ee801f0042 0x1400f80070206)) (q (w 0x7c09a8058800f 0x44c1064017800e 0xbb400b83950016 0x5e00a801f000a) (w 0x6a4166805b005d 0x191c00b8321104a 0x1c00280150c8a 0x54085802e802b))) (q (q (w 0x209400386450c8e 0x7c2f780050642 0xb7407684b2800b 0x59a003c4f90cc2) (w 0x9d200ac41b039e 0x20e200bc217091a 0x14c448182010ebe 0xd0408c800504b6)) (q (w 0x210c3fb80050e8e 0xa0c17882dc803f 0x7e068801e8043 0x1c9a011cc830009) (w 0x211c59888c70516 0x14c4481836f0ebe 0x9627c86610042 0x56297868d0029)))) (q (q (q (w 0x9400a823b0465 0x140118839002b 0x7c32387d70fee 0x2cac65c82e0803f) (w 0x19846bc80210c7e 0x8e032807109f2 0x184c30a83bf0361 0xbdc3658759132a)) (q (w 0x7e456801e804b 0x286a012c5e90049 0x9e08082f105b6 0x20ec441895304b6) (w 0x8fc00b89528053 0x1f0200bc25b0202 0x2c0e48511021e 0x9ec03e83d5118a))) (q (q (w 0x11240fc8425084e 0x1440a878d0052 0x191c00a402981de 0x8400b4015836e) (w 0xa40db80151086 0x1244009882501a6 0x3bc2dd854f1406 0x19a435584f30d96)) (q (w 0x14bc38884f70d72 0x1fdc00f87d7000a 0x220c01387468027 0x209442b88191616) (w 0x1ac2a785bb0186 0x19a427986cb00e2 0x366200ac4f70d56 0x68c0d240178076))))) (q (q (q (q (w 0x86596801f8e66 0x1b2c00286430099 0x16ec037402789e6 0x18fa014c4f70cd2) (w 0x1c440e8023047a 0xae11e82e08047 0xa40b186c512e2 0x1ae401386470046)) (q (w 0x1427984f70d96 0xa5400240298026 0xce4d58242805f 0x1f5c0148645005d) (w 0x290c0f040298fee 0x1b74393845b116e 0xbc43838741003e 0x1d1c29784f305e6))) (q (q (w 0xbe38f806b011a 0x1aac20d8d6d0065 0x14687800509ee 0x95c0128846806b) (w 0x106c279855f0066 0x212427b86ab000a 0x191c01186470b52 0x140148013006a)) (q (w 0x354c20d40238fae 0xba012cb7f002e 0x209442180050822 0x157c0128b7f002e) (w 0x167200bc0130046 0x20c42283b906f2 0x2542012c8250382 0xa63ca800b0892)))) (q (q (q (w 0x20940668111108d 0x191c0028b7f03aa 0x3342088024805f 0xbc0358065104a) (w 0x5c323855f0836 0x2dfc0ea8825019a 0x1f5c00280130046 0x270c4fd817c8027)) (q (w 0x1fda00bc4f70daa 0x258450440138026 0x13da011c43110ea 0x304a012c0710172) (w 0x96c012402f93f6 0x210c0028013102e 0xd632380338fae 0x95c0f389c506f9))) (q (q (w 0x1b2c38c80a504aa 0x196434e85ea8077 0x10e12b8b311656 0x64025c1230489) (w 0x2cac02186a30002 0x211a000c2550126 0x19dc0194019806a 0x1444fd800080a3)) (q (w 0x9436a86ab0032 0xb5427b83730922 0x4c00280710abe 0x26c04c89748003) (w 0x153c20d806b037a 0x25ea00cc4f90e9e 0x6f2012c095012e 0x440b405380d6)))))) (q (q (q (q (q (w 0x12142cf80d88003 0x4ac4ba845f070a 0x2cc459586e50d5a 0x27ec0ef825504ae) (w 0x1a8c02540598daa 0x77c12a8b2b0366 0x1584308404b8d56 0x4ac4ba85cf0956)) (q (w 0xfc3568059048a 0x77c0258b2b01fe 0x1aac297868d02ce 0x13e43a784f30eb2) (w 0x9427b86d513f6 0x20e401fc5e90032 0x14a025c071108e 0x50c01f8019004a))) (q (q (w 0x189c0258815103a 0x1401a800100a2 0xcc2d4801305aa 0x21c41840018fae) (w 0xd606283788067 0x1f0c005810d0231 0x6bc11f8201051a 0x2d4177834105d6)) (q (w 0x210c002808d0e8e 0x1aac36a80111092 0x4321864709ee 0xd4469540118026) (w 0xc0c0bb89090a4a 0x239c279883502f2 0xba201fc2b70a5e 0xc8c169404b8646)))) (q (q (q (w 0x28e2028c0050012 0x2cb40d282ff0566 0x20c412a82570196 0x102c1e3884d104e) (w 0x106c0b380ef00a2 0x166002852f0d1a 0x146004811f00a1 0x250c49a842b03d5)) (q (w 0x16e15b825b0402 0x16c08c80ef1111 0xbbc1a0803f0096 0xcc046874704b6) (w 0x104416a8627104a 0x13dc35584f30e82 0x164002805100ca 0x157c5bf8d9915f6))) (q (q (w 0x6401281bc807f 0x1ac414882b187a 0x268431489ca804b 0xe444ce854102c6) (w 0x2924027838b113e 0x1d3c297870700f2 0x13e22b8d9909f2 0x20bc02780350005)) (q (w 0x1d1c17782b70096 0x104416a8033011a 0xfc012806b00ca 0x2bec02c805100be) (w 0x145bf8d990abe 0x28c00880130002 0x401880130022 0x238c42a40038026))))) (q (q (q (q (w 0x10442a4025906a 0x59c02183c68063 0x6406280cb037a 0x27ec355852f0d1a) (w 0x29da00cc4f70daa 0x13043e582ef0332 0x13042bc80251b56 0x19146d581271592)) (q (w 0xce29788e716fe 0x2092018c0311055 0x14442380310032 0x157c16a80050066) (w 0x4c5bf8afb0c8a 0xe00080030022 0xab400489fd0015 0x642bf81b88033))) (q (q (w 0x40088003000a 0x11c0dc40198026 0x400980030032 0x645687d70022) (w 0x864470400382e6 0x14bc19a88e70e8e 0x3bc07b810b1772 0x190c00080050006)) (q (w 0x20dc1aa87be8023 0x2ee419a89cb0e8e 0x442bf88250c86 0x65c07b810b01de) (w 0x22b400280010006 0x157c12789c08023 0x440b0401380d2 0xbe41778a008033)))) (q (q (q (w 0x2cc47d88288063 0xf460089e5176a 0x64002825b0062 0x400180f70216) (w 0x224c29e40318022 0xc440c884d1062 0x3408580f701de 0xc08181130016)) (q (w 0x11a006c0010022 0x44c005800d0afe 0x64001810301ee 0x1efa006c8ad0002) (w 0x1cc40a280118602 0x2ee4424841d0982 0x3bc07b810b0c8a 0x212403b80108033))) (q (q (w 0x3400c88250c8a 0xc07b810b01de 0x1e5a000c8ad0002 0xe3b28a39162e) (w 0x40b380ef061d 0x40c8800500e2 0x280412a801c801b 0x205c38583728023)) (q (w 0x1f5c09d80050fee 0x76000830e8033 0x40c884910009 0x6400e80ef0276) (w 0x42c4ff40198fae 0x407b830e803b 0x407b87a48063 0x22b46c088808067))))))) (q (q (q (q (q (q (w 0xd43f187aa806b 0x190c42180050066 0x8aa019c8170032 0x205c3d584c90fc6) (w 0x209400289051086 0x23442140338066 0xcc15c8905006b 0xf840ce4033800a)) (q (w 0xb7405d832e807b 0x95401e81b705c2 0x175450882770c06 0x22b4000800505ea) (w 0x199201fc4f70d72 0xca01dc4f30076 0x1e041b340418c8e 0x3642021c0f7044e))) (q (q (w 0x2ee43e1841d06aa 0x1c64456877313be 0x28e41a0804309e6 0xae445680010c8a) (w 0x10e00c80330082 0x123c31482bf17a5 0x1f2c292825507e6 0x28e450080d509ea)) (q (w 0x142798719004a 0x12cc06089f2808f 0xd0418b804b84fe 0xae441280011472) (w 0x6402189050082 0x27bc0d8404f8fee 0x54c3e587a30f66 0x1c6412b855f004a)))) (q (q (q (w 0x13cc51c8a01008e 0x1fdc00285a90c8a 0x20946008905009e 0xcc02082b90086) (w 0xce01a8004804b 0xc601280310031 0x44c6ad81ed0bfd 0xb0416981e905d2)) (q (w 0x940968019000a 0x2ee444040418002 0xc3c174810b05de 0x64409680051086) (w 0x9401880410002 0x10600c8dcd0032 0x9843aa861d0979 0x44c0058d5b0636))) (q (q (w 0xb0416981e905d2 0x10e000812d000a 0x326a023c3551471 0xc3c17781030226) (w 0x156c42487c3008e 0x10e021800100aa 0xd04698803b0ef5 0x2144ef82fd0402)) (q (w 0x6401880430216 0x191442480050322 0x373400080250082 0x59427b40198032) (w 0x190c15c808c804b 0x10440c880051086 0xc632280010032 0xbd401a403b9b0e))))) (q (q (q (q (w 0x6443fb87ab000a 0x191c00c80010822 0x409f8004806b 0x13aa020c8250fee) (w 0x36ac4f08b7508ce 0x19400740438002 0x2ff4365867b0cd2 0x13cc27b841b0f3e)) (q (w 0x10c41287f1027e 0x64401a82b9000a 0x1f5c00080190822 0x1ff426a89e8801f) (w 0xb843cf87f30ff6 0x14500841b047a 0x10440c884f70d72 0xcbc00340438002))) (q (q (w 0x1fdc00080050186 0x28e412a82570086 0x142ad80371402 0xd400782b90076) (w 0x400c84110322 0x64401a82b90082 0x1f5c00080190822 0x2a003c7d70276)) (q (w 0xd040018293008a 0x28e41ff849d0936 0xea44fe8033018e 0x3e00080051b56) (w 0x42c00584430005 0x1418b811b03ba 0x451c83410036 0xc400788250096)))) (q (q (q (w 0x10440c887f70572 0x6400380350002 0x6dc00887b2801f 0x28e43b2803d007e) (w 0x3c01a82b90062 0x42088191000e 0x6443fb8019000a 0x241400080190822)) (q (w 0x40128004800f 0x7a008c839001f 0x242426284c30dbe 0x41417982f10e82) (w 0x96c046874709e6 0x293420240198abe 0xbc426284c30e4e 0x41420d837905e6))) (q (q (w 0x400284f3027e 0x231a00dc50f019a 0x122012c1b7065e 0x1ff4579801711ce) (w 0x210200bc7fb0fde 0x3c41f882d110e 0x101c20a4031819a 0x12019c0f30002)) (q (w 0x11c4421881710f6 0xd6003800107f2 0x199452b801911c1 0x1b2c035817b047a) (w 0xdcc27984f70836 0x401a8825019a 0x191c32180050c0e 0x271400f884e806b)))))) (q (q (q (q (q (w 0x8f437386dd0cca 0x1ac4ce817b073a 0xbc401c82a50e82 0x106c26284c305e6) (w 0x4fc2a784f309ee 0x181c0008373147e 0x3cc099855f09da 0x3cc0b48643000a)) (q (w 0xd401988250002 0x2334003401f8c8e 0x6744a940338002 0x13cc00786cb1076) (w 0x140198825019a 0x42019c01f0c86 0x401980f302d2 0x463fb8647003e))) (q (q (w 0xfe44218023102d 0x207a00fc005000e 0x3341b9884f0032 0x69410d882e8047) (w 0x8f4332802306a6 0xbc4346806b02f6 0x2bcc27b841b05e6 0x7c41280cd027e)) (q (w 0x190c00286070002 0x3a008c6470022 0x1ac41c81b7019e 0xf1c17982f11206) (w 0x96c04687470a62 0x191c0088843000a 0x4a008c7d70fee 0x40028843029a)))) (q (q (q (w 0x2d8400c89c08027 0x33409f811106e6 0x40028013104a 0x1ac01080148027) (w 0x102c080883505e2 0x236c2af871f011a 0x210c27987410d96 0x443fb8013000a)) (q (w 0x18fa00ac6450027 0x106c40e8d790056 0x6627c866106e6 0x3cc26084910059) (w 0x640b4875d01de 0x5400280110002 0x36ac1388872803f 0x7e0038001003e))) (q (q (w 0xa72010c0190009 0x294c0c38477030a 0x2400087950052 0x106c02f802102ae) (w 0x1400f8825019a 0x7e3fb80130022 0x27ec3e68b230f95 0x1b2c4b989ef1092)) (q (w 0x95417b84f30e32 0x4ba010c63f04ae 0x204c5c6881f165a 0x13cc36581670042) (w 0x204a010c63f0192 0x84038816304ca 0x245c3468019108e 0x44002886315e6))))) (q (q (q (q (w 0x7c00985a90abe 0x36044454021802a 0xf544f0844f105e 0xea426084dd0542) (w 0x4c00380211b56 0x2112009c015003e 0x6442481050036 0x140098825019a)) (q (w 0x1fdc00a801f0022 0x4432280688027 0x18a00ac013000a 0x106400a8009135a) (w 0x4c2ad800108e2 0x444007883e8013 0x4c0048825019a 0x20fa004c7f70022))) (q (q (w 0x334007813f05ee 0x20943fb80050002 0x156c0008009006e 0x132004c0110026) (w 0x1427986cb0c8a 0xac20d400f8022 0x5bc0178840802b 0x6627986cb105a)) (q (w 0x198400080250009 0x5406180c90032 0x18fc4ca825504ae 0xc4412884705ee) (w 0x13e433084f30d96 0x4c0028009001e 0x15c03d40138022 0x14c0ef82530116)))) (q (q (q (w 0x3f43db80fb0336 0x244c268842b044a 0x5fc4f483190f06 0x1fec3fe87f3002e) (w 0x3c27984f70026 0x1c00080050012 0x2bca004c7d70022 0x14004800d0d1a)) (q (w 0x1a004c0d10fae 0x1a006c00913ca 0x25041d3400f945e 0x9c004800f000a) (w 0x460048dcd001a 0x42009cd330005 0x242c42a40158c8a 0xc66c83550ffa))) (q (q (w 0x1b5438b800f0026 0x1400a864709ee 0xe00680110012 0x34001801d1ad5) (w 0x156c02a40038012 0x74c0b880e1097a 0x3dc089800b0636 0x7a418782e90206)) (w 0x40048003025a 0xe 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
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
  intro h32 h53 h55 h59 h61 h71 h75 h95 h112 h117 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4054,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1023,(R u98 Z1937 98),(R Z3015 u114 114)⟩,⟨Z398,Z1236,Z2117,Z3451⟩,⟨Z634,(R u32 Z1411 32),(R Z2324 u111 111),Z3706⟩,⟨(R u32 Z785 32),(R (R u32 Z1631 32) u64 64),Z2656,Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),(R u128 Z3115 128)⟩,⟨(R u65 Z440 65),Z1273,(R u98 Z2160 98),Z3505⟩,⟨Z660,Z1453,Z2361,Z3763⟩,⟨(R (R Z829 u96 96) u112 112),Z1778,(R (R Z2778 u50 50) u53 53),Z3924⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4157,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1153 u55 55),Z2040,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z522,(R u82 Z1316 82),Z2223,Z3591⟩,⟨Z705,Z1500,(R u63 Z2394 63),Z3826⟩,⟨Z948,(R u34 Z1814 34),Z2904,Z3955⟩⟩,⟨⟨Z309,(R u32 Z1197 32),(R Z2088 u33 33),Z3333⟩,⟨Z610,(R Z1366 u59 59),Z2258,Z3641⟩,⟨Z729,Z1536,Z2598,Z3864⟩,⟨(R u18 Z973 18),Z1882,(R (R Z2961 u123 123) u125 125),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,(R u98 Z1948 98),Z3085⟩,⟨(R Z402 u71 71),Z1248,(R u34 Z2128 34),Z3462⟩,⟨Z646,Z1423,Z2329,Z3724⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),Z2678,Z3907⟩⟩,⟨⟨⟨Z172,Z4122,Z172,Z172⟩,(R u82 Z1107 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3196⟩,⟨(R u65 Z452 65),(R Z1282 u81 81),Z2170,Z3540⟩,⟨Z666,(R Z1470 u61 61),Z2365,Z3774⟩,⟨(R u82 Z907 82),Z1789,Z2859,Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4161 u53 53) u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1176 u71 71) u95 95),Z2047,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨Z529,(R u82 Z1325 82),(R u48 Z2230 48),Z3613⟩,⟨Z713,(R u32 Z1504 32),(R u63 Z2402 63),Z3831⟩,⟨Z952,(R u98 Z1829 98),Z2922,Z3960⟩⟩,⟨⟨Z316,Z1211,Z2094,Z3341⟩,⟨(R Z615 u75 75),(R (R (R Z1390 u75 75) u95 95) u123 123),(R Z2270 u112 112),Z3661⟩,⟨Z749,(R u63 (R u32 Z1562 32) 63),(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨(R u18 Z985 18),(R (R Z1903 u97 97) u117 117),Z2966,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4103,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1074 u81 81) u117 117),Z1958,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u1 Z411 1),(R Z1259 u17 17),(R u34 Z2137 34),Z3488⟩,⟨Z651,Z1430,(R u48 Z2333 48),Z3739⟩,⟨(R u48 (R u32 Z796 32) 48),Z1746,Z2682,Z3914⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,(R u82 Z1114 82),(R u48 Z2019 48),(R (R Z3200 u61 61) u64 64)⟩,⟨Z497,(R u18 Z1290 18),(R Z2193 u59 59),Z3560⟩,⟨Z670,Z1479,(R Z2377 u112 112),Z3794⟩,⟨Z922,(R Z1794 u97 97),(R (R Z2880 u55 55) u64 64),Z3938⟩⟩,⟨⟨⟨Z275,Z4165,Z275,Z275⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2065,Z3320⟩,⟨Z536,(R u82 Z1332 82),(R u48 Z2240 48),Z3617⟩,⟨Z718,(R u32 Z1514 32),(R (R u48 Z2458 48) u64 64),Z3841⟩,⟨Z962,(R u98 Z1840 98),(R (R Z2935 u59 59) u61 61),Z3969⟩⟩,⟨⟨Z320,Z1218,Z2102,Z3385⟩,⟨Z620,(R u32 Z1395 32),Z2285,Z3684⟩,⟨(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111),(R u63 Z1572 63),(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R Z2989 u50 50),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4110,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1082 18),(R Z1982 u55 55),(R u128 Z3109 128)⟩,⟨(R u1 Z423 1),Z1265,(R u98 Z2152 98),Z3495⟩,⟨Z656,(R Z1442 u96 96),(R u48 Z2343 48),Z3758⟩,⟨Z808,Z1763,Z2753,Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4153 u53 53) u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,(R u48 Z2028 48),(R u128 Z3219 128)⟩,⟨Z513,(R u18 Z1302 18),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3579⟩,⟨Z698,(R (R Z1495 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3813⟩,⟨Z936,(R u34 Z1801 34),(R u128 Z2896 128),Z3945⟩⟩,⟨⟨(R Z294 u66 66),(R u32 Z1190 32),Z2077,Z3325⟩,⟨Z588,Z1344,Z2247,Z3632⟩,⟨Z722,Z1532,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3858⟩,⟨(R Z967 u81 81),Z1867,Z2948,Z3977⟩⟩,⟨⟨Z377,(R Z1232 u96 96),(R Z2111 u97 97),Z3424⟩,⟨Z630,Z1403,(R Z2302 u61 61),Z3696⟩,⟨(R u48 Z781 48),(R u32 Z1620 32),Z2647,Z3886⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),Z2994,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4055,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1046 u17 17) u53 53),(R u98 Z1938 98),(R Z3016 u114 114)⟩,⟨Z399,Z1239,(R u34 Z2119 34),Z3452⟩,⟨Z638,(R u32 Z1412 32),(R (R Z2325 u111 111) u125 125),Z3716⟩,⟨(R u48 Z786 48),(R u34 Z1719 34),Z2664,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),(R (R Z2006 u71 71) u111 111),Z3117⟩,⟨(R u65 Z441 65),Z1274,(R u98 Z2161 98),Z3517⟩,⟨Z663,Z1455,Z2362,Z3764⟩,⟨(R u18 Z890 18),Z1779,(R (R Z2800 u114 114) u117 117),Z3928⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4158 u53 53) u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1154 u55 55),Z2041,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z524,(R u82 Z1319 82),(R u48 Z2224 48),Z3595⟩,⟨Z706,(R u32 Z1501 32),(R u63 Z2396 63),Z3828⟩,⟨Z949,(R u98 Z1826 98),(R u128 Z2905 128),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨Z310,(R u32 Z1199 32),(R Z2089 u33 33),Z3335⟩,⟨(R Z612 u75 75),(R Z1367 u59 59),Z2259,Z3642⟩,⟨Z735,(R Z1552 u96 96),(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨(R u18 Z981 18),Z1893,(R Z2962 u123 123),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4062,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1057,(R u98 Z1949 98),Z3086⟩,⟨(R Z403 u71 71),Z1251,(R u34 Z2131 34),Z3463⟩,⟨Z647,Z1424,(R u48 Z2330 48),Z3726⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1736 98),Z2679,Z3908⟩⟩,⟨⟨⟨Z175,Z4123,Z175,Z175⟩,(R u82 Z1108 82),Z2011,Z3197⟩,⟨(R Z455 u75 75),(R Z1285 u81 81),Z2174,Z3543⟩,⟨Z667,(R Z1471 u61 61),Z2374,Z3784⟩,⟨(R u82 Z910 82),Z1790,Z2872,(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4162,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2059 u112 112),Z3317⟩,⟨Z530,(R u82 Z1328 82),Z2233,Z3614⟩,⟨Z715,Z1510,(R u48 Z2446 48),Z3832⟩,⟨Z953,(R u98 Z1836 98),Z2932,Z3963⟩⟩,⟨⟨Z317,Z1212,Z2096,Z3351⟩,⟨(R Z616 u75 75),(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2275 u112 112),Z3668⟩,⟨(R (R (R Z772 u71 71) u75 75) u111 111),(R u63 (R u32 Z1563 32) 63),Z2623,Z3875⟩,⟨(R u82 Z997 82),(R (R Z1904 u97 97) u117 117),Z2968,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4104,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,Z1962,(R (R Z3093 u59 59) u64 64)⟩,⟨(R u1 Z417 1),(R Z1260 u17 17),(R u98 Z2145 98),Z3489⟩,⟨Z652,Z1436,Z2339,Z3741⟩,⟨(R u48 (R u32 Z797 32) 48),Z1752,(R Z2696 u114 114),Z3915⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4130,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1115 82),(R u48 Z2020 48),(R (R Z3201 u61 61) u64 64)⟩,⟨Z498,(R u18 Z1293 18),(R Z2195 u59 59),Z3561⟩,⟨Z671,Z1481,(R Z2378 u112 112),Z3799⟩,⟨Z924,(R Z1795 u97 97),(R (R Z2881 u55 55) u64 64),Z3939⟩⟩,⟨⟨⟨Z277,Z4166,Z277,Z277⟩,Z1182,Z2067,Z3321⟩,⟨Z565,Z1337,(R u48 Z2241 48),Z3618⟩,⟨Z719,(R u32 Z1515 32),(R (R u48 Z2459 48) u64 64),Z3848⟩,⟨Z963,(R u98 Z1841 98),(R (R Z2938 u59 59) u61 61),Z3971⟩⟩,⟨⟨Z323,Z1224,Z2103,Z3397⟩,⟨Z621,(R u32 Z1399 32),(R Z2297 u61 61),Z3686⟩,⟨(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111),(R u63 Z1573 63),(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),(R Z2990 u50 50),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4111,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),(R Z1983 u55 55),(R u128 Z3110 128)⟩,⟨(R u1 Z424 1),Z1267,(R u98 Z2154 98),Z3496⟩,⟨Z657,(R Z1446 u96 96),(R u48 Z2344 48),Z3759⟩,⟨Z814,Z1766,Z2767,Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1132,(R u48 Z2029 48),Z3222⟩,⟨Z515,(R u18 Z1303 18),(R (R Z2220 u75 75) u123 123),Z3582⟩,⟨Z700,(R (R Z1496 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3816⟩,⟨Z937,(R u34 Z1810 34),Z2901,Z3949⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1191 32),Z2080,Z3326⟩,⟨Z590,Z1349,Z2252,Z3633⟩,⟨Z723,Z1533,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3860⟩,⟨Z970,(R (R Z1875 u33 33) u53 53),Z2958,Z3979⟩⟩,⟨⟨Z378,(R Z1233 u96 96),(R Z2112 u97 97),Z3432⟩,⟨Z631,Z1404,Z2307,Z3697⟩,⟨Z782,(R (R u32 Z1628 32) u64 64),Z2652,Z3895⟩,⟨(R u82 Z1011 82),(R u34 Z1924 34),Z2995,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1048 u17 17) u53 53),(R u98 Z1942 98),(R Z3017 u114 114)⟩,⟨(R Z400 u71 71),Z1242,(R u34 Z2122 34),Z3456⟩,⟨Z643,(R u32 Z1413 32),(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1723 34),(R Z2670 u50 50),Z3902⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),(R (R Z4119 u53 53) u117 117),(R (R Z139 u71 71) u75 75),(R (R Z139 u71 71) u75 75)⟩,(R u18 Z1095 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3121 u123 123)⟩,⟨(R u65 Z449 65),Z1277,(R u98 Z2163 98),Z3524⟩,⟨Z664,Z1464,Z2363,Z3765⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1780,(R (R Z2802 u114 114) u117 117),Z3929⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4159 u53 53) u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1155 u55 55),Z2043,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z525,(R u82 Z1322 82),(R u48 Z2228 48),Z3596⟩,⟨Z707,(R u32 Z1502 32),(R u63 Z2398 63),Z3829⟩,⟨Z950,(R u98 Z1827 98),(R Z2908 u119 119),Z3957⟩⟩,⟨⟨Z314,(R u32 Z1200 32),Z2091,Z3337⟩,⟨(R Z613 u75 75),(R (R Z1388 u75 75) u95 95),Z2265,Z3649⟩,⟨Z747,(R u63 (R u32 Z1557 32) 63),(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨(R u18 Z982 18),(R (R Z1899 u97 97) u117 117),(R (R Z2964 u123 123) u125 125),Z4024⟩⟩⟩,⟨⟨⟨⟨Z88,Z4063,Z88,Z88⟩,Z1063,(R u98 Z1950 98),Z3087⟩,⟨(R Z404 u71 71),Z1254,(R u34 Z2132 34),Z3465⟩,⟨Z648,Z1428,(R u48 Z2331 48),Z3733⟩,⟨(R u32 Z794 32),(R u98 Z1739 98),Z2680,Z3912⟩⟩,⟨⟨⟨Z176,Z4127,Z176,Z176⟩,(R u82 Z1109 82),(R u48 Z2013 48),(R (R Z3198 u61 61) u64 64)⟩,⟨Z486,(R Z1286 u81 81),Z2179,Z3553⟩,⟨Z668,(R Z1473 u61 61),Z2375,Z3787⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1791,Z2875,Z3936⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4163,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2063 u112 112),Z3318⟩,⟨Z531,(R u82 Z1329 82),(R u48 Z2235 48),Z3615⟩,⟨Z716,(R u32 Z1512 32),(R u48 Z2448 48),Z3835⟩,⟨Z960,(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),Z3964⟩⟩,⟨⟨Z318,Z1214,Z2097,Z3357⟩,⟨Z617,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2276,Z3670⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u63 Z1569 63),Z2630,Z3880⟩,⟨(R u82 Z998 82),Z1905,Z2969,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),Z1965,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u1 Z420 1),Z1262,(R u98 Z2148 98),Z3491⟩,⟨Z653,Z1440,(R u48 Z2341 48),Z3745⟩,⟨Z804,Z1754,(R Z2697 u114 114),Z3916⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4131,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1119 82),(R u48 Z2025 48),(R u128 Z3215 128)⟩,⟨(R Z509 u66 66),(R u18 Z1297 18),(R Z2196 u59 59),Z3572⟩,⟨Z694,Z1490,(R Z2379 u112 112),Z3800⟩,⟨Z926,(R Z1796 u97 97),(R (R Z2883 u55 55) u64 64),Z3940⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,(R u32 Z1184 32),Z2070,Z3323⟩,⟨Z574,Z1341,(R u48 Z2242 48),Z3619⟩,⟨Z720,(R u32 Z1516 32),(R (R u48 Z2460 48) u64 64),Z3849⟩,⟨(R Z964 u81 81),Z1852,Z2946,Z3975⟩⟩,⟨⟨Z353,Z1227,Z2106,Z3399⟩,⟨Z622,(R u32 Z1400 32),(R Z2299 u61 61),Z3688⟩,⟨Z777,(R u32 Z1607 32),(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨(R u82 Z1008 82),(R u34 Z1917 34),(R Z2991 u50 50),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1087 18),(R Z1984 u55 55),Z3113⟩,⟨(R u1 Z426 1),Z1268,(R u98 Z2157 98),Z3498⟩,⟨Z658,Z1447,(R u48 Z2345 48),Z3760⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1769 u33 33),Z2768,Z3922⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1135,(R u48 Z2031 48),(R Z3228 u125 125)⟩,⟨Z518,(R u18 Z1305 18),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3587⟩,⟨Z701,(R (R Z1497 u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3817⟩,⟨(R Z940 u17 17),(R u34 Z1811 34),(R u128 Z2902 128),Z3950⟩⟩,⟨⟨Z302,Z1192,Z2083,Z3327⟩,⟨Z604,(R Z1363 u59 59),Z2253,Z3635⟩,⟨Z724,Z1534,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3861⟩,⟨(R u18 Z971 18),(R (R Z1877 u33 33) u53 53),(R (R Z2959 u123 123) u125 125),Z3980⟩⟩,⟨⟨Z395,(R Z1234 u96 96),(R Z2114 u97 97),Z3445⟩,⟨Z632,(R u32 Z1406 32),Z2320,Z3703⟩,⟨(R u32 Z783 32),(R (R u32 Z1629 32) u64 64),Z2654,Z3896⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),Z2997,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4060 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u98 Z1943 98),Z3071⟩,⟨(R Z401 u71 71),Z1247,(R u34 Z2125 34),Z3460⟩,⟨Z645,Z1418,(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨(R u32 Z789 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2671 u50 50),Z3906⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4120,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1103 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3177⟩,⟨(R u65 Z450 65),Z1280,Z2166,Z3536⟩,⟨Z665,(R Z1469 u61 61),Z2364,Z3773⟩,⟨(R u82 Z906 82),Z1781,(R (R Z2804 u114 114) u117 117),Z3930⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4160 u53 53) u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1156,Z2044,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z528,(R u82 Z1323 82),(R u48 Z2229 48),Z3602⟩,⟨Z710,(R u32 Z1503 32),(R u63 Z2401 63),Z3830⟩,⟨Z951,(R u98 Z1828 98),Z2912,Z3959⟩⟩,⟨⟨Z315,(R u32 Z1202 32),Z2093,Z3339⟩,⟨(R Z614 u75 75),(R (R Z1389 u95 95) u123 123),Z2269,Z3651⟩,⟨Z748,(R u63 (R u32 Z1560 32) 63),(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨(R u18 Z983 18),(R (R Z1901 u97 97) u117 117),Z2965,(R (R Z4029 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4064,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1072 u81 81) u117 117),Z1955,Z3091⟩,⟨Z406,(R Z1256 u17 17),(R u34 Z2134 34),Z3467⟩,⟨Z650,Z1429,(R u48 Z2332 48),Z3735⟩,⟨(R u48 Z795 48),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2681,(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨Z184,(R (R Z4128 u53 53) u117 117),Z184,Z184⟩,(R u82 Z1113 82),(R u48 Z2016 48),(R (R Z3199 u61 61) u64 64)⟩,⟨Z489,Z1288,(R Z2191 u59 59),Z3559⟩,⟨Z669,Z1478,(R Z2376 u112 112),Z3789⟩,⟨Z917,Z1792,Z2878,Z3937⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4164,(R Z244 u71 71),(R Z244 u71 71)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2064,Z3319⟩,⟨Z532,(R u82 Z1331 82),(R u48 Z2236 48),Z3616⟩,⟨Z717,(R u32 Z1513 32),(R (R u48 Z2456 48) u64 64),Z3837⟩,⟨Z961,(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),Z3965⟩⟩,⟨⟨Z319,Z1215,Z2100,Z3382⟩,⟨Z618,Z1394,Z2283,Z3680⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u63 Z1571 63),Z2636,Z3881⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),Z2978,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4109 u53 53) u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),(R Z1979 u55 55),(R (R Z3096 u59 59) u64 64)⟩,⟨(R u1 Z421 1),Z1264,(R u98 Z2151 98),Z3493⟩,⟨Z654,(R Z1441 u96 96),(R u48 Z2342 48),Z3756⟩,⟨Z805,Z1756,(R Z2699 u114 114),Z3917⟩⟩,⟨⟨⟨Z194,Z4132,Z194,Z194⟩,(R u82 Z1121 82),(R u48 Z2026 48),(R u128 Z3216 128)⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨Z695,(R Z1494 u95 95),(R Z2381 u112 112),Z3810⟩,⟨Z935,(R u34 Z1800 34),(R (R Z2884 u55 55) u64 64),Z3944⟩⟩,⟨⟨Z288,(R u32 Z1187 32),Z2076,Z3324⟩,⟨Z575,Z1343,Z2243,Z3620⟩,⟨Z721,Z1525,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3854⟩,⟨(R Z966 u81 81),Z1854,Z2947,(R (R Z3976 u53 53) u117 117)⟩⟩,⟨⟨Z363,(R Z1230 u96 96),Z2109,Z3422⟩,⟨Z628,(R u32 Z1401 32),(R Z2300 u61 61),Z3691⟩,⟨(R u32 Z780 32),(R u32 Z1617 32),(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),Z2992,(R (R Z4045 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4113,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1088 18),Z1985,(R u128 Z3114 128)⟩,⟨(R u65 Z437 65),Z1271,(R u98 Z2158 98),Z3500⟩,⟨Z659,Z1452,Z2354,Z3762⟩,⟨(R (R Z827 u96 96) u112 112),Z1777,(R (R Z2776 u50 50) u53 53),Z3923⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1151 u55 55),Z2034,(R u63 Z3246 63)⟩,⟨Z519,(R u18 Z1306 18),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3589⟩,⟨Z704,(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2392 48) 63),Z3823⟩,⟨(R Z941 u17 17),(R u34 Z1813 34),(R u128 Z2903 128),Z3951⟩⟩,⟨⟨Z308,(R u32 Z1196 32),(R Z2086 u33 33),Z3328⟩,⟨Z607,(R Z1364 u59 59),Z2257,Z3639⟩,⟨Z726,Z1535,Z2594,Z3863⟩,⟨(R u18 Z972 18),Z1880,(R (R Z2960 u123 123) u125 125),Z4017⟩⟩,⟨⟨Z396,Z1235,(R Z2115 u97 97),Z3449⟩,⟨Z633,(R u32 Z1407 32),(R (R Z2323 u111 111) u125 125),Z3704⟩,⟨(R u48 Z784 48),(R (R u32 Z1630 32) u64 64),Z2655,Z3897⟩,⟨Z1021,(R u98 Z1936 98),Z2998,Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
