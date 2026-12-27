import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2576589 : Store4 := (node (node (node (node (node (lf 155655) (lf 35737953558553) (lf 136904835915945) (lf 3539307)) (node (lf 50031738724379) (lf 106115557138589) (lf 1085497268139327664) (lf 102265050841116)) (node (lf 7046832169) (lf 132506252353681) (lf 14020102025498824769596) (lf 128657222615126)) (node (lf 106114751783081) (lf 68725987057755) (lf 3359031) (lf 106114751783081))) (node (node (lf 11544002701) (lf 136902151184567) (lf 137454927315179) (lf 3375481)) (node (lf 990895282651873420) (lf 106115557171377) (lf 68727597867123) (lf 131953073193006)) (node (lf 58827831894059) (lf 48934106587207) (lf 2056415) (lf 136354475212896)) (node (lf 32439284441139) (lf 123160135155868) (lf 3375425) (lf 32439284441139))) (node (node (lf 792713258540826760) (lf 33539064487979) (lf 138554573168874) (lf 3539327)) (node (lf 794641) (lf 7047094345) (lf 2039929) (lf 1523770)) (node (lf 15906349229) (lf 48934106603545) (lf 3293443) (lf 138555109113976)) (node (lf 1482805) (lf 123709958095056) (lf 3473751) (lf 1482805))) (node (node (lf 5838921751) (lf 35738222026781) (lf 13577380161132188991568) (lf 85772107743256)) (node (lf 56628540203047) (lf 5033746447) (lf 136904768684216) (lf 131954281152576)) (node (lf 1071953480082833550) (lf 136354476007576) (lf 3260709) (lf 1071953480082833550)) (node (lf 31339772796967) (lf 131407277777063) (lf 3228003) (lf 31339772796967)))) (node (node (node (lf 4764852231) (lf 66524816023605) (lf 136355549880488) (lf 3375473)) (node (lf 6107127819) (lf 139101174472861) (lf 63228563054643) (lf 119857237147676)) (node (lf 11342766217) (lf 63228026200147) (lf 139105067180221) (lf 138552827412566)) (node (lf 132504104607919) (lf 68725718605853) (lf 3506487) (lf 132504104607919))) (node (node (lf 3154255887) (lf 106115288703129) (lf 68727060930667) (lf 3187075)) (node (lf 221199) (lf 12953551024) (lf 68727597867093) (lf 102266795671606)) (node (lf 10994736874783114616842) (lf 1540279456911474710) (lf 8658067569) (lf 133056342933606)) (node (lf 63225878470707) (lf 14967070935) (lf 3227973) (lf 63225878470707))) (node (node (lf 3422773267) (lf 1414163272303001626) (lf 16175194347) (lf 102264245534736)) (node (lf 6510092313) (lf 7181393995) (lf 66527500640313) (lf 126456320278586)) (node (lf 26941189349415) (lf 48934106505241) (lf 3482023) (lf 26941189349415)) (node (lf 4094107701) (lf 194620672491619) (lf 3391835) (lf 4094107701))) (node (node (lf 14362542231) (lf 68723570860061) (lf 132507192107185) (lf 105563317338136)) (node (lf 10847144912192706764806) (lf 183623408467982) (lf 16980598971) (lf 1753174)) (node (lf 62125695688749) (lf 1558296054712647754) (lf 3326247) (lf 62125695688749)) (node (lf 1396146124410372118) (lf 15571148966) (lf 3359079) (lf 1396146124410372118)))) (node (node (node (lf 11275534473) (lf 66524279021593) (lf 58830516477995) (lf 3482023)) (node (lf 14631010459) (lf 9298023808194401697948) (lf 1666395090623021106) (lf 131951865233436)) (node (lf 15637815465) (lf 63228026183699) (lf 139104664395965) (lf 131956025983066)) (node (lf 132503030833297) (lf 68725718491165) (lf 3359035) (lf 132503030833297))) (node (node (lf 3154239495) (lf 136902151184553) (lf 68727060930637) (lf 3416479)) (node (lf 237593) (lf 5839069255) (lf 13724936103172250435636) (lf 123157516910646)) (node (lf 7315234859) (lf 14899937495) (lf 8658034785) (lf 133056611369066)) (node (lf 102816619602099) (lf 6510288977) (lf 3359055) (lf 102816619602099))) (node (node (lf 12080873621) (lf 103366643826842) (lf 16040943791) (lf 119856431841296)) (node (lf 1417385) (lf 12175328519691929477130) (lf 13872528070709319761976) (lf 136351925076026)) (node (lf 1360113478899417102) (lf 66526963769369) (lf 3408159) (lf 1360113478899417102)) (node (lf 16443154611) (lf 57731273482311) (lf 3539291) (lf 16443154611))) (node (node (lf 5973155865) (lf 106115557187765) (lf 132507057856721) (lf 123155503644696)) (node (lf 127005875364007) (lf 7583965257) (lf 16846250203) (lf 1917034)) (node (lf 62126769446959) (lf 122610379350171) (lf 3359023) (lf 62126769446959)) (node (lf 100617327796375) (lf 66528037642343) (lf 3506535) (lf 100617327796375)))) (node (node (node (lf 5033385995) (lf 101717107974297) (lf 1630361895557480490) (lf 3277173)) (node (lf 121506572181645) (lf 4362575929) (lf 137455330025650) (lf 1425454)) (node (lf 32438747504683) (lf 6241853525) (lf 1139548160517701820) (lf 126458870415456)) (node (lf 132504104607889) (lf 123709890977949) (lf 3506491) (lf 132504104607889))) (node (node (lf 11678122127) (lf 9150449853405433594008) (lf 139104396091627) (lf 3408255)) (node (lf 204817) (lf 6912794631) (lf 139104933028021) (lf 133053121708086)) (node (lf 12685025453) (lf 14899929238) (lf 8657838145) (lf 136355548954736)) (node (lf 102266796671155) (lf 123710025179345) (lf 3178833) (lf 102266796671155))) (node (node (lf 47832447000599) (lf 137451504287898) (lf 70926084186217) (lf 131951059927056)) (node (lf 1368103) (lf 6241787981) (lf 136904835801273) (lf 119859653066816)) (node (lf 131403519221903) (lf 136903762043033) (lf 3522847) (lf 131403519221903)) (node (lf 12685058197) (lf 1612345848116297798) (lf 3375457) (lf 12685058197))) (node (node (lf 972878684850651272) (lf 139100906021045) (lf 1085498367919587536) (lf 133051108442136)) (node (lf 3288670247) (lf 62127843418129) (lf 68727329366109) (lf 2064508)) (node (lf 91882494649641645356941328) (lf 1126021967399051418) (lf 3506479) (lf 91882494649641645356941328)) (node (lf 1515577) (lf 13282196222757367775272) (lf 3359083) (lf 1515577))))) (node (node (node (node (lf 141838208024582) (lf 66524816023607) (lf 136905372803241) (lf 3244397)) (node (lf 3959644179) (lf 139101174472885) (lf 1990771) (lf 105563585773596)) (node (lf 7046897705) (lf 16107839632) (lf 14020102025498287898684) (lf 131955757547606)) (node (lf 97318524493969) (lf 53332555816989) (lf 3408183) (lf 97318524493969))) (node (node (lf 1171471) (lf 101717107875993) (lf 16779149547) (lf 3408249)) (node (lf 8117414155484147122316) (lf 106115490054320) (lf 66528306159701) (lf 133052584837166)) (node (lf 58827026554891) (lf 48934106587159) (lf 1958111) (lf 138553498501216)) (node (lf 63225610018867) (lf 138553297944732) (lf 3522881) (lf 63225610018867))) (node (node (lf 936845489248256140) (lf 33539064422427) (lf 131957302050988) (lf 83572547584016)) (node (lf 794689) (lf 7047159881) (lf 66528306077785) (lf 117660227125306)) (node (lf 15906218125) (lf 66526963769431) (lf 3326211) (lf 15906218125)) (node (lf 3825639475) (lf 123709958062288) (lf 3490135) (lf 3825639475))) (node (node (lf 47832446984199) (lf 68723839311931) (lf 13577380161132188991536) (lf 95667712540696)) (node (lf 56628003266567) (lf 183623811153990) (lf 16980599027) (lf 133053792796736)) (node (lf 130853629116558) (lf 1794139) (lf 3309861) (lf 130853629116558)) (node (lf 1396146674501828646) (lf 15973810407) (lf 3260771) (lf 1396146674501828646)))) (node (node (node (lf 4764917767) (lf 66524279119897) (lf 1925227) (lf 3408241)) (node (lf 6107389979) (lf 139100905971869) (lf 1666395641519816786) (lf 123155772080156)) (node (lf 15637749927) (lf 63228026216531) (lf 139105067049149) (lf 123159932829786)) (node (lf 132503030849681) (lf 68725987057749) (lf 3522871) (lf 132503030849681))) (node (node (lf 3154239499) (lf 136902151184565) (lf 62129722712109) (lf 3219847)) (node (lf 188431) (lf 12953518256) (lf 68727597867061) (lf 1490998)) (node (lf 10994736881380184383498) (lf 1540279456911376406) (lf 8658067553) (lf 136354877866086)) (node (lf 63225610002451) (lf 123160269373654) (lf 3293509) (lf 63225610002451))) (node (node (lf 5570256915) (lf 1414163272302936090) (lf 16175194343) (lf 105562780467216)) (node (lf 6510092305) (lf 6107521035) (lf 13872528070710125199448) (lf 128655343566906)) (node (lf 26941189316623) (lf 66526426882073) (lf 3514795) (lf 26941189316623)) (node (lf 7852204085) (lf 194621209362531) (lf 3440987) (lf 7852204085))) (node (node (lf 14362787991) (lf 68723839311901) (lf 132507192074449) (lf 1245208)) (node (lf 100617059377319) (lf 1712209) (lf 16846315755) (lf 1785946)) (node (lf 35737416622121) (lf 1558296054712647706) (lf 3162411) (lf 35737416622121)) (node (lf 101717107957927) (lf 130857454854310) (lf 3408231) (lf 101717107957927)))) (node (node (node (lf 1812062219) (lf 94298575369917379513745432) (lf 1630362445917470794) (lf 3359091)) (node (lf 14631256219) (lf 9298023808194401632412) (lf 138005152948403) (lf 133051376877596)) (node (lf 12416524425) (lf 12470404365078758055954) (lf 1139548161054703836) (lf 133055537627226)) (node (lf 106114751733905) (lf 105180088500219139439820828) (lf 3391803) (lf 106114751733905))) (node (node (lf 122887) (lf 136902151184537) (lf 68727060930605) (lf 3441021)) (node (lf 237585) (lf 56630687899719) (lf 139104933028083) (lf 126456051843126)) (node (lf 4094042157) (lf 122060287959190) (lf 8658034753) (lf 136355146301546)) (node (lf 133602945179827) (lf 12987084341976316444752) (lf 3440975) (lf 133602945179827))) (node (node (lf 1237015) (lf 137451571470514) (lf 16040911023) (lf 123154966773776)) (node (lf 1482921) (lf 5436448843) (lf 136905641238745) (lf 138550948364346)) (node (lf 1360113478899384334) (lf 66526426767385) (lf 3440927) (lf 1360113478899384334)) (node (lf 12685090997) (lf 57731273482279) (lf 3178845) (lf 12685090997))) (node (node (lf 119309428007063) (lf 106115557187757) (lf 132507057856689) (lf 126454038577176)) (node (lf 100067236446375) (lf 7584096337) (lf 16846250171) (lf 1966192)) (node (lf 62125695688721) (lf 137453853442267) (lf 3408175) (lf 62125695688721)) (node (lf 101167352135846) (lf 66527500754985) (lf 3539303) (lf 101167352135846)))) (node (node (node (lf 5033517067) (lf 136901614297269) (lf 137454927315179) (lf 3309941)) (node (lf 121508719730837) (lf 4362575921) (lf 16376553650) (lf 123156980039726)) (node (lf 58827026571307) (lf 7852466261) (lf 1139544861982818492) (lf 128657893703776)) (node (lf 8855234388183685070992) (lf 139103053766813) (lf 3522875) (lf 8855234388183685070992))) (node (node (lf 1179791) (lf 9150418326558640242840) (lf 132507057873069) (lf 3441023)) (node (lf 532505) (lf 5973286983) (lf 136355885498548) (lf 136351656640566)) (node (lf 11879686285) (lf 1777753) (lf 3162371) (lf 138554572243056)) (node (lf 133053122248883) (lf 123709890961617) (lf 3342675) (lf 133053122248883))) (node (node (lf 5838659603) (lf 1548349) (lf 62129722695761) (lf 133050571571216)) (node (lf 30239724216359) (lf 7315628109) (lf 136905574121688) (lf 123158187999296)) (node (lf 96768768655502) (lf 136904298930329) (lf 3178789) (lf 96768768655502)) (node (lf 16443220149) (lf 1612345848116297766) (lf 3490145) (lf 16443220149))) (node (node (lf 1269787) (lf 103916399599773) (lf 1085498367919587504) (lf 136349643374616)) (node (lf 3825541159) (lf 62127843385361) (lf 68727329235005) (lf 119861129461846)) (node (lf 106114751783085) (lf 137453719216282) (lf 3522863) (lf 106114751783085)) (node (lf 35737953558581) (lf 13282196226605859799080) (lf 3391851) (lf 35737953558581))))) (node (node (node (node (lf 1543626759) (lf 66524279136297) (lf 131957033582760) (lf 3342701)) (node (lf 6107127827) (lf 106115557073053) (lf 64329148555315) (lf 1277980)) (node (lf 11879653543) (lf 50033618231379) (lf 139105067245789) (lf 133055269191766)) (node (lf 132503030849705) (lf 68725718605909) (lf 3424567) (lf 132503030849705))) (node (node (lf 3154255887) (lf 136901614297257) (lf 16779165931) (lf 3424633)) (node (lf 990895282651824268) (lf 106115490054320) (lf 68727329415253) (lf 136351119769646)) (node (lf 58827831861259) (lf 47834326425623) (lf 16779165918) (lf 128658296356966)) (node (lf 63225878454323) (lf 15101321435) (lf 3547567) (lf 63225878454323))) (node (node (lf 936845489248239752) (lf 32439015923739) (lf 138554371817644) (lf 85771570872336)) (node (lf 4362313753) (lf 6107537483) (lf 66528306077753) (lf 119859250413626)) (node (lf 1062952877965025420) (lf 53332287348761) (lf 3350935) (lf 1062952877965025420)) (node (lf 4094074931) (lf 123709823844560) (lf 3539287) (lf 4094074931))) (node (node (lf 118209782161559) (lf 68723570860085) (lf 13577380161132188794928) (lf 100065759117336)) (node (lf 56628540137479) (lf 183623811153934) (lf 16980599019) (lf 136352327729216)) (node (lf 1450033) (lf 51133398278219) (lf 3326245) (lf 1450033)) (node (lf 1396146674501828630) (lf 130857454854310) (lf 3309923) (lf 1396146674501828630)))) (node (node (node (lf 92919001391241) (lf 66524816023593) (lf 59930565173291) (lf 3441009)) (node (lf 120409073885339) (lf 139100905906333) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 12416589993) (lf 50033618214931) (lf 139104664527069) (lf 126458467762266)) (node (lf 106114751766673) (lf 68725987057693) (lf 3178809) (lf 106114751766673))) (node (node (lf 122891) (lf 136901614280857) (lf 68726792478797) (lf 3375485)) (node (lf 1812127759) (lf 630857) (lf 13724918087124272185396) (lf 117659958689846)) (node (lf 1417261) (lf 1540278906820018198) (lf 8658067521) (lf 138553901154406)) (node (lf 63225878437907) (lf 1843297) (lf 3342661) (lf 63225878437907))) (node (node (lf 99516339658901) (lf 1414162721943142426) (lf 16175194287) (lf 1179664)) (node (lf 368681) (lf 7181262859) (lf 13872528070710125199416) (lf 131953878499386)) (node (lf 25841409253391) (lf 66526426865689) (lf 3547567) (lf 25841409253391)) (node (lf 12416622771) (lf 194621209395299) (lf 3473755) (lf 12416622771))) (node (node (lf 1253401) (lf 68723570810909) (lf 132507192074417) (lf 117657945423896)) (node (lf 127005338443943) (lf 7583965261) (lf 16846315739) (lf 1835104)) (node (lf 26941189333009) (lf 1558296054712582170) (lf 3244331) (lf 26941189333009)) (node (lf 101717107957911) (lf 15973802150) (lf 3424615) (lf 101717107957911)))) (node (node (node (lf 2885804043) (lf 94300641436780481642561560) (lf 1630362445917470762) (lf 3391859)) (node (lf 6241361947) (lf 9298010295745849426076) (lf 16779215091) (lf 136349911810076)) (node (lf 15637881001) (lf 6241820755) (lf 1139548161054703804) (lf 136354072559706)) (node (lf 132504104607913) (lf 105181121531399715324264476) (lf 3440955) (lf 132504104607913))) (node (node (lf 3154239495) (lf 136901614182553) (lf 13429734148749316948012) (lf 3359103)) (node (lf 532509) (lf 6912925767) (lf 136905641320629) (lf 128655075131446)) (node (lf 7315267629) (lf 14497276054) (lf 8657969249) (lf 138554169589866)) (node (lf 133603213615283) (lf 123710025212121) (lf 3457359) (lf 133603213615283))) (node (node (lf 3691192343) (lf 1126003273486450842) (lf 1080995317913796782) (lf 126453501706256)) (node (lf 1482925) (lf 6241755211) (lf 136905641238713) (lf 1572928)) (node (lf 1360112928808026126) (lf 136904298930391) (lf 3473695) (lf 1360112928808026126)) (node (lf 12416622741) (lf 57731273252903) (lf 3244381) (lf 12416622741))) (node (node (lf 828746454143238280) (lf 106115557187741) (lf 132507057660081) (lf 128653061865496)) (node (lf 126455515512999) (lf 6510223377) (lf 16846119099) (lf 1982578)) (node (lf 62126769446957) (lf 122060556427418) (lf 3440943) (lf 62126769446957)) (node (lf 101167352135830) (lf 66528037642313) (lf 3309929) (lf 101167352135830)))) (node (node (node (lf 95118293082253) (lf 106115288719529) (lf 137454927315179) (lf 3342709)) (node (lf 990878240020267148) (lf 4362543153) (lf 16779206834) (lf 126455514972206)) (node (lf 58827831877675) (lf 7852499029) (lf 3129472) (lf 131956428636256)) (node (lf 8855301943827363070096) (lf 139103322218653) (lf 3309885) (lf 8855301943827363070096))) (node (node (lf 1425551) (lf 9150449853405433495704) (lf 139104127639725) (lf 3473791)) (node (lf 794649) (lf 7047028807) (lf 138554908754100) (lf 138550679928886)) (node (lf 15906250925) (lf 53332287348821) (lf 3187075) (lf 136355683172466)) (node (lf 133053390684339) (lf 1013431976714764496) (lf 3359063) (lf 133053390684339))) (node (node (lf 47832446984211) (lf 35738222026805) (lf 70926084153393) (lf 136349106503696)) (node (lf 56628003282983) (lf 5436432399) (lf 136905574121656) (lf 126456722931776)) (node (lf 130853696299174) (lf 123159866687640) (lf 3195173) (lf 130853696299174)) (node (lf 16443154581) (lf 1612345848116068390) (lf 3514795) (lf 16443154581))) (node (node (lf 3959660571) (lf 139100906021037) (lf 1085498367919390896) (lf 138548666662936)) (node (lf 7046766631) (lf 62128917192721) (lf 14020102025498824900700) (lf 123159664394326)) (node (lf 97318524526737) (lf 137453853434010) (lf 3178801) (lf 97318524526737)) (node (lf 66524279136309) (lf 136905372803303) (lf 3441003) (lf 66524279136309))))) (node (node (node (node (lf 2617368583) (lf 66524279136281) (lf 136355080093864) (lf 3285391)) (node (lf 3959644171) (lf 139101174472877) (lf 64329148424243) (lf 117658213859356)) (node (lf 12416524455) (lf 63227757764691) (lf 139105067180253) (lf 136353804124246)) (node (lf 106114751783057) (lf 68725718605901) (lf 3473719) (lf 106114751783057))) (node (node (lf 139279) (lf 136901614297241) (lf 1941613) (lf 3449251)) (node (lf 221207) (lf 12953551032) (lf 68727329415221) (lf 138550143057966)) (node (lf 10994520702001000833034) (lf 1540279456911474758) (lf 8658067577) (lf 131956831289446)) (node (lf 32439284424723) (lf 15101321431) (lf 3178821) (lf 32439284424723))) (node (node (lf 3422740499) (lf 1414163272303001642) (lf 138554573168812) (lf 100065222246416)) (node (lf 6509797393) (lf 7181279307) (lf 66528305946681) (lf 123157785346106)) (node (lf 1433647) (lf 66526426882121) (lf 3449251) (lf 1433647)) (node (lf 7852171315) (lf 63229100089443) (lf 3359067) (lf 7852171315))) (node (node (lf 12215058583) (lf 68723570860077) (lf 13577380161131920359472) (lf 102264782405656)) (node (lf 10847144907794660253702) (lf 183623811121166) (lf 16980599003) (lf 138551351017536)) (node (lf 35737416622125) (lf 50033349713947) (lf 3211559) (lf 35737416622125)) (node (lf 1396146674501730326) (lf 130857454854310) (lf 3342691) (lf 1396146674501730326)))) (node (node (node (lf 11275468937) (lf 66524816023577) (lf 59930564976683) (lf 3457393)) (node (lf 12483526811) (lf 9298023808194401697964) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 11879653513) (lf 63227757748243) (lf 139104664527037) (lf 128657491050586)) (node (lf 132504104607917) (lf 68725718556701) (lf 3211577) (lf 132504104607917))) (node (node (lf 3154239499) (lf 106115288604825) (lf 68726792478765) (lf 3391869)) (node (lf 157231907782670) (lf 178126521466952) (lf 13724936101522781667380) (lf 119858981978166)) (node (lf 4094009387) (lf 122610110881943) (lf 8658034801) (lf 131957099724906)) (node (lf 11289920813158069854226) (lf 53332555800657) (lf 3162443) (lf 11289920813158069854226))) (node (node (lf 12080840853) (lf 138001394393267) (lf 16040943847) (lf 117657408552976)) (node (lf 160532187676712) (lf 58829979607051) (lf 13872528070710125068344) (lf 133053390143546)) (node (lf 1360113478899417126) (lf 66526963769417) (lf 3383707) (lf 1360113478899417126)) (node (lf 12685058227) (lf 1892455) (lf 3490139) (lf 12685058227))) (node (node (lf 5972893719) (lf 95509714830349899516968988) (lf 132507191877809) (lf 119856968712216)) (node (lf 127005875314855) (lf 6510223433) (lf 16846315707) (lf 1884262)) (node (lf 62125695688745) (lf 1558295504352788506) (lf 3309867) (lf 62125695688745)) (node (lf 101717107859607) (lf 1908841) (lf 3457383) (lf 101717107859607)))) (node (node (node (lf 2885902347) (lf 106115288719541) (lf 1630362445917274154) (lf 3424627)) (node (lf 6241624093) (lf 1581121) (lf 137455330025650) (lf 138548935098396)) (node (lf 15637749897) (lf 7852433491) (lf 1139548161054572732) (lf 138553095848026)) (node (lf 132503030800529) (lf 139103322218715) (lf 3473723) (lf 132503030800529))) (node (node (lf 385039) (lf 7084382990303170461848) (lf 13429788193594314162220) (lf 3383707)) (node (lf 794653) (lf 5839052807) (lf 139104664576181) (lf 131953610063926)) (node (lf 7315365933) (lf 122060287959190) (lf 8657969217) (lf 133057014022256)) (node (lf 133603213631667) (lf 123710025212113) (lf 3490127) (lf 133603213631667))) (node (node (lf 5838675991) (lf 137451571470490) (lf 1974385) (lf 128652524994576)) (node (lf 12081004712) (lf 7315497035) (lf 136905641107641) (lf 117660629778496)) (node (lf 131403519221927) (lf 123709622509721) (lf 3490079) (lf 131403519221927)) (node (lf 16443187381) (lf 56631493189671) (lf 3318163) (lf 16443187381))) (node (node (lf 972878684850667656) (lf 139101174472891) (lf 132506789224625) (lf 131951596797976)) (node (lf 126456052383911) (lf 7583965201) (lf 2072701) (lf 2031736)) (node (lf 62126769446953) (lf 1126021967399051418) (lf 3457327) (lf 62126769446953)) (node (lf 101167352037526) (lf 66528037642281) (lf 3342697) (lf 101167352037526)))) (node (node (node (lf 11543904397) (lf 106115288719513) (lf 15973843179) (lf 3252619)) (node (lf 990895282651873428) (lf 11806492703664571351088) (lf 2007157) (lf 128654538260526)) (node (lf 32438747488267) (lf 1761367) (lf 2056431) (lf 133055940280416)) (node (lf 1466419) (lf 138553499295962) (lf 3350935) (lf 1466419))) (node (node (lf 114910844559501) (lf 1531963) (lf 139104396091565) (lf 3506559)) (node (lf 532497) (lf 5973352521) (lf 138555110105268) (lf 105565599039546)) (node (lf 12684992653) (lf 66526426882133) (lf 3195139) (lf 138554706460786)) (node (lf 133053390700723) (lf 123709958095064) (lf 3424599) (lf 133053390700723))) (node (node (lf 5838659591) (lf 35738222026797) (lf 62129454063665) (lf 138548129792016)) (node (lf 30239724199943) (lf 5436399631) (lf 136905573990584) (lf 128655746220096)) (node (lf 130853696299150) (lf 136354006220952) (lf 3227941) (lf 130853696299150)) (node (lf 1499191) (lf 1612345298024710182) (lf 3162467) (lf 1499191))) (node (node (lf 6107144219) (lf 139100906021021) (lf 1085498367650955440) (lf 100066027552796)) (node (lf 3825606697) (lf 101553901350691461164236816) (lf 14020102025498824900668) (lf 126458199326806)) (node (lf 132503030849709) (lf 1810525) (lf 3162419) (lf 132503030849709)) (node (lf 35737953558569) (lf 132506789404841) (lf 3457387) (lf 35737953558569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0e32981730d35 0x15d22f4c6370bd1 0x1d1e2f687458c4e 0x1d2638c83f10e41) (w 0x18922d1c54d0b45 0x189c306474b8c4e 0x22c36346258c4a 0x15c631b85708e9b)) (q (w 0x1b223a7c3f10995 0x14723a8c70d0116 0x18822a7c54f0c6a 0x18dc2ec47538c6e) (w 0x1d5e31b86348eab 0x16422ecc51d0bb2 0x15242f745918c6e 0x18823acc3df0bdf))) (q (q (w 0x1d6e28e87578eae 0x10222c0c7530b01 0x18dc30447538216 0x15623afc6350ebb) (w 0x3840a745598a9a 0x1d8e2b886088ec3 0x152c3b2c63f0a39 0x4840a847678aae)) (q (w 0x156c314857e8ed3 0xa7a0d7c0cf035e 0x75c25f457f84c6 0x12ac13284fe8ed7) (w 0xfdc231476d8a4e 0x1894231476f82de 0x149c21483f109a2 0x1dc60e681b88c4b)))) (q (q (q (w 0xabc2ea861f0b51 0xd6427043938726 0x175625984988b53 0x1b4a3b9c4390835) (w 0x35a3bac6e704ea 0x9fc35f47778452 0x176a3bac7750512 0x18442da45db8bba)) (q (w 0xaaa3bcc63d0b6b 0x17742db477b832a 0x1df62a385848b6f 0x1baa2e3c6370b8d) (w 0x152c2cc477f811a 0x1e0e31885928f03 0x1e042e747858aa2 0x1dfe3bf86c08f03))) (q (q (w 0xa522e3c5c70c59 0x1e1e15382ab0272 0xabc3c4c5450b59 0x18ec28e478b8aca) (w 0x146409e82a88c77 0x8bc3bb478d850e 0x1e46078815c8f1f 0x9223c9c5490aed)) (q (w 0x152c2c44795833e 0x16fe31385be8b13 0x154a2dec6370b79 0x184431e47978efa) (w 0x54c2bbc51d0aee 0x15ee2a6857a8f33 0x16ca2e2c5c502a6 0x5ec154479b8b7e))))) (q (q (q (q (w 0x18ba3cfc2870f3b 0x152c2ab47a18c62 0x1b6c10187208f47 0x18ac2ae47a58d62) (w 0x35a2c7c0cf0b1e 0x9cc3c747a78302 0x1eae0bd80d68f53 0x152c2bc47ad8d4e)) (q (w 0x1a9a2a5c55702a6 0xaba2abc7ad0302 0x8bc06b47ad8b4e 0x1ec614382a88f5f) (w 0x151606785450ac9 0x1eaa2b2c4b309bd 0x9cc12947ab8302 0x1ed60c482a48f67))) (q (q (w 0x17223dbc7830b05 0x17b41ee47b98c62 0x149c39045478a8e 0x14d439047bb8a56) (w 0x14c435d47bd8a5e 0x1eac3d847bf8d62 0x1d142c247b181ae 0x1d1608880d68b0b)) (q (w 0x4e426f84e103b6 0x1f0e0c782a88f83 0xd6c3e047c5850e 0x1f0610f82a70556) (w 0x26e0ec809b00a1 0x1c323e3c6270b65 0x1b8a3e4c7290616 0xf723e5c6d90616)))) (q (q (q (w 0x1fc38547cd87e2 0x14c439547cf8d16 0x101c23d47d18e32 0x74424981bc8fa7) (w 0x1b2403e868c8927 0x18fe2ee863e8fab 0x1ef438e85310e71 0x9c40d882528faf)) (q (w 0x15262a4860e8fb3 0x1a2c39183890e15 0x10860a084208c1f 0x92a2fcc6370bf1) (w 0x8e23edc2690242 0x8ea11cc23d01a6 0x185a11ec0d101aa 0x1f7e2ca87dd8c4e))) (q (q (w 0x11ea3f0c2a104a5 0x18dc30947e3888a 0x18de213847a8c27 0x1f9635780e10e19) (w 0x18543f3c6310b05 0x1fae0e982948fd3 0x9523f6c62109a1 0x5523f7c1cd03a6)) (q (w 0x18a429d47f18b0a 0x33c001855b0fe7 0x46e08d81230feb 0x1852251c4a3099d) (w 0x1fa40f247f78c62 0x1fe609081548fd3 0x14ee29e853b0005 0x182a29ec7830bd5)))))) (q (q (q (q (q (w 0x128424745eb8f42 0x79c2c084d08ff7 0x1ffe31885728ffb 0x80c33d45938b26) (w 0xa5415248018402 0x34406981951007 0x1b4409086a4900b 0x15362a6859a900f)) (q (w 0x18b22cdc0e107bd 0xe3427e45918b22 0x202e213841c9013 0x145a2d8c75d0b61) (w 0x78a3aec49f04b6 0x80c37b480d8f6e 0x1ffc30a480f8daa 0x17fe30885fe8c2b))) (q (q (w 0x4e40af46118b2e 0x144c0ed84ba9023 0x6a412448138a32 0x205e0908416902b) (w 0x184620b86110495 0x160c40cc6310bf5 0x109c24f85149037 0x207e10e82a4903b)) (q (w 0x17f2410c4750885 0x122c20986170c4e 0x185e2a682468bfb 0x17ea3b1c76302a1) (w 0x109c23c45fb8ffe 0x16be31485ae8fff 0x1b92411c4290a05 0x10a42324825840e)))) (q (q (q (w 0x189e31385ec904f 0x11e423e8111080d 0x17263f385c89053 0x136c27081d70979) (w 0x20ae1a584ce8fcf 0x1012416c3ef09c1 0x20be26d84df022a 0x105a418c11109c1)) (q (w 0xf4c23148338bfe 0x165c3c9815087a7 0xaac0e982a8906b 0x34c06a819b106f) (w 0xc3f985a69073 0x73c15345a7855e 0x1fd23f9c7710372 0x12fa41dc1a1034e))) (q (q (w 0x35a41ec51103b6 0x9d41d1483f821a 0xd5419b484184ee 0xa9c086823a9087) (w 0xd5419848458552 0x21261f784dc908f 0x95a425c0f503e5 0x1e2c067484d84e6)) (q (w 0xaac09c82a68f17 0x21461cb8372909f 0x214e37d80810d0d 0x215626d811509bd) (w 0x215e27781b70939 0x133a42cc0f107d9 0x12843abc51d0eae 0x21763dc863890b7))))) (q (q (q (q (w 0x79242fc51d06d2 0xc2c0d4836b0b92 0xb1416585a68b93 0x218e0a0851290c3) (w 0x104a432c19508f5 0xc142d348678852 0x1fc1b64869861a 0x4f4222486b8592)) (q (w 0x94a436c47f08f2 0x1492437c1d103b6 0x2cc330487189de 0x138c28948738c86) (w 0x21de008804490eb 0x170a43cc38106d9 0x64c15545898b12 0x21f608280f490f7))) (q (q (w 0x18fe28e863f0b85 0x18e428e487f8656 0x220e13a82a69103 0x147431786310c71) (w 0xaba318c4fd0c5f 0xa2415345ad8b5a 0x221631684fe8c73 0x18d631a87550765)) (q (w 0x21fa2e1c5dd0b85 0x1534320475580c2 0x222628e824d110f 0x19042c5c5a50b15) (w 0x81c2d2c51d03ca 0x9a4124488b80b2 0x223e0fc82aa911b 0x7a2448c1150555)))) (q (q (q (w 0x34c07a48938b16 0x1d7c28e489583e6 0x225e1f883d88ebf 0x7ca44cc10d03ed) (w 0x41c270489b843a 0xf9244ec40107ca 0x17ac27e489f81de 0x1d4c1f645eb88c2)) (q (w 0xfbc230475387c6 0x21d625988749143 0x1012451c08b0499 0x22c1b648a58216) (w 0x16ae2d582ae914f 0x125424e81d1097d 0xabc3c485689153 0x15a631a851c855f))) (q (q (w 0x14722e7c5dd0b9d 0x1840f245dd910e 0x17762ee82488c6b 0xa922f6c7c70bd9) (w 0x21741b5478984b6 0xad417147c78a3a 0x1de63bc851c90bb 0x42443c22109bd)) (q (w 0x14bc3a748ab8212 0x1dbe297876e8e9f 0xa2a0c5410005 0x14fc00145438a86) (w 0x14fe2ad80ce8007 0x33a2adc55d019d 0x1584067455d8abe 0x33e2b180ce8abf))))))) (q (q (q (q (q (q (w 0x14722b0c6410a39 0x18a42ef451d8c7a 0x15ae314856a8ac7 0x156a001c62b0005) (w 0x187c2f0455b8c56 0x157630f855c8bbf 0x157a2f0c6070bc5 0x175c2a0455f8c0e)) (q (w 0x16ae2eb85aa8a83 0x15fa2a1c59f0a85 0xcfc2d5457f8a5a 0x2b4174459f868e) (w 0x16fc2da836f065a 0x220431d851d0f72 0x178e164885c8baf 0x4f4068840708fd))) (q (q (w 0x2232303c829088a 0xafc3c5461f8102 0x18a62a785a0857f 0xba2315c75f08c9) (w 0x112c292463d8f36 0x145c0a084428c83 0xadc15885a690bb 0x22b614282a8911b)) (q (w 0x21aa457c7b91101 0x12fc24c48b18712 0x22d62a185e69167 0x21b245bc11d0f15) (w 0x9dc28c48b987fa 0x1e260fc87889177 0xcca315c4290c55 0xc4443048bd80ca)))) (q (q (q (w 0x22fe2e3836a8623 0xa9a460c62d0a01 0x173c2f848c383f2 0xb2415a83d906d2) (w 0x223e0b2888e8be3 0x9a404088bf0a01 0x187c243836a917f 0xac4430461f8a02)) (q (w 0x17d2463c2b7118b 0x150c2fb45f58b56 0x104c2ff85c09193 0xb2415a83c7064e) (w 0xe2445f48cb8616 0x10cc218878a917f 0xa9c09c819a8867 0x9cc15448cd8556))) (q (q (w 0x11dc15548cf831e 0x234e3af846091a3 0x187a42ec85d0a25 0xdaa30fc3890102) (w 0x172a46ac07f0712 0x87c15348d78fba 0x236e02780a491b3 0x217a46ec3ef08f1)) (q (w 0xbcc2b4485f8592 0x23860cc82a891bf 0x132c26881cb095d 0x228630488a0895f) (w 0xb8a471c4b7092d 0x104a472c2d905aa 0x17da473c2db05aa 0x113c21248e98a8a))))) (q (q (q (q (w 0x23b624f849691d7 0xf62477c27704ad 0x1ec3ca48dd91ba 0x1e5627683770932) (w 0x2182475c4eb11d5 0xad419348f180be 0x23d615a832a91e7 0x10cc1068177053d)) (q (w 0x140c28084ab0952 0xa9c04d807891ef 0xbb421884608137 0x23ee0db81f291f3) (w 0x18da028c05100f1 0x664155463782ca 0x15742b6812891fb 0x157611082a48253))) (q (q (w 0x22e22b6c4e706ed 0xcec26f48b98896 0x2406227852491ff 0x240e187805b0659) (w 0xe2e1c5833d0765 0xaaa482c4490a49 0x8cc27049078466 0x12e410d84dc9213)) (q (w 0x10f413e85189217 0x12e413c8516921b 0x39e2b380e6921f 0x49a488c1bb04a5) (w 0x122a2b5c53f0ad6 0x137a489c63b0fba 0x76c25e49158436 0x10f41468518922f)))) (q (q (q (w 0x894270491989ca 0x247608684e09237 0x1492188c3090621 0xc2c479491f89e6) (w 0x245231fc63f1243 0x50428b4915896a 0x249621f85149247 0x212a493c2730549)) (q (w 0x9a430f4929836e 0x24ae08884048c3f 0x1452496c917054d 0x76c12a492f887a) (w 0x1284280425583a2 0x5d40bb85449263 0x24d611082a69267 0x186e2d5861b0959))) (q (q (w 0x6e2073c0f901cd 0x76c1534937839e 0xaa249cc4bf0ed6 0x63c23e893b8282) (w 0x24fe1fe83e2927b 0x2506200823509c1 0xc9a4a1c30b0651 0x1e0412549458616)) (q (w 0x251e0cf81f28f03 0x172602c80810b91 0x13824a4c54d0495 0x24b426f494b8462) (w 0x25360eb8514925b 0x7ca4a7c4bd09b9 0x76c24b4951837a 0x13ac4804953839e)))))) (q (q (q (q (q (w 0x255e277825292ab 0x256625584a90865 0x5824adc08106d5 0x9a4281495d830e) (w 0xfd41fb843292bf 0x258e02481ae92c3 0x259604180870a85 0x59e0b3816b0a7d)) (q (w 0x5ae12b81cf04b1 0x57a4b3c18902b9 0x73c28b496982fe 0xad431e892092d7) (w 0x25b60da82528c7b 0x64c4b7c22f0555 0x25ce11482a692e3 0x63445649758502))) (q (q (w 0x25de14082a6915b 0x25e6022811710ed 0x25ee09c813d0a31 0x27404f813f003d) (w 0x25fe04087da92fb 0x46a4c0c2c906d9 0x164441149838092 0x23722c8c2690fb6)) (q (w 0x3641f648dd8bde 0x261e06c8152930b 0xfb41f780d90ff9 0x5fc3e947fd87c6) (w 0x1824233498981a2 0x209c09087629317 0x12540e881b88ec7 0x74424e41b9893a)))) (q (q (q (w 0xfb408580f2931b 0x48438d498f87c6 0x13d427889918d8e 0x203640682489327) (w 0x105a4cac593048d 0x101426e49978bf6 0x266e27681b89333 0x14924cec4e30a49)) (q (w 0x3743fa499f89ca 0x6a424740dd81c6 0x268e3fb848e9343 0x78a4d2c57b029d) (w 0x112421249a78352 0x26ae28889169353 0xde24cac99502a9 0x47c3fa43798736))) (q (q (w 0x4f422149ad8232 0x3644a349af8a2a 0x15ec2a6814f048e 0x26c60708718928f) (w 0x26ce0d08265048d 0x12324dac42909fd 0x13a412949b7878e 0x26ee25984949373)) (q (w 0x1ac24dec2f708cd 0x18419449b19362 0x1b3403e8690937f 0x270e08684dc9383) (w 0x10ee224843b0839 0xba24e2c2f305c9 0x16ca4e3c727056a 0x185c2b045478a8e))))) (q (q (q (q (w 0x15ba30bc2630b67 0x49e093856f8a82 0x3da45dc4e91175 0x27260af815b08a6) (w 0x10924e5c21f0d55 0x13bc0dd49cd89e6 0x1452128c25704a2 0x1dac24b49cf8976)) (q (w 0x2746226815c8ed7 0x274e36e82b50dad 0x5724eac1d304a5 0x273a4ebc10d020e) (w 0x273e13e843d09ca 0x26224ecc27d1221 0x27524c4c43f089a 0x41c0ad49d5839a))) (q (q (w 0xe0c34b49db821a 0x11444e649dd8702 0x57408380f693bf 0x15142f383ca93c3) (w 0x279616482e293c7 0x27224f3c2c905c9 0x35a4e4c18713b6 0xe3438b49db84e6)) (q (w 0x1cc24f4c9dd0d12 0x128432d49eb8942 0x128438949ed8cbe 0x27c61d183be93df) (w 0x1024f9c4b30a29 0x9c415340218042 0xb2c162886893eb 0x27e613880d693ef)))) (q (q (q (w 0x275a4fdc4250de1 0x11440b149fd8a3e 0x280619d83c293ff 0x27ee291852113f5) (w 0x183a501c9d701ad 0x8c4155460f93d2 0x281e2218514940b 0x28261bf833b077d)) (q (w 0xcca505c2770551 0x229426e433380ce 0xafa507c4bd141b 0x4cc07f81c905b2) (w 0x118c27f84fd08c2 0xfc423140ff8a52 0x284613b82a4857f 0x284e1fe844b08f5))) (q (q (w 0xb243b285b705c9 0x12042258406942b 0x8c45084a1788fa 0x146c0e984dc9433) (w 0x13d41bb4a1b8972 0x10a44694377811a 0xa2c28b48d38a52 0x287e0908414943b)) (q (w 0xa4614880d50525 0x1eec39185310e81 0x175627185d48527 0x1d661e387590a39) (w 0x1eee368834b0ccd 0x2886335834b0ded 0x288e35d834b0cc9 0x1382512c1410fa5)))))))) (q (q (q (q (q (q (q (w 0x4e406b4a278442 0xd0c1a586709453 0x19ec1a287209457 0xd443364a2d9456) (w 0x8741554a2f8dfa 0x1c1a519c1811463 0x1cd2516ca2d145e 0xce43744a358592)) (q (w 0x28e615a83dc946f 0x28ee0bd82870549 0x1f4a51ec2eb0779 0x3440a0815d01e2) (w 0x29060078078947f 0x7ca00fc01f0149 0x1f8a127c951049e 0x8cc1534a438806))) (q (q (w 0x27ce27189f2948b 0x1492523c1b101ad 0x14d43bc4a4988a6 0x1e4c00d81509497) (w 0xe042d7851d05a2 0x17641c583b30f5a 0x1d7c29a84650862 0x292c17282e70562)) (q (w 0x220a168c2f30a6a 0x1d6c3a7438b8466 0x16be09e88208863 0x28ba2ecc4e9121d) (w 0x13b424e475b9456 0x208627485248f5b 0x209a486c4e51219 0x11244cf48278a52)))) (q (q (q (w 0x267e27189ba921f 0x208a498c5271261 0x3544e749bb8a52 0x28ae2268698939f) (w 0x164249fc44b127d 0x34452145918a52 0x10c62978430945f 0x17aa42dc52710b5)) (q (w 0x14d446f45eb8a52 0x23be27488ee91bf 0x185a47cc52911f1 0x14a43b146178a5a) (w 0x9dc13884be8ec7 0x1c8c05b86969487 0x29361c489309497 0x35a4a6c94d054d))) (q (q (w 0xf1c1ed4a4f83b6 0x85c14182a494a3 0x35c10b82a494a7 0x295e10b80d694ab) (w 0x3ac06b4a59843a 0xf3252ec15d14b7 0xb2431e4a5f8bce 0x298e0e781bc94c3)) (q (w 0x7d2532c2b50e59 0x113451f4a67839e 0x29a60e7849a947f 0x35a535c0f11419) (w 0x7c424e4a6d850e 0x29c620483e494df 0x512539c45307d9 0xfc43a04145803a))))) (q (q (q (q (w 0xa1406b4a758e5a 0xf0a53cc28114ef 0x29f61818a7b86be 0x149253fc2f70ca5) (w 0x23a41fc4a8189da 0x23a6082824e87f3 0x126a541c10512a1 0x21f44a84a858366)) (q (w 0x2a260ed84dc950f 0x24c242cc45310b1 0x10145134a8b84d2 0x2a3e223841c951b) (w 0x2a4639483f10e79 0x2a4e39283f10e65 0x1c7c38589430df9 0x2a5e164836e952b))) (q (q (w 0x1c2254cc3f10ddd 0x1be254dc7050942 0x106254ec6f50942 0x138c4714a9f8592) (w 0x2a8e17585e29543 0x1f4a552c03b02c1 0x9cc4fc4aa7888a 0x2aae197835c9553)) (q (w 0x7d240fc195103d 0x112420d4aad80ca 0x2ac60db876a955f 0xdca559c43f0a31) (w 0x12ec4924ab5874a 0x2ade1f889bc924b 0x253a55cc7d91165 0x34c082811111f6)))) (q (q (q (w 0xbee17d84329577 0x88455ec4ef1561 0x2a7654e86f6957f 0x1cda560c17b124d) (w 0x1c52561c73b0942 0x15aa562c6950712 0x604152456b825e 0x2b2602b8942958f)) (q (w 0x1092511ca230d59 0xfc42664acb88a2 0x2b3e0488256959b 0x57a568c54908cd) (w 0x291a569c44d0316 0x255a56ac18d0326 0xec0b14957836e 0x2b66274851495af))) (q (q (w 0x2461cb839d0121 0xce256dc4bb15b1 0xd2c4a14add83de 0x58c0be803a95bf) (w 0x5f62218ada8077 0x2b2c570c44315b1 0x2b96212844295c7 0x12f2573c35b00d1)) (q (w 0x2b6a574c1b70362 0x10720bec17d027a 0x17c2575ca8f027a 0x3bc1f645f18616) (w 0x149c317893095db 0x18b4476850095df 0x100c4a748ed8a9e 0x2bce1d4852495e3)))))) (q (q (q (q (q (w 0x253a460c54f1181 0x26a57ac2310802 0xaac1df809b821e 0x2bde0d481e4821f) (w 0x2be63b285b705d1 0x145a57dc4eb0a49 0x218e273886309ce 0x2bf611180eb03ed)) (q (w 0x35a57fc2211165 0x1f43444b01887e 0x17c61e385f09607 0x265e09089970ed1) (w 0x53a3b9c4e50ee5 0x1da230ac48d0c2a 0xa0c5364b058af6 0x1372584c2a7160f))) (q (q (w 0x29843614b0b8966 0x1b2c36786c90d8a 0x1846090861094c3 0x2c0a586c2c90e15) (w 0x6545024b0f8116 0x78a584cb091623 0xf1c0708a1f1036 0x112c1f1481b8352)) (q (w 0x2c5613b89b89627 0xfec16b83170be9 0x124424682bd0202 0x53c1ed83df0832) (w 0x1e4c1e381211036 0x1fdc2c385ff0bde 0x3840d481e30b06 0x17d622487728203)))) (q (q (q (w 0x8ac3b9c23101ad 0x2b62584cb091037 0x8ac06b4b1784ee 0x2c6e06c815c9633) (w 0x2c7603080550cd9 0x12ea584c7c51611 0x138c584851b03ae 0x1a14063864c963f)) (q (w 0x35a590c6ed018f 0xf04590801f03aa 0x7e08681990b5e 0x2c7433280570d59) (w 0x10fc00f82a883ab 0x7e2728521163e 0xa84284c50908f5 0x2f43294b1d8a3e))) (q (q (w 0x14c41d94b1f8172 0x219452b4b2386a2 0x7c283847b031e 0x269a592c51f163a) (w 0x19943398b2781c2 0x176c59186670cf2 0x14c42b087650b16 0x2c8e0fc86990dee)) (q (w 0x3840a78585134d 0x1b1c38d87190242 0x1b022c2c71f0d62 0x1bac37a86e90b92) (w 0x1aac33586850662 0x13a429083bb073a 0x2ca61bf84e309ce 0x2c8c59485850d35))))) (q (q (q (q (w 0x2c941f180d70452 0x5940c4818f05d6 0x141c432847b08f2 0x7e458e801f06fe) (w 0x1394274851f1612 0x1424152401f89c6 0xf6a283c01f0a3e 0x189c24689a7098a)) (q (w 0x15cc2ba87f70efa 0x6a41e380e1029e 0x1abc38a870d0242 0x142638787130d8a) (w 0x1b022c2c283054d 0x20d4125469b8242 0x1b04090808b006e 0x62434c82a704b6))) (q (q (w 0x13a400f850702ca 0x2c4c34c85090de2 0x139427384e91612 0x141c0c4816509c6) (w 0x1e4c01b87688a13 0x22c1268597106b 0x59427286f10242 0x1b0428381890d32)) (q (w 0x6540c4884b033e 0xf8c274801f0a0e 0x298c42548658a3e 0x2c0c1254b13854e) (w 0x1e0c153825b0512 0x48401287690ae6 0x219438786c50ca2 0x139427384e90d32)))) (q (q (q (w 0x6240cc8165003e 0x158200fc5090a0e 0x2c142b04507934a 0x219601287688a13) (w 0x14724d2c44b07c9 0xdc1744b038a52 0x79a591c2b5163b 0x7e41514b2580c2)) (q (w 0x2a860da8aa09653 0x33a595c1a703d1 0x7ca596c0fb0396 0x170c54a4b2f8442) (w 0xea403086fc952b 0x268618589a09663 0x1c9247fc49f11fd 0xb9c17282b50592))) (q (q (w 0x1ad407087249667 0x287a59ac1530ed2 0x61c1544b378852 0x94c0f5815c9673) (w 0x2cf60c682a89677 0x18aa59fc2b505cd 0xdb25a0c52905ee 0x225445947818f02)) (q (w 0x2d0e2f283ca912b 0x2d1625084ab13c5 0x53c0a8800701d1 0x2d261798826968f) (w 0x14ea576caed01ad 0xd6c26f4b4b810e 0x26961f789a4969b 0x15825a7c30108f9))))))) (q (q (q (q (q (q (w 0x1ec1be49499292 0x140c207836c96a3 0x2d560ed829496a7 0x1e161258785015d) (w 0x137a5abc5491605 0x35a5acc4b50456 0x3c03a4b5b839a 0x118a03ac1d303b2)) (q (w 0x12c240ec4cd103a 0x12cc28b4317862e 0x13942d744b189c6 0x2d761e085170a36) (w 0x5725afc44d13ad 0xaf41fd4b6188a6 0x12025b1c3db07be 0x2b40f4497992f2))) (q (q (w 0x1fd25b2c155015b 0x20c5a547f581b6 0x37c06d853f1697 0x91c4d98b6504ce) (w 0x15342c5857b1112 0xd3c1d942678ac2 0x35c11582a6869f 0x16ce09085b296cf)) (q (w 0xc5e24683170921 0x15142b1861d0792 0x5940a94b698a7e 0xc4015854096d7) (w 0x2dbe08c814e96db 0xc0421c844908f9 0x2dce18083c096e3 0x2d323c2c0370f09)))) (q (q (q (w 0x135c1df4b758466 0x2de6273837296ef 0x212a5bdc121048d 0xf1c2484b7d8366) (w 0x24ae4958b0a96ff 0x227a485c4051215 0xb5c21b489f822a 0x220440c841885af)) (q (w 0x7ca5c0c3c7086f 0x10c25c1c1cf03a6 0x205a5c2caef1412 0x3ac4a848178592) (w 0x1da42c9824a970f 0x34c03a45938242 0xff40c4884a80eb 0x128434b4b898442))) (q (q (w 0x57c34c4b8b8d26 0x9662908258971b 0x1a625c7c5211151 0x3640a5816182c2) (w 0x95a0a5c1650046 0x148424e4b9184f6 0x2e5629082529727 0x2e4a5cbc15d0d31)) (q (w 0xad42cd4b99836a 0x2e6e0cf849c8b37 0x284a5cec0370d31 0x1092509c1410272) (w 0x23fc2474b9f8a42 0xbd4179865891ff 0x2e8e20080d69743 0x7da5d2c5211099))))) (q (q (q (q (w 0x3c44e84ba78216 0x1f663ec80d69753 0x57246ac30b11a9 0x1c725d5c0eb0302) (w 0xd7426f4bad8a52 0x23061c088c0975f 0x19a25d8c0f307d9 0x752400c801104a)) (q (w 0xe84258431f863e 0x2ece0708798904b 0x2ed6290827d04a5 0x9f4431837104ad) (w 0x3540dd48638a42 0x38415a8758976f 0x1bb429c86d49773 0x2ace13e8ab28a73))) (q (q (w 0x148424a4bbb8a42 0x2efe13e80d6977b 0x19425cfc523173d 0x2e425e0c65f0702) (w 0xea43744b918a42 0x1a4403f87109787 0x14c19d8334978b 0x2f260cf85dc978f)) (q (w 0x25425e5cb7d01ad 0x90c0a84bcd81de 0x2f3e04285a68487 0x2ede5ca8bb701ad) (w 0x1aaa5e8c1b51729 0x6ec5ca4bd380c2 0x2f5e21c842297ab 0x13825dfc279177d)))) (q (q (q (w 0x42c4a84bd98806 0x27a2b2c4e10aca 0x7da026c04d0516 0x201c39941098212) (w 0x148c2908420900f 0x2f761ac833497b7 0x86610c81b31559 0x119a30dc2c10c35)) (q (w 0x1fc40f44bdf92c2 0x2f8629187528fe3 0x1bb25f1c1a90bb9 0x148c1f64be58186) (w 0xd3e177834e97cf 0xc461b6831106d5 0x137a5ecc23517b1 0x28e2116c22d096a))) (q (q (w 0x148c4e64be981c2 0x2fb60908a9e97d7 0x27964f2832110bd 0x2fbe0d4830b0921) (w 0x2fc623d81410fc5 0x2fce147813f0139 0x263a084c10900ed 0x1dd43414bf58a46)) (q (w 0x8562c782148eeb 0x1b522c7c4b509b9 0x23241fd4be597ca 0xb3417780e301fa) (w 0x2cfc481875907b2 0x16d41e382b51646 0x18ec2df851d0bde 0x38c18385a681fb)))))) (q (q (q (q (q (w 0xc9c16682c705de 0x2c8c59f89030eb2 0x14742da82b50686 0x1a0a071c63b0b7e) (w 0x48445142c7816e 0xc9e1c1886a85df 0xdaa1c1c14108f5 0xfee1858943014e)) (q (w 0xb3e04482cf06dd 0xbba27ec5c709f9 0x3843fc45c78352 0x1ae43948731006e) (w 0x9dc153486b8d9e 0x1b0401b8b349147 0x1a02464c2ab02ca 0x23245f24903816e))) (q (q (w 0x232634c85610af6 0x23225fbc0e114a1 0x35a464cbe51146 0x15341774bf9832a) (w 0xf1c16484190c02 0x1adc5fdc1a90242 0xdc3f84bfd8a6a 0xea4374806117ff)) (q (w 0x6a45fe87111803 0x1adc07086cd0242 0x1c9c39788a30a6a 0x1bdc29a8b090e6e) (w 0x232434c8be50a62 0x1c2c5988bfe9193 0x232646486ec9663 0x1c925fec9210e49)))) (q (q (q (w 0x2ffe36586b5164e 0xfcc164811b0831 0x6ac0d186d10016 0x78c4d381e707b6) (w 0x189c3be80e10eb2 0xf1c44088190c76 0x2c5f686a88017 0x2e4408819078e)) (q (w 0x2c36485c70d65 0x18ec3be886b17fe 0x15842bd88810f06 0x68e0308bc28017) (w 0x3844d381e70d8a 0xea407186e88b8f 0x171c35786bb006e 0x171e03086e881c7))) (q (q (w 0x1acc38681a315ed 0x21ac5ff80e30d92 0x15843be857b0016 0x9dc5db400b8c76) (w 0x1b1c3be8b2681c7 0x18ec358871f0e32 0x404368400b8016 0x24920d1c7330e7a)) (q (w 0x14c43764925850e 0x1efc3de87d10346 0x8bc11480e30016 0x2f9446481f90466) (w 0xdc5d940e38d32 0x7a20d1c2ab02ca 0x1c3c0d483a90b8e 0x3f437445c78d96))))) (q (q (q (q (w 0xb2435780370752 0x4841e38b370832 0x68c35486b50d7a 0x21ac26088811032) (w 0xa9a07ec5610af6 0x6a42d981a384b6 0x1b2435987250e52 0x171c0d188c08f7b)) (q (w 0x1df439987350942 0xd9c24845c78c76 0x4840d488890832 0x220440c863b0fba) (w 0x10644c1848c8f7f 0x7f426283810622 0x1b4436982b90592 0x20643dc87dd0f7e))) (q (q (w 0x40c3ac82bd1102 0x18ec31383c707b6 0x2b444441fd81c2 0x1df409081a902aa) (w 0x2b62b0857b0c76 0x2b43628bb91785 0x2b607085c703fa 0x6b406e803702a9)) (q (w 0x123421782cd0386 0xf1c25084150832 0x1ad435d86bd0242 0x18ec3ee80ad0d52) (w 0x15842bd88811032 0x1ef407e800b10d6 0x1a3a056c5610af6 0x7445ca40dd816e)))) (q (q (q (w 0x3f626e84bd122e 0x189c0708a5101b9 0x22c435741ad8c76 0xf6415a86ad0752) (w 0x1ad435e867f078e 0x1ee431d8627035a 0x2dc34641ad9102 0x22c438941ad835a)) (q (w 0x1ee45f487050752 0x1a4c31d88810c4e 0x1ae439487310e7e 0xe2c07e83ef035a) (w 0xc9c34b41c38d32 0x48c2a185ad085a 0x1064209804b0612 0xae4164885f06da))) (q (q (w 0xf1c44088190f72 0x1d64441812393ba 0x18dc5d941fd81c2 0xfc401b88090e06) (w 0x1c1c3438a9b0e12 0x46a166c3ef0a46 0x123413681550356 0xfcc2508501006e)) (q (w 0x1c5438b868913d2 0x2ee415c82cd0752 0x18ec3ee854f0c5a 0x1d641e385610af6) (w 0xaf40fe811b81c2 0x6ae44180e10eb2 0x14040cf825b1729 0x19fc250838d091a))))))))) (q (q (q (q (q (q (q (q (w 0xf1c0d586bb0d7a 0x153c31681ad0386 0x220c06e863b0fba 0x1a645f280e3015a) (w 0xe340d185008357 0x1cac396868d0942 0x70c2a7862d0356 0x1a6407180ad1106)) (q (w 0x22c434941ab97ca 0x6b644087b91106 0x1c141a182b50ea9 0x1cfc0d687130752) (w 0x1ae439e87290e62 0x2f9405681c30356 0x2f52056c0e30d32 0xaf409141ab84ea))) (q (q (w 0x189c07083db0eb2 0x6ac08d83c70c76 0x18ec31380e107b6 0x8a400586f1078e) (w 0x38c05681f90466 0x2b44e58be50d32 0x1ffc393411b97ca 0x28544e2863105d6)) (q (w 0x1c3401b82c90702 0xd0c1f786ff0752 0x1cb4250885b099a 0x16d4378811b0e56) (w 0x148c2a7851d0c42 0x2b40fc823301c6 0x1c1208dcbe50d32 0x260438983a900c2)))) (q (q (q (w 0x1a4c1c6825900f6 0x78c0f3819f0356 0x18ec440877d0f72 0x1ca4398873f01c2) (w 0x8a4005811b0d72 0x2f9405681f90466 0x2f52005c0e30d32 0x1b1c345827512ea)) (q (w 0x1ee438587bf1162 0xf1c37e88810752 0x1c7c38c87231772 0x2f94005871b0d62) (w 0x1b4a005c0e30d32 0x1c5a056c6bd17f6 0x4840d480ad1802 0x2b635e80e10da6))) (q (q (w 0x1cd4056838b1495 0xa4c295872d0e7e 0x6a45fd8b30815b 0xaaa08dc0e10242) (w 0x17cc2bd803716d6 0x1b1c07e83ef07b6 0x1c6407083c70236 0x2b438d86b10e3e)) (q (w 0x38c00582930466 0x2e5fa869917ca 0xaaa056c10507d9 0x2c2439940e38f52) (w 0x1be207ec7350e5e 0x63c06b411b8a56 0x6ae29081b88247 0x2b3439941ad8016))))) (q (q (q (q (w 0x1b420e1c7250e5e 0x7f636486cd159a 0xf8a136c5310ded 0x260438642b98812) (w 0x1aba166c1e301c2 0x1ee40e182cd1302 0x18ec44086210efa 0x67c24f82b90a9e)) (q (w 0x2c5458b807b06e2 0x1e3409e884d06fe 0x8cc117878f119e 0x148415382a903f2) (w 0x70e13b86990a46 0xae65e881950245 0x12cc412886315c1 0x2f940e181ac859b))) (q (q (w 0x9dc15c82a88387 0x1f5c1c582cc8573 0x6b413b81c30572 0x254a0e1c00b17ca) (w 0x25fc38a42b98a42 0x1b4439987410d2a 0xc2603e87da859b 0xc4636887410d2a)) (q (w 0xdc629a852b0e75 0xfce36681210e5d 0xfbc1ea83eb0e49 0xfcc2328467081e) (w 0x54406c82e505ce 0x18242bd85b502a6 0x148c2a785610a3a 0x103e138897287ab)))) (q (q (q (w 0x31a071c0e30551 0x103c06b81930716 0x8cc153827301c6 0x6b40058be5171e) (w 0xa0c4b9400b8386 0x2e00586ec835b 0xaac1538195160d 0x6b406b41c3843e)) (q (w 0xe2e10f82a7050e 0x2c2c01b87d707a9 0x4440828ba112a2 0x5940e1838b12e2) (w 0x70e10f82ab035a 0xe2e06980d50335 0x2f9400581c30d31 0x2c10f82aa8387))) (q (q (w 0x25d4063442d97ca 0x6540c788fd01ae 0x2f94005821f085a 0x171e4ba80d6885b) (w 0xaac153813912e2 0x270231bc21f0be7 0x182452580af1692 0x54c2bc85710f46)) (q (w 0x299c02980dd006e 0x18dc14a8b8301b2 0xa9c155813902ca 0x2f94005821f0d32) (w 0xf5206ec42d0386 0x1a641558165006e 0xf565d08371043e 0xaac466810503ed)))))) (q (q (q (q (q (w 0x15e609089948ae3 0x3745f283d50015 0xa9a06ec1c3085a 0x87c4b8840f13b6) (w 0x87c06e8883018e 0x2e3768be50016 0x2a06ec10501ad 0x1484547400b973e)) (q (w 0x2ef437a41c38a46 0x10b61398b3c87ab 0x18de06180bd0cd1 0x19aa354c52307c5) (w 0x2dc33046ad817a 0x127c24a46b9817a 0x1d6600586ac8e7f 0x2c523d4c3ad028e))) (q (q (w 0xe3434a47bd948e 0x87455d47bf8e82 0x1f6e05886968fa3 0x2f432147ff8cfa) (w 0x8743bd48098182 0x20960d980d68ef7 0x2542431c0290ca1 0x2a6c280486b9706)) (q (w 0xa8a458c7090e0e 0x116c26548c1831a 0x116e31d874b0c62 0x24a2464c0d51249) (w 0x245e27786411562 0x26e2492c27712ad 0x247a4a9c8c9148e 0x4f4211497f889e)))) (q (q (q (w 0x13b411088a89307 0x26e60b98762932b 0x24124e5c02505fa 0xa0406b49dd89d6) (w 0x230614288c0942b 0xa92533c1f107d9 0x2ac628f818f0706 0x2aee369808b0e2d)) (q (w 0x23064608a15054d 0x2b36328808b0c91 0x1272570c21715fd 0x1f42c84aff89de) (w 0x22b406b438d871a 0xc4618887328b23 0x1c0c37f8a9b0861 0x1cda54dc707145a))) (q (q (w 0x54a58bc73b10b6 0x272c39c4b27806e 0x1b443a0865d0e66 0x2e2c3a7868c9663) (w 0x1b4c09087349693 0x2e560698bcc96d7 0x1ce25d0c1ef14e1 0x93c3204b17962e)) (q (w 0x65415280d301de 0x34c5784bb7843a 0x153c3f64af1843a 0x24be143892e8fdb) (w 0x24025dcc3f10fd9 0x12ec497490189ca 0x87406b492f89ca 0x6541ff87e29787))))) (q (q (q (q (w 0x116c1d94bcd81a2 0x35a22dc7650bb6 0x25d453b4bd1896a 0x3bc20083e897d3) (w 0x31c5f4864297db 0x19325fac9350182 0x4e42e34bfb8182 0x141a5ffc2a70556)) (q (w 0x300e0908c0181b2 0xa5434786811706 0x19240cf85b2980b 0x3bc0c981f30cae) (w 0x4e43358c0517fe 0xa9c155825b02ca 0x255405e80b70182 0x4f40cd4c058f52))) (q (q (w 0x1ccc1c68694980f 0x2fa43424c098e72 0x2e5435680b7126a 0x29dc1534c0b980a) (w 0x1a0403f86c494ef 0x303e47e8bfa981b 0x19bc250838108b5 0x19f433d86770cf2)) (q (w 0x1a54577869288b7 0x4e42e38a4b0c1e 0x2dc15382ab04b6 0x13c46058c0f08b6) (w 0x1ea41d6844f0a4a 0x116e6028b95017a 0x300a607c1db1269 0x300e36086f102ca)))) (q (q (q (w 0x30464ba82ab12a2 0x59409089470ac1 0xaac347868104b6 0x19ac5ff80b7054e) (w 0x2f46028b9508b6 0x3016032833888b7 0x1a125efcbdf08c9 0x1a6c3784c13816e)) (q (w 0x30565ff80c68d37 0x27745e6866b11fa 0x305e3d4844b017a 0x19ac47e8b951829) (w 0x2ffa60acc17017a 0x305e3d48955172a 0x241c49a813916a9 0x1ab460b833b09be))) (q (q (w 0x2dc34a4b5588b6 0x22f437483431833 0x1ea43568c1716aa 0x1b0a5aac45b0676) (w 0x190a60bc7091396 0x19f433b86751396 0x305c38149cb8cce 0x272c45e87010c9e)) (q (w 0x272e19d8b310686 0x2cc63a08c090da1 0x1a1c384838d0d85 0x2cc41a187010e06) (w 0x272c35685f3117a 0x116c19d80bd0f52 0x116e6058b55182a 0x272e4ee8af117e9))))))) (q (q (q (q (q (q (w 0x196432f82d10c9d 0x59408885a90182 0x31c01b8bff120e 0x2ffc088890685a3) (w 0xb4419d8a8c95e3 0x102c3d480bd1396 0x1572546c45b1012 0x2a340688111052a)) (q (w 0xcec513891515e2 0x20244e5840b05a2 0x2542168c7a9017a 0x34c466455d941e) (w 0x51c4e582d10aba 0xb4622d80bd0f52 0xa5448ac1cf1095 0x24d40c9818d17d2))) (q (q (w 0x51c168866b120e 0x2ffa168c45b017a 0x202406382ab032a 0x289e27588a89397) (w 0x2a0c15542d185a2 0x25d4578c8cd151b 0x51c4e58809018e 0x2df414a49cb85a2)) (q (w 0xa9c155884f0326 0x3440c988029663 0x6f4425480381a6 0x2d564ba887b037b) (w 0xb445aa88031625 0x272c22d81470d5a 0x196421482be85a3 0x2c4e32f89cb8cae)))) (q (q (q (w 0x51c42581b314ed 0x19242d9865694ef 0x4140f9819f0182 0x29dc15382ab04b6) (w 0x2d560a38bca94ef 0xb4422d85f314ed 0x29de06385f38d5a 0xa9c155813916a9)) (q (w 0x1c941c6868c96ab 0xe3639386c90e5a 0x17cc53b880316a9 0x2b0c4db45f388b6) (w 0x27aa4dbc7370e5e 0x12844da49eb8852 0x1c9c39687290e4a 0x1ab41688c1094ef))) (q (q (w 0x2df60638b558be6 0x119c05b83b11691 0x18843fb89b707e2 0x5942a788810c12) (w 0x23841518c19071a 0x6f40cf81cf126a 0x2d545be88031096 0x116c16881470be6)) (q (w 0xe364b880d685a3 0x2f4168821f0cd5 0xa2446c866a85a3 0xb4660980bd05a2) (w 0x2ae21d8c4290c61 0xf9222dc4ef036e 0x22a21f2c0ef0222 0x87c44145f389de))))) (q (q (q (q (w 0xb4435680b70d0a 0x1c2430f86fa85a3 0x1c1636187050d0e 0xf96454851f07c9) (w 0x2a12401c4ed092d 0x12842184a8583b6 0x1dc084800e9573 0x1a2440b868e8213)) (q (w 0x63c1c182a89693 0x1025aac0d70707 0x2ee437940118022 0x1c525bec6ef0dee) (w 0x1d0434a873d0c3e 0xa143e14bcb8da2 0xd461a887568f87 0xc7a5f4c0290cb9))) (q (q (w 0x9fc360431f83be 0x2bce2768af297eb 0x24ba464cb091191 0x34c57a492f81aa) (w 0x43e117810e95eb 0xafa5c4c4031711 0x14c41a742bf8a5e 0x15961128564869f)) (q (w 0x2f7a5ffc221129d 0x14dc47b4bdf8a4e 0x1596069856491ef 0xa9a315c5290c55) (w 0xbd41724c0993f2 0xaac1388bf89817 0x233c52c88cf054e 0x1ce44db872694b3)))) (q (q (q (w 0xbf42148656936f 0x20aa17ec46708c6 0x19dc39c87031586 0x21f643e81f69587) (w 0xaac466827111d1 0x1f4406b48e9854e 0x12ec4d747d184e2 0x30561e386ee9823)) (q (w 0x254260bc7c501ad 0x115206ec28701ba 0x4441f44c19828e 0x28c60c98a309837) (w 0x19322c2c2170b09 0x1dec06b42f585ea 0x35a60fc7c5183b 0x10a438d4c219462))) (q (q (w 0x132c4b084fe9847 0x82c3a587a1071e 0x216c31d888115de 0x194a105c4a104d2) (w 0x1bb21c7c7431682 0x84417d474385a2 0x118c23384ab0952 0x122a108c4cb09a2)) (q (w 0x1d2c4a284cb07a2 0x18b431985bd0c26 0x16c459f42fb8616 0x16c61a5867c87a3) (w 0x1c622dec3d11379 0x28f2309c71b1202 0x1d7c15f463386fe 0x85c4fa475f8852)))))) (q (q (q (q (q (w 0x1a3c526870e92c3 0x1d3c311875f0f42 0xbec49846238942 0x188c34887110712) (w 0x2ff438742fb8942 0x23340778c1a8c47 0xd7e1af83be81df 0x28265778a0910b5)) (q (w 0x28f60b282a904b6 0x2936211851f083d 0x23325fec7bb0d85 0xe245774c1b972a) (w 0x1a1a613c269184b 0x1c1c37d8a79184a 0x1a5a612c25b0e12 0xe243404c298102))) (q (q (w 0x15245ef4c2b8d8a 0x22bc4ad4c2d9606 0x1c5456286d10616 0x30be1c4868492b7) (w 0x48a604ca571811 0x48e15382a9042e 0xdfc1af4c318ef6 0x1a544ad87409867)) (q (w 0xd7e1cc835e92b7 0x19c402b8a950ec9 0x29d254ac6fd145a 0x19ea61ac7ed10b6) (w 0x19f261bc65d0172 0x30ee42d8c398172 0x30ec61ec0b90cf1 0xf0c19d875713da)))) (q (q (q (w 0x195a61dc2a703f2 0x30ea61fc6750172 0xb4454a8c370606 0x30ee02b8ade952b) (w 0x2a54620c18d01ad 0xa9c10b821d0552 0x194405c866e952b 0x19e405886929887)) (q (w 0x311e05c8644988b 0x311457783890cc2 0x31263ff8c371886 0x9cc13a82711842) (w 0x2bba625ca9504b6 0x1c8438f87230c1e 0xbec1f48a76989b 0x153c316833b0846))) (q (q (w 0x197c059869685f7 0x1bec1c48686989f 0x128427f842705f6 0x313c2a7862d15de) (w 0x196c059869285f7 0x1a5446a871498a3 0x313c62882fb0e0e 0x23340878111020a)) (q (w 0x87c155816511d2 0x51c62688810f72 0x312c46c825b04ea 0x9c41398c2105a2) (w 0x2f7a17dcc4b11b2 0x9941e188d585d6 0x282419d87bb067e 0x2e432748e990b6))))) (q (q (q (q (w 0x51c5784c218cda 0x312414082851786 0x2bc654a825b05f6 0x19aa624cc3315dd) (w 0x18ec2df86eb1876 0x28c437a8c250dee 0x2a0a54aca9515e2 0xaac0a388cd0716)) (q (w 0xbee17d8a95043e 0x1bac37c8c2f15dd 0x28c437b85c704b6 0xa9c155813905f6) (w 0xbee37a8a95043e 0x216c1a580b10d0d 0x213404688730fb6 0xaa40fc821d0336))) (q (q (w 0xbec27a8147054e 0x2c434845c7986e 0x21cc62487da909b 0x30dc2e3825b04ea) (w 0x85c62045c78e86 0x2a0e51882a70552 0x171e2e38a311552 0x1bd21bbc39906ed)) (q (w 0x2bbc37b45c78b8e 0x2a561b9837f0df2 0x87c153825b09ea 0x171e17d85c70dea) (w 0xf0c1a6826511a9 0x23a419d866d0d86 0x197a132ca0910b6 0x2b0c132866d9872)))) (q (q (q (w 0xa9c15481f902ca 0x30dc2a786210c12 0x93c1cc837284cb 0x4e41c58105052a) (w 0xbec0a382ab119a 0x23562e3874304ca 0x2f0c50482850ffd 0x96c46a81f9042e)) (q (w 0x171c3a18c3704ca 0x235612d8c4884cb 0x19f406b82810fb5 0x1ffa46ac13911aa) (w 0x7e45e18a09115a 0x96c46a88370556 0x99451887431506 0xd7c34942658dee))) (q (q (w 0x99438f86790162 0x2a52132c2fb05a2 0x66c1c58105049e 0xa9c155813904b6) (w 0x23c1ba424f843e 0x24c41bf8a290502 0x28c437c825b0c5a 0x153c17d8147049e)) (q (w 0x87c15582a70b8e 0x93e37a86f704ca 0x1a14132c0b10cd5 0xd7e153827505f7) (w 0xe2e43980b1188d 0x93c0cc877b14f2 0xe2a2e3c24f1862 0x2f0c3e18a7b0602)))))))) (q (q (q (q (q (q (q (w 0x1bb42e388370556 0x2d2a2e3c24f05a2 0x163405782e7056e 0xbac01b86c10dd2) (w 0xdfc08183c10426 0x1284577885b0996 0x1e419d86f918a2 0x76403a8053001e)) (q (w 0xa5c0ef82950382 0x153c31088fd00da 0x1d943d1851d0b6a 0x1dec155813913f2) (w 0xa9c12d82d10dda 0x29e412785c7043e 0x1dec2e3821f054e 0x29ea007c6f7049e))) (q (q (w 0x4e43e840758602 0x34c0888bfe8383 0x93e46082948427 0x250c16f84670e21) (w 0x1e4c38281530656 0x18b42df87830f72 0x18ec440851d0c12 0x13c437844cb8a9e)) (q (w 0x1b0428381210996 0x14c06c828102ca 0x137c19d83ef03ea 0x13745c183e10a4a) (w 0x93c0e7884b03b6 0x24d409c81c1119a 0x51c11082ab0426 0x13721f0c6f5001e)))) (q (q (q (w 0x8840e781db1712 0x2ffc1fe81bc8997 0x70410983e10996 0x3c11089350556) (w 0x9dc360400f828e 0x13142334213854e 0x1bcc37782eb0862 0x1bdc53d8a2116fa)) (q (w 0xf862a786090dd2 0xcac4a182b50e19 0x19cc551866e898b 0xcec1a583c30cea) (w 0xf860b283e08b1b 0x163453087690c45 0x51c01b8151100e 0xa9c13b8a8c8b1b))) (q (q (w 0x204a2e3c00f0b0a 0x2c1a311c4e7072e 0x171e00782a70b8e 0x2b6c0be843d0f79) (w 0x1c161ce8684887b 0x16323dec4bb16b9 0x16d43c9863b0b7e 0x16361cb8c210a3a)) (q (w 0x163453880d9164d 0x1e4c25d89af0a3e 0x35c497818d0a3a 0x87c0b286ed0f7a) (w 0x874154843d05a2 0x1bd400785850b8e 0x3c2e3821d160e 0x16360078585183e))))) (q (q (q (q (w 0x24d4155827701b9 0x3c2c2858d0442 0x37610e82a6801f 0x105c5a382d3055d) (w 0xabe2148121104e 0xfdc1fa82f90f15 0x84431584ab0952 0x1eec32486cb1056)) (q (w 0x199c36886d30d9a 0x153c31086090d86 0xfd425482ae8423 0x1d5c53a83f707e2) (w 0x20642a786090fda 0xb4e28e87931102 0xf0c33e82eb0c55 0x1636169833b0696))) (q (q (w 0x1cac21483d3166d 0x484283858d0e82 0x220440c854f0c12 0x1c941a58bb887a7) (w 0xf4e1e987330cea 0x1c042c6c429057d 0xf4c38487070dfe 0x278a1e9c54f0c12)) (q (w 0x10a459b876f0eda 0x171c014865e8b8f 0x20642a7862d0c12 0x1e4c3b483cf1102) (w 0x1da45f4878b8a3a 0x16aa3e8c51d0f26 0xfd40678bdf05f2 0x1fb425584a907ee)))) (q (q (q (w 0x195c33a834b1056 0x1f4439987350e02 0x188430481df07a6 0x219439742f98a9e) (w 0x1e4c10882f90cb2 0xbdc59f42118a3a 0x295c0c68a7c85f3 0xaa4153821f0dda)) (q (w 0x1d8a3e8c2d101ba 0x48c3e8476385ee 0x16cc37840dd81ba 0x3c22d86c0904f) (w 0x251c09086f090cb 0x96c43288738ac2 0x235606e82a102ca 0xfc401482f70b79))) (q (q (w 0x1b4436686490d92 0x289c46a45bd8d86 0x1e2c16948d5801e 0x844390871b0eb6) (w 0x1d6c312421183be 0xf4c38c87210e36 0x1896175887687a7 0x20ac25584a9185a)) (q (w 0x18242e387010cea 0x20642a7862d0c42 0x2654166475b9102 0xf4c1e7875a8f17) (w 0xb440ef82110f16 0x4fc09681f90906 0x87452b82850ffe 0x2afc43288810f06)))))) (q (q (q (q (q (w 0x2354155821f001e 0x2704125421181ba 0x295c142821107e6 0x22043c1821d04b6) (w 0x23541558abf10ca 0x258a108c00f01ba 0x16cc090824b0eda 0x153c31686f10852)) (q (w 0x258a1e9c8810f06 0x20ac2d9824b038e 0x1c2439a8b6b0cfa 0x5bc0b486f707a6) (w 0x7e412d848303be 0x1e0c2a78621043e 0x3741558abf1102 0x219410886f3001e))) (q (q (w 0x8460078a2711aa 0xe4606783910b55 0xaac0b2825b10e5 0x3c10889dd01ba) (w 0x147c57043d390ca 0x11142d987d3033e 0x147c45444458de2 0x96c22281410fa6)) (q (w 0x8443bd800f13ba 0x3741e982a110ca 0x218c4f28852888b 0x1e4c09087691292) (w 0x19d22d5c51d0b6a 0x190a3adc7010696 0x214c0d7834b02da 0x16ac0e389490092)))) (q (q (q (w 0xdfc3ad85b30242 0x1fb4266833b077e 0x1f0c1c182cd07de 0x29ec17580d7025a) (w 0x112c27686ed00ea 0x18843c184450c82 0xb440ef854f1102 0x1dec48b825b0906)) (q (w 0x3c10889dd028e 0x87c10b81f910ca 0x84a024c0dd07a6 0x67c4138049043a) (w 0x96c15581051136 0x1b0203ac21d054e 0x376024800f124a 0x1d5a0b6c8350a39))) (q (q (w 0x3740b687330eb6 0x594153821f03f2 0x138c15489af093e 0x1d45368049001e) (w 0xf4203ac0490b0a 0x29fc32989bd0052 0x1bf438e86130e92 0x1a34040870c81bb)) (q (w 0x17742df885311ea 0x43c19d88510c76 0x67c02980dd14fa 0x4142de889b03ee) (w 0xaac12d828902ca 0xb4410e8a31054e 0x2554492840b09c6 0x3e024800f00ea))))) (q (q (q (q (w 0x16140078a6d0fa1 0x1242c28c1f0092 0x1262298698801f 0x1d6078845314e1) (w 0x1c7c38e8ab90e31 0x163437740dd8e46 0x1fb461a8a90821f 0x1bfc1a5867282db)) (q (w 0x1cb41348a76838f 0x84e2d887088423 0x26f2166c9df0d31 0x10c42a789ed0c12) (w 0x2a2c33e43d187e2 0x22c21e9c6610cf2 0xd2c384868704d2 0xbac1de837f07a6))) (q (q (w 0x153c304862d08ce 0x1a621dec33b07e2 0x3c44b3444590b2 0x19822d5c44b0d32) (w 0x16c63dd834b04d2 0x16c434382690d85 0x13fc1c48b8a8b63 0x16f627f89ef0a06)) (q (w 0x604309ca57054d 0x1bf60c08aa902f6 0xaa415582731785 0x1a6437e86ff906e) (w 0x60452b46fd801e 0x60403a471f82f6 0x1db60c38b208e93 0x1d0439987bf1045)))) (q (q (q (w 0x2c5c316816d0e42 0x1ae406e478b8a9e 0x256c39e40dd945a 0x114420e84f101ba) (w 0x50412d8a9b0f16 0x3c45b040dd945a 0x7e410f80dd083b 0x20dc15482ab052a)) (q (w 0xd0c21840dd8eda 0x1bb437b8a9d0dde 0x1db63a486e90de6 0xaa415582851785) (w 0x1bf406e876d106e 0x24c206ec00f0d32 0xefc39b873b06fe 0x24c21dec33b077a))) (q (q (w 0xf4439b873b1866 0x96c0c3854f0c5a 0x1a6438f82a702ca 0x1b223b6c0dd001e) (w 0x1c9c339868d0416 0x1d243b6872d0e52 0x82e37e800f0d32 0xdfc1de87bb1161)) (q (w 0x71c317833b077e 0x96c0b280dd0416 0x1a643a4871f054e 0x29e437b800f0dfa) (w 0x1a640c0871f054e 0xf44379420b801e 0x764520833b0dde 0x61c0c08165052a))))))) (q (q (q (q (q (q (w 0xef610f82a702f6 0x1bbc54e8b850de9 0xef414086f30aae 0x1bf434c874901ba) (w 0x87c153825b001e 0x2c5a105c6f70416 0xd2c1e9416d82da 0xdfc31788b10f76)) (q (w 0x96c0b6833b077e 0x3745e182850dee 0x7e415488370dfa 0x1d410582ab043e) (w 0x1a6410582ab043a 0x20dc06b40dd801e 0x1dec34c81890417 0xaa451f8698877b))) (q (q (w 0x3c06e83bd031e 0xf463d5869881bb 0xf4e46986331375 0xf4a319c45115f5) (w 0x1d6c109833b0b62 0x1c22109cbb907e2 0xbf21e9c7230686 0x61c37686ef07e2)) (q (w 0x1bba17ec2ab02ca 0x182417e81f91772 0x1a6437b8a2d0a9e 0x2f433e42fd801e) (w 0x1a6431982fd0e46 0xbf637980dd001e 0xf8617e83e10555 0x35c4af812d0721)))) (q (q (q (w 0x12a4364868d12b2 0x2ee41fb83f50956 0x85c10e84d1099e 0x18b431083e103f2) (w 0xe4606e845b0a9e 0xdfc562849f0f29 0x10a4134895f09fe 0xfde36887330d2a)) (q (w 0xe440fc8213038d 0x18b431983f707c2 0x1a6444087830a9e 0xbf406e800f08b6) (w 0xf840fc8212838f 0x18cc0e387410e5a 0x116c34c854f0c5a 0x71e17e80dd001e))) (q (q (w 0xaac0b2810f0de1 0xf0c17588d2821f 0xfc45dc833b0eb6 0x182408781f90dde) (w 0xa042ab42138a9e 0x1fb40fc82ab054e 0x1c2433e8a750696 0x18cc0e386f70426)) (q (w 0xbf406e800f0d32 0x84e142879c838f 0x71c37942fd81ae 0xe463a4841c838f) (w 0xf8610f8a85054d 0x1bdc5818549021d 0xaac1f085570de6 0x18cc1c881c7043e))))) (q (q (q (q (w 0x43e06e800f0d32 0x13bc55e844d1129 0x2a9a0e3c871036e 0x6243da8805144a) (w 0x24ec3e943e1889a 0xf8410b821d01ae 0x27421fbc44d0312 0x11343f18aa70216)) (q (w 0x10743e183f6883b 0x3c0e386990312 0x16ac06e810f13ba 0x107206ec10f001e) (w 0x6243da83e1050a 0x43e4ee81c70d32 0x1c84391875f0e35 0x10c21f0c71d0e32))) (q (q (w 0x119c4f582eb1402 0x19da1fbc3f1057e 0xfdc3ff441d909a 0x96c0b28a77083a) (w 0x153c3168609054e 0x59416883e10dee 0x149427a89f087ef 0xf840b6833b08aa)) (q (w 0x1bdc0fc816505a2 0x7242b543e187ee 0x13fc26680fb0036 0x1d2c1ed8413082a) (w 0x18342f485f90f42 0x128423186090c16 0x1a7c1f88429078e 0x1a94353869d0d46)))) (q (q (q (w 0x5b437b41c98d42 0xa9c0fc83310676 0x5940e483e104ea 0x72637f823f01ba) (w 0x35a1f0c0b10d15 0x85c0e484f31306 0xaa20e4c35f043a 0x85c10e81c913b6)) (q (w 0x94a0e4c5f306be 0x1634379435f948e 0xfde0b286ef0de2 0x26d2254c54f0c12) (w 0x96c37886f3153a 0x153c31684a9054a 0x1332254c6f90dee 0x7e43798a9d1532))) (q (q (w 0x12a62a784a90c42 0x1bda255cadd02b9 0x114448f44a98952 0x15ac22d84a88ad7) (w 0x72606e8c050392 0xa9c54380d31229 0x2d5c1fb44a98556 0xfde0a385570de6)) (q (w 0x84636482110d19 0x29dc5898ab70839 0x18b4153825b0502 0x5941fb854f0c12) (w 0x1bdc0e484a9030e 0x26dc55b8b128aaf 0x182431687f70422 0xfdc4ba854f1102)))))) (q (q (q (q (q (w 0x2ab40cf818702ca 0x37415584a90aae 0x372108c6f70392 0x7e40b6833b0662) (w 0x84637b82110953 0xafc2abc1650555 0x68c4a3458d8852 0x68e3698b6b0aae)) (q (w 0x15840d1858d0de1 0x19b20d1c54f0c12 0xaac1fb81870432 0x272c05c86748aaf) (w 0x5941fb81870432 0x1a642ab858d0556 0x3742a786090346 0x1bcc37782110392))) (q (q (w 0xf0c61187228347 0xafc233833b05d6 0x153c30483f11772 0xd3406682ae8aaf) (w 0x19cc16985c706a6 0x155c39686c90e4a 0x15ec304862d1032 0xb442b0854f1102)) (q (w 0x7240ef83f70d32 0x85c0fc82110906 0x3360d18165043e 0x96c4dd83af0dd9) (w 0xcec17582a90786 0x153c5dc88d30c5a 0xfc406681a303f2 0x1bcc37786f90de2)))) (q (q (q (w 0x109c20f40cd8dee 0x13c42a7862d0b7a 0x73c42584510a4a 0x21ac09c8105052a) (w 0x33415382ab04b6 0x20e414a41a38392 0x18cc1538b31109e 0x3340e481a30423)) (q (w 0x2ab4058867c8347 0x84434b82a714c6 0x3340e480dd0346 0xdfc57741a38952) (w 0x33451381a28423 0xabe0698b868347 0xb4e142817b0549 0x2a1a07fc43301fd))) (q (q (w 0xa9c15582810f56 0x68e25481c90346 0x68a0e4c06510f9 0x33637b80cd144e) (w 0x1a2c36382691899 0x5cc3b141a38e46 0xd4e10e8b94869b 0x35c0c980ef0555)) (q (w 0xaac09c80cd04e2 0x15ec59340ef854e 0x36434c8561075f 0xaac0b280ef10d6) (w 0xc0c1e140ef854e 0xfde38e8b170676 0x1f4219c0370b25 0x1a1437886c104d2))))) (q (q (q (q (w 0x7bc1f444a982ca 0x33410e84090672 0x1baa077c0dd01de 0x1a1437a86c1184e) (w 0x155e058866683df 0x1f405884330ce9 0x10a434844338aae 0x1a3c1d786011692)) (q (w 0x1e121d7c4330d02 0x1b4c34b8b6b00fa 0x200c06c8053075e 0x8645c181db03ea) (w 0x59409c82950366 0x255415382ab04b6 0x2d0432442198d32 0xf400843af8d96))) (q (q (w 0x12a415487eb027e 0x1ffc34c821d043e 0x116c10c821f0716 0x33406e80ef12aa) (w 0x1c72077c0cd0722 0x1bca10cc71b071e 0x19b432686f11682 0x25fc154816511b2)) (q (w 0x85c10e859104ea 0x3bc0668275054e 0x10a41648996871f 0xdc1d78c43187e) (w 0x28f40b9865a875f 0x1cc21d7c3af0867 0x216c367865b1372 0xefc1e0833b05d6)))) (q (q (q (w 0xb4410c83af0732 0x142210cc699006e 0x1cd4369865f02e6 0xb4401b83f70432) (w 0x87c0fc869901de 0x866066838f1836 0x54a1d7cb1f0ce1 0xebc53880d90866)) (q (w 0xd4c60d81f9043e 0x15dc1fb869905a2 0xdc22781f905a2 0xe3c34c8c1b0432) (w 0x306c10f866d019a 0x21aa10cc38f019a 0x295c15382ab1806 0xe3c34c80cd06a6))) (q (q (w 0xfde0778219115a 0xd4c1538281049d 0x1bc057424f915a 0x22c2b080370ab2) (w 0x2a74375866b0eae 0x93c0fc821f0d82 0xfdc227852509e2 0x1a6407780cd0432)) (q (w 0xf944664219871e 0x147c5d0424f8556 0x93c10e88a90672 0x2302127c0cd01ba) (w 0xe3e51888ad14ae 0x21640778219049e 0xd5c45e40cd819a 0x33606686f681df)))))))))) (q (q (q (w 0x86635382d10e45 0x332127c8cf1811 0xc2439843e594b2 0x25da184c6930d9e) (w 0x8441e043f7842e 0xe2c470830104b6 0x153407786990612 0x13c40f742118ac2)) (q (w 0x1d0c0668211120a 0x1ffc1f2869901ba 0x37434c874301de 0xa9c14081bc83df) (w 0x7bc3e183e514ae 0x7be37b80cd0ef6 0x2522108c165130d 0x1f436381a31326))) (q (q (w 0x1b1c10c868b04d2 0x93a0d1c69905a2 0x3bc1c5424f976e 0x11f40a187ea8867) (w 0x66418082ab10ee 0x3bc219844b11c2 0x190412781a30867 0x33406e81ef176e)) (w 0x347 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,216055242899462),(5,123160269013145),(7,74961592134352171284037679),(8,6494010602255776071820),(15,1139548710609158337),(16,6494028618853308809352),(29,1071954029838704806),(36,16040910894),(38,9335043392731394293913),(40,7969822201140479205512),(58,9150666051476381884584),(72,139103322218651),(77,66801121396443999460728985),(86,130857387303081),(99,10470162529),(102,76171477301768167257202816),(103,222104838832168),(110,76171477220698975918022784),(113,106115422879897),(115,14462706747891402465286),(119,1013431976378949785),(126,8633945489401927565418),(127,4237642504136466491769222900821201007961079848),(128,2434173912501107104681488659439663),(132,7969822202789545296016),(135,41875712506518260970563835464791810094),(141,16912490593),(145,1085473625686335656),(147,17531121683048928624328710),(148,32038452888361113923944458),(162,8707709976289488380049),(165,130845172359183),(176,1071953479478657070),(179,1747432393037717551),(181,137451504312474),(182,5111781311528574055189794104475704),(190,5132063721132225743661129644015793),(209,5111781311527909805800194474999936),(213,133605629575350),(214,139101174407321),(215,34456378341592113233592338),(220,137455262449846),(222,599232499111769452597506064552),(224,76171513983568989845381297),(225,1135039063265108140),(227,623996742166850879349765660855),(228,69521167556555821282607257),(234,117659959230487),(247,5111781311528205084315261183836288),(254,7626800101776549144912080545464376),(261,106114684649640),(264,1360184405452513294),(265,106114617548957),(266,36270136028414079079350296),(268,76170591646362004960051324),(278,1121529912375025817),(284,1116998273120780440),(286,1116994424628682904),(289,91276150149420264703877134),(296,846779546498138266),(298,1126034609567867034),(300,122608097312922),(306,1245213),(307,38690238179429178918953002),(310,16644055137),(328,1135012671898730652),(329,138555109933185),(343,8929061902373466005673),(348,133605629599925),(351,13577348635934797389872),(355,105563586043968),(358,15772114990),(359,1558304301049856011),(360,869295341987176495),(361,869295894897729693),(363,13429788193594314154028),(375,11585037213481465954351),(378,9664471121),(380,12322934004626560786446),(381,1278104),(382,869293695874433181),(388,777499493317219479498777313327),(392,777502516148493539412450148399),(395,921139219441970303187357696050),(399,83568722632727),(403,1558304301452582941),(409,999917878961946776),(422,37783101309035418944151566),(423,1585333595798208585),(424,4722911482202741473305),(425,8929264569304701395113),(431,9224218816401340989608),(440,138554572284001),(443,1013431976647418013),(444,9335178523264364552346),(449,1085498367650832557),(453,10470228112),(454,869293695672983697),(455,106115154288785),(456,9150666051477053038767),(457,29017651170518961222123548),(471,123155504037984),(472,4722929496602325114972),(478,1085473625350701102),(488,106114953125934),(489,9298167937122211668057),(490,16376389746),(496,123155772080153),(498,76171477220687430643277952),(505,8855491099955487432747),(507,106115154485405),(508,36271648864101102147436584),(509,104584701487576381735501911),(519,106115422920857),(526,131951865561200),(528,1126030764498460845),(534,106115422855313),(536,544999334170386520),(537,343044673535472750326283078395042205073564),(539,576519582752784426),(541,137455128633517),(542,344406966300796451057163960318324695769256),(546,15503646766),(557,9298276039460818215095),(585,138005152481459),(593,113643749955256794804297784),(597,71939277589814799928524975),(599,7627107077052457967525339046019156),(600,1139547611231649980),(610,103371644061172647422779414),(613,75264524470952838343073969),(638,12802616916633994494044),(643,576487143736950822),(654,3473536),(668,15033958529),(669,213856219643910),(670,2941243),(671,213308745809960),(672,222652312666118),(673,224851335921670),(674,224853617901608),(675,1508763056686546982),(676,3481969),(677,1292559484488826894),(678,3547451),(679,3383424),(684,3547423),(685,216057524879400),(686,5111783787408652625982233968566452),(687,220455571390504),(688,3539072),(689,3187043),(690,9335174016363987919017),(692,576514084792107088),(693,129207515963567),(694,1139532766281162906),(695,164378196393990),(696,72542670448853150797578384),(699,2482304),(700,32340979549720044529565710),(701,3547439),(703,11806479192865622130736),(704,3088695),(706,139101174423733),(708,2810167),(709,3547447),(711,1121529913448792245),(712,869293695404581009),(717,13208332681419566800943),(719,1824024375511933004),(721,3547457),(722,576491542320398358),(723,3099395317538511470598),(724,1121523864993988761),(726,224306009833544),(727,130307833077937),(729,4722848401019082522671),(730,3481935),(731,3514703),(734,63143441566232495411131400889119375420),(735,3449175),(737,3514711),(738,1544761063621574670),(740,2332704912893443004169322554957849),(743,3514715),(746,139104933011634),(747,4722776358269995270214),(748,1139547609687875765),(749,3514721),(750,576493741612089370),(751,3252579),(752,3285347),(753,12322906983029065572432),(757,37783212016548400826384464),(758,2941263),(759,3481959),(760,34760565385583354886971479),(762,16980517099),(765,2973999),(766,35063092006408789468790858),(767,3481963),(771,76171477306280565729444048),(775,1135030266030686301),(776,32644945066126123295170586),(777,869298094457847976),(778,287236849347309189185243791398),(779,562985691509047338),(781,297140974715045566830726447156),(783,7708172398800220013494626989596701),(785,9335169527061367496923),(786,6494010602255776055377),(787,3449191),(788,2629760),(789,563012083009585200),(791,3121280),(792,576529479565672540),(793,133606435176623),(794,1396163716999209010),(795,12886147169),(796,139101174431901),(797,3440768),(798,34760417753075723381850126),(799,4722884453457749278807),(800,137455128600798),(822,138548666826876),(845,128655343083563),(852,15571149023),(854,1245281),(860,10470228065),(898,139103322218524),(927,16779206773),(929,1008912431685042223),(930,128105185681580),(931,2941231),(933,3449209),(934,1008908577555570715),(935,13872496542763753201752),(936,1035947773545725979),(937,136355549921511),(938,576509136654090295),(939,576527280542253112),(940,123160269013089),(941,8634040080387332194393),(942,1139548159443116093),(944,11142297321521979711530),(946,3506304),(947,2351232),(948,11142315338119512449038),(949,9298285049412207452338),(951,13577348635934796931113),(952,102266998014131),(953,1121502422503948460),(954,7084400972808057208860),(955,869296444452176025),(956,2744448),(957,132504104657065),(958,3449143),(959,86322065391674),(960,27808651491857247890653210),(961,3416379),(963,9298028310144627409052),(964,106114683740217),(966,1139548159443738797),(967,106115288629401),(968,1071983717189550255),(969,3481903),(971,2547999),(972,576487143736918030),(973,2810191),(975,139101174358189),(976,3416445),(977,3514655),(978,9150593972441799458873),(979,869293696008708268),(980,14966071343),(981,106114953126063),(982,16309248178),(983,869296444989079705),(984,1139516820677845160),(985,1126006022265520301),(987,2580791),(988,3416411),(990,5132063721131672287313315082174641),(992,1121520015226888345),(993,132504104575133),(994,139104395731117),(995,576511335945879578),(996,8929260079443331440723),(997,8929206021953145167936),(998,13208413754460270542886),(999,1008926173768187931),(1001,74962293218737005958398120),(1002,1035930179346415643),(1003,136355549806721),(1004,9224241334399477842088),(1005,138548935098393),(1006,3449203),(1007,3039547),(1008,9224241334399612108977),(1009,76171219038350535755694252),(1010,8486484158686758821927),(1011,1135044011537268952),(1012,1670866251771428886),(1013,9298010295746184970396),(1014,576527279736946744),(1015,1126002723596443802),(1016,16624574905800796888285198),(1017,106115355820211),(1018,136189122091238943172161781766),(1019,3416435),(1020,11142315338119445266446),(1021,13651153631026661179442),(1022,589329278888835222493649625110),(1023,138548935327868),(1024,1116998270905163831),(1027,9150639005139001606187),(1028,10201727073),(1029,137454927306861),(1030,18136064262251954405949466),(1031,136352327213111),(1032,1071960626908471438),(1033,9335178537559559864540),(1034,11585073225236054728730),(1035,13355929156955450859567),(1036,3416427),(1037,136902151184556),(1038,511845829468966211746820725466381578338352),(1039,1085473625686335657),(1040,139104194642107),(1042,1094475326778867880),(1043,8633652720237682245679),(1044,9150670558927857172688),(1045,113643749955257344492765209),(1046,136903694680169),(1047,1121530463741853912),(1048,1121515066820534441),(1049,1914089222441615402),(1051,12953493680),(1053,17833685210871661313736710),(1054,136355885326525),(1055,101716906614956),(1056,995415377369866427),(1057,1121520017173307542),(1058,9150454358654328406168),(1059,136904298971351),(1060,136905573728361),(1061,8486331036855090659496),(1063,12953518253),(1064,1139548159779520731),(1066,136905573990569),(1067,16308986039),(1068,15503646895),(1069,563016481593032760),(1070,9335178535360402374876),(1071,576519582350270546),(1072,3357685765020355543046),(1075,13356005721448725102666),(1076,27506272503542194532073478),(1077,8929075414271926919334),(1078,9298244511517399384272),(1079,137455396675765),(1082,1139547611231781084),(1084,12765709902292852490266),(1085,106115221495953),(1087,576509136654090262),(1088,3408000),(1089,106115422945437),(1090,15200693646216236204092),(1091,1121530462130938039),(1092,576493191252230170),(1093,4722911466257004249113),(1094,3210111812980367835146),(1095,12952477745),(1096,128106058088617),(1097,1950088878576943126),(1099,13208413754460270772294),(1100,824256049930616982),(1101,869295345343209638),(1102,1121527164602876073),(1103,1071983717323825321),(1104,15201166525826176221264),(1105,139101174456504),(1106,131957033582759),(1107,1558296054712582203),(1108,138555244347635),(1109,11208425609),(1110,106114483200145),(1111,2842752),(1113,9298285049412207411378),(1114,195164521971718),(1115,264944558653512676857186967592),(1116,9298280541963685781712),(1117,1139540462862344379),(1119,38690238436154151035953181),(1121,12953550905),(1122,27506272508045244336586758),(1123,3357699280767241740306),(1124,9335178534260957520045),(1125,34760602292582301121052759),(1126,8855306451275415355536),(1127,132504104689837),(1128,1085495617328259256),(1129,563012083009781840),(1131,3039579),(1132,106115490046105),(1133,8117414168128732201100),(1134,1052321879954918158025959948358),(1135,62128917282904),(1136,132504104698001),(1137,1139548160987144370),(1138,183624683593798),(1139,1630361895557636173),(1141,16309379303),(1142,75566829645245257066709052),(1143,139101174456474),(1144,27506272508045244403736594),(1145,1540287703315832914),(1147,7708107968796173888456230609363004),(1148,1657393389933232205),(1149,1094477526137757862),(1150,132504104665233),(1151,111834825621627465345155122),(1152,139103993389278),(1153,102265051160634),(1155,136902151110809),(1156,1121523865061171353),(1157,76473745650164369345388712),(1158,1139539913106481325),(1159,139104396075230),(1160,9224462011331243327668),(1161,576524531696156754),(1162,69520208325863988654358696),(1164,1139539913106366621),(1165,1121523865061089449),(1166,1121523865061040297),(1168,12618090917005437370455),(1169,9335178535360200933549),(1170,1139544309341053111),(1171,869297544769175725),(1172,73450729886136926427529384),(1173,76473745663680668939780273),(1174,9298280542512233324728),(1176,14020088512500852293692),(1177,1842034374364004401),(1178,136902151209143),(1179,103916332564659),(1180,138555110105281),(1181,130305081344173),(1182,1085498366040219821),(1183,16712081639),(1184,1121523315305160857),(1185,12618090910408166268950),(1186,12618090910408166268998),(1188,576493741612023834),(1189,1121523865061171369),(1190,9335178530959201370293),(1191,9298280542513306992820),(1192,8929061902373466046630),(1193,42041906583190285788024128131952992424),(1195,133603280773303),(1198,8781519470032237764750),(1200,106115422937269),(1202,224854087524358),(1204,1085498363825463438),(1205,9335178535359059763379),(1206,1126033510123397301),(1207,106114684625049),(1208,106114214731921),(1209,106115490029721),(1210,106115020071065),(1212,72846488431829688402452620),(1213,1139548159443607725),(1214,990878240020267152),(1216,1558304301117038618),(1218,15973802023),(1220,9335169526511208620205),(1221,15200693639618360901680),(1222,137455397134517),(1223,130857387344046),(1224,8634085135073625366571),(1228,9187577558973266985128),(1229,133605361139894),(1230,139104530317534),(1231,16980582643),(1232,111829918476942290041921591),(1233,1878064824006098994),(1234,132506654654569),(1235,11437499272096421175334),(1236,16779190507),(1237,134706416558269),(1238,17833574512392270791196678),(1239,76473782561672416254722225),(1240,8486511180284925698087),(1241,11585118260682304167978),(1245,14020088508102268911676),(1247,1540279456911474743),(1249,1121530463204548777),(1250,1504264404458881038),(1251,100954161410866409458188302),(1252,7121276478450253832334),(1254,15973834939),(1255,9335169527061300076717),(1256,132502963740838),(1257,1035945574924869696),(1258,137451504345269),(1259,130854300278953),(1260,76473782552636076452118701),(1262,133606837936350),(1263,15772115119),(1264,8781686108717082607791),(1267,1504261105521393678),(1268,1135026963334570077),(1270,9298248963432396005392),(1273,1139547611231781052),(1274,106115422945461),(1275,3357699280217485934598),(1276,869298644482097320),(1277,1826922),(1278,138001125859497),(1279,129204361674894),(1281,1071958428220776620),(1282,136902151110825),(1283,76473782561672416254722220),(1285,139101174456496),(1286,9187577558973266985127),(1287,623997044361407791257462669479),(1288,1139516821147680944),(1289,1121528813870096557),(1290,869298643475431581),(1291,9150670557826466054312),(1292,9335174003719671251113),(1293,9335174027362191507637),(1294,9335178535359059763357),(1295,13355929156955920621615),(1297,9150548930945954291766),(1300,103915929870504),(1301,16175194158),(1303,76171514199768713148104873),(1304,106115154387089),(1305,106115154436265),(1306,1135035757280059467),(1307,14899396694),(1308,1612345848116207654),(1309,1139516820946280621),(1312,7969822194543208071312),(1313,1117027410715844795),(1314,136902151209113),(1316,137454457438383),(1317,138553498763388),(1318,1933547),(1319,134702859387048),(1320,13208386729564038815782),(1321,1139516820879220912),(1322,7121289989798959087784),(1325,824257699600760999),(1326,8781474436785414463660),(1327,224308023345251),(1330,1135033558256771143),(1331,1071983717189574807),(1332,134156727591093),(1333,75264635363083714307678375),(1335,1126033509787689111),(1336,9150666055327893749926),(1337,15503581350),(1344,133606636503259),(1347,599232499111769452597506089134),(1348,1121523863249158325),(1351,9298285045013825806508),(1353,9150639029324163661929),(1355,1558304301049856026),(1359,1630361895557619754),(1360,139104529899701),(1362,1071953480082833552),(1364,106115557187752),(1365,1008928926641356951),(1367,137455128641771),(1368,9261351020068693541037),(1369,9335178533709792370861),(1370,137454054768859),(1373,1135026965348057115),(1374,9298276039460415545527),(1376,869297544769167533),(1377,62478827583202574600462077227852234808),(1379,869298094524981417),(1380,12618090910408166268953),(1381,16779141295),(1382,981886983012048912),(1383,1126019766228050076),(1384,15680308985534809243696),(1385,132502896386190),(1386,7121285486199533084817),(1387,130853629116560),(1388,1139544861982556347),(1389,76473708765686720051503284),(1391,103367622207080622914215958),(1393,626473226745220408669849903276),(1394,1126031864211808428),(1395,1121520016837755031),(1396,1135041808822624435),(1397,9298285045013825806513),(1398,1071983717189583020),(1399,563016481593065532),(1401,133606636478679),(1402,9298280542513239957673),(1403,11437499272096421175318),(1404,70373710807054),(1406,824254950418882710),(1407,16308986034),(1408,1139543212782157992),(1409,28455182449),(1410,15975362285431414972430),(1411,139101174472872),(1412,139104932995265),(1413,1139547611231748280),(1414,1008926170479853643),(1415,119857236893723),(1416,136905372475561),(1418,139101174456498),(1420,1121502422503882920),(1421,130853696299047),(1422,183623408468015),(1424,15033663632),(1425,1504258906229653551),(1426,1396163716999208998),(1428,106115489988665),(1429,11437247068317056942099),(1430,1819518574713471015),(1431,1121502422369714342),(1433,100953940049925980071526414),(1434,747786514375139103323181146126),(1435,109412398870107956040917039),(1436,106115489980561),(1437,619041957665775254447674753199),(1438,106115489964177),(1439,1504258906229702670),(1441,222109000056931),(1442,37783396502000237560561704),(1445,213858971246598),(1446,1121530462734844057),(1447,8892402629996791070865),(1448,137453853433883),(1449,63145347830456800377835441619514777626),(1450,8892402627795620364456),(1452,1121529912375124149),(1453,101716839465128),(1455,132503567720617),(1457,891425031574052344718489354278),(1458,767614100285683728870908674075),(1459,1121502422705209512),(1460,61479310120983581885907971940762877992),(1461,9298212957725321977899),(1462,222654258888719),(1463,11142099159290017587238),(1464,9335137998014946607249),(1465,1085491220154384529),(1466,1121530462734917785),(1467,9187582054326020571321),(1468,139103120883931),(1469,11585037196439035723823),(1470,9150666050922934370360),(1471,13651108587333000773682),(1472,4722884455657577725994),(1473,103916131229862),(1478,130853696028718),(1479,138555110088927),(1480,1004405532851937434),(1481,16309280946),(1482,8929264565456276480169),(1483,130853696225326),(1484,133605629583541),(1485,16779206707),(1486,1425423),(1487,1925343),(1489,1121524415823511724),(1490,1004408832326475930),(1491,1049439880529387670),(1492,1085494516071661743),(1493,1071962826468614313),(1494,1080987064529297504),(1495,9187577550176100221080),(1496,1071983717122425000),(1497,4722830383871055749134),(1498,1139533313822048429),(1499,73148904457782165740380329),(1500,4722911480553876947000),(1501,9335137991417541386413),(1502,16376553695),(1503,139100906021032),(1504,9298140877039728304144),(1505,869296445190471852),(1506,1080983767806246939),(1507,14429134871),(1508,806214706070511642),(1509,517286693199944774364586859855298941681784),(1510,76171219038350535688724649),(1511,27506161791550352840015878),(1512,1121531013698519208),(1513,12214525975),(1514,8929228537758970462388),(1515,139105000104171),(1516,1121528812863299737),(1517,129207583088813),(1518,136903627317398),(1520,136355549864159),(1521,4722884429816101527578),(1522,1835200),(1523,15503974566),(1525,15772410043),(1526,136904701305001),(1527,111829881506892948957519927),(1528,76171219038350535755800752),(1529,5111711971772919562686222809907348),(1530,139100905775162),(1531,108203104088588605979025455),(1532,1085473625149415596),(1533,1179745),(1534,9150548933144977547322),(1536,752171509736661034),(1539,8855504605810728960144),(1540,869297544702034088),(1541,1504255606821888014),(1542,981886983817609243),(1543,1121531010343166133),(1544,5132068674705845428627354439549105),(1545,1278049),(1546,126451555590243),(1547,1139543209829367976),(1548,1080995317913796655),(1550,1085473625350766764),(1553,8634085101539662078048),(1556,9297861642867312123931),(1557,8043618171438351753274),(1566,133051108442129),(1569,119856969154650),(1570,133051377188978),(1575,138548935262332),(1576,133051377123442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576589,get4 s2576589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c127c3f701ad 0x7bc5db81a30953 0x1eb438541a3819a 0x16cc4a4819f0102) (w 0x1a2c38d82690242 0x1a6416886c70432 0x285c0a087ea83df 0x23840cc83010556)) (q (w 0x1dec0f780ef0716 0x68c06681c713ba 0x3343bd84a901ba 0x9a45868780838f) (w 0x1c2c30787cf0242 0x1b1c10c868b0e36 0x3a20f7c69905a2 0x156c0d785670002))) (q (q (w 0x55409981c501f2 0x4843b482ef0496 0x2f3421981ee8003 0x12a42258a8113ba) (w 0x71c225845b179a 0x33406e81a313ba 0x3e610e82ae81d3 0x3e43e9893b0779)) (q (w 0x11340c4814707ca 0x43a099c0cd01d2 0x51c06e81330956 0x334074844d0312) (w 0x33407481891752 0xa9c10e843c819b 0x33413b82a912c2 0x376066827712ae)))) (q (q (q (w 0x9dc40f84e912a5 0x33413b80dd12ae 0x3a6090888881bb 0xbbc1b584870999) (w 0x1bd43758b0f07e2 0x1bcc37886ef0dee 0xdfc1cb839d0d82 0x15343a586ed0f7a)) (q (w 0x1d942b0863b0b9e 0x161454381f90542 0x37434c82d1019a 0xa2410f82fa821f) (w 0x33408782a90556 0x1824310881c821f 0x1bbc37b854f07e2 0xa9c0b281f90de6))) (q (q (w 0x33408784e50552 0x3be07782fa821f 0x33408782890e86 0x2142087c699001e) (w 0x11544ce413389c6 0xbea087c0cd021e 0xa9c15582890392 0x68e34c800f019a)) (q (w 0xbec1ce891901ad 0x43c2c282d10dda 0x1a640d1821d043e 0xad444b410f819a) (w 0x1bb20d7c3c70347 0x3e406b41c58686 0x7260c082aa838f 0x1e7c0f7c58501ad))))) (q (q (q (q (w 0x43e0878a33019a 0x1a6210cc39b0ad9 0xb2437542a18e86 0x287c20c84270c46) (w 0x48437786f5078e 0x2c3a157c90f0de2 0x96c144824b0266 0xdc3b481650552)) (q (w 0x15ec2a68819055e 0x1b0409085611102 0x1a6448782a10de2 0x4ce08780dd019a) (w 0x2624529899d038d 0x43c0998189089a 0x5f206ec0cd01ba 0x161413b82a9124a))) (q (q (w 0xa243de82a8821f 0xa1c59e4133873a 0xa8409980ee82fb 0x33434c800f0b0a) (w 0xaa42d785188267 0x71e1ce82890782 0x3c09984e301de 0x37448082a10d32)) (q (w 0x3e403a400f819a 0x3c229899d1042 0x305a007c0cd01ba 0x112c4ce8bb70b0a) (w 0x3e06e800f019a 0x19aa066c2f3167d 0x1b5206ec6d5041e 0x19437440ef8186)))) (q (q (q (w 0xb1a157c66b0267 0x30c36e42c78186 0x10662728aca87cb 0x10ce36f8a970db1) (w 0x20aa21ec30b16fd 0x7444b5445b841e 0x676086819c8953 0x2052255c89f1729)) (q (w 0xd5437b45098fbe 0xd36014834c8aaf 0x2052135c26b1375 0x1cea2adcaf70f6e) (w 0x1c5a2b3c52f0a4e 0x14a439c456d9852 0x2d4322458d8a4e 0x22c1b54593817e))) (q (q (w 0xebe40483ae8b57 0x16c638d80c30dbd 0x19a22e3c0c30db1 0x19822f4c6830162) (w 0x81c3fe45f38176 0x180605d86d48bf3 0x181c5be460b801e 0x182c35582070bf2)) (q (w 0xd541ab85270cd6 0x155c19d80530776 0x1be41988339073e 0x148428f84e309d6) (w 0x181e5e488ec8bf3 0x552305c44d0a49 0x1c2a2bbc0e10aee 0x66441b460d8b8e)))))) (q (q (q (q (q (w 0x9a404086068c1f 0xec426188d28c0f 0x2602261c2f311be 0x281227ec42909fa) (w 0x1d02311c2311062 0x2d42f9469d8ace 0x1a7e611871c8be7 0x1932350c1811409)) (q (w 0x8bc0e446a38052 0x1a9616488668393 0xb1c36d80b50d15 0x1a9e0b8829e858f) (w 0x1b3e38a852f0e21 0x1932136c26d0dd9 0x14c438d46fd8166 0x8fc34c8121100e))) (q (q (w 0x1c7e59c83ae8dff 0xe9c198835704c9 0x211a394c3a10d0a 0x22a41cf8731874e) (w 0x236438f8698873f 0x1bb45f2853105a2 0x1444259839d0dee 0x6e424a8729073e)) (q (w 0x17a2394c5f9047e 0x163434e45e98be6 0x19ec05886948be7 0x1a7e34f87228d3b) (w 0x1d2639380e10d6d 0xdc61b88bad0e45 0x1c822efc5df0c05 0x43449546038186)))) (q (q (q (w 0x1d8e1b083348ebf 0x1db62d28bc70ead 0x1aac36a880f0a66 0x127c24e819f10ae) (w 0x21123c2c6f7092a 0x1cc441478b86ae 0xce43c583a106c2 0x7e431c40738662)) (q (w 0x1bb41d085310eda 0x1bdc3c28073074e 0x67c24f85110966 0x215c24e84950d56) (w 0x1ca4360839f1542 0xc042c940738bf2 0x1a622fcc3c3073f 0x100c4a5472982c6))) (q (q (w 0x100c118894e8f0b 0x13723c5cb0901a6 0x63c15547959356 0x209424d479d8442) (w 0x88426e84030f3a 0x148446883c08f3b 0x1e7424d877109ba 0x1b5226ec49509de)) (q (w 0x1fc23b8c6f90a5a 0x13743b8479d81c2 0x2fe43b844dd933e 0x2ac43b847ad8fc6) (w 0x267c28f84eb0f5a 0x137426b84d3096a 0x3842e2832a8f5b 0xee429245c580b2))))) (q (q (q (q (w 0x11bc15547b590da 0x1ed429187710782 0x137426b84d3133e 0x11be3d689a90f5a) (w 0xaaa26ecbd10929 0x35c0c7838309aa 0xe0e3c28495096a 0xe0c3d6c521077d)) (q (w 0x148c1df438388de 0x1dc21c1c46f0706 0xe0e37a8383133e 0xe8a237c2b50659) (w 0x1e1406b83a38f86 0xe0c4cf877116b2 0xe9429247b58dea 0x1ed637a87b509da))) (q (q (w 0xdf406b88cf011d 0x1ede5ac87850732 0x147c3db83a309b9 0x1dc43c287b50a46) (w 0xe8e37a8383133e 0x135c26ec84f01ad 0x1dc45888495096a 0x1e161d186f5133e)) (q (w 0x28541538a690f0d 0x136415582a7031e 0x13bc588886d09a6 0x1dc43c2851f09d6) (w 0xe8c1dd86f5133e 0x50424043a38706 0x63c42782a909b2 0xa9c236879489b3)))) (q (q (q (w 0x136406b822b106e 0xe8c241878b0776 0x1f9c23583c288db 0x120c1d28b0908da) (w 0xdf2235cab50746 0xdcc1cc808f811e 0x11ac292446d874a 0xa42e2446b874a)) (q (w 0x3dc55244d9856a 0xb2459987008b8b 0x1e161d383308e03 0x14a437c478b8dd2) (w 0x1ed629486f28f2b 0x8da3dbc4e913b1 0xdc17347bb83ae 0x1efe22689688f7b))) (q (q (w 0xc5618a804b0b4d 0xcda320c4e90c81 0xa7a19bc00b06b2 0x150406781fb04ba) (w 0x36c06f8119023e 0x168c2bd815302a2 0xece2ed83b2823f 0x15a629883430ad1)) (q (w 0xdb23b3c767015d 0x1e8c05747cf93ee 0x168c31688f68fa3 0x14b413185610a9e) (w 0x1fc64a186d88fbf 0x24823fec7b906dd 0x1b6a3cdcb3f0f36 0x128441547a98f52))))))) (q (q (q (q (q (q (w 0x201618587c69007 0x1ca2404c98503d1 0x148c394c023006e 0x100c4e1847e903b) (w 0x1fc3ba481f8a46 0xc2c1b747758116 0x1b5429b86f29043 0x148428c8b011047)) (q (w 0x3052412c539073a 0xc2c16485fd07c6 0xe0c37486eb0de2 0xe941d385230806) (w 0x109c29984390dee 0x148428b849f0a32 0x1b5429b88250de6 0x26821c1c539073a))) (q (q (w 0xee442a45098a12 0x208c37b80d7103e 0x14de29c86d50a66 0x24722fec3a50dd5) (w 0x100c23c847b0772 0x143c14680d70a46 0xa3441185370dee 0x14e436a85330706)) (q (w 0x145c25c86f68707 0x14841ce83830516 0xa2e36a85330a72 0x1b521c1c5330ded) (w 0x11e63428403816a 0x2d4342428b8516 0x207e1d386e88a6f 0x2442145c28b0ee1)))) (q (q (q (w 0x6a4366482593aa 0x1bdc29986d49057 0x109c46e85c09063 0xf1c15a88cb1242) (w 0x3840d48614906b 0xb942f683da8c2b 0x57c4e8802301b2 0x1bac16483c7089a)) (q (w 0x139c27186f10dea 0x57e175877109ca 0x144c36a84d30705 0xe0e29c83bb0ee2) (w 0x57c37783fd1061 0x113423d83ef0706 0x20c450d80d682bf 0x57c23b817f030a))) (q (q (w 0x57e29c83bb0ee2 0x232c1c1c3e30ddd 0xd543748b790dd6 0xeec19d828b0746) (w 0x1bc42388427089a 0x14e40af87710872 0x2de4375415f9062 0xa449f86ef0f36)) (q (w 0xbac19d86e90c9a 0x155c0af86990602 0x1dc436a85331062 0x1bd429c83bb0516) (w 0x120c1d1883082bf 0x57e29c815f0a67 0x4de09b81310495 0x1a641ef814d153d))))) (q (q (q (q (w 0x170422685ef0bfe 0x18f441a82b5078e 0x1bac37782c91242 0xcec37886e9127e) (w 0x20c41aa86f502be 0xa2c428815f8a72 0x1dc45eb85390ee2 0x1394273815e87bf)) (q (w 0x14e4299877107be 0xf7e0d4880c82bf 0x7a20afc15f1045 0xcc437445338352) (w 0x17061cb8ab48aaf 0x139455745ed89ce 0x235c1b5463d8de2 0x1e6e0cf807b091e))) (q (q (w 0x1b6a406c0270c99 0x1da418c6370176 0x1c04375406b80d6 0xe742fc407785ca) (w 0x1dc414586d50a72 0x14e41df882302be 0x1b020afc15f0516 0xc2c196428b8116)) (q (w 0x17e601188108a73 0x1c061a580570651 0xcb2303c3890c0d 0xc9417447718b86) (w 0x1e32411c5b7015e 0x43a41ac521073a 0x220241cc27d126a 0x1bd4185884d9346)))) (q (q (q (w 0x57c24f88518dd2 0x9f441c85fd0a2e 0x2f3a41cc3a70a42 0xe1c1c2836f059e) (w 0x217c15b82b10f72 0xb3e16485d71102 0x2b1a2ebca3301ad 0x2b04290835f043a)) (q (w 0xc2c167435f84e2 0x214e01b80ae859f 0x218e05782e10659 0x9d459c486586de) (w 0x20ce419851c90db 0x11fa438c22f1105 0x2a221ffc3ff0896 0x8ac2c7447f83a6))) (q (q (w 0xd76005835c8b1f 0x1eee26d87bb09c1 0x10a4294854f1109 0x21de07b815c90e7) (w 0x13a409e89f31049 0x35425c8a0690fb 0x9e44378ad89107 0x7845b1427989d2)) (q (w 0x20ce1648832910b 0x2a5a219c7cb0865 0x1abc35a87cb8616 0x2bdc26389a0912b) (w 0x17442c58061137e 0xc2c2e587dd0b7e 0x227e21c863c898f 0x178a317c62f0a05)))))) (q (q (q (q (q (w 0xbb42d645e38ef2 0x250c35748b185e2 0x22fe25088be917b 0x18ba460c2b510fd) (w 0x1284318462f84c6 0x2346427815e9197 0x113c46ac4f10849 0x1b84436800a91bb)) (q (w 0x30c32c86910cee 0x1c7406080b7017a 0xcec41683d890db 0xf1c31d88c10c4e) (w 0x57c440482d856a 0x23b606c879891d3 0x1b3247ac40f01ad 0x158247bc7110116))) (q (q (w 0x17bc2cd49059126 0x17be0d488888b37 0xaaa444c171029d 0x70611089350382) (w 0xd7a487caa914a9 0x9cc59d435f842e 0x148c2908ac102f6 0xcac2c48af6922f)) (q (w 0x12b248cc34b00b2 0x98c31784ff063a 0xe2256c54f0c5a 0x249c560803995aa) (w 0x24760f681b101ae 0x24740e080391431 0xaba01cc91d1466 0x57c029882d0176)))) (q (q (q (w 0x56450882af8daa 0x1bd42748acb0de2 0x1bb45a6866a82b3 0x20b636a80ef0176) (w 0x250a48ec1ed0072 0xdf4375830b11fe 0x56437748ff8a3e 0x13a4292803d08a6)) (q (w 0x6dc0f6891d15d2 0x2b2c15786f082b3 0x1bbc29086f5007a 0xe40ac852307da) (w 0xe60f881ed036e 0x5661978ae706b9 0x1f0424787f711d1 0x1bac03486e90616))) (q (q (w 0xd7637a83a5074e 0x1bb2247cb090de5 0x137c24f835d0eb2 0x6dc0f6819f02b2) (w 0xe40f8852302c6 0x114c60a86f082b3 0x23fc099435d8ad6 0x2bc05d807b0cd6)) (q (w 0xd7434c8053006e 0x2ba424684e90a4a 0x1bd40f6819f093e 0x4ce36a8159036e) (w 0x1a63e0884700d1 0x14ac29a848f0df1 0x1a603486ed05a2 0x16fc3d181331059))))) (q (q (q (q (w 0x23a431d87650fee 0x1a64034815f03da 0x2b043d3406982b2 0x114c377815b055e) (w 0x1a44ff86f102c6 0x1bd40f881ed0362 0x233201cc039036e 0x2eec41c40699612)) (q (w 0x2b541554133921a 0x56e418867082b3 0xebc0ac82af8c6e 0xd7615a853882b3) (w 0x123e37187f10dad 0x14e632a88c10c9d 0x15ae46087c90651 0xb42327c15f0ec9))) (q (q (w 0x5c437346558a6a 0x273c08747598e76 0x14840db88c90442 0x2b540348ada821f) (w 0x6dc0878927027a 0x245c13980d10362 0x43e13982a680d3 0x245c34c82930e85)) (q (w 0x1a6034810f0442 0x43e2918bab01ad 0x2c0ac47438362 0x6c45e180690e86) (w 0xd7c52d406980d2 0x6c629087d882b3 0x6c40858aab1235 0x1ecc0ac800b03ea)))) (q (q (q (w 0x8840348b2f0a42 0x1bb432a86988363 0x14c4168435f8de6 0xb4637686990dee) (w 0x14843d981590362 0x243a0acc06903e6 0x87429089170fc2 0x1a40d8815905a2)) (q (w 0x148c579807280d3 0x148c2908ae480e7 0xaac0c380c682b3 0xbf2063c6b9043e) (w 0x22a437a41b187ee 0x1bb410980c685fb 0x1bb41fb80c68cab 0x31c32a810e818f))) (q (q (w 0x41455581f6818f 0x31c0058623140a 0x2542087c22101ae 0xaaa32ac1050ebe) (w 0x88400583af031a 0xb42087c10f018e 0xeba087c10f018e 0x31c005810f0c1e)) (q (w 0x1bfc29886c685a3 0xea41d0460f900e 0x12e428b8639175e 0x14843eb83710506) (w 0x43c10b80c70016 0x10a436f410f85a2 0x119c230875902e2 0x134c24d44b982be)))))))) (q (q (q (q (q (q (q (w 0x89c1ad84e08937 0x1d0e0c382aa8dff 0x7023afc93f0de5 0x26ba0e0c93504ee) (w 0x23323d3c4e30966 0x1bda3e0c2ab020a 0x2cba3e4c6f30a5e 0x1f660d9858f114a)) (q (w 0x1f8610b8b83054d 0x9b23f8c293001d 0xe40fb48079612 0x20c61108b2f105b) (w 0x110c3dbc0d50f6d 0x20b641681f29073 0xa8a47fc17107e5 0x2112487c193045e))) (q (q (w 0x2cc325491783ae 0x57a2c9c5930d06 0x112c5e6410f821e 0x11ae235815e8c97) (w 0x95a341c80702bd 0x149c401491b89de 0x22fe29388be9007 0x21f248cc2071231)) (q (w 0x30240af487d8272 0x20e641c8440923b 0xec248fc5f31585 0x149c2de43b18a52) (w 0x130e29884c28b7b 0x57a0b6c56702d9 0x14bc5dc456793f2 0x232e29388ca9243)))) (q (q (q (w 0x13f2296c52d0c5d 0x13040b644fd8a52 0x6045800082db 0x11ba294c3a51491) (w 0x1a0c007446f80c2 0xa82168c2d10fe2 0x1f5a063c00f018e 0x1e1a063c0c705a2)) (q (w 0x48c2f942d1922a 0x18be29386f88247 0x31c1d2800f072e 0x18bc37b46838dee) (w 0x31c1d2800f0c5f 0x31c1d2868316f2 0xf5e1eb8a9e8d07 0x1c5a308c0810c21))) (q (q (w 0x2e323f8c7150a4e 0x197248ac023006e 0x35a492c65f0a4e 0x23840218837027e) (w 0x1f2451883010332 0x1a8c1de4043818e 0x1a62351c0230086 0x1f1449280290f7e)) (q (w 0x1f2401180430d46 0x5ec40882a88087 0x20461a589208d47 0x8c0c386a30415) (w 0x28c4021800f0a46 0x3072021cb9d101a 0x25e2406c199106e 0x2034497c13f0282))))) (q (q (q (q (w 0x66447082ab043e 0x1b4a406c0c70602 0x1a5249dc6d10a4e 0x1fc4040856d0a4e) (w 0x1e1c10f838a8adb 0x3543e187c5119e 0x59447647c3901a 0x1fac14a82ab0fc2)) (q (w 0x184c3e183bd0086 0x184a3f5c7c30ef6 0x1fac4fc87c30ef6 0x2ba309c7c30ef6) (w 0x7d402980d90a96 0x59410b80430fc2 0x35c0e783bd106e 0x247449d856d0246))) (q (q (w 0x1a0c30987c30ef6 0x93c3e1877b03de 0x1cca091c7c30ef6 0xdbc3fd82c90846) (w 0x30f432d41ef8616 0x1c54401866e849f 0x1ba4127866d03de 0x18ec3dc87f70e96)) (q (w 0x94c03d819f1102 0x3c29083a704ae 0x7e410f8adb0be6 0xaa41538957027a) (w 0x1a0c063842d04e6 0x1a520f7c9610246 0x93e185807f0ff6 0x93c32880b30d11)))) (q (q (q (w 0x313c62880af0dd2 0x22043b287f70f46 0x7cc0fb819f00a6 0x23ec2f9800f074e) (w 0xa9c3e0827704ea 0x35c10e8a311466 0x1a0c063896103de 0x21aa0f7c1230086)) (q (w 0x7bc09182a70f82 0x1d9404587d083e7 0x15c62180b90c92 0x202c232424f8b1a) (w 0x2c0c1a685490cea 0x19dc33382f702e6 0x93e2c6824f0c86 0x23dc1a6c2f90e19))) (q (q (w 0x14742ee85b50116 0x148c1f543bd8b1a 0x1b3417c86c88a97 0x163428e85b5077a) (w 0xef456680ae877b 0x14c2a587650f46 0x44444d81f7033e 0x96c15588cd0f82)) (q (w 0x1ba412788d9043e 0xe9c29185210086 0x7bc091858d018e 0x6c2127c1470d06) (w 0x48c1c841b19466 0x19441a68710877b 0x2cc324434d8df6 0x16d41a686070a97)))))) (q (q (q (q (q (w 0xbe4346456d8a3a 0x1a1c17cc6910c8a 0xef428e856d0b6a 0x16341d385210086) (w 0x6c434181ef0246 0x15b6063824f0d32 0x2cc324861f0cb5 0x16d41a686e905f2)) (q (w 0x14743c187b90f42 0x6c42b683911102 0x10c341824f0d32 0x163406383a703de) (w 0x10a43ad424f8246 0x2f2c5ed85bd02da 0x1e843dc878304b6 0x22cc27b858d1102))) (q (q (w 0x57407881eb083a 0x20dc14a81f9043e 0x61c59c87430362 0x31c1d385230a42) (w 0x1a0c0f784f70246 0x1084154416d849e 0xb4415341b1831a 0x4fc31241eb83de)) (q (w 0x6340d882a900ee 0x7ac10b821f01ae 0x148c29080430d06 0x28c427b80c7074e) (w 0x93a0f5c16d049e 0x8443f04217871e 0x1a3a108c043106e 0x148438786cb0c0e)))) (q (q (q (w 0x30ac5a28b3685a3 0x10a44dd88730ede 0xaa4188825b05a2 0x4b40c681b1083a) (w 0x8443c380d7043e 0x1e4c2da81eb079e 0x1e0c40c87a10a92 0x148c29088810a3a)) (q (w 0x1a0c27b81230b1a 0x5b434c824f1462 0x1d6a096c21703de 0x96c250885b10e6) (w 0x6c448f82a90612 0x35c0fc821f031a 0x1d2c5e582110f0e 0x1e0c3dc87a10f26))) (q (q (w 0x4b4440851d0c76 0x28c40b68699042e 0x1a0c27b858d049e 0x148c29081ef0246) (w 0x7ca096c0c7074e 0xaa20b6c21d1462 0x1ffa0d8c2871822 0x4b40f78787043e)) (q (w 0x7ac0d880d683d7 0x6c620585210246 0x5942f98b6b1801 0x7ae41b85850fc2) (w 0x5b44fd840b0362 0x51c09681ef0246 0x4b409181ea82db 0x2c8c00041b183de))))) (q (q (q (q (w 0xb243c187930b6a 0x1c2439a88810a3a 0x7ae2f986d30e2e 0x48400083d702a9) (w 0x2bc192836e8003 0x4361868100fe 0x616482e90592 0x19bc4a4825b11b1)) (q (w 0x1a240588b0f0242 0x1a0c0ef80010d8a 0x120c1d381ef0086 0x20643dc878302da) (w 0x14742da87931102 0x606387650f46 0x7ce518817d01ad 0x434780b30cae))) (q (q (w 0x4b424181eb0362 0x1a0c021812303de 0x5b406383a703be 0x1a5429786908003) (w 0x48c3e4800082db 0x204433e4001973e 0x1cb43a0873b0e12 0xe9c09183bd03e6)) (q (w 0x1d0c10f81f9025a 0x1a640c38837018e 0x161462741b18002 0x313a0f5c1b1025a) (w 0x28cc0d881eb0f62 0x609680010d32 0x20d4154883f054d 0x175c2b841b18512)))) (q (q (q (w 0x236410f8053050a 0x2e43d1867d015e 0x17cc32f8abb0eca 0x48c02186830362) (w 0x41fb812d03de 0x28c42c84043818e 0x600083f70086 0x48c00087c9001d)) (q (w 0x411086548003 0x14d4376400f81a6 0x31e07586988087 0x8842008b0b06a5) (w 0x35c007c00f0002 0x1e540e082ab0b0a 0x88446880010442 0x242a091c6f30002))) (q (q (w 0x4b600080d314e6 0x21fc28e82df15a1 0xfbc0b281230dd2 0xcec0e781f500a6) (w 0x76c443847f06aa 0x884155813901ae 0x1a643cc8001126a 0x1f8406c81db14d6)) (q (w 0x59449a813901ae 0x48c00082210556 0x230437741b18de6 0x14c5f686e90676) (w 0x884155810503ee 0x40d8862306aa 0x13b429441b18246 0x7ae06c83e88383))))))) (q (q (q (q (q (q (w 0x242c06b8a3b0379 0x4110892b001e 0x3c409680d683df 0x884155412d9476) (w 0x88409641f38002 0x7cc0f7800f0002 0x3e0d881230542 0x1a4292815706bd)) (q (w 0x4110882d0362 0x3e00784e903e6 0x2662034c1b106bd 0x8842ae80f903a2) (w 0x2cbc0348859001e 0xaaa07cc0011062 0x88407c87d90f56 0x3e603488590002))) (q (q (w 0x35c1698ac10f0d 0x3c00082210fb2 0x1a442c80f901d6 0x48c6078a0e8247) (w 0x21641108a0d001e 0x3e03480f90002 0x1a615a8547167d 0xaac09c84cb01ad)) (q (w 0x411089351622 0x1ec2ee4001801e 0xeec027809d0d82 0x3e06a815f06b6) (w 0x10ec04ec8270d81 0x57c00784df0926 0x11f40cf813f04b6 0x3e14881410272)))) (q (q (q (w 0x212c0cf815f0139 0x124c21d86990002 0x284c068884b04b6 0xe041d9859881f3) (w 0x13b437886eb16f6 0x1bb43608495083e 0x3e426f833b0df2 0x57c0de8699001e)) (q (w 0x67c12d80d50002 0xbac50980d11096 0x3e0a0813908fa 0x3c07ac0f51059) (w 0x6f2007ca1301a2 0x3d606880d501ea 0x3d4494809d0d31 0x67c12d800102be))) (q (q (w 0x112450980d11096 0x267c0de400f801e 0x34406a800f04fa 0x134c24a400f9426) (w 0x50409c844d08f6 0x1a603486ee813b 0x36450983390dd2 0xfbc3df802313a2)) (q (w 0x113423e82eb08f6 0x126c0f881410272 0x274423d809d0a42 0x4e40a0800f089a) (w 0x3d62908a6e813b 0x1a43748557066a 0x274175802301b2 0xfbc3df89d11426))))) (q (q (q (q (w 0x3c226847d08f6 0x1da007c1390282 0xb1a034c7650b6e 0x19c204ec001074e) (w 0x17a207cc6b907c2 0x1542d24123813e 0x4b63388721040e 0x17720abc2030b49)) (q (w 0x1b1c36d82630116 0x6c614987230e16 0xfb204fcbf3013d 0x81c3ab40ed81da) (w 0x19c1d38762837b 0x134c19a41ef836e 0x14840f9c3e3092a 0x6dc03381ef0a46))) (q (q (w 0xbcc1c085ea83df 0x1bac37c86f30852 0x127c35483ef0de2 0x277c1d48495133e) (w 0xe9c0f7800b127e 0x2eec3a941f58a42 0x148c29080d71152 0x2c07681f500e6)) (q (w 0x1bb41d3852303de 0x3b6290849d074e 0x144a0f7c08b152d 0x10fc3a941f59246) (w 0xa3404e42118a46 0x12cc1088519042f 0x7ca108c0730a42 0x14842918be703e2)))) (q (q (q (w 0x12fc1088aec83e3 0x12545c9852303e2 0x4b435841f18a42 0x3b40f881b8825b) (w 0x281431b40ed8a42 0x7c4502815a83e3 0x7c6082889882b7 0x7dc032815b1151)) (q (w 0x6c20adc3a70a42 0x2af4459819f0c6e 0x42908223044a 0xa3c04981228363) (w 0xe9c00580730752 0x2c02788570002 0x3ae06883a701d6 0x7b4270811102b5))) (q (q (w 0x1484197849d1152 0x6c40fb412381d6 0xe9c1d480eb0246 0x22a426b833481d7) (w 0x48e0fb8521092a 0x4ec09c80a50139 0x5fc005804f00e6 0x24c05140a5874e)) (q (w 0x74049897c8147 0x28c007840482b7 0xea4076807302b6 0x3ac06b804f10ae) (w 0xcbc24e81ed09c2 0x48c03285211152 0x2f7425f400f813a 0x3e00780f5177a)))))) (q (q (q (q (q (w 0xea40008093013d 0x3c027809d00e6 0x3b407b400f90ae 0x6aa027c0d1001e) (w 0x2e4407c409d801e 0x1d9a04fc09d074e 0x1ac43388055103a 0x18dc21683ae8147)) (q (w 0x13c00783a70146 0x27e04f807b013a 0x27c0af88cf06e1 0x1c5a04ec09d074e) (w 0xec43b409f946a 0x344027809d0016 0x3c07683a70a46 0x16a4484819c8077))) (q (q (w 0xec5c7874506b2 0xe9c005852302ba 0x2760608656809f 0x260416480a905c9) (w 0x1ee40608bc10ca2 0x14ac3b285b71102 0xa4c28e409d813a 0x6146058a2f0b6a)) (q (w 0x35c04f865f004e 0x28c17a809c8147 0x2e7c02786ed0a46 0xe9c005803b0752) (w 0x35c4b880ee809f 0xec1d3804f0dda 0x13e1d386ed0d5a 0x1f8a04ec3a70dd9)))) (q (q (q (w 0x148c06b810b020a 0xe0426186e48147 0x16c42e386e70b52 0x41408382ab0c6e) (w 0x30c1d483a70216 0x274051886d01ae 0xec5cf83a7009e 0x3e290800f0372)) (q (w 0x10fc05288750fa5 0x3b4039852301a2 0x37437b403b801e 0xd4437b404f8002) (w 0x2c02786ed0cd6 0xe9c087852314ba 0xeba027c1ab0076 0xe9c0f8819700ca))) (q (q (w 0x6ac01d804f01ae 0x148439f800f133e 0xa7c10786708077 0x13e0b886370c06) (w 0x13c38e80c90ced 0x43c3d485610b46 0x60c1d7404f8002 0x148c027869914ba)) (q (w 0x19457e404f81a2 0x1462032c3a70016 0x1cc027825b0886 0x3441d3803b001e) (w 0x3c4cf852100ca 0x13e14682c68077 0x404980a1058d 0x85c29085190286))))) (q (q (q (q (w 0x1cc007803b01ae 0x1b9201dc3a9074e 0x80c39c40658c06 0x6aa051c6b70dc2) (w 0x22c4a4403b8076 0xee5cf803a814b 0x2a06ec99f001d 0x148c45d823913ae)) (q (w 0x1bb43c780ee81d7 0xec42b83a700ce 0xa9207ac0d1066a 0x1db440787ab1486) (w 0x1bdc37686ab0a62 0xec42b80dd074e 0x125424f849d033e 0xe9c005810f8a42))) (q (q (w 0xec42b806701ea 0x57c31b812c81eb 0x3d607a83348247 0x125428780eb021d) (w 0xec06e852110ae 0x3ae1d38073001e 0x2a096c3a706c1 0x3741d3812d01d6)) (q (w 0x7e43b640eb81ea 0x37408786f70d56 0x12740cf803b10ae 0x57c2908495093e) (w 0x3443c78ac6821f 0xe9c1b080eb021e 0xd82075c0f501ba 0xe9c07a80eb0016)))) (q (q (q (w 0x25ec06b40eb81ba 0x249c09140f58a42 0x67c0db80d70476 0x43c5da80d6821f) (w 0x21da07ac00b01ea 0x9f40db8519027a 0x3ac07a80d7176a 0x3b4007803b01ba)) (q (w 0x1cc1d385230a42 0xee29087b2801f 0x3c290898d1779 0x1ce25b8a1c801f) (w 0x3761d789751641 0x3ae0f485890659 0x3b613b827f0bd1 0x2d4a07ac2db0725))) (q (q (w 0x2204052862d0f72 0x2d32052c08b0a9e 0x1bf4342410f844e 0x4b60e480d68247) (w 0x19ac59c82830f3e 0x65e5bb851a82b7 0x4e409e87ad0a31 0x217c26a88d0833b)) (q (w 0xc0a0d8c5210a2a 0x262a0f6c15f031a 0xbac0f681f18a9e 0x1e2c18581b10786) (w 0x1bcc37586f50de2 0xe5c1bf8165127e 0x4f44f983ef033a 0x17c437741b18272))))))))) (q (q (q (q (q (q (q (q (w 0x1bac37a86f10f16 0x13a412b41ed87de 0x7ce03d80810d96 0x27cc1bf81b103d9) (w 0x6741cb8139027a 0x6c427284228363 0x27cc37a41b1827a 0x26820f6c139027a)) (q (w 0x19fc02c81a90fd2 0x19aa107c6610d12 0x84637586ab0b92 0x8cc26d849f041e) (w 0xe5c1ce837f03f2 0x138400081b1033a 0xa7a107c1ed0362 0x59427081f90c52))) (q (q (w 0x57c36a82610362 0x83c0ce839d0d0a 0x6741cb86ea841f 0xb2421181f2842f) (w 0x22043dc836b06d2 0x85c185800102be 0x67426d850506fe 0x7ce0d88139027a)) (q (w 0x95c129830b0f35 0x7cc3408689042f 0x127c1cb839d06fe 0x6740d884db0a0a) (w 0x27cc3db419d8272 0x6743608139027a 0x1e1437481ed041e 0x6c6290878c833b)))) (q (q (q (w 0x95a0f6c4030e09 0x1fc0458681177e 0x7ce086852100f6 0x35a107c39d0b25) (w 0x22c340421d822a 0x2b4c34c421f80fe 0x88e5878c0c8443 0x5f6091817d0719)) (q (w 0x8e632b80b30d1d 0x7b40d6839d02f9 0xaa40ce884482fb 0x7b600080d5050e) (w 0xe2c01b815b0cc5 0x15642df80af0e02 0xdfc1b585d10b96 0x5f400081d50dd2))) (q (q (w 0x31120adc3a7073a 0x5f4374815b0616 0x56e34e83a7073a 0xa0c15381f30456) (w 0x12641ce883702fa 0xa9c0eb81cd0a42 0x2c433741f38506 0x5f40f9824f8d12)) (q (w 0x12520f9c3a5073a 0x35c31188450a22 0x5f40f681f30002 0x56a12bc521076a) (w 0x188c4228841043e 0x5f40f986eb0002 0x95c1d2839d076a 0xed40f681f301ae))))) (q (q (q (q (w 0xe740be85e902fa 0x5f6259885482b7 0x7b60af88af0865 0x1c520f9c7a31045) (w 0x24520d1c70d0346 0x29740dc421f8a46 0x95e06880d3030a 0x1b0437881211065)) (q (w 0x95e12b86990dd6 0x6e2130c1211291 0x148423c828f8002 0x2bdc3c488148523) (w 0x154c3be85510f06 0x1abc56f86ba8543 0x154c2df80010542 0xdbc17080ae8543))) (q (q (w 0xc2c15084c71232 0x1a2434986950cfe 0xe2a150c0010162 0x131c0f7867516e2) (w 0x199433d86790616 0x88c37482a10cde 0x40ea83a50522 0x11e4584896f074e)) (q (w 0x199c05886808543 0x11e44b782a105a3 0x11e44b782d08543 0x19fc0d4888a85a3) (w 0x2814058816d0d2a 0xb4e1d380010dd2 0x2f8a16dc96f1889 0x131c29785ab012e)))) (q (q (q (w 0x19dc332867b0616 0x2814169866f0cc2 0x25bc15082d105b6 0xe9411184790002) (w 0x25e1d386e90522 0x2cd2150c54b0d01 0x15543c986a9084a 0xa842918521015e)) (q (w 0x1a6401b81650222 0x88c04b81930302 0x2f4c1d284790002 0x11e400083a70dd2) (w 0x10f446b81ee812f 0x6c406b42a18616 0x25c23c815b035a 0xe9415086ea812f))) (q (q (w 0x6c60d483a70dd2 0xa8633980b10d19 0x25c14881b11889 0x6c41f682a08363) (w 0x1a3a0d8c0970a46 0x25c0d886750162 0x1994058867e8363 0x11e400081b10543)) (q (w 0x1d744d041b1812e 0xb463fb8783102a 0x8c01b895d0d31 0xb4e11180af0716) (w 0x6c63608b9f0361 0x6a4168858303d1 0x88c290815b188a 0x7543748291074a)))))) (q (q (q (q (q (w 0x25c1d384790002 0x93c36081b101b2 0x25c1508097074a 0x1aaa04bc4790002) (w 0x2ec36a81b18002 0xf24489424f8cd6 0x414488448523 0x148403982890962)) (q (w 0x77c0d5407382b6 0x2ec37141ab849e 0x16940d482a18cf2 0xc7c40082d182be) (w 0x6ac1d386e9049e 0xa9c48b851685b7 0x56c29082db0512 0xb6e12781df012e))) (q (q (w 0x135c5cf85af0789 0xaa415385190a2e 0xb7e0ad85210512 0x1ba418f81f905a1) (w 0xbd6100867885c3 0x80633782010db1 0x1fdc10089a10541 0x127c18f88e905a2)) (q (w 0x93c1d386e9074a 0x25c16d82df0356 0x123c4a182f48543 0x1d9416885c30402) (w 0xa8417084df0676 0x6ac16d82df02be 0x1ba41d2824f063e 0x6ae3608097074e)))) (q (q (q (w 0x18e441a81ad0f5d 0x2820d6c0970356 0xe94050c1430126 0x14840ad8519012e) (w 0x56621c81588287 0x56421382570885 0x145c25d814301ae 0x56c1d285230a32)) (q (w 0x50e0d6815f0a42 0x1b0424e808b1791 0x57c29083a50dd6 0x5660a1825b035a) (w 0x22c100c7cb0de1 0x1bac5cf8bf50dea 0x50c0d688e90f72 0x1ba40ac83a5012e))) (q (q (w 0x110c4094143874e 0xe94049804c82b3 0x13604b81ab02b6 0x153c27088a10de5) (w 0x57c06b823517b2 0x146421382eb035a 0x56c0d5835b078a 0x28402681430a42)) (q (w 0x56c1d285210a32 0x5f406b4093812e 0x127c28486aa8143 0x1b0442a85650116) (w 0xa3405080d70dea 0xd6c375809304b6 0x25c0d5804d0286 0x1361d283a70dd2))))) (q (q (q (q (w 0x1aac049c30b08dd 0x170c37486f50dde 0x57c0858765105a 0x8d44a088a309c2) (w 0xe94375804d074e 0x8945d384e0812f 0x14841298bd50072 0x176406b80a104fe)) (q (w 0x17a20a1c15b009a 0x176405080d7012e 0x25e0a1815b009a 0x145a050c2311145) (w 0x56c29084d701da 0x15aa076c35b009a 0x1d9437481d50b86 0x42e200810b105a))) (q (q (w 0x19ca0a1c56b0dd1 0x15c33786790c7e 0x1d942e181430dd2 0x57c19d835b133e) (w 0xe9c1d2804d0142 0x267c085852307c6 0x57c19d835b01da 0xe9c1d2804d0142)) (q (w 0x176406b80a1012e 0x56204bc04d02b6 0x14840ad8097173e 0x1484129804c8143) (w 0x3b425484ba81db 0x25c290815b0a2e 0x1c5422d866e81db 0x42e0af86fb0db2)))) (q (q (q (w 0xe9429b877503d9 0x9fc37583a70dd2 0x13427b80ed04ee 0x28605085f5074a) (w 0x1aac0cf806102ad 0x1b5437b8857093a 0xe9c076c15f0dd2 0x9dc05080970a42)) (q (w 0x1cc1c54143809a 0x1340c98a0a80e7 0x56608682a682af 0x55c0ac896f00e5) (w 0x50c28b84b701ae 0x1ce0ad80a10a42 0x23a432781f30ff9 0x2ba0a1c0370592))) (q (q (w 0x1cc07641578f2e 0x14841d380970142 0x6dc0994073809a 0x1340398bb5033e) (w 0x12c4076409782b6 0x2b3c41a80971072 0x24345dd83a5074e 0x56c026827d0a32)) (q (w 0x1baa026c0730a42 0x40af819f10a2 0xe40fa849f1086 0x13a4026827d04a6) (w 0xe6274804d06e6 0x1c44397843d0e4d 0x1192039c7030e6e 0xe425d409782e2))))))) (q (q (q (q (q (q (w 0xe627481f501aa 0xe7413e84e9159d 0x1c3201cc039072e 0x1c5438786fb035e) (w 0xe2076c7130143 0x1c0a01cc27d12ae 0x1cdc388872f059e 0x4ce0af875902e2)) (q (w 0x32e39080cb0cb9 0x14fa0acc22b13e9 0x7ec0ff816716de 0x59e02e8b2a82b7) (w 0x40e08180fb07b5 0x5f629188770015 0x25b20d5c1210ec1 0x2fc32641ad84e2))) (q (q (w 0xec20f6c6d5036f 0x131c2d541f3893e 0xe042b441f58616 0x2e04214872c849f) (w 0x2b2433d4257882e 0xa86383873d0e2a 0x19da168c0bb0cf5 0x170c19442db8176)) (q (w 0x14c429580fc85bf 0x132407f40fd82be 0x2d0a07fc209041a 0x4843b4876116da) (w 0x2db42bb83ca8413 0x5bc29f80cf0ac6 0x48459b820902d2 0x1bd427581b88413)))) (q (q (q (w 0x17942528290841b 0xb2c164854110c2 0x20dc467821c8523 0x1874256421d8556) (w 0x185c499848505c3 0x17fc21489b3082a 0x21cc2b0854d1606 0x24cc17042f584c6)) (q (w 0x177405381e485c3 0x15842c581fb0342 0x186c23141e584c6 0x105430b82f5090a) (w 0x2c0c2ff85491366 0x21cc18e85610a9a 0x10a429682d904c6 0xbe416088b685f3))) (q (q (w 0x18ac23181ff05b2 0x168c58185490afe 0x98c439831d0ac2 0xb8a16cc4290a5a) (w 0xcaa171c5b70822 0xc4c2a082e7000a 0x124443383650096 0x16b415e82c305c6)) (q (w 0x17fc3b285c30b6e 0x163444087f71606 0x98c439831d08ae 0x1b4409284290a5a) (w 0xf1c1fc404b8b76 0x117c02582ad11ce 0x24cc2968b030bfe 0x115c2c6842905c2))))) (q (q (q (q (w 0x5dc0ba80cf0da2 0x12c45888d28097 0x24cc17081a9102a 0x15842a682d905ea) (w 0x21cc18e84570b1a 0x1ccc214852d04c6 0x115c2c681e50da2 0x59410f404b8da2)) (q (w 0x217a067c62b13ce 0x2a0bac385060a 0x9d447041e5874a 0xaf612d88c2855b) (w 0xb0e186805b10c9 0x8ea171c0d110ed 0x441b82ab13fa 0xbe61cc83be85eb))) (q (q (w 0x2ba184c0010da9 0x9a457743118116 0xc4e1ce83be84d3 0x205a18fc3c70d49) (w 0x96c2ff8515084e 0xb244c087810b9a 0x267c37a43258242 0x99e0908266865f)) (q (w 0x6a40d081a70411 0x1474133857b0bfe 0x2c2433b42098ac2 0xcd629885350cf6) (w 0xd3615588371405 0xcd629583350cf9 0x35a1a8c0270cb9 0x282c0c0817b035a)))) (q (q (q (w 0x13a457141ad89d2 0x35c437818904ee 0xa920c0c4e90302 0x13a40008181104a) (w 0x6b43db81ad04ee 0x14d435841818002 0xcd433841ad8d6e 0xd4e00087b6866b)) (q (w 0xa9c154887d1089 0xd7e06a82770002 0x13a448d80910f19 0x1c82048c35304ee) (w 0x18d21b0c65d0182 0xd0c32384cf0b02 0x940ab436b8182 0x1ac4329863500c2))) (q (q (w 0x67c24f836106d6 0x1ec12987d715b2 0x10b40fc8233027a 0xa9c15488cf1236) (w 0xd4c13b84e90dd2 0x60400086990122 0x267c488409186be 0x4f627482770002)) (q (w 0x9dc09e81cd054d 0x4f613b84e904a6 0x55e38885350e15 0x60615389d51089) (w 0xc2c337834b0e29 0x602129c32b065a 0x9dc2748001027a 0x2443c782a6827b)))))) (q (q (q (q (q (w 0x2642048c13d04ee 0x183c58483f30a6a 0x14d407e413d8d32 0x1b1c2958b6a81fb) (w 0x4840a3815f027a 0xd5c3c2413d8de2 0x43406b835f0303 0xa9c1548825036a)) (q (w 0x13a413b8091162a 0x6d60af80010d36 0xd4e0da83550c5d 0x18ba1afc7b50df1) (w 0x57c13882a70456 0x79c2cd858686c3 0x1bbc07083c706d7 0x19ac355893f00b2))) (q (q (w 0xd6c0af80010746 0x1bc40fc862f06be 0xe3e0da83530dd2 0x193449f84d90ddd) (w 0xd7c47e86ab0cd6 0xd4c374833b06b6 0xaac0b281b50002 0x17ca1a9c15f071e)) (q (w 0xaac468835317f2 0x6d40af8361071e 0xd86588862e86a7 0xf1c070805906d5) (w 0x8cc35586ef0cd6 0xdae0af800103f2 0x120c1b5892d02bd 0x1bc4317893f0746)))) (q (q (q (w 0xd4c3c58353036a 0x48436081b506be 0x56406b41b58de2 0xd4e0af88cf1622) (w 0xa9c15489d5107d 0xd4c14984e904ee 0x24421a9c15f119e 0x9dc44182a90f4e)) (q (w 0xd4c1b887d709d2 0x57c00081b5027a 0x6d61aa8556827b 0xd4e02688470121) (w 0x19aa1b5c4ef0de9 0x14bc35d438f80aa 0xe460af80010d6e 0xebe38c852b0e59))) (q (q (w 0xece32f852b0ca5 0x19f20d8c1b102bd 0x19c21dec293066e 0xa4c1de852b066e) (w 0xef6554815e866f 0x1c6a19ac33502bd 0x1d1c5fb40fd81fa 0x14ac35e43d78ec2)) (q (w 0xf6e0af80010d62 0xa9a1f0c84907ad 0x57c0ca818f16b6 0x1af429386ba87d3) (w 0xfde1f4835e87e7 0xfe60af80010fe5 0x24400081811089 0xd54199440382be))))) (q (q (q (q (w 0x26bc0e88403148a 0x41fc84e90122 0xfdc02683e902be 0x13a444189108667) (w 0x6fc3d3815f0002 0x419987d70f4e 0x6fe1fb83e902be 0x6fc199c2a902bd)) (q (w 0xfa613b8936837f 0xd7a1fbc15f0002 0x6fc0af800107d2 0xe8c24181ba87f3) (w 0x6fc0e7815f0002 0xfca0ddc62f07f2 0x6ea1f9c15f0002 0x6fc0af800107d2))) (q (q (w 0xfde1fb81be8377 0xa540708a13075d 0xa4c12d823f0af2 0x14ac36943f987b6) (w 0xcdc37444038d8e 0x1e74029805500c2 0x57c1de864b075e 0x6fc0cf813d028e)) (q (w 0x35a19bc1bb07b6 0x38414283af0c96 0xcdc201857907f2 0x57c01b83f707b6) (w 0x6fc0e7825b033e 0xdc20e7c1bb01fa 0x73c0af800107d2 0x269a0ddc1bf0376)))) (q (q (q (w 0x1e4c3be8761111e 0x6a412385970b2a 0x57a0dfc0e102be 0x14ac34540dd81ba) (w 0x37406b41cf8d2e 0xccc0ca8199031e 0x2f437640dd82be 0x73a19ac335066f)) (q (w 0x35c1d982810166 0x57c09c81950332 0x37419a82330556 0x1daa06ec15f0526) (w 0x1f4c37a81cf8a3e 0x35c49d8141037e 0xaac483883707e6 0x6ec09e815f12de))) (q (q (w 0x1f8a140c3cf04b6 0x6fc08a86f5039e 0x41f9823b047a 0x4560dd813d02be) (w 0x4541d181bf0d55 0x96c06e813d0002 0xa0436081d302be 0x1dca08ac15f0556)) (q (w 0x454155827104e6 0xe3c0f341cf82be 0xa40aa85750efa 0x159c49280e112de) (w 0xaac0fc81cf07e6 0x4f40af811504e6 0x45649f86ee8053 0x57a014c62f0052)))))))) (q (q (q (q (q (q (w 0x241c20341cf906e 0x24bc5a784810896 0xc040af80d70282 0xa606e8029039e) (w 0xccc014836102bd 0x45407086aa8053 0x11aa08ac15f0002 0x2a7c375414189ea)) (q (w 0x6fc36041418282 0x8ac1d182a704b6 0xf1c0a080d702be 0x53c2b988190746) (w 0x4540d886f10dde 0x5940c78195127e 0x4f40af802901ba 0x37624e86f48053))) (q (q (w 0x91a014c0290c5d 0x4560d48a510a7a 0xf1c0aa85fb0829 0x201c014414181c2) (w 0x664091414f82be 0x57c28c839d0666 0x238c06b412389c6 0x48c21f84e30376)) (q (w 0xa2091c029029e 0x75c152418f9602 0x6fe014815f0a2e 0x2c5436080810649) (w 0x57c37886eb0d0a 0x14340e7c0290376 0x6fc1bf8397073a 0x101a0dfc14f0052)))) (q (q (q (w 0x6fc28f801f1762 0x2c240a38001031e 0x1bba0c7c02902be 0x1bc407983e70282) (w 0x51c0af80010d56 0x109c01b86f5027a 0x63c23984690246 0x14544a684ba8283)) (q (w 0xaa20dfc15f031f 0x2c240df801f08ee 0x504091802902be 0xa4584818e837f) (w 0x2ec4414418f82be 0x63c28f8b090002 0x6fc091815f028e 0xa458381410052))) (q (q (w 0x142c0e7412382be 0x2c241bf8397107a 0x57c0148289029e 0x1a1416486108283) (w 0x109c37886eb0d82 0xa2413b825b0a26 0x63e0a0815f0052 0x2c2400081b91025)) (q (w 0x9dc0c7850f02be 0x63e0a0815f0052 0x6540c78891003d 0x7e0af80290246) (w 0x7a0c7c99d0de9 0x53c026814116f2 0x654154401f8052 0x7e091801f02be))))) (q (q (q (q (w 0x1b1a014c5d50de9 0x28da091c6cd0a6a 0x1a2a0a0c05300b2 0x55c10c86910a6a) (w 0x93403d82ef00fa 0x1e9c37a81230352 0x407e87d7035a 0x15cc3c1801f0a46)) (q (w 0x2c5409e816502a2 0x3f60af81bb0666 0xa9c17d82330f91 0x3f40e3801f02be) (w 0xd7c291815f0a3e 0x122406e40fd803e 0x55e00f835e829f 0x552021c0430de5))) (q (q (w 0x6a40d841ad83d6 0x1e0c36086f5048e 0x4f42ea81ad0ae6 0x55c13b825b0376) (w 0x51c22a815f01fa 0x7c60c41ad803e 0xa0c14381ad1746 0x3f60af80fd02ae)) (q (w 0x1f5c04085c10d9d 0x7c07e87c882af 0x127c1f040fd806e 0x1164080861503f2) (w 0xf5c2b98819082a 0x4062608761078e 0x6b638c85350e4d 0x51c0af800101e5)))) (q (q (q (w 0x3f41f1840107da 0x2c540918101035a 0x1e9c37a815f0376 0x3ce00f813d02ca) (w 0x1a1437482110d81 0xdfc1cb839d06aa 0x301c0cd8197033a 0x57c00081f9021a)) (q (w 0x1e9c37a82a7009a 0x51c0dd8b15003e 0x3ce0af80f3148a 0x3cc0c6819316cd) (w 0x3ce0af82a902be 0x1bc2091c1b50dd1 0x57c00086ab01e6 0x40422e811481e7))) (q (q (w 0x1bc436086ef01c2 0x96c00f813d0de6 0x6c40af80f304ee 0x51c0af8001131e) (w 0x1f240dd802901fa 0x139c3674029803e 0xd7a040c1570102 0x3aa00fc01f0052)) (q (w 0xa602c82b50616 0x6a407086eb0246 0xd7c37a86ef0b82 0x26a424e8523089e) (w 0x7c36087f3084a 0x3ae0af80010d56 0x3ac4d4835306bd 0x1ba2075c01f02be)))))) (q (q (q (q (q (w 0x6a407087310052 0x1b0437586f50dde 0x13cc27884eb131e 0x1aac33580eb0a3e) (w 0x7c0a3815f0002 0x3ae29786768053 0x18bc297889f0de5 0x19ea079c40b0dee)) (q (w 0x7e42ad40eb81d6 0xe440af82ab0102 0x7c01480f28103 0x7e079801e8053) (w 0x293a079c19512dd 0x29141ad8b750c46 0xa400f823311a2 0x46c376401f82be))) (q (q (w 0xa600f815f1612 0x10a07ec0370621 0x7c136801f0052 0xccc0c487c8803f) (w 0xa60af801f0d32 0x61c33580b90c99 0x1a640148a450203 0x10a014c15f003e)) (q (w 0xa415440439612 0x106434c402982be 0xa0c00f83d0822b 0xa208dc15f0052) (w 0x2812091c15f160e 0x4f60af81230236 0x57c0148277051d 0x504040415789c6)))) (q (q (q (w 0xaac5af816d01d6 0x134014828904b6 0x1a6409e812312de 0x1bd408d815f003e) (w 0x10c136808182ae 0x4355815f0102 0xa413b86c102be 0x8745f8402982be)) (q (w 0xa431740438552 0x1a640c4835e8103 0x3ae014815f003e 0x21da014c02906bd) (w 0xaa4588881b1426 0x2040af80010556 0x1a64014844d01d6 0x2e6c37a401f803e))) (q (q (w 0xdfc0f98bbc8053 0x16d406782eb078a 0x2ba040c01f0a3a 0xa743f640cf8446) (w 0x18241fa82f108ce 0x1bc2075c01f0a9e 0x1bac20d83830bc6 0x148423b84750f16)) (q (w 0xee417583a50a46 0x127208dc303003e 0x148c290810914ce 0x77452041098772) (w 0x178c377412381a6 0x4f6375841b0de2 0xc0c08484710f16 0x43c1138123097a))))) (q (q (q (q (w 0xe9429185210dfe 0x7c1dc82eb009a 0xff4238813c8213 0xbac1d285230a42) (w 0x4f61818123803e 0xee41d386e909c2 0x13409e87e68283 0x4f61d386e90772)) (q (w 0x1a620abc93f0605 0x16dc03b80370b8a 0xe9c1d285230eca 0x55c1758b9f003e) (w 0x46c0848141046a 0x8c21280768213 0xe9c1d285230a42 0xb3c378411b85d6))) (q (q (w 0x148437586f9084a 0x7c02683a50a46 0x50637a83a70dd2 0x1be45cf80810de1) (w 0x1341d286f30dd6 0xee40a081090602 0x50616d86e08213 0x1a9a0abc5230f21)) (q (w 0x178c1c1415f803e 0x1bac24a86f109aa 0xe9429185210f16 0x2e7c00f83b905d6) (w 0x9ec139847882db 0x4f60b6813c832b 0x20920cbc27b11b5 0x66e000852104e6)))) (q (w 0x148c02088ab05a5 0xe9c00081d5074a 0x10401180ce8083 0xaa409f87650f46) (w 0x35c0cd818d115a 0xe9c000862303aa 0x5b41d281090772 0x20c01f027a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,216055242899462),(5,123160269013145),(7,16309280983),(8,6494010602255776071820),(15,129),(16,6494028618853308809352),(20,16778149939),(28,1139534413333717165),(29,1004408832326516909),(32,75263934310261464245936308),(33,76171219038350533138538672),(36,16040910894),(37,614088988508747883508341940279),(38,16980386015),(39,1139533863913496749),(40,7969822201140479205512),(50,136354475802744),(52,70730646931632088215584782),(53,7969957311330068406408),(57,7505090788874315469965556129333298),(58,9150666051476381884584),(59,100953940049995807582715918),(64,601706869398268839613084557403),(71,1126021967331672220),(72,139102583791803),(73,12618090917005437362231),(75,111225898279994890608189487),(77,66801121396443999460728985),(78,14967038048),(79,1135035763588563019),(80,7261716727097430492021553269448794),(81,9150666030035837517881),(82,38690238395622304749420603),(86,130857387303081),(99,100616656707630),(101,1117015862554853441),(102,12322934004627232448526),(110,16778674290),(113,106115422879897),(115,14462706747891402465286),(116,4722848400468722704410),(117,544997683224977473),(118,7261716729515429759248802490753114),(119,1572961),(121,132504104542361),(122,32946770778245046251094044),(124,15033663640),(126,1288079525166833686),(127,517290344743233387603466977292448157933625),(128,106114751783064),(129,1612345298024603689),(132,1121520017240367257),(133,931005870987166365753912754266),(135,1121530462734835865),(138,16980467758),(141,12323460992862300807311),(143,8782600290678451883182326737420302),(145,75264524651116617331777623),(147,17531121683048928624328710),(148,32038452888361113923944458),(150,869293695874465945),(153,41875590804630882761886797407042543663),(155,1414190210337841178),(158,9187491981233088831632),(160,131954281480304),(161,7084031659498214383642),(162,8707709976289488380049),(165,130845172359183),(167,1125997770021953587),(171,1040454121751445679),(172,136902151200949),(173,960732746783178471124440047654),(175,11806425149670160793647),(176,1071953479478657070),(179,11437373171306787553299),(181,137451504312474),(186,4722929491653046231125),(190,69521499773588983699013785),(192,15101255833),(199,139104194642034),(202,12685107373),(203,66497819971831223200972940),(209,886440030015632504590749614167),(213,91277847448039477437923375),(215,108203325485551235583762519),(219,1179713),(220,137455262449846),(222,4722911482202137485337),(224,1094501718145327279),(225,1135039063265108140),(226,123153423212631),(228,106114617516185),(234,117659959230487),(242,122610244763801),(246,1573008),(247,1558304301049856059),(248,576522881690370096),(250,36574249208860685067837495),(254,7626800101776549144912080545464376),(256,12766200804547840630810),(260,38690238422652146703327279),(261,106114684649640),(262,129205100003442),(263,1139534415615492240),(265,106114617548957),(266,36270136028414079079350296),(267,619026846055816789373013942359),(271,14966718479),(272,132500883095598),(273,119859250954267),(278,1121529912375025817),(284,128653330612330),(289,91276150149420264703877134),(295,4612231007314721300560),(296,846779546498138266),(297,846825948315481241548315213846),(298,1126034609567867034),(299,7342856267819662037427588050796586),(300,122608097312922),(304,4722848401019082498074),(306,1245213),(307,38690238395604160391561263),(308,4612231017210392829981),(309,114852565058373786924490781),(316,139104060137653),(325,12482994203),(328,21270183518516150426978300462750646278),(336,846825949201222249091968204888),(342,1085473625619013777),(343,15033958552),(348,133605629599925),(350,12952510521),(351,13577348635934797389872),(353,104584702257691367991099411),(355,15033958556),(358,15772114990),(359,4722929496052166516823),(360,136349643374657),(363,13429788193594314154028),(364,21270183530898875956055283809779089456),(365,131951596798017),(367,1932092624492707862),(368,21270183530899178409064774434367635505),(369,8781686107067412504749),(378,9261382523824467468440),(380,1013431976647655581),(382,138555244347506),(388,1499200),(393,1139534415682797725),(394,28110587807869520008265734),(395,921139219441970303187357696050),(399,109412398879118454434881627),(403,1558304301452582941),(407,16980582514),(411,1835033),(422,1071962825998852268),(423,1585333595798208585),(424,136349106503695),(430,12618090917005437362198),(437,16845856882),(443,1013431976647418013),(444,9335178523264364552346),(453,10470228112),(454,869293695672983697),(457,29017651170518961222123548),(463,1085491219281444929),(472,563013732679901276),(489,9298167937122211668057),(490,16376389746),(495,34758831188952601950732314),(498,126456722931809),(509,104584701487576381735501911),(511,1085494517749383337),(519,106115422920857),(528,1126030764498460845),(534,106115422855313),(536,544999334170386520),(539,576519582752784426),(546,15503646766),(566,137454054760634),(572,1573020),(593,113643749955256794804297784),(597,8929296115392813916329),(599,7627107077052457967525339046019156),(604,7464550728467797665528642026471471),(610,103371644061172647422779414),(622,106115221586088),(638,37783212016547850265255962),(643,576487143736950822),(654,3473536),(665,11437499272096353927190),(668,69521130482893446224986128),(669,213856219643910),(671,213308745809960),(672,222652312666118),(673,224851335921670),(674,224853617901608),(676,3481969),(678,3547451),(679,3383424),(684,3547423),(687,220455571390504),(688,3539072),(695,164378196393990),(699,4722830383870988599310),(701,3547439),(709,3547447),(711,1121529913448865973),(712,869293695404581009),(719,1824024375511933004),(721,3547457),(722,576491542320398358),(723,3099395317538511470598),(725,1558296054712647739),(728,128657894408298),(729,4722848401019082522671),(730,3481935),(731,3514703),(735,3449175),(737,3514711),(743,3514715),(749,3514721),(750,576493741612089370),(751,2990435),(752,3285347),(753,4722848424660730306640),(756,12886179992),(757,37783212016548400826384464),(758,16980386011),(759,4722884429266077171738),(762,16980517099),(764,1071960626908471311),(766,15101321306),(767,3481963),(768,1572889),(773,137455128527023),(774,123159933616218),(785,136903694753961),(787,3449191),(792,576529479565672540),(793,133606435176623),(794,1396163716999209010),(797,3440768),(798,139104396083306),(799,4722884453457749278807),(800,1139543212379848891),(847,9298240005718076661856),(848,136902151102633),(849,1071962825931726990),(850,13356005721448725102683),(854,1245281),(895,1121523865665069209),(898,139103322218524),(911,1008912432020971672),(916,15973269519),(920,16711950551),(929,106115221545105),(932,8855473083357954695207),(933,3449209),(934,1008908577555570715),(935,13872496542763753201752),(936,1035947773545725979),(937,136355549921511),(938,576509136654090295),(939,576527280542253112),(940,9298239982621621100591),(943,16711999600),(944,11142297321521979711530),(946,3506304),(947,70370489188366),(948,11142315338119512449038),(952,1932092074401251350),(955,869296444452176025),(956,2744448),(958,3449143),(959,86322065391674),(961,3416379),(965,15101263958),(968,1071983717189550255),(976,3416445),(977,3514655),(978,9150593972441799458873),(987,1139543759182545069),(988,3416411),(989,75264192533143952200892568),(990,183623811121199),(994,139104395731117),(995,576511335945879578),(998,13208413754460270542886),(999,856682315837033566918496436230),(1002,1035930179346415643),(1005,138548935098393),(1006,3449203),(1007,37783396483980339681173563),(1010,8486484158686758821927),(1015,1126002723596443802),(1018,136189122091238943172161781766),(1019,3416435),(1020,11142315338119445266446),(1026,4722884447410435317786),(1028,11438053309408520585238),(1029,137454927306861),(1031,136352327213111),(1036,3416427),(1039,15101321302),(1040,12765664862997775466522),(1042,9224462011331243352246),(1045,8855274888140710928435),(1046,1121499123901980838),(1047,1121530463741853912),(1051,12953493680),(1053,17833685210871661313736710),(1062,576524531696025650),(1063,12953518253),(1065,157233317101590),(1067,16308986039),(1068,15503646895),(1070,9335178535360402374876),(1071,576519582350270546),(1072,3357685765020355543046),(1073,103373709506519208892252182),(1076,27506272503542194532073478),(1080,869297543762387097),(1081,563013732679901244),(1084,12765709902292852490266),(1085,106115221495953),(1088,3408000),(1090,59822521210098784730594229708680224808),(1092,11142342363015744405542),(1094,3210111812980367835146),(1097,1950088878576943126),(1098,856725237389530740534217719834),(1099,13208413754460270772294),(1102,1121527164602876073),(1106,131957033582759),(1107,1558296054712582203),(1110,106114483200145),(1114,195164521971718),(1116,9298280541963685781712),(1118,846816880043501910492797386774),(1119,37783396492986989851140125),(1120,576517383058546710),(1122,27506272508045244336586758),(1123,3357699280767241740306),(1124,9335178534260957520045),(1125,563016481593196636),(1129,563012083009781840),(1130,15973834971),(1133,8117414168128732201100),(1134,15772475611),(1135,62128917282904),(1138,183624683593798),(1140,3408064),(1141,16309379303),(1143,139101174456474),(1144,27506272508045244403736594),(1145,1540287703315832914),(1146,869297543963803801),(1147,1080983769819512859),(1148,1657393389933232205),(1151,72544183090809514660061227),(1152,139103993389278),(1153,102265051160634),(1154,576490992228941846),(1159,869298093518168209),(1160,9224462011331243327668),(1161,576524531696156754),(1162,15973351439),(1168,544997684231733304),(1176,14020088512500852293692),(1180,138555110105281),(1182,1085498366040219821),(1185,12618090910408166268950),(1186,12618090910408166268998),(1202,224854087524358),(1207,106114684625049),(1209,106115490029721),(1210,106115020071065),(1216,1558304301117038618),(1218,15973802023),(1223,130857387344046),(1229,133605361139894),(1234,132506654654569),(1235,11437499272096421175334),(1236,16779190507),(1238,17833574512392270791196678),(1240,8486511180284925698087),(1245,14020088508102268911676),(1247,1540279456911474743),(1250,1504264404458881038),(1251,100954161410866409458188302),(1252,7121276478450253832334),(1254,15973834939),(1257,1035945574924869696),(1262,133606837936350),(1263,15772115119),(1264,8781686108717082607791),(1267,1504261105521393678),(1268,1135026963334570077),(1270,9298248963432396005392),(1275,3357699280217485934598),(1290,869298643475431581),(1291,9150670557826466054312),(1295,13355929156955920621615),(1297,9150548930945954291766),(1300,103915929870504),(1301,16175194158),(1308,1612345848116207654),(1312,7969822194543208071312),(1316,137454457438383),(1317,138553498763388),(1318,1933547),(1327,224308023345251),(1330,1135033558256771143),(1336,9150666055327893749926),(1337,15503581350),(1351,9298285045013825806508),(1353,9150639029324163661929),(1359,1630361895557619754),(1369,9335178533709792370861),(1373,1135026965348057115),(1376,869297544769167533),(1387,130853629116560),(1397,9298285045013825806513),(1399,563016481593065532),(1402,9298280542513239957673),(1403,11437499272096421175318),(1404,70373710807054),(1407,16308986034),(1410,15975362285431414972430),(1412,139104932995265),(1415,119857236893723),(1416,136905372475561),(1420,1121502422503882920),(1421,130853696299047),(1422,183623408468015),(1426,1396163716999208998),(1428,106115489988665),(1430,1819518574713471015),(1436,106115489980561),(1439,1504258906229702670),(1445,213858971246598),(1448,137453853433883),(1450,8892402627795620364456),(1452,1121529912375124149),(1458,767614100285683728870908674075),(1460,61479310120983581885907971940762877992),(1462,222654258888719),(1465,1085491220154384529),(1466,1121530462734917785),(1469,11585037196439035723823),(1481,16309280946),(1483,130853696225326),(1484,133605629583541),(1486,1425423),(1487,1925343),(1490,1004408832326475930),(1497,4722830383871055749134),(1506,1080983767806246939),(1513,12214525975),(1520,136355549864159),(1521,4722884429816101527578),(1522,1835200),(1523,15503974566),(1525,15772410043),(1527,111829881506892948957519927),(1528,76171219038350535755800752),(1533,1179745),(1534,9150548933144977547322),(1541,1504255606821888014),(1545,1278049),(1569,119856969154650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc08d81570079 0x33e09c80d1046e 0x4208dc01f0ec9 0x4fc09c811b019e) (w 0x5142f4401181a2 0x44180804d0882 0x33e084813d0082 0x17a408483b711b5)) (q (w 0x4f400880cf007e 0x148421281090082 0xdc0b040118a46 0x1d942db80770046) (w 0x41c0868a8f113a 0x4f4180801101ae 0xe9c1d285230a42 0x7c1dc82eb009a))) (q (q (w 0x1cec16787108023 0x1ad201fc01f0e5e 0x79c35786bd059e 0x18ec3be83ed01b2) (w 0x75437485230dea 0x7c02683a5074e 0x1de29084968083 0x102067c01f03e1)) (q (w 0x111c41780770836 0x13429185210602 0x86c0e680d503f2 0xee400881d70212) (w 0x136c37481230606 0xee41d3801103ae 0x1384091878a8023 0x4ca020c3b90022)))) (q (q (q (w 0x148c2908153084a 0xdc02683a7074a 0x1de00f85610af6 0x1b84230880b0971) (w 0x1a642a7860900ee 0x20b406c88a501e2 0xbac02685230a42 0xee400884e107de)) (q (w 0x1b7a03bc01f0082 0x1b9c36c82cf173e 0x1ba41d286f5009a 0x1aaa078c01f074e) (w 0x57406c829d03ce 0x1df41d381d50a46 0x1a6400f81650c76 0x42417580cf02e2))) (q (q (w 0xee400884e107de 0x42416d80f100ee 0x3f203bc0f10082 0x19a435f86d900ae) (w 0x1e8c0a080cf02e2 0x7c1f786990eca 0xc2c431882081e3 0x1afc36c80570116)) (q (w 0x23a43dc86f50cd2 0x1d943d1863b0b7e 0x694094410d803e 0x92c2ee88210036) (w 0x19bc13188d30116 0x1bd405d86670cfa 0x1ee43c180f1028e 0x1824230813511d2))))) (q (q (q (q (w 0x33c08681770a9e 0xee400884e107de 0x1ba4026814105d6 0x42402083a700ee) (w 0x1bca03bc01f074a 0x1dc1558165019e 0x4427083ef05d6 0xa9a03bc0410772)) (q (w 0x12d415586231452 0xee400884df00ee 0x4ec09c88da821b 0x7600e83028247) (w 0x1ba407881570371 0x35c091801d032e 0xe9c1d28521080a 0x138408483b705d6))) (q (q (w 0x4426f84b50082 0x1dc08684790772 0x106c46986f0803b 0x148c29086f30df2) (w 0x4427083ef05d6 0x7406884470772 0x1bda008c04d0082 0x2141948861067e)) (q (w 0x18ec3b385bf06ce 0x2f4c00f82b70562 0x1ba43b285b705ca 0xd9c196801f05d6) (w 0x1e8c2db80af05ca 0x2f4c31d87650b7e 0x1ba4008864d004e 0x7600f82eb074e)))) (q (q (q (w 0x17f2020c8eb0de9 0x6dc184401d803a 0x1094034401d803a 0xe9c1d285230a42) (w 0x1c9a03bc01f05d6 0x1342f1872d0102 0x7418083b905d6 0x2a4c3974081803e)) (q (w 0xf8c0408b9f01e3 0xc04008852307de 0x52c1ee4109803a 0x18ec06782b50c4e) (w 0x2e7c034872f0e4a 0xe9c1d285230102 0x42400e830105d6 0x442918753003e))) (q (q (w 0x1c3a034c01d0602 0x102446980d10386 0x1c5c00882eb07de 0x741808711009a) (w 0x10943874109874a 0xf8c38683f111a6 0x1c5438b87110212 0xe94291852100d2)) (q (w 0xc0400882eb009a 0x28e43924069803a 0xb2412b410d81e2 0x52c0674123803e) (w 0x3b409180f1021a 0xbac1d3852300ee 0x17fc31d86270022 0x1bd45cf803f0a3a)))))) (q (q (q (q (q (w 0xe94026801d0602 0x445f040ed803e 0x2a4a078c01d0602 0x59423280cf081a) (w 0x3c403b80ed043e 0x153c3048b9f007e 0x1341d280690dea 0x74180801105d6)) (q (w 0xfe1d386e9003e 0x7c18584a11225 0x22c131824880d3 0x1cb403486f480ef) (w 0x10241f180810e56 0xdc34c821f0306 0xbac29185e313ce 0xfc00e83010022))) (q (q (w 0x2e7c378804d103e 0xf8c0d14081803e 0x189c04087110212 0x441d285230c76) (w 0x207c01f801d0602 0x4600f8779003e 0x7604482cb06dd 0xb9201fc0850585)) (q (w 0xdc3de8081918e 0x1bd427181b8819f 0x6a40a6890481db 0x1bd2078c01f0bde) (w 0x6cc37a410989da 0x48e24b86f4821b 0x12ea094c4eb0de9 0x7c14f41358906)))) (q (q (q (w 0x4f627186f48277 0x134209fc01f099d 0x7c2664141803e 0x53600f85028297) (w 0x13fa0abc01f08c5 0x7c2804161803e 0x5de00f846682db 0x1bd20c1c01f0945)) (q (w 0x7c2d2418d90ae 0x66e00f8754832f 0x1d5a0cec01f0a9d 0x7c2b041a3803e) (w 0x6b600f863a834b 0x14720d8c01f1101 0x7c42f41b3803e 0x6ee00f84ae836b))) (q (q (w 0x1bd20dfc01f0c7d 0x7c48941c39336 0x73624189ec838f 0x18c20e7c48315e9) (w 0x6e437a41d3803e 0x75e00f85dc8373 0x16ca0eec01f15f1 0x7c28341eb803e)) (q (w 0x7ce00f8bb283e3 0x1bd20fec01f03f9 0xae437a42119726 0x86e00f8be28433) (w 0x1bd210ec9dd0de9 0x120c464421f8c66 0x8ee24184aa846f 0x1f1a11ec01f0aed))))) (q (q (q (q (w 0x7c402424d803e 0x9b6241882484af 0x47a138c4831221 0x2d6437a411f803e) (w 0xa065cc86f484f7 0xb3a141c01f1181 0x163c37a428f803e 0xa7e00f84368527)) (q (w 0x178a152caff0de9 0x7c3b342b9803e 0xb3e00f85388587 0x21320e0c1c10de9) (w 0x120c3db42d3803e 0x1ce241807285b7 0x292099c4830265 0x7c07440a5803e))) (q (q (w 0x6f600f81bc81d3 0x982007c00f0de9 0x7c16c4261803e 0xa8624182a085b3) (w 0xa4204bc01f012d 0x7c1704291803e 0x5d600f817485c3 0x822133c01f04cd)) (q (w 0x8b437a401f803e 0x11340c480428413 0x8b60d481968087 0x6fc35942ef8d82) (w 0xc0e19b866a85f7 0x2ba188c1a901d1 0x3d40b043258066 0x6b207ac4a11262)))) (q (q (q (w 0x822196c9430b7e 0x67c091420986b6 0xcce0268a488247 0xcd61cd87c508f1) (w 0x77c19a8ab30371 0xe5c163433589ce 0x139c19a82370736 0xdec03d821a846f)) (q (w 0x1464559825b0d82 0x139c19a843f046e 0xb1e1468478846f 0xb1c28d837f0369) (w 0x1bac31e81350616 0x1f14374823701aa 0x32c37240d5887e 0x1d2c0e2813e8197))) (q (q (w 0x145424f86e9035a 0x32c06a843f027a 0x10fc0a240cb8f8a 0x4f428c83a10322) (w 0x354065843f046e 0x4d6180820e8197 0x4d450b8191041d 0x34428c87c50196)) (q (w 0x32e06a813d087e 0x4f4065827d0371 0x13a065c1df01aa 0xe7c36a404f850e) (w 0xa1c09c804f142e 0x13e21f80d1051a 0x31424f87050a35 0x19ac3e286d50346))))))) (q (q (q (q (q (q (w 0x1bdc198833b06ae 0x32c027843f009a 0x13c3e28be4809f 0x13c3e2880e809f) (w 0x9601281f2809f 0xc5a062c3570661 0x151430c85f7110a 0x32e0fd81ff0abe)) (q (w 0xa8a068cc130dd9 0x3560cc890f0eee 0x35409acbfb0dd9 0x2c2402780d10512) (w 0x2f9418180010d56 0x3561a18920809f 0xb0a09cc26d054d 0x1c7c34c80f181e2))) (q (q (w 0x1c2c36382890116 0x4fe1ce839b055e 0x3e607c82650e09 0x2f409f84e90271) (w 0x414486ab00aa 0x19ac07c839d055e 0x32606486ec80ab 0xdfc1dd82570f15)) (q (w 0x1c141cb86eb00fe 0x2440fa86c081f3 0xd6c1ab86f70dd2 0x1aac37580f90786) (w 0x1c1405a86d50002 0x1541bf804d072e 0x1a2405b870a80ab 0xf24596848c8123)))) (q (q (q (w 0x15602a80d081f3 0x71a09cc49f0245 0xf6209fc307063a 0x4b20a2c2c10566) (w 0x19aa096c9750426 0x23141b441918466 0x6942d1813a8333 0xf242ef84348277)) (q (w 0x95c27d82d2838b 0x71e0d4830b0436 0x7d64dd87a10361 0x92107c3a506ed) (w 0x9d4154402582e6 0x8de3b8811a82e7 0x1942132c3d30e81 0x2f433742758182))) (q (q (w 0x1b2404580f084fb 0x992143c6b30e1a 0x5060a581410942 0x62415482770085) (w 0x20604082e68087 0xcca0a5c2130699 0x113c4c7413d827a 0x1b0404584fc8427)) (q (w 0x1bcc37c86eb0de2 0x35c0ca825084cb 0x1bcc27e86f8832b 0x65403d86eb0de2) (w 0x74424f837f0372 0x148c44e83d501ba 0x4417e88b9076a 0x9920cac3a50082))))) (q (q (q (q (w 0xbf445c8195031a 0x441ea8041093e 0x70a0cac37f074a 0x3c1d541d18002) (w 0x1b6405d866e84a3 0x271c17b82ce84cb 0xac4430808107d6 0xcac1868305056e)) (q (w 0x6cc2df85b50652 0x1a640ea8037035a 0x1a8419d81050222 0x2c4431182ab0326) (w 0x1bac29180010462 0x19aa082c00f0dd2 0x41608281938c02 0x26436a8045036d))) (q (q (w 0x1441d58011078a 0x138408b811100f2 0x8d4069800f0c46 0xd6c128400f820a) (w 0x14ea007c105001e 0x1ba2017c035005e 0x4c40934035868a 0x4c47285a6808b)) (q (w 0x21840ee836906de 0x1461858347067e 0x7a459680e50a81 0x91a03cc0610c6a) (w 0x16dc040409984b6 0x34e17580818236 0xac415b87cf0499 0x46c0cd83890b9e)))) (q (q (q (w 0x134000873b0d6e 0x2f14348871108f2 0x68c09c819681cb 0x4461b58a48820b) (w 0xa5208bc45105c5 0x61c59c88370296 0x37609480dc824f 0xb2454f80450825)) (q (w 0x46c24382de808b 0x81c02c81bd032e 0x4e604581428263 0x5e12380170491) (w 0x1afa0d1c3a50781 0x30c37341b78186 0x2bdc14c8246837b 0x6b40d2877d0a9a))) (q (q (w 0xdfc12b42318352 0x9261ab8066846b 0x203c398835b00d5 0x3dc0f3800d020e) (w 0xe6c047400d81b2 0xad40ee406b86e6 0x3de41586b6811f 0x41e36c808b0d7d)) (q (w 0x2fea0eec3811195 0xa361548277830e 0xe9c04e800b01de 0x240c58783de852b) (w 0x7e4142815d01b2 0x38c41b82ab01ae 0x1aac0e4825b0a46 0x3bc00582770002)))))) (q (q (q (q (q (w 0xea4128809d052a 0x2f433d40e3874e 0x27407186ac81df 0x86c15e8196813b) (w 0x27419840e38352 0x26c444981a482bb 0x274033833884a3 0x25cc13842778002)) (q (w 0x8e4324825b09e6 0x7341d8826915de 0x4059865d0cbe 0x6060c08276839b) (w 0xe32134c0370585 0x34413b8975115a 0x2c140d242718302 0x4d213bc71b0d8e))) (q (q (w 0x1bc20c0c18104e2 0x46c2e7898101ba 0x9c604e833881bb 0x1b1a14ac3e50e31) (w 0x6f439141b7836e 0xace1cc8374837b 0x64a025c04b0e81 0x3160c0809d018a)) (q (w 0xaf610d82990459 0x3160c080c517c9 0x1b6a0c0c2d10dc9 0x12840ee816104c6) (w 0x7760c5869882c3 0x91a160c44b131d 0x14fc0ad811903c2 0x7ec14c811f005e)))) (q (q (q (w 0xbe2bd829d03fe 0x1ba208fc1091491 0x27401a415b813a 0x35a01ac6ed0cd6) (w 0x95426f403b8076 0x6620f0c5210fde 0x94c185803f056e 0xd2c1a0806f0e2a)) (q (w 0x96c10b8bfc8333 0x2bbc18585ab0942 0x66433d866f0cfa 0xf141bf804d0a42) (w 0x170c3d1833b0022 0xd41d2811b0b9e 0x1b620ccc09d0dd2 0x94e083821784ae))) (q (q (w 0x43558af70d81 0x6942c5837f04a6 0x64a129c09d0dd2 0x1ec10b42558002) (w 0xea0acc1e102b2 0x1ec12b82650c46 0x65c0cf815904b2 0x2ec12982550d56)) (q (w 0xdfc04e86e9074a 0xcec01a8011078a 0x19ac038806f0332 0x53e0cf814e82b3) (w 0x288c0cb89390245 0x13429081810002 0x1c4037803502b2 0x48e04e86e90696))))) (q (q (q (q (w 0x19240c0c27b0b21 0x21820ccc6bf0d02 0xdfc04588a7064a 0x1e8c19d8011078a) (w 0x7860d3811b0b9e 0x99462181810d11 0xd41d2800f0676 0x65c0cc81e102b2)) (q (w 0x2c405c82550d56 0x1c4037833b0176 0x27437483410692 0x56401a83a5001e) (w 0x9ec01d41818246 0xf640a782368077 0x2f9c1f786dd13a6 0x79c06c803b0f76))) (q (q (w 0x6b40cf858b0c4e 0x148405d8197034a 0xe94007807100de 0x48c0c0818d0d56) (w 0x1ba419d803502b2 0x22f201ac66b013a 0x170c15081d50262 0xbec357403b8236)) (q (w 0x1c6077872080df 0xabc00086ab0262 0x3be04e80350dd2 0x412064c0c90611) (w 0xd437b82070a42 0x148417e40ef81de 0x1aac02c80ee820b 0x32604e80c90dd2)))) (q (q (q (w 0x1c5c31084a10215 0xec196819d0002 0xe940ad86f7009a 0x15c04e80350192) (w 0x13429082fd02b6 0x21ec50a403b8192 0x51202bc8ad054e 0x3264fb854314be)) (q (w 0x131201dc03b0cd5 0x1bc0d680590b7e 0x8ac10c82a680df 0x14840a7880881df) (w 0x5ec08b410b8a46 0x22b458c8056822f 0xec62180b10d12 0xcb402bc3a50326))) (q (q (w 0x16401d8035039e 0x64c00086e90d56 0x1bc181804d013a 0x1ba401a8303074a) (w 0x1be04e81930002 0x148c1fe829316a9 0x3bc01d4123801e 0x45a098c06f0326)) (q (w 0x1a9434741178002 0x2c41d287db01ca 0x1a9432c40e5809a 0x39445686570cbe) (w 0x42c07780d70172 0x20642c585bf0652 0x48c0d881a5035a 0x16401a804100ae)))))))) (q (q (q (q (q (q (q (w 0x64c00086e90d56 0x1bc007804d013a 0x15e01d8303074a 0x1a32072c5231279) (w 0x35c16788ad0506 0x15c05880b90262 0x1bc18183a5001e 0x437486ab00b2)) (q (w 0xec01a809d0326 0x1d3438540358cd6 0x15e11d80748077 0x1ca02cc0610a65) (w 0x1be0d887f701ee 0x1b5c36c828f0dbd 0xdc0a981330eb2 0x1c5c04986bc80e7))) (q (q (w 0x29c11a83c480eb 0x170c4a282370676 0xbfa049c30b0236 0x16e41b482e5070e) (w 0x173c2db853b0522 0x24c37540b18236 0xf1419d832c8173 0xda4410837f014e)) (q (w 0x173c38b809f0616 0x2a405840ef8236 0x1b7c14880bf1042 0x7415a82b70562) (w 0x170c3d1828f007e 0x115c185811b0b9e 0x1345cf80ef075a 0xe9404e86e90126)))) (q (q (q (w 0x1a62058cbe50022 0xfb442c80d900e6 0x2c414782b50e4a 0x6942bd85230126) (w 0x2743748b9f01de 0x2f941d28011009a 0x2312039cbe50bfa 0xf241b4848b0636)) (q (w 0x15041e285e506fe 0xfc00e82b70676 0x1d41858093065a 0x173c2e187a30e2e) (w 0x1840d887f70236 0xadc14840758d56 0xaec08d85c306ba 0xda4042830b065a))) (q (q (w 0xcec1e2837f04ae 0x173c1858093065a 0x1aac03080b18236 0x1ba4039840b00ea) (w 0xe94008804d013a 0x2f941d286eb17ca 0x1ba405880ee80eb 0xe94008804d013a)) (q (w 0x18403a86eb0163 0x27437480730d56 0xd2039cbe5074a 0x108406b4075825a) (w 0x4d40c38b39106e 0xd429185210392 0x39410540ef80e6 0xd40e480110312))))) (q (q (q (q (w 0x192418588be81ef 0x2cc32f86510cba 0x61c0ed8b750d0a 0x274374883712e6) (w 0x1cc01a804d074a 0x5ec48a82c28217 0x1aac030810b01ae 0x1d40e489df0446)) (q (w 0xd429180ef074a 0x27403980010dd2 0x2b04139826c81df 0x48e03980010a42) (w 0x1bb405b80750d09 0x23d2099c0730263 0xd403981c90246 0x38c05886c48247))) (q (q (w 0x48c111889500c2 0xe9403a811b0b9e 0x437480ef0266 0x35a03ac09d00e6) (w 0x4401a80f301ca 0x25d4111826881cb 0x2c0f2869901ca 0x1aac030803500ea)) (q (w 0x27403980010dd2 0xa1457582a881df 0x1cc02685230a42 0x35c056896e81e7) (w 0x25d4005852301e6 0x1aac03082690446 0x1d40f2869901de 0x1cc00086e9006a)))) (q (q (q (w 0x7c36240ad813a 0x2aec05680b10e1e 0x1a64077826911ee 0x1d4005804d03ca) (w 0x1ba43558061006a 0x2b604e80730002 0x1a145e280950399 0x73c117887b10e2)) (q (w 0xb0c03d8ba501ae 0x2b420780e5006e 0x2c02686ab00c2 0xd403a869903ca) (w 0x27403980010dd2 0x7240c3817c812b 0xd40058001026a 0x42a056c09500e6))) (q (q (w 0x2b4039803512ea 0x1bc05880a081cb 0x35c42781170466 0x7240d6862701ca) (w 0xe9401a809501ee 0x1ba43558061015a 0x1be04e80730002 0xd7407080590d89)) (q (w 0x6942e1858b050e 0x18403786990236 0x1cc00086e90d56 0x2b41d28095013a) (w 0x8bc04d896e80df 0xcec5d283c501ae 0x18416184c500f6 0x1d434c80370d56)))))) (q (q (q (q (q (w 0x1bc207811b0b86 0x25405683a50022 0x1cc00086e9006a 0x5fc23e406f813a) (w 0x148403781b880e7 0x256037818c80eb 0x41204dc2e105b1 0x4c45f240a180de)) (q (w 0x282005c0350016 0xf12050c00b009a 0x1484050835b032a 0xd4037804d0022) (w 0x22d41e640ad8016 0x39603782108163 0x3be0aa88ff02a5 0x434079c4bf07a9))) (q (q (w 0x2c026806f01ca 0x109c0e9407580ea 0x13429180730df2 0x1bc104800f01ae) (w 0xd6c1e2837f074a 0xd4087849f0022 0x1bfc00784050016 0xd400583a5015a)) (q (w 0x1bc2039c06f00ea 0xe9436086eb0272 0x1a6404e86e90016 0x14840dc8b9f00e6) (w 0x224434407380de 0x1bc14080f280eb 0x396039800b009a 0xba2079cbeb00e5)))) (q (q (q (w 0xa640b68a65013e 0x7a406c87290daa 0x1e842db858b032e 0x46c0d2849f033e) (w 0x3cc1ea82a511d2 0x1840268523015a 0xdfc37480950d56 0x4401a835b078a)) (q (w 0x1cc1d280e5013a 0x1c3a008c06f0016 0x82426e404d803e 0x44050800f0466) (w 0xd4037800b074a 0x1a409b81c48017 0xb142fa81bd02c2 0x22c0f7836f0b62))) (q (q (w 0x18340db80650616 0x115c1e780c50dd2 0x23a43d087b90f06 0x21e416e824e801f) (w 0x4ec07381e68023 0x1b6c3d2800304c6 0xb0c192802d0022 0x162c04586ab00c2)) (q (w 0x23a43dc803f034a 0x19408d85c30f46 0x62c3c880c50dd2 0x7b422583cf028e) (w 0x9341a789f68007 0x23a43dc838110f2 0x314374811b0bb6 0x1b6c01480768023))))) (q (q (q (q (w 0x16c402f81290022 0xc34c814301fa 0x1e0c3d1804f037a 0x19404588e90236) (w 0x3c06286e9036e 0xcec1fd40038dd6 0xf0c3dc85c306fe 0xc04474811b0782)) (q (w 0xc06286e903da 0x67c06e400f8016 0x1be4131808b03ae 0xdfc1ce86d50d82) (w 0x7b423c83010782 0x1bac0058003001e 0x3e0c283fe8007 0xe52008c0030de5))) (q (q (w 0x179c1e48069027e 0xa629d85430ba6 0xa201ac45300ad 0x16c0a887690036) (w 0x5c413480ab00be 0xb5437b80350d32 0x95c2bd85cf06de 0x30c00181a50236)) (q (w 0x1b04045830b016a 0xf3c06286e90022 0x22c15e40118dd6 0x31437480610d82) (w 0x1c54101822c8037 0x1aac030801b0d8a 0x1b5406286e90022 0x1a640a186f08023)))) (q (q (q (w 0x1b04045804110b2 0x1bac00880c50dd2 0xa600880408037 0x2c9406c8a731739) (w 0x1bcc076804b0406 0x44360808b0586 0x162c37486ab00c2 0x6c01480c5034a)) (q (w 0xe36a86eb0006 0xa008c4f11351 0x68a00dc44f11aa 0x1aa014c1ed0602) (w 0x502027c00b09ce 0x1fe414e80d9134a 0x13c34c803704ee 0x67431080c310b2))) (q (q (w 0x15e06281a50af6 0x1aac3d280610459 0x16e06281b70dd2 0x1a6401b817104ed) (w 0x16c02b871d006a 0x6dc03285b10186 0x15e36a801b0006 0xbf202dc11d048d)) (q (w 0x1a6005810900d6 0x7a202bc00300ae 0xe6423c406b848a 0xdc077406f8052) (w 0x29c2039c1a50af6 0x364236851f0476 0x1b5401a869900e6 0x15c00d800300de))))))) (q (q (q (q (q (q (w 0x12a01ac00300d2 0x1aac17780a30406 0x31437480610bda 0x15c03780350d56) (w 0x1a436a80030036 0x10bc20a40038006 0xb5c14f401b823a 0x187418b8241082a)) (q (w 0x97412f85450c0a 0x2dca01ac1ad0fba 0x424236404b8016 0xd7402f805080af) (w 0x1e8c0df82b5007e 0x46c2e785c30b6e 0x194001829500a3 0x19630680c50dd2))) (q (q (w 0x1a6395835d0e29 0xd74362826301e9 0x1a41a3833f0ea2 0x131419d83131576) (w 0x2d437480a70446 0x170c0ce862d0186 0x1a600580c50236 0x24c18c80ab01a5)) (q (w 0x95c1ae803f037e 0x1ba43958715056a 0x46c2e785c30f46 0xc377406f818a) (w 0x24e19f80fe80e7 0x1ba403980510dd5 0x194034806f018a 0xb2404740518006)))) (q (q (q (w 0xa0c1a3886880cb 0x23c0558033005a 0x1a606286e906de 0x23cc11b834711e1) (w 0xe1c1c2806906ca 0x173c3d185c3007e 0x31437482b50236 0xb142cf81ba80df)) (q (w 0x1884126836d060a 0x179408d85cf033a 0x23ca04ac5e10c32 0x2394034859f06ca) (w 0x170c2db85e5012a 0x1ba415a811b0b9e 0x23940344095818a 0x1ba415a89810592))) (q (q (w 0x1c3e64069818a 0xd1c19080af10d2 0xa7415f40078646 0x2763a7892109f2) (w 0x314374834701d5 0x17c0648b3e813f 0x1a414182cb0156 0x189c08d85cf0b6e)) (q (w 0x314374830d035a 0xcec126836d0143 0xc0402583c306fe 0x2c08d85cf03da) (w 0x248414e81768097 0xc4c1e0833b05d6 0x28e00583f1073a 0x16dc03480950799))))) (q (q (q (q (w 0x299444b811b0b9e 0x1ba437983f10146 0x6743048479018a 0x1bca034c1ad0c4e) (w 0x1cc37b828b0096 0x28204ac05117ca 0x1ba447c82cb000e 0x1e8c0ce8609018a)) (q (w 0x9340d6862707e2 0x1a408d85cf06da 0x1cc37b828b0096 0x254001805117ca) (w 0xa2c025806900de 0x1cc37b805117ca 0xc6404e40078006 0x27c47c87df0726))) (q (q (w 0xfc40ce86210c12 0x1e00386ea8097 0x13e003804f0df1 0x7f404f80930861) (w 0x18b431086090d9a 0x14606286e9033a 0x30c028804b0de5 0x11e41cc802906c6)) (q (w 0xc0038be5016a 0x1cc37b804f0942 0x1b540038be500ae 0xbc417688688007) (w 0xcc41ac8066800f 0x2172014c00b0672 0x49a025c48d093e 0x1bc2027c64d115a)))) (q (q (q (w 0x61c09a40518ed2 0xe6c02a40578556 0x15ec4d6815080ab 0x2641514067834a) (w 0x1232034c1650292 0x1da403383c90396 0x36c4b285e700d2 0x15340fc805901be)) (q (w 0x20c3be87dd0af6 0x6b40d281970152 0x1841e781a904d2 0x31437480010d56) (w 0x26fc16a831480cf 0x66c46f82b1056e 0x6600c811b0b86 0x2b5a033c0670d81))) (q (q (w 0x7e402c874301b2 0x1840d681970efa 0x6a434c80c50dd2 0x11b2037c0010d56) (w 0x114c037407389e2 0x19e36080670d32 0x4642a085e701f1 0x5c123808312ca)) (q (w 0x1f740d4821b16f6 0x37c0d2854d035a 0x20e054824280df 0x15ec034806f01e2) (w 0x65c0fc81a50a9a 0x1df402c81a900c2 0x1aac06286e9035a 0x13455d40698002)))))) (q (q (q (q (q (w 0x18d2026c08b11ee 0x37c151883b03f2 0xa240b2816f02d2 0x23dc02680510ff2) (w 0x6b43be80a9010e 0x31437481a50af6 0x13637880010d56 0x1be04582750075)) (q (w 0x292c146825b0149 0x63c027809113d2 0x1bb406086f100ce 0x4245a8404f8016) (w 0x1e8c03088530016 0x19c06286e90236 0x24600086ab0d32 0x214c026c04d0445))) (q (q (w 0x18408d87a30122 0x31437480010d56 0x410980918d32 0x1df458d81e88127) (w 0x19c0e84095835a 0x8340498453009e 0x263a049c0670002 0x266049844b0002)) (q (w 0x26410e811f009d 0x2c049844b00ce 0x33c19e8018809f 0xb0c2db8085138a) (w 0x1b0200cc0610236 0x2441d404f809e 0x2904102833b0336 0x4740b180d903ce)))) (q (q (q (w 0x76412581d7024a 0x25cc11c835104b6 0x35c09382090452 0x88c16180230d46) (w 0x114c03081c9025a 0x1df4033813d0382 0x1ba40d2854d035a 0x13c00086ab018a)) (q (w 0x114c080814a8013 0x2ce42fc81268127 0x24c111838b0586 0x114c0e0813d0012) (w 0x435580610122 0x13c03380c50dd2 0xb04048c0670082 0x2417a40938002))) (q (q (w 0x6241548bf107fa 0x19c049860b027a 0x2c048844b009e 0x2636080670082) (w 0x1aac03480e100b1 0x10600080c50dd2 0x1cb2027c1ad0efa 0x2c1bc401f803e)) (q (w 0x5bc0b4883a80cf 0x1a6402781c280d3 0x7c39340918002 0x24e090823d003f) (w 0x3840b28b2903cd 0x96c00f80998356 0x1df404980a904c2 0x1aac0d2857b035a))))) (q (q (q (q (w 0x10ac137401f8002 0x1c9c1e580b7143e 0x2642f2859d0e32 0x15ec40c84f716da) (w 0x6840d3825b0efa 0x6940d8801f0586 0x1840748261035a 0x31437486ab009a)) (q (w 0xa5c34c804f0122 0x7e37880090002 0x15a026c06101c5 0x4b434a40918322) (w 0x7e406a809100e2 0x2dc06286e900ae 0x1bb437786f3017a 0x235200fc009003e))) (q (q (w 0x1a62038c01f08a2 0x13c45a8404f809e 0x384035823c8123 0x2c048801e80d7) (w 0x24e03082688123 0x1ba403886990122 0x1c600086ab018a 0x1ba403080a900d5)) (q (w 0x61c0374091818a 0x1a64228804d012a 0x18400f81a90082 0x1df403886ab0dd2) (w 0x10600080c5035a 0x9f4026c12d0d31 0x22c111875100d6 0x1aac37480610152)))) (q (q (q (w 0x3140d6877d00e2 0x87a035c0090002 0x24c34c406f8016 0x7c020806b00de) (w 0x435580c50dd2 0x464081883a80d7 0x69c0f381f10162 0x26c4018802b00d2)) (q (w 0x189c037869904a2 0x6b402082c30efa 0x1ac38c871d0076 0x2400f840b00e2) (w 0x1aac06286e900c2 0x139c033401f8002 0x1f54133872d0057 0x22c5b287e501c2))) (q (q (w 0x418881a900f6 0x15ec0d6877d0242 0x26a2018c009034a 0x62404a403b8252) (w 0x18400f844d0083 0x435580c50dd2 0x19c018869880cf 0x435581a90de2)) (q (w 0x1ba403080408063 0x13c00086ab018a 0x112400086ab0352 0x15a018c01f0062) (w 0x4226818913c2 0xf2c00d40418012 0x1cb42be85e702f2 0x37c0158b4b12ca))))))))) (q (q (q (q (q (q (q (w 0x1fe43ea875101b6 0x1ec054809102a2 0x1df409086ab052e 0x20640d2857b035a) (w 0x214c00480010362 0x10434c811b0f46 0x18400f84570de2 0x435580c50dd2)) (q (w 0xc401d80310182 0x2636086ed003e 0x1f437582b30d09 0x7e005807b0116) (w 0x1a6432689c90e85 0x8c0008853004e 0x1ba403082c30057 0x46c3d1801f018a))) (q (q (w 0x400486c10d56 0xc600583728013 0xf0a01dc15d0dd1 0x2c1df40418016) (w 0x15e00583c0809f 0x2402033c00b06f9 0x2c32040698016 0x1be005811080d7)) (q (w 0xbe2038c00b1491 0x2c189407d8016 0x2460c386988017 0xf2049c4510d31) (w 0x51c4c7403d828e 0x1be0378698812b 0x1a62038c0710d31 0x3c34c40438086)))) (q (q (q (w 0x26606286e8801f 0x1b5204ec0090005 0x59c01740a18012 0x2e00584788147) (w 0x2414a80e11649 0x11c2b740a58132 0x54002812f0256 0x1d844d381e303ce)) (q (w 0x2da200ac0e103e6 0x97c4d3825d01b6 0x57c00a86c90352 0xdc066401582e2) (w 0x2436e86db0dc2 0x269a023c11b0b6e 0x64a051c7490146 0x14ea005c00b06b6))) (q (q (w 0x7cc0b381e9000a 0x4645b4853f01c2 0x7fc0fd8017048e 0x2640b880150532) (w 0x1b0436a80a30352 0x102c0ef80090132 0x6742d084f70982 0x6942a6858b0af6)) (q (w 0x27408a81ad0fba 0x2932002c09d065e 0x22c0e34015884e 0x5e0de80990c1a) (w 0x240db809311aa 0xbc023408b800a 0x6dc05280e102ce 0x162c04c8009052a))))) (q (q (q (q (w 0xbe04581a50a9a 0x26455d80610579 0x98c00f821a808f 0x1cc023c0470117) (w 0x28401780050d82 0x6da002c1df041a 0x1baa00bc009002e 0x6a436a86f900ee)) (q (w 0x240d2854d0d82 0x83400280110bea 0x37c0f4400583be 0x5c40ab401180c6) (w 0x18e0348004805f 0x5a002c8dd0009 0x71a002c00500c6 0x2437386d9020e))) (q (q (w 0x143608073008e 0x77c10680630132 0x85404382bc800b 0x16431a80fb00f2) (w 0x2640d2858b00c2 0x6c25380178352 0x12340d888190942 0x1f741e38491061e)) (q (w 0x11e04c81a9035a 0x6f402a84e70095 0x1b45f7860d008e 0x1b0415783c70352) (w 0x2404c85b1052a 0x12e00281ad0fba 0x156004800b0139 0x11c37c404b8096)))) (q (q (q (w 0x1b5437886ef0176 0x24002804b0d82 0x12e0048be4808f 0x162c04c898500b1) (w 0x1b040238049034a 0x97c02e87f4808f 0x4c118888904ba 0x144090831103d6)) (q (w 0x6a4008857b0de2 0x26400281a50b16 0xa6c041401182e2 0x44397831103d6) (w 0x15ec05086c10352 0x460028047034a 0x3b2009c35b0081 0x18d2023c01103be))) (q (q (w 0x1c8c04d81fb0342 0x162c061871d0d3e 0x130404c86f1034a 0x443608047013a) (w 0x46a028c0a1000a 0xd6c0ea405985be 0x72c0d0804f032e 0x534439809b06fe)) (q (w 0x1be437882630852 0x27426086f30daa 0x77c00488e90f42 0x31402886c10022) (w 0x2e5a008c005008e 0x16c065404783ba 0x6942a683c7006a 0x6a40d888190c4e)))))) (q (q (q (q (q (w 0xd60ff81ad0fba 0x2640d2858b0c69 0xa52028c6c10352 0x1b0402886d5006a) (w 0x13dc00884570012 0x14378809d0982 0x1d7c04e832f00aa 0xd60088457013a)) (q (w 0x1284253830f002d 0x1b400d848d0922 0x6f414a82af078e 0x1f7437880990012) (w 0xd40d88819035a 0x1636081a9000a 0xd4002808b0df1 0x11a002c6c10142))) (q (q (w 0x64c0f68061001a 0x6942c581df0012 0x44515804b0132 0x42407e86ea801b) (w 0x77c36081b900c2 0x2640d28559000a 0x1d7c04e4005801a 0x16008800508ae)) (q (w 0x3621382eb012d 0x13f42f580150de1 0x1be437582eb06fe 0x104027849f07de) (w 0x43c37f800b00fa 0x64c001801f06b6 0x1aac0048be508f2 0x1637986c1000a)))) (q (q (q (w 0x109c1f183ef005d 0x4a005ca4d089e 0x2ec326866b0602 0x2436a8003017e) (w 0x8fc001c04b000a 0x262798002800b 0xa008c08d0005 0x9fc001401389d2)) (q (w 0x5e27a8002802b 0xa00dc0050efd 0x23bc001401f831a 0xd64e68002805f) (w 0xa020c42d0005 0x9e4001404780d6 0x13e03780028097 0xa028c82d0005))) (q (q (w 0xe4001405585b6 0x16e15680028073 0xa02ec16b0005 0x83c0014063859a) (w 0x1ae0b9800280d3 0x112001c0430005 0x31c0284005800a 0x17406b4043844a)) (q (w 0x6a022c01300aa 0x1c200dc07b0402 0xbb444640558026 0x2234176808080bb) (w 0xdc11b801d067e 0x1d04185832d007e 0x170c3d187170e76 0x14200ec11b0b9e))))) (q (q (q (q (w 0xcfc0c14051844e 0x7dc1b7886103f2 0x14c053805f01b2 0xc2c01f809f02a6) (w 0x1cec3a08759003a 0x173c2e187a30e2e 0x15ec0ce86210236 0x7604c8001034a)) (q (w 0x342029c44b0129 0x17e00b80670022 0xb0a01ac44f0069 0x19c03d809900c2) (w 0x423c406d802e 0x4401b806d0d56 0x1d4a036c01700ce 0xa622280490052))) (q (q (w 0xb0c3d1802b08f1 0xa437480610236 0x4403684450d56 0x4600b806700f6) (w 0x6617980190131 0x64355800117c9 0x4437586f30dda 0x9240ae4019806e)) (q (w 0x3428c402b84e2 0x1c1400a86d500ae 0x363428013005e 0x279c0ba805d1639) (w 0x1be401a86f10592 0x1fc0428089001a 0xb0c2db854900f6 0x1ba4030811b0366)))) (q (q (q (w 0x1bac37981df0056 0xa3c006801c8027 0x364378801b00a2 0x11e40c981530016) (w 0x2d42e7857b0a92 0x26408d81a50366 0x400f86d502e2 0xdc00c80130d56)) (q (w 0x2e00886eb0de6 0x1d40da831900b1 0xbc417682b7111a 0xb0c4f382e90112) (w 0xfc2db80610592 0x46c2e785c30f46 0xa3c02a86f8801b 0x142a185e70796))) (q (q (w 0xfc006802d0066 0x1e8c2e185cf1032 0x1aac374811b0362 0x18c22280290de2) (w 0x1bcc00886eb0016 0x33404c4005879e 0x1bcc376811b0b6e 0x35a005c0050dde)) (q (w 0x20dc15580210226 0x5c436a804100d6 0x940f9864d02ca 0xbac03480b88023) (w 0x26415a8b3f08f2 0x443558001003e 0xf4005811b0b6e 0x1437786f3006e))))))) (q (q (q (q (w 0x1bac15c80988003 0x1bcc37682f300be 0x18c37880050dde 0x244154400b8002) (w 0x9ac326825b0daa 0x1be41bf80b303ea 0x1a42f680310d0a 0x4603186f1002e)) (q (w 0xea006c00d0131 0x4e37482710492 0xad415c8007046d 0xb4019801300c2) (w 0x18c37881df001a 0x6c43d080110dd6 0x1bdc0d78098800f 0x109c02580d70086))) (q (q (w 0xf1c37c84130072 0x1c355801f063e 0x1e8400886eb0592 0x6b40d886271032) (w 0x403186f10016 0x600286ef0de6 0x2f92002c2210c99 0x302c342864d00b6)) (q (w 0xd437882c9064e 0x16dc01b86ed0002 0x17c375811b0b9e 0x2600489a8800f) (w 0x1c37580650ddd 0x1bc401b809900be 0x12003c0010012 0x160008023004e)))) (q (q (w 0x19ac342804d17c9 0x1bb400380bd016e 0x11c14786f8800f 0x400486f1003e) (w 0xb2404786ef00a6 0xdc04c806d0dd6 0x2e00080090de2 0x24034800308f1)) (q (w 0x1be403d80448007 0x1114027828f1042 0x23c17586ef001e 0xc37582c913ce) (w 0x26408d85b70b9e 0x1bc4003800b000a 0x10012 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h16 h31 h55 h59 h61 h67 h79 h85 h95 h97 h101 h103 h105 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576589 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1400,Z2682,Z3809⟩,⟨Z628,Z1538,(R Z2911 u128 128),Z3945⟩,⟨(R u18 Z983 18),Z2057,(R Z3200 u61 61),Z4119⟩,⟨Z1213,Z2332,Z3572,Z1213⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1427,(R (R Z2750 u85 85) u101 101),Z3858⟩,⟨(R Z721 u80 80),Z1643,Z2966,Z4030⟩,⟨Z1038,Z2172,(R u127 Z3255 127),Z4139⟩,⟨Z1236,(R (R Z2377 u102 102) u106 106),Z3614,Z1236⟩⟩,⟨⟨(R Z400 u80 80),Z1452,(R (R Z2800 u102 102) u114 114),Z3886⟩,⟨(R u16 (R u15 Z786 15) 16),(R u34 Z1811 34),Z3071,(R u97 Z4052 97)⟩,⟨(R u82 Z1120 82),Z2227,Z3325,Z4167⟩,⟨Z1288,(R (R Z2485 u80 80) u128 128),Z3721,Z1288⟩⟩,⟨⟨(R u15 Z531 15),Z1503,(R Z2880 u55 55),Z3918⟩,⟨Z935,(R u39 Z1971 39),(R (R Z3122 u123 123) u128 128),Z4075⟩,⟨(R Z1180 u95 95),(R (R Z2275 u100 100) u106 106),Z3493,(R Z1180 u95 95)⟩,⟨Z1343,Z2627,Z3769,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1407,(R (R Z2699 u100 100) u114 114),Z3826⟩,⟨(R u15 Z633 15),Z1542,Z2932,Z3951⟩,⟨(R u82 Z999 82),Z2070,Z3212,Z4123⟩,⟨Z1217,Z2339,Z3578,Z1217⟩⟩,⟨⟨(R u39 Z310 39),Z1432,Z2755,Z3866⟩,⟨(R u16 (R u15 Z726 15) 16),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2977,Z4034⟩,⟨(R Z1046 u17 17),(R (R Z2193 u47 47) u59 59),(R u63 Z3266 63),Z4155⟩,⟨Z1248,(R u127 Z2420 127),Z3635,Z1248⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1470 u31 31) u61 61),(R u127 Z2834 127),Z3902⟩,⟨(R u16 Z796 16),(R u39 Z1866 39),Z3091,Z4059⟩,⟨Z1130,Z2232,Z3335,Z1130⟩,⟨(R u18 Z1299 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3735,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1510,Z2889,Z3925⟩,⟨(R Z941 u17 17),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u127 Z3154 127),(R u97 Z4082 97)⟩,⟨Z1186,(R (R Z2297 u47 47) u61 61),Z3506,Z1186⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3784,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1414,Z2719,Z3830⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1549,(R (R Z2938 u59 59) u61 61),Z3957⟩,⟨(R u82 Z1009 82),Z2083,Z3222,Z4129⟩,⟨Z1224,Z2349,Z3589,Z1224⟩⟩,⟨⟨(R u15 Z317 15),Z1438,Z2767,Z3875⟩,⟨(R u16 (R u15 Z778 15) 16),(R u39 Z1751 39),(R Z2991 u50 50),Z4041⟩,⟨(R u18 Z1083 18),(R (R (R Z2217 u99 99) u105 105) u123 123),(R u63 Z3270 63),Z4159⟩,⟨Z1262,(R u16 Z2453 16),Z3680,Z1262⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R Z1494 u85 85) u95 95),(R u127 Z2847 127),Z3908⟩,⟨(R u82 Z906 82),(R Z1877 u33 33),(R Z3096 u59 59),Z4063⟩,⟨(R (R Z1153 u31 31) u55 55),Z2242,Z3462,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u82 Z1323 82),Z2597,Z3741,(R u82 Z1323 82)⟩⟩,⟨⟨(R u16 Z584 16),Z1527,Z2897,Z3931⟩,⟨Z961,(R u39 Z2017 39),(R u127 Z3164 127),(R u97 Z4094 97)⟩,⟨Z1191,Z2306,Z3536,Z1191⟩,⟨Z1381,Z2652,Z3791,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1423,(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨Z715,(R u16 Z1618 16),(R (R Z2961 u105 105) u123 123),(R u97 Z4021 97)⟩,⟨Z1025,(R u34 Z2128 34),(R Z3227 u128 128),Z4135⟩,⟨Z1228,Z2359,Z3595,Z1228⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z1443,Z2781,Z3882⟩,⟨(R u16 (R u15 Z782 15) 16),(R u39 Z1765 39),Z3004,Z4047⟩,⟨(R u82 Z1113 82),(R (R (R Z2222 u99 99) u105 105) u123 123),(R u63 Z3274 63),Z4163⟩,⟨(R (R Z1282 u73 73) u81 81),Z2466,Z3689,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z522,(R (R Z1499 u85 85) u95 95),Z2870,Z3914⟩,⟨Z917,(R u34 Z1916 34),Z3117,Z4069⟩,⟨Z1165,Z2259,Z3467,Z1165⟩,⟨(R u82 Z1331 82),(R (R Z2615 u55 55) u59 59),Z3758,(R u82 Z1331 82)⟩⟩,⟨⟨(R Z617 u80 80),Z1533,(R Z2906 u128 128),Z3937⟩,⟨(R u18 Z971 18),Z2027,Z3194,(R u97 Z4102 97)⟩,⟨Z1208,(R Z2326 u101 101),Z3542,Z1208⟩,⟨Z1394,(R Z2671 u50 50),Z3801,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1401,Z2691,Z3813⟩,⟨(R u15 Z630 15),Z1539,Z2912,Z3946⟩,⟨(R u18 Z985 18),(R (R (R Z2060 u100 100) u102 102) u103 103),(R Z3201 u61 61),Z4120⟩,⟨Z1214,Z2333,Z3574,Z1214⟩⟩,⟨⟨Z300,Z1428,(R (R (R Z2751 u85 85) u101 101) u113 113),Z3859⟩,⟨Z722,(R (R Z1653 u80 80) u95 95),Z2968,Z4031⟩,⟨Z1039,Z2174,(R u127 Z3260 127),Z4140⟩,⟨Z1239,(R (R Z2380 u102 102) u106 106),Z3619,Z1239⟩⟩,⟨⟨(R Z403 u80 80),Z1455,(R (R Z2802 u102 102) u114 114),Z3895⟩,⟨(R u16 (R u15 Z787 15) 16),(R u34 Z1813 34),Z3085,Z4054⟩,⟨(R u82 Z1121 82),Z2229,Z3327,(R u82 Z1121 82)⟩,⟨(R u18 Z1290 18),(R (R Z2486 u80 80) u128 128),Z3722,(R u18 Z1290 18)⟩⟩,⟨⟨Z532,Z1504,(R Z2881 u55 55),Z3922⟩,⟨Z936,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 Z3151 127),Z4076⟩,⟨(R (R Z1181 u85 85) u95 95),Z2276,Z3495,(R (R Z1181 u85 85) u95 95)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3771,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1410,Z2700,Z3827⟩,⟨(R u15 Z634 15),Z1545,(R (R Z2933 u59 59) u61 61),Z3952⟩,⟨(R u82 Z1000 82),Z2076,Z3213,Z4124⟩,⟨Z1218,Z2341,Z3579,Z1218⟩⟩,⟨⟨(R u15 Z314 15),Z1433,Z2757,Z3868⟩,⟨(R u16 (R u15 Z729 15) 16),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2978,(R u97 Z4037 97)⟩,⟨(R Z1048 u17 17),(R (R Z2195 u47 47) u59 59),(R u63 Z3267 63),Z4156⟩,⟨Z1251,(R (R Z2430 u79 79) u103 103),Z3639,Z1251⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1471 u31 31) u61 61),(R u127 Z2837 127),Z3903⟩,⟨(R u16 Z797 16),(R u39 Z1867 39),(R Z3092 u59 59),Z4060⟩,⟨Z1135,Z2233,Z3337,Z1135⟩,⟨(R u18 Z1303 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3737,(R u18 Z1303 18)⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z1516,Z2891,(R u97 Z3927 97)⟩,⟨Z948,Z2011,(R u127 Z3161 127),(R u97 Z4084 97)⟩,⟨Z1187,(R (R Z2299 u47 47) u61 61),Z3517,Z1187⟩,⟨Z1369,(R (R Z2645 u99 99) u123 123),Z3786,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1415,(R (R Z2721 u55 55) u61 61),Z3833⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1550,Z2945,Z3958⟩,⟨(R u82 Z1010 82),(R Z2086 u33 33),(R Z3224 u128 128),Z4130⟩,⟨Z1225,Z2351,Z3591,Z1225⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1439,Z2768,Z3876⟩,⟨(R u16 (R u15 Z779 15) 16),Z1754,Z2992,Z4044⟩,⟨(R u18 Z1087 18),(R (R Z2219 u105 105) u123 123),(R u63 Z3271 63),Z4160⟩,⟨Z1265,(R Z2456 u47 47),Z3683,Z1265⟩⟩,⟨⟨Z512,(R (R Z1495 u85 85) u95 95),(R u127 Z2850 127),Z3909⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),Z3111,Z4064⟩,⟨(R (R Z1154 u31 31) u55 55),Z2243,Z3463,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u82 Z1325 82),Z2598,Z3742,(R u82 Z1325 82)⟩⟩,⟨⟨Z601,Z1528,Z2898,Z3934⟩,⟨(R (R Z964 u67 67) u81 81),(R u39 Z2019 39),(R u127 Z3165 127),(R u97 Z4096 97)⟩,⟨Z1192,(R (R Z2323 u101 101) u105 105),Z3538,Z1192⟩,⟨(R (R Z1389 u95 95) u123 123),Z2656,Z3792,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1424,(R (R Z2747 u101 101) u113 113),Z3848⟩,⟨Z716,(R u16 Z1620 16),(R (R (R Z2962 u105 105) u113 113) u123 123),Z4025⟩,⟨Z1027,(R u34 Z2131 34),(R Z3229 u128 128),Z4136⟩,⟨Z1231,Z2365,Z3596,Z1231⟩⟩,⟨⟨(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103),Z1444,Z2783,Z3883⟩,⟨(R u16 (R u15 Z783 15) 16),(R u34 Z1801 34),(R (R Z3015 u106 106) u114 114),Z4048⟩,⟨(R u82 Z1114 82),Z2223,Z3317,Z4164⟩,⟨(R (R Z1285 u73 73) u81 81),Z2472,Z3706,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u15 Z525 15),Z1500,Z2871,Z3915⟩,⟨Z922,(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128),Z4070⟩,⟨(R (R Z1176 u85 85) u95 95),Z2268,Z3488,(R (R Z1176 u85 85) u95 95)⟩,⟨(R u82 Z1332 82),(R (R Z2616 u55 55) u59 59),Z3762,(R u82 Z1332 82)⟩⟩,⟨⟨Z618,Z1534,(R Z2907 u128 128),Z3938⟩,⟨(R u18 Z972 18),Z2030,Z3196,Z4114⟩,⟨Z1210,(R (R Z2327 u101 101) u105 105),Z3543,Z1210⟩,⟨Z1395,(R Z2673 u50 50),Z3803,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1403,(R (R Z2696 u100 100) u114 114),Z3817⟩,⟨(R u15 Z631 15),Z1540,Z2921,(R u97 Z3948 97)⟩,⟨(R u82 Z997 82),Z2065,Z3209,Z4121⟩,⟨Z1215,Z2335,Z3575,Z1215⟩⟩,⟨⟨(R u15 Z308 15),Z1429,(R (R (R Z2752 u85 85) u101 101) u113 113),Z3860⟩,⟨(R Z723 u80 80),(R (R Z1654 u95 95) u128 128),Z2971,Z4032⟩,⟨Z1043,Z2185,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4153⟩,⟨Z1242,(R u127 Z2411 127),Z3620,Z1242⟩⟩,⟨⟨(R Z405 u80 80),Z1464,(R (R Z2804 u102 102) u114 114),Z3896⟩,⟨(R u16 Z789 16),(R u39 Z1854 39),Z3086,Z4055⟩,⟨(R Z1126 u85 85),Z2230,Z3328,(R Z1126 u85 85)⟩,⟨(R u18 Z1293 18),(R (R Z2487 u80 80) u128 128),Z3724,(R u18 Z1293 18)⟩⟩,⟨⟨Z548,Z1507,(R Z2883 u55 55),Z3923⟩,⟨Z937,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u127 Z3152 127),Z4077⟩,⟨Z1182,Z2281,Z3496,Z1182⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2642 u113 113) u123 123),Z3773,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z184,Z1412,Z2707,Z3828⟩,⟨Z654,Z1546,(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨(R u82 Z1007 82),Z2077,Z3220,Z4127⟩,⟨Z1222,Z2345,Z3581,Z1222⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1436,Z2761,Z3873⟩,⟨(R u15 Z735 15),(R u34 Z1719 34),(R Z2989 u50 50),Z4039⟩,⟨Z1076,(R (R Z2196 u47 47) u59 59),(R u63 Z3268 63),Z4157⟩,⟨Z1254,Z2435,Z3641,Z1254⟩⟩,⟨⟨Z497,(R (R Z1473 u31 31) u61 61),(R u127 Z2841 127),(R u97 Z3905 97)⟩,⟨(R u18 Z890 18),(R u39 Z1868 39),(R Z3093 u59 59),Z4061⟩,⟨Z1141,Z2239,Z3339,Z1141⟩,⟨(R u82 Z1316 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3738,(R u82 Z1316 82)⟩⟩,⟨⟨Z565,Z1519,Z2892,Z3929⟩,⟨Z950,(R u39 Z2014 39),(R u127 Z3162 127),(R u97 Z4086 97)⟩,⟨Z1188,(R (R Z2300 u47 47) u61 61),Z3521,Z1188⟩,⟨Z1370,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3787,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1420,(R (R Z2722 u55 55) u61 61),Z3835⟩,⟨(R u16 Z675 16),Z1551,(R (R (R Z2959 u105 105) u113 113) u123 123),Z3959⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),(R Z3225 u128 128),Z4131⟩,⟨Z1226,Z2355,Z3593,Z1226⟩⟩,⟨⟨(R u39 Z319 39),Z1440,(R Z2776 u50 50),Z3880⟩,⟨(R u16 (R u15 Z780 15) 16),(R u39 Z1763 39),Z2995,Z4045⟩,⟨(R u18 Z1089 18),(R (R (R Z2220 u99 99) u105 105) u123 123),(R u63 Z3272 63),Z4161⟩,⟨Z1268,Z2462,Z3684,Z1268⟩⟩,⟨⟨(R u15 Z518 15),(R Z1496 u95 95),(R Z2855 u103 103),Z3912⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z3112,(R u97 Z4066 97)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2255,Z3464,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u82 Z1328 82),Z2604,Z3745,(R u82 Z1328 82)⟩⟩,⟨⟨(R Z612 u80 80),Z1529,Z2901,Z3935⟩,⟨(R (R Z966 u67 67) u81 81),(R u39 Z2020 39),(R u127 Z3166 127),(R u97 Z4098 97)⟩,⟨Z1197,(R (R Z2324 u101 101) u105 105),Z3539,Z1197⟩,⟨(R (R Z1390 u95 95) u123 123),Z2664,Z3799,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z287,Z1425,(R (R Z2748 u85 85) u113 113),Z3849⟩,⟨(R Z719 u80 80),(R u16 Z1623 16),(R (R (R Z2964 u105 105) u113 113) u123 123),Z4028⟩,⟨Z1032,(R u34 Z2134 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4137⟩,⟨Z1234,Z2371,Z3603,Z1234⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103),Z1445,Z2788,Z3884⟩,⟨(R u16 (R u15 Z784 15) 16),(R u34 Z1802 34),(R (R Z3016 u106 106) u114 114),Z4049⟩,⟨(R u82 Z1115 82),Z2224,Z3318,Z4165⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2482 u128 128),Z3716,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z528,Z1501,Z2877,Z3916⟩,⟨Z924,(R u39 Z1962 39),(R (R Z3119 u123 123) u128 128),Z4073⟩,⟨(R (R Z1177 u85 85) u95 95),(R (R Z2271 u100 100) u106 106),Z3489,(R (R Z1177 u85 85) u95 95)⟩,⟨(R u82 Z1334 82),(R (R Z2619 u55 55) u59 59),Z3763,(R u82 Z1334 82)⟩⟩,⟨⟨(R u15 Z621 15),Z1535,(R Z2909 u128 128),Z3939⟩,⟨(R u18 Z974 18),Z2031,(R Z3198 u61 61),Z4115⟩,⟨Z1211,(R (R Z2328 u101 101) u105 105),Z3545,Z1211⟩,⟨Z1398,Z2678,Z3805,Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1404,(R (R Z2697 u100 100) u114 114),Z3823⟩,⟨(R u15 Z632 15),Z1541,Z2922,Z3950⟩,⟨(R u82 Z998 82),Z2067,Z3211,Z4122⟩,⟨Z1216,Z2337,Z3577,Z1216⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1430,Z2753,Z3861⟩,⟨(R u16 (R u15 Z725 15) 16),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2972,Z4033⟩,⟨(R Z1044 u17 17),(R (R Z2191 u47 47) u59 59),(R u63 Z3265 63),Z4154⟩,⟨Z1247,(R u127 Z2414 127),Z3632,Z1247⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1469 u31 31) u61 61),(R (R Z2805 u102 102) u114 114),Z3901⟩,⟨(R u16 Z792 16),(R u39 Z1855 39),Z3087,Z4056⟩,⟨Z1129,Z2231,Z3333,Z1129⟩,⟨(R u18 Z1297 18),Z2499,Z3733,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1509,(R Z2884 u55 55),Z3924⟩,⟨(R Z940 u17 17),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u127 Z3153 127),Z4078⟩,⟨Z1184,Z2294,Z3500,Z1184⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2643 u99 99) u113 113),Z3774,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1413,Z2710,Z3829⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1548,(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨(R u82 Z1008 82),Z2080,Z3221,Z4128⟩,⟨Z1223,Z2348,Z3582,Z1223⟩⟩,⟨⟨(R u39 Z316 39),Z1437,Z2762,Z3874⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2990 u50 50),Z4040⟩,⟨(R u18 Z1081 18),Z2203,(R u63 Z3269 63),Z4158⟩,⟨(R Z1259 u17 17),Z2446,Z3661,(R Z1259 u17 17)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1480,(R u127 Z2843 127),Z3907⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1872,(R Z3094 u59 59),Z4062⟩,⟨(R (R Z1151 u31 31) u55 55),Z2240,Z3341,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u82 Z1319 82),Z2594,Z3739,(R u82 Z1319 82)⟩⟩,⟨⟨(R u16 Z572 16),Z1526,Z2895,Z3930⟩,⟨Z952,(R u39 Z2016 39),(R u127 Z3163 127),(R u97 Z4092 97)⟩,⟨Z1189,(R (R Z2302 u47 47) u61 61),Z3524,Z1189⟩,⟨Z1375,Z2647,Z3789,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1421,(R (R Z2724 u55 55) u61 61),Z3837⟩,⟨(R u16 Z687 16),Z1606,(R (R Z2960 u113 113) u123 123),Z3960⟩,⟨(R u82 Z1012 82),(R u34 Z2125 34),(R Z3226 u128 128),Z4132⟩,⟨Z1227,Z2358,Z3594,Z1227⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1441,(R Z2779 u50 50),Z3881⟩,⟨(R u16 (R u15 Z781 15) 16),(R u39 Z1764 39),Z2998,Z4046⟩,⟨(R u18 Z1094 18),(R (R Z2221 u99 99) u123 123),(R u63 Z3273 63),Z4162⟩,⟨Z1274,Z2463,Z3686,Z1274⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z1497 u85 85) u95 95),Z2859,Z3913⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1911 34),Z3113,Z4068⟩,⟨Z1162,Z2256,Z3465,Z1162⟩,⟨(R u82 Z1329 82),Z2610,Z3756,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z616 u80 80),Z1530,Z2904,Z3936⟩,⟨(R (R Z967 u67 67) u81 81),(R u39 Z2021 39),Z3177,(R u97 Z4100 97)⟩,⟨Z1200,(R Z2325 u105 105),Z3540,Z1200⟩,⟨(R (R Z1392 u95 95) u123 123),Z2665,Z3800,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1426,(R (R (R Z2749 u85 85) u101 101) u113 113),Z3854⟩,⟨(R Z720 u80 80),(R Z1628 u31 31),Z2965,Z4029⟩,⟨Z1037,Z2170,(R u127 Z3254 127),Z4138⟩,⟨Z1235,(R (R Z2376 u102 102) u106 106),Z3613,Z1235⟩⟩,⟨⟨Z395,Z1447,Z2794,Z3885⟩,⟨(R u16 (R u15 Z785 15) 16),(R u34 Z1810 34),(R (R Z3017 u106 106) u114 114),Z4050⟩,⟨(R u82 Z1119 82),Z2226,Z3319,Z4166⟩,⟨(R (R Z1287 u73 73) u81 81),(R (R Z2484 u80 80) u128 128),Z3719,(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨(R u15 Z530 15),Z1502,Z2878,Z3917⟩,⟨Z934,(R u39 Z1965 39),(R (R Z3120 u123 123) u128 128),Z4074⟩,⟨(R (R Z1179 u85 85) u95 95),(R (R Z2273 u100 100) u106 106),Z3491,(R (R Z1179 u85 85) u95 95)⟩,⟨Z1341,(R (R Z2620 u55 55) u59 59),Z3765,Z1341⟩⟩,⟨⟨(R u15 Z622 15),Z1536,(R Z2910 u128 128),Z3944⟩,⟨(R u18 Z981 18),Z2037,(R Z3199 u61 61),Z4118⟩,⟨Z1212,Z2329,Z3553,Z1212⟩,⟨Z1399,Z2680,Z3806,Z1399⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
