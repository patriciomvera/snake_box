import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2453953 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279043) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32439284441139) (lf 14832836821) (lf 3375385)) (node (lf 113811198697611) (lf 833265998702641304) (lf 1810525) (lf 3424599)) (node (lf 88520954929301) (lf 1630279) (lf 1044962122311188646) (lf 1179678)) (node (lf 10805780625) (lf 14832738507) (lf 112434676557187076642734132) (lf 16241279006))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 6863008549520194945170) (lf 47834326425623) (lf 3309861)) (node (lf 5570224147) (lf 103366643826858) (lf 16980353237) (lf 3359079)) (node (lf 32437673615371) (lf 1035945575462789254) (lf 130307900334283) (lf 16912613500)) (node (lf 1482925) (lf 114363102478534) (lf 1990871) (lf 15435874339))) (node (node (node (lf 900812294652502150) (lf 16644874360) (lf 900812294652502150) (lf 900812294652502150)) (lf 16443154611) (lf 66526426767385) (lf 3506487)) (node (lf 117108257235091) (lf 139100906021045) (lf 120960776274080) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 14564270217) (lf 1067481769849749676) (lf 136349643374616)) (node (lf 15637749927) (lf 941365585509941392) (lf 2072701) (lf 1425509))) (node (node (lf 86321394720907) (lf 100617327796375) (lf 51133398278219) (lf 3547567)) (node (lf 30238650327047) (lf 499745) (lf 860261) (lf 3187075)) (node (lf 52229017165847) (lf 129207314800843) (lf 16443662515) (lf 133051376877596)) (node (lf 8633859947400709554314) (lf 133605361344659) (lf 25636356158) (lf 133053121708086)))) (node (node (node (node (lf 1204363) (lf 15369617486) (lf 1204363) (lf 1204363)) (lf 63225878470707) (lf 14832803989) (lf 3293467)) (node (lf 88520417992841) (lf 33539064487979) (lf 68725718605853) (lf 3342681)) (node (lf 7969714099905612644488) (lf 56630687948871) (lf 66527500755017) (lf 12214992950)) (node (lf 417827) (lf 15906513101) (lf 139104933028053) (lf 1425571))) (node (node (node (lf 11208417415) (lf 126458467762266) (lf 11208417415) (lf 11208417415)) (lf 8929061901273685835922) (lf 12617996332616565440534) (lf 3309863)) (node (lf 10403094675) (lf 1548349) (lf 16980353181) (lf 3506535)) (node (lf 85232590957988797898440714) (lf 7047028807) (lf 129758144512170) (lf 11678187544)) (node (lf 1368103) (lf 113813011087502) (lf 1761463) (lf 16241279011))) (node (node (node (lf 2885804043) (lf 133056342933606) (lf 2885804043) (lf 2885804043)) (lf 12685058197) (lf 14564384969) (lf 3391803)) (node (lf 954862087519248530) (lf 139100905971869) (lf 120960776274080) (lf 3424627)) (node (lf 103914386186389) (lf 50033081294923) (lf 860241) (lf 10940022812)) (node (lf 58827831861259) (lf 63228026200147) (lf 1711436585663037500) (lf 16241770610))) (node (node (lf 112711552868493) (lf 3825655861) (lf 12765570287955625000986) (lf 3342661)) (node (lf 100615582834835) (lf 614467) (lf 1908965) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 1053962173398221003) (lf 16309182643) (lf 1335326)) (node (lf 12684992653) (lf 1089990970954113170) (lf 3260675) (lf 117660227125306)))) (node (node (node (node (lf 1006706695) (lf 136353267253326) (lf 1006706695) (lf 1006706695)) (lf 92487031301390908245950482) (lf 52232775721043) (lf 3440927)) (node (lf 936828446616682632) (lf 11584834534455804051498) (lf 14832853197) (lf 3244381)) (node (lf 7969822190145161560200) (lf 118211393167559) (lf 1117020816129425576) (lf 14362476630)) (node (lf 1466531) (lf 1695823) (lf 9298276040563618513076) (lf 13825064995))) (node (node (node (lf 84122371432583) (lf 138553095848026) (lf 84122371432583) (lf 84122371432583)) (lf 3557187605) (lf 118211661586583) (lf 3309867)) (node (lf 12013723795) (lf 68723570860085) (lf 6376087583) (lf 3391851)) (node (lf 120407060603019) (lf 14027399367) (lf 8389501035) (lf 113259898847256)) (node (lf 100617059377319) (lf 1513254010252525640) (lf 66528305946681) (lf 16912449571))) (node (node (node (lf 5033517067) (lf 136355146301546) (lf 5033517067) (lf 5033517067)) (lf 31339772796967) (lf 16711885013) (lf 3522875)) (node (lf 17044108140551) (lf 516155) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 8117288054694580748428) (lf 50033081278475) (lf 64329148555315) (lf 10469531676)) (node (lf 129204361732267) (lf 63228026183699) (lf 139104127525053) (lf 12214362166))) (node (node (lf 43432789794827) (lf 66524279136281) (lf 121510733439131) (lf 3457359)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 57731273482311) (lf 3383707)) (node (lf 1318945) (lf 1053962173398212746) (lf 66528306159701) (lf 548894)) (node (lf 96218744414351) (lf 7852433491) (lf 3350935) (lf 126456320278586)))) (node (node (node (node (lf 2617434119) (lf 15369683030) (lf 2617434119) (lf 2617434119)) (lf 133603213615283) (lf 52232775720983) (lf 3178789)) (node (lf 1204243) (lf 103916399648939) (lf 121510733455517) (lf 3162467)) (node (lf 50029859676187) (lf 127008023109831) (lf 1630362445917470794) (lf 15436218470)) (node (lf 1482915) (lf 12322848423588720590862) (lf 2040039) (lf 14630469667))) (node (node (node (lf 110511187370119) (lf 15705350250) (lf 110511187370119) (lf 110511187370119)) (lf 7852236853) (lf 66526426882133) (lf 3309875)) (node (lf 14161436819) (lf 8389107741) (lf 14832836817) (lf 3375473)) (node (lf 837755303000948874) (lf 14564335817) (lf 139104127639725) (lf 15369175064)) (node (lf 127005875364007) (lf 114912858284177) (lf 1693419988130136120) (lf 1425475))) (node (node (node (lf 13624270987) (lf 138555109113976) (lf 13624270987) (lf 13624270987)) (lf 11437260579666835947542) (lf 16711884953) (lf 3408193)) (node (lf 47832447000599) (lf 4228341791) (lf 1089997568963535010) (lf 3424633)) (node (lf 8117414157133615890572) (lf 120410416455883) (lf 1666395641519685682) (lf 10469810204)) (node (lf 129205167055019) (lf 133605361361107) (lf 139104060407996) (lf 12214640694))) (node (node (lf 113809185431691) (lf 11511308765289750364184) (lf 120960977617050) (lf 3277139)) (node (lf 1253401) (lf 1745101) (lf 1612345848116297766) (lf 3506559)) (node (lf 2214830105) (lf 6241787981) (lf 68727597867093) (lf 827422)) (node (lf 11745443982) (lf 14564368595) (lf 3514795) (lf 138550948364346))))) (node (node (node (node (node (lf 1138823) (lf 16643981379) (lf 1138823) (lf 1138823)) (lf 63225610018867) (lf 16443449557) (lf 3522841)) (node (lf 113811198697607) (lf 1116994424628740264) (lf 68725718605909) (lf 3473751)) (node (lf 88520954929289) (lf 47834058006599) (lf 1908841) (lf 1179683)) (node (lf 88521156264080) (lf 15906480331) (lf 139104933028083) (lf 16643981342))) (node (node (node (lf 10134610055) (lf 138552827412566) (lf 10134610055) (lf 10134610055)) (lf 8929061901273753084066) (lf 12617996333166656897094) (lf 3326245)) (node (lf 3422773267) (lf 103366643826842) (lf 14832803997) (lf 3408231)) (node (lf 50029859659787) (lf 1646665) (lf 130307900334251) (lf 85772107743256)) (node (lf 1876141) (lf 936862535504150670) (lf 1990839) (lf 15436374118))) (node (node (node (lf 1138699) (lf 16912449637) (lf 1138699) (lf 1138699)) (lf 12685090997) (lf 12691760790363645214744) (lf 3522871)) (node (lf 99516339658901) (lf 103916399599773) (lf 14765719712) (lf 3539313)) (node (lf 85837127663781805736280076) (lf 15638012041) (lf 1135037413527748780) (lf 138548666662936)) (node (lf 12416524425) (lf 1728595) (lf 68727329366109) (lf 1876142))) (node (node (lf 95117487743115) (lf 12282290327) (lf 51133398212635) (lf 3178821)) (node (lf 47830836371463) (lf 466977) (lf 893029) (lf 3219847)) (node (lf 17044242358287) (lf 120410416439435) (lf 134706483585203) (lf 136349911810076)) (node (lf 8633913990596238000266) (lf 981902380739747986) (lf 3162371) (lf 136351656640566)))) (node (node (node (node (lf 1335435) (lf 126457662455886) (lf 1335435) (lf 1335435)) (lf 63225610002451) (lf 16443416725) (lf 3490077)) (node (lf 114908697059465) (lf 33539064487963) (lf 68725718556701) (lf 3359067)) (node (lf 7969822190145161576596) (lf 47834057990151) (lf 8121032777) (lf 12483428410)) (node (lf 811043) (lf 14027432077) (lf 139104933028021) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 128657491050586) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 119311441748167) (lf 3326247)) (node (lf 12013707411) (lf 4094124085) (lf 9298154428528259072156) (lf 3539303)) (node (lf 102814874558611) (lf 5973352521) (lf 129758144315562) (lf 100065759117336)) (node (lf 56628540137479) (lf 1712209) (lf 1117025763931635894) (lf 16241680498))) (node (node (node (lf 5033287691) (lf 136354877866086) (lf 5033287691) (lf 5033287691)) (lf 16443220149) (lf 16711885015) (lf 3440955)) (node (lf 1237015) (lf 139100905906333) (lf 1859683) (lf 3473779)) (node (lf 121508719730843) (lf 58829174317131) (lf 202317388120144) (lf 11678220316)) (node (lf 1342104577679573002) (lf 63228026216531) (lf 1711436585662906428) (lf 16644423800))) (node (node (lf 918828891648401546) (lf 66524279136309) (lf 12765570287955624935450) (lf 3342663)) (node (lf 118207768879251) (lf 680003) (lf 1941733) (lf 3441021)) (node (lf 86441664369572614550798350) (lf 981897982156300426) (lf 1099011914909499570) (lf 1425438)) (node (lf 15906349229) (lf 1744981) (lf 3285391) (lf 119859250413626)))) (node (node (node (node (lf 1543626759) (lf 138552290541646) (lf 1543626759) (lf 1543626759)) (lf 92487031319405306755432466) (lf 48934106587207) (lf 3473695)) (node (lf 936836693155233932) (lf 11584834534455804051482) (lf 16980353243) (lf 3342685)) (node (lf 1269787) (lf 127007486189767) (lf 1117020815994978472) (lf 14630912090)) (node (lf 1859747) (lf 43435743043599) (lf 9150688575524852891828) (lf 13825761358))) (node (node (node (lf 92918464454791) (lf 15435874405) (lf 92918464454791) (lf 92918464454791)) (lf 4094107701) (lf 14430134423) (lf 3326251)) (node (lf 14161207443) (lf 68723570860061) (lf 6376054863) (lf 3441003)) (node (lf 120409073885339) (lf 14564270279) (lf 7315742797) (lf 117657945423896)) (node (lf 96218610196615) (lf 14027448525) (lf 66527500640313) (lf 16912769148))) (node (node (node (lf 13624254603) (lf 138554169589866) (lf 13624254603) (lf 13624254603)) (lf 31339772796951) (lf 14564368537) (lf 3277117)) (node (lf 30238650343447) (lf 516151) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 8117414157133615939732) (lf 58829174300683) (lf 64329148424243) (lf 113260167282716)) (node (lf 102815948431499) (lf 102157552558725185994768402) (lf 139104597410012) (lf 113261912113206))) (node (node (lf 43432789794823) (lf 3825639449) (lf 121510733373595) (lf 3490127)) (node (lf 819738705199775878) (lf 1679561) (lf 57731273482279) (lf 3408255)) (node (lf 18144022470681) (lf 1679437) (lf 66528306159669) (lf 13825064990)) (node (lf 96218677297294) (lf 6241853525) (lf 3416479) (lf 128655343566906)))) (node (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 102816619585683) (lf 48934106488855) (lf 3195173)) (node (lf 1812111379) (lf 103916399648923) (lf 139103053766861) (lf 3260771)) (node (lf 50031738724379) (lf 118211393151111) (lf 1630362445917470762) (lf 15704653930)) (node (lf 1417385) (lf 12322848423038629232654) (lf 2040023) (lf 14631067738))) (node (node (node (lf 92919001391241) (lf 16241279077) (lf 92919001391241) (lf 92919001391241)) (lf 12416622771) (lf 66526426882121) (lf 3359031)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 14832836769) (lf 3408241)) (node (lf 981870491076804746) (lf 15638077641) (lf 139104127393965) (lf 126454038577176)) (node (lf 127005338427527) (lf 14027448465) (lf 1693419987324829752) (lf 13825851470))) (node (node (lf 11476885643) (lf 11437260579666835849238) (lf 9150562459341049888920) (lf 3440961)) (node (lf 30238650327059) (lf 4228309023) (lf 1089999767986790562) (lf 3449251)) (node (lf 18144022454295) (lf 129206509478091) (lf 1666395090623021106) (lf 15369207836)) (node (lf 129204361715851) (lf 120410819158163) (lf 1139544861982818492) (lf 15369420854))) (node (node (lf 96216999387271) (lf 101717107974297) (lf 120960977551514) (lf 3342675)) (node (lf 48930482233367) (lf 1876173) (lf 1612345848116068390) (lf 3539327)) (node (lf 88521223381137) (lf 7315529805) (lf 68727597867061) (lf 1875998)) (node (lf 11745411214) (lf 14832804051) (lf 3547567) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 117661569302606) (lf 1204359) (lf 1204359)) (lf 63225878454323) (lf 14564368533) (lf 3244315)) (node (lf 927820697673220230) (lf 1116994424494424216) (lf 51133398294557) (lf 3490135)) (node (lf 119309428007049) (lf 56630151028807) (lf 8121032807) (lf 1335440)) (node (lf 319523) (lf 13758980237) (lf 139104664576213) (lf 16912449566))) (node (node (node (lf 11208351879) (lf 14630559834) (lf 11208351879) (lf 11208351879)) (lf 8929043885775664726162) (lf 12617996333166656897046) (lf 3162407)) (node (lf 5570256915) (lf 103366643761306) (lf 16980353229) (lf 3424615)) (node (lf 50031738740763) (lf 5436416071) (lf 130307900137643) (lf 10200793112)) (node (lf 1876149) (lf 114363102478478) (lf 1892567) (lf 15704342563))) (node (node (node (lf 1006739467) (lf 16913309820) (lf 1006739467) (lf 1006739467)) (lf 12416622741) (lf 14564384981) (lf 3211577)) (node (lf 117108525703317) (lf 139100906021037) (lf 14765654176) (lf 3359091)) (node (lf 103914654638235) (lf 8560262142083443769480) (lf 893033) (lf 10469228572)) (node (lf 1044936279962468488) (lf 50033618231379) (lf 68727329366077) (lf 15436464230))) (node (node (lf 95118293082253) (lf 828762948696850582) (lf 50033349713947) (lf 3227973)) (node (lf 47832447049751) (lf 1441185969646010400) (lf 958565) (lf 3375485)) (node (lf 52228882915351) (lf 129206509461643) (lf 16309313747) (lf 138548935098396)) (node (lf 12684992683) (lf 1089988771796639890) (lf 3187075) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 128656685744206) (lf 1335443) (lf 1335443)) (lf 63225878437907) (lf 9003002018649834406036) (lf 3522845)) (node (lf 114908697043081) (lf 33539064422427) (lf 12839352759550854397980) (lf 3391835)) (node (lf 7969822186296669536392) (lf 56630151012359) (lf 13282196222757368004680) (lf 1179715)) (node (lf 1368227) (lf 15906611405) (lf 139104664330421) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 133055537627226) (lf 13356032135) (lf 13356032135)) (lf 3825639475) (lf 14564384979) (lf 3162411)) (node (lf 14161191059) (lf 4094124061) (lf 6376087639) (lf 3342697)) (node (lf 120407060603027) (lf 7047094345) (lf 129207784521898) (lf 102264782405656)) (node (lf 1324087979878400006) (lf 5436465229) (lf 2039929) (lf 16643981347))) (node (node (node (lf 2885902347) (lf 138553901154406) (lf 2885902347) (lf 2885902347)) (lf 16443154581) (lf 14564384921) (lf 3473723)) (node (lf 17044108140563) (lf 851282596235411612) (lf 63229100089443) (lf 3506547)) (node (lf 121506572181645) (lf 58829979623499) (lf 1990771) (lf 100066027552796)) (node (lf 1342130965958639626) (lf 50033618214931) (lf 1711436585126035516) (lf 16912859260))) (node (node (lf 918828892453707914) (lf 3825655833) (lf 12765570287405265141786) (lf 3342667)) (node (lf 100615582834823) (lf 811075) (lf 2007269) (lf 3539325)) (node (lf 86441664369572614550765582) (lf 1053955576194228362) (lf 2007157) (lf 12214255646)) (node (lf 15906218125) (lf 5973385299) (lf 3293443) (lf 12483076154)))) (node (node (node (node (lf 2617368583) (lf 119861129461846) (lf 2617368583) (lf 2617368583)) (lf 102816619602099) (lf 48934106587159) (lf 3490079)) (node (lf 936836693155233928) (lf 11584834534455803985946) (lf 14832853149) (lf 3318163)) (node (lf 17044376608787) (lf 113812943986823) (lf 1925227) (lf 1179749)) (node (lf 160535408967714) (lf 12322848423588720623686) (lf 9298276040562678857908) (lf 14362001443))) (node (node (node (lf 110510650499207) (lf 15436914790) (lf 110510650499207) (lf 110510650499207)) (lf 7852204085) (lf 972895731106496662) (lf 3162419)) (node (lf 12013756563) (lf 4094074909) (lf 6376054815) (lf 3457387)) (node (lf 120409073868947) (lf 15638012103) (lf 8389501005) (lf 119856968712216)) (node (lf 127005338443943) (lf 114912858316945) (lf 1693419988130267224) (lf 12215238710))) (node (node (node (lf 10403045515) (lf 136355683172466) (lf 10403045515) (lf 10403045515)) (lf 30239992635415) (lf 16711885001) (lf 3350935)) (node (lf 47830836387863) (lf 516127) (lf 133606435250403) (lf 3375481)) (node (lf 8117414157133615939724) (lf 58829979607051) (lf 1666395641519816786) (lf 117658213859356)) (node (lf 129205167038635) (lf 102158438020455122562727954) (lf 139104597409980) (lf 117659958689846))) (node (node (lf 1216014781350232070) (lf 8120639541) (lf 120410684874907) (lf 3244369)) (node (lf 963853893275631750) (lf 1745097) (lf 57731273252903) (lf 3441023)) (node (lf 2214846493) (lf 5436448843) (lf 68727329415253) (lf 14362001438)) (node (lf 11745444006) (lf 7852466261) (lf 3449251) (lf 133053390143546)))) (node (node (node (node (lf 4765048839) (lf 128657222615126) (lf 4765048839) (lf 4765048839)) (lf 133603213631667) (lf 52232641470535) (lf 3227941)) (node (lf 3422724115) (lf 103916399583387) (lf 121510733389981) (lf 3309923)) (node (lf 32437673615379) (lf 127007486173319) (lf 1630362445917274154) (lf 16241524850)) (node (lf 1482921) (lf 114912858300615) (lf 2039991) (lf 1876003))) (node (node (node (lf 110511187435657) (lf 16242221170) (lf 110511187435657) (lf 110511187435657)) (lf 12685058227) (lf 66526426882073) (lf 3408183)) (node (lf 86321931657363) (lf 11658900734477227950108) (lf 14832771233) (lf 3441009)) (node (lf 981886983751221386) (lf 14027399305) (lf 1135037413930598604) (lf 128653061865496)) (node (lf 8486322021408760414342) (lf 14027432081) (lf 16712114393) (lf 14362722390))) (node (node (lf 13624369291) (lf 11437260579116744491030) (lf 1794139) (lf 3473729)) (node (lf 47830836371475) (lf 499769) (lf 1876069) (lf 3473785)) (node (lf 18144022454287) (lf 129207314784459) (lf 16443662563) (lf 126454307012636)) (node (lf 129205167022219) (lf 133605361377491) (lf 1139544861982818492) (lf 126456051843126))) (node (node (lf 113809185431687) (lf 101717107875993) (lf 990912328639266970) (lf 3359063)) (node (lf 84628054252200188107210772) (lf 1876181) (lf 1612345298024710182) (lf 10201727000)) (node (lf 10805813401) (lf 7315628109) (lf 112434528969722038816768052) (lf 15435874334)) (node (lf 96218677297294) (lf 16443416787) (lf 3383707) (lf 1876035))))) (node (node (node (node (node (lf 1335431) (lf 119860592590926) (lf 1335431) (lf 1335431)) (lf 32439284424723) (lf 16443482325) (lf 3277083)) (node (lf 79724190736521) (lf 1531963) (lf 68725718605901) (lf 3539287)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 7047274569) (lf 1425552)) (node (lf 352291) (lf 14832771277) (lf 134706483601589) (lf 1425443))) (node (node (node (lf 13355835527) (lf 15369715802) (lf 13355835527) (lf 13355835527)) (lf 8929061900174174208146) (lf 12617996333166656798742) (lf 3211559)) (node (lf 5570453523) (lf 102816283967642) (lf 14832738461) (lf 3457383)) (node (lf 85232590831888008332066826) (lf 5973286983) (lf 129758144512202) (lf 10200834072)) (node (lf 1026919682631073954) (lf 114363102445710) (lf 1892535) (lf 15704809578))) (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 16443187381) (lf 119311441764505) (lf 3359035)) (node (lf 954862087250813074) (lf 139100906021021) (lf 14497218720) (lf 3391859)) (node (lf 121506840682651) (lf 1663051) (lf 893009) (lf 10469269532)) (node (lf 1400875) (lf 63227757764691) (lf 1711436585663037532) (lf 15704899690))) (node (node (lf 112710479126669) (lf 1515577) (lf 12765570287955625001034) (lf 3293509)) (node (lf 47832446984199) (lf 581699) (lf 1876195) (lf 3391869)) (node (lf 86440483642843358226989070) (lf 129207314768011) (lf 16309313715) (lf 286750)) (node (lf 15906218155) (lf 1089990970819895442) (lf 3227907) (lf 113262180548666)))) (node (node (node (node (lf 89070240874630) (lf 133054732320846) (lf 89070240874630) (lf 89070240874630)) (lf 92484965266054652776169490) (lf 1761367) (lf 3359007)) (node (lf 720655664502898824) (lf 32439015923739) (lf 14832853205) (lf 3490139)) (node (lf 7969822190145161576584) (lf 98531217821732469624815622) (lf 128108608430249) (lf 13825605710)) (node (lf 1400995) (lf 15906480269) (lf 9298276040563618513108) (lf 12482723875))) (node (node (node (lf 1122313) (lf 136354072559706) (lf 1122313) (lf 1122313)) (lf 4094074931) (lf 14564384967) (lf 3244331)) (node (lf 10403111059) (lf 8389107771) (lf 6376087631) (lf 3359083)) (node (lf 102814874558603) (lf 7047159881) (lf 1941613) (lf 10201096216)) (node (lf 1324114368157466630) (lf 5436465225) (lf 66528306077785) (lf 16644333688))) (node (node (node (lf 5033385995) (lf 133056611369066) (lf 5033385995) (lf 5033385995)) (lf 1499191) (lf 119311441666201) (lf 3506491)) (node (lf 47830433718291) (lf 1135011022027194524) (lf 106993846205060452603936802) (lf 3277173)) (node (lf 121508719730837) (lf 58829979639883) (lf 64329148555347) (lf 102265050841116)) (node (lf 102816082665643) (lf 63227757748243) (lf 139104664395965) (lf 102266795671606))) (node (node (lf 1171471) (lf 8120639543) (lf 121510733439179) (lf 3440975)) (node (lf 118207768879239) (lf 630857) (lf 1892455) (lf 3359103)) (node (lf 86441664369572064459407374) (lf 1053962173263995018) (lf 68727597867123) (lf 12482723870)) (node (lf 1062952877763674252) (lf 6241820755) (lf 3326211) (lf 15369453626)))) (node (node (node (node (lf 4764852231) (lf 14362124374) (lf 4764852231) (lf 4764852231)) (lf 102816485367955) (lf 52232775721031) (lf 3522847)) (node (lf 936836693155217544) (lf 11584834533905444192282) (lf 139103053766869) (lf 3514795)) (node (lf 32437673631771) (lf 118210990497927) (lf 59930565173323) (lf 1876112)) (node (lf 1384611) (lf 12322848423588720623630) (lf 2040051) (lf 14362632278))) (node (node (node (lf 92919001325703) (lf 15704342629) (lf 92919001325703) (lf 92919001325703)) (lf 4094074901) (lf 1777753) (lf 3277107)) (node (lf 14161240211) (lf 8389107765) (lf 6375989279) (lf 3285391)) (node (lf 120409073868939) (lf 13490512009) (lf 139104127639757) (lf 10201374744)) (node (lf 100617059360903) (lf 14027448521) (lf 1693419988130267192) (lf 12483674170))) (node (node (node (lf 11476787339) (lf 138554706460786) (lf 11476787339) (lf 11476787339)) (lf 11437260579666835947558) (lf 14564270233) (lf 3375425)) (node (lf 47830433718279) (lf 4228341815) (lf 1053968771944571042) (lf 3408249)) (node (lf 8117414155484147122316) (lf 99739700883462732043010058) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 102816082649227) (lf 120410953392339) (lf 139104597278908) (lf 119858981978166))) (node (node (lf 96216999387275) (lf 8120639513) (lf 120960977617098) (lf 3162451)) (node (lf 963870385950048390) (lf 1876169) (lf 1612345848116297798) (lf 3473791)) (node (lf 2214846489) (lf 6241755211) (lf 68727329415221) (lf 14630469662)) (node (lf 96218677297294) (lf 7852499029) (lf 3482023) (lf 136351925076026)))) (node (node (node (node (lf 9597689991) (lf 133055269191766) (lf 9597689991) (lf 9597689991)) (lf 133603213598867) (lf 52232641470487) (lf 3260709)) (node (lf 3422740499) (lf 102816351084699) (lf 139103053766813) (lf 3342691)) (node (lf 50029859659795) (lf 1035941177416278150) (lf 1630361895557480490) (lf 16644178040)) (node (lf 1876137) (lf 114912858300559) (lf 1990887) (lf 1876131))) (node (node (node (lf 900812294115631238) (lf 16643981413) (lf 900812294115631238) (lf 900812294115631238)) (lf 12148170901) (lf 66526426865689) (lf 3424567)) (node (lf 99516071190675) (lf 103916399665309) (lf 14765719760) (lf 3457393)) (node (lf 1286173) (lf 15638143177) (lf 1135037413930598572) (lf 133051108442136)) (node (lf 12416524455) (lf 14027399313) (lf 1121530463204868280) (lf 14631157850))) (node (node (lf 13624500363) (lf 12416639143) (lf 52233044189267) (lf 3522881)) (node (lf 47832446984211) (lf 4094107681) (lf 827491) (lf 3539321)) (node (lf 18144022421519) (lf 120410282221707) (lf 16443662547) (lf 128653330300956)) (node (lf 6862972516324592599178) (lf 120410953375891) (lf 778303) (lf 128655075131446))) (node (node (lf 113811198713999) (lf 136901614182553) (lf 120410617757850) (lf 3408215)) (node (lf 84628054252200188107210760) (lf 125358554317000) (lf 15504007335) (lf 10470162460)) (node (lf 10805813393) (lf 14027432139) (lf 112434676543674628493180980) (lf 15704342558)) (node (lf 1466419) (lf 14295916693) (lf 3244303) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216e0c2818b09f1 0xe9242ec33905fd 0x1a8242fc3a90662 0x1bc430748618de2) (w 0x5a2431c6570c1f 0xe92432c2d5024a 0x197a433c07f076a 0x44c151465f8bf6)) (q (w 0x21ae36d86d890d3 0x1b6c35e486d8cb6 0xbfa438c6d910df 0xb4c3da444f889e) (w 0x20c03e870690e7 0x21de28285b490eb 0x21e641481250fe1 0x17e443dc6f90bc1))) (q (q (w 0x1bbc2f0487d8c2a 0x220636a887f8bfa 0x1bba441c6f10da9 0x218436a48858de2) (w 0x141443b84f7110f 0x222e37886469113 0x13f4353c5f70d4d 0x221644286d4911b)) (q (w 0x18ea447c88110ed 0xd8423b48839106 0x224e1bf885c9123 0x1bc435c4895874e) (w 0xee417f48978dde 0x17ec30b43b5876a 0x185e0ec81fc8773 0x22662f085fb0df5)))) (q (q (q (w 0x226e17282ad0ead 0x22763b581d90edd 0xea244fc12502d5 0xb443db4895912a) (w 0x64410f800e9143 0x22961dd83a69147 0x186431ac6e10c69 0x95a108c1950422)) (q (w 0x91c2ca48a784de 0x15ec15885c89153 0x21a615488689157 0x224a456c88b0cad) (w 0x11e426184c507f2 0x1b4c33248af88f6 0x123417886911163 0x22ce16382a28d23))) (q (q (w 0x1b9245ac797001d 0x9f408348b78bfa 0x19c636086709173 0x18fa339c6970ce5) (w 0x1ba432c48bb8bea 0x12b43bb48bd8dce 0x2306378868a917f 0x1922461c5f90c9d)) (q (w 0x230c34748c58dd2 0x1e6e3cd800e9187 0x3a463c8c10dc9 0x17c433448c98f66) (w 0xbfa465c62305e2 0x129425088cd876e 0xe82467c4c3098e 0x124446648d18632))))) (q (q (q (q (w 0x234e37a85e0919b 0xbfc25283b30989 0x2356467845708a6 0xbfa44cc8990c85) (w 0x11ea46bc4a50942 0x113a46cc49b06b2 0x23544034447888e 0xecc17f444f904e)) (q (w 0x1e1425a882291b7 0x1dcc25a880491bb 0x12dc259877491bf 0x1e7c00748df91be) (w 0x1bc431d479f85fe 0x21b643685b88c77 0x96c470c63b0cad 0x23962fc864091c7))) (q (q (w 0x239e27584ed0ba5 0x1844474c6db0d01 0x19f2476c42711d7 0x23c636a88ef8de2) (w 0x174a479c8bb0c21 0x23d617f85930712 0x23de30a88e504b9 0x3a47cc0af01ed)) (q (w 0x23a4337478d8f1a 0x9bc41048fb884e 0x126c17f48fd8faa 0x23fe37486e68937) (w 0x186a2fcc5f90c29 0x18560ca86450dc6 0x187c10985eb0c6d 0x20643cb81a68bd7)))) (q (q (q (w 0x191633182f08c6f 0x1e5e42287b3034d 0x17c60ca85f10c45 0x7d2311c2d30ed9) (w 0x76429547b383b2 0x240e374868c9203 0x53c06449058cfe 0x1ef20a7c2490812)) (q (w 0x2062483c76b096a 0xbfa484c77b096a 0x242e26283a10702 0x1dac3de88ed02d9) (w 0x24361d9890a91db 0x243e3dd84b70ed5 0x205245fc8bf0ee9 0x22fe45f84b50962))) (q (q (w 0x7f2488c36308ed 0xf2c41449138372 0xab43b249159092 0xab43ae4917855e) (w 0xab43fa49198fe2 0xae43e6491b8ec2 0xb543b5491d8e96 0x1e0c258882e923f)) (q (w 0x248e28284fa9243 0x24963c184b71021 0x249e3c184b51041 0x9e641f861504f1) (w 0x3a30ac789001d 0x13343bf47938f26 0x7e2495c7811253 0x24be040892d83ae)))))) (q (q (q (q (q (w 0x1fc43be81170eb9 0x1be634b86f89263 0x1afa499c87d02d9 0x1bc435745f78bee) (w 0x16ea49ac6d50d5f 0xe9a49bc54b10e2 0x191c14a4939863a 0xf0c21a46478bfa)) (q (w 0x1b2636d86c89277 0x1c0249ec6f10d89 0x14c42e6493f80fe 0x172c45e82e49283) (w 0x1b924a2c2b91287 0x252628c89478d5e 0x18f24a5c93d0d71 0x1b124a6c6c70dd2))) (q (q (w 0xacc2ab85cb116e 0x17d437548b78412 0x21224a7c6d90b96 0x207a4a8c5a50b42) (w 0x25464a8881b0b3e 0x24de2988505126d 0x254e11d82430545 0x7e24aac8ff0dad)) (q (w 0x22b41494957839e 0x256e37085e292b3 0x25760ca80010c32 0x1e0a4afc5710b71) (w 0x1ba436349618ade 0x16e420c825892c7 0x17f42f986d50c7a 0x10662ef86c50d8e)))) (q (q (q (w 0x104412c88830b71 0x177c20c8559083e 0x1b1c37486a28833 0x212c2d28820883f) (w 0x16642cd881a8be7 0x9bc42845f38be6 0x1b164b087848bfb 0x1b1e2cb859b103d)) (q (w 0x1b1c42a85a11041 0x17942f180009107 0x179619883208bc7 0x156235dc8ff0d75) (w 0x17941d249618ade 0x14c42e445e58752 0x1b944a04965855e 0x9b4137874092cf))) (q (q (w 0xb94456829492d3 0x1ed24b5c5df055e 0x14c42e3496d84de 0x251e4a3851e92df) (w 0xea24b8c5310a31 0x82414b497386b2 0x17ec32849758bbe 0x19462b785ca8bf7)) (q (w 0x13624bbc26f1021 0x1b924bcc19309ce 0x174296497b9116 0x164296497d80b6) (w 0x15bc20c497f80ae 0x14142dd44198412 0x260e2b685d29303 0x175a4c2c1d903f1))))) (q (q (q (q (w 0x13624c3c56d0552 0x13624c4c5990b2e 0x126a4c5c5a30b4e 0xf7c23f449b892e) (w 0x100c2c9498d826a 0x26464708258931f 0x111e22380eb0869 0x260e2aa852f1305)) (q (w 0x1ad24c9c13508f1 0x92c2e946b58d82 0x79c0fc49958bb2 0x26660f281f8932f) (w 0x7ea4cdc9970bb2 0x824149499d8052 0x1ac637486b0933f 0x220a4d0c3fd07c9))) (q (q (w 0xa424d1c5f3099a 0x18fc12b49a58bf6 0x17622fac1ff0bea 0x1b8433b463f880e) (w 0x19de17883d30cc6 0x23324d3c56f1025 0x130c26388cd891e 0x26ae21e85ba9353)) (q (w 0xbfa4d6c6db0d49 0x100417f49af8922 0x26ce20182fe9363 0x26d6222844905fd) (w 0x10d24dbc45505fd 0xe0423789b9936a 0x26be24789ae9377 0x14620e2c5030389)))) (q (q (q (w 0x15b42db49839306 0x26fe4a485cc937b 0x236a4e0c6b50a39 0x256c33148db876e) (w 0x25724adc2f10002 0x1652103c201040e 0x3a2cac5cf0496 0xe1c2614197832e)) (q (w 0xbe422d85cf898e 0x87415349c385e6 0x232e4658194938b 0x271e26283390985) (w 0x1ef24e4c4030ba5 0x1efa4e5c7bb0966 0x135a4e6c7bd095a 0xd841d044d789ce))) (q (q (w 0xc243dd88db139f 0xc043e184d50f8a 0x274624985d689ab 0x11e22f5c5eb0329) (w 0x4e24e9c47f0702 0x5a24eac0b50536 0x16e24ebc4b501aa 0x15bc442c5e1110a)) (q (w 0x276e48186f293b3 0x13624eec5e108ce 0x256a26cc5a10b4a 0xdb24efc34906a2) (w 0x278623c847700ba 0xb924f1c2b905c9 0x5fc1e0486d90da 0xbe417a84bf0986))))))) (q (q (q (q (q (q (w 0x279e43985e093cb 0xa3e28f828f0ab5 0xec417888b10ce9 0xf341e2895a8763) (w 0x115c22982fe8ceb 0x26de22889b69163 0x27a61a7811908d5 0x27ae16c811702d1)) (q (w 0x25c049801f0081 0x17402a83a4803f 0x27b629b85268083 0x232a310c6210329) (w 0x171c2e683f50472 0x5c417249ef8dca 0x226644c825893e3 0x1d2a472c8e50d09))) (q (q (w 0x21f40b449f3818a 0x27de0c0870693eb 0x9624fcc6d51301 0x141427b49fb91e6) (w 0x27fe169825893fb 0x280621288eb02d9 0x27f2501c2a70f6d 0x1bd4502c6db0d4a)) (q (w 0x1be43424a078bc2 0x282621386f98bc2 0x1bca505c6f30bc1 0x1784373c6e70dd2) (w 0xbc2507c5c7141b 0x221c2dd46698cd2 0x221e3e2850509ee 0x221a508c8bd0b99)))) (q (q (q (w 0x1e4383488792da 0x150c0f3852c9427 0x285617c85850aba 0xe8450bc3bb0e0d) (w 0x1a1250cc5a10642 0x1b9c2e64a1b8d2e 0xb6c50446e78bc2 0x132c4434a0981ca)) (q (w 0x12844f787cc910f 0x1c1c0c084c10902 0x1ae42a583ab075a 0x141427b86a10de2) (w 0x10dc3e087870f72 0x12244f9840c93df 0x132c4f749f38902 0x28563e18a1493df))) (q (q (w 0xa64110800903bd 0x150c46b85d7047a 0x77e2b5852d03ce 0xbe43e18789110e) (w 0x1f2c1848a150443 0x1eec2d087bd0b2e 0x221e2d187c51432 0x77a50ac9f70985)) (q (w 0x14bc3e1878913de 0x17ec37d49ef85f2 0x27ba50ec5e1052e 0x10f43948a15080e) (w 0x168c44384370876 0x1ef418485970f96 0x1f1450c87bb0b42 0x28662478476910f))))) (q (q (q (q (w 0x21dc438c8710a95 0x28863e28505143f 0x1f2c29784bf0756 0x101c201856d0b2e) (w 0x278c2448a109447 0x247c4b6874b123a 0x1ca4261817d02e2 0x101c3e68a23087a)) (q (w 0x168c29784030b0a 0x165c3e585a10f7a 0x197c4f14a118f7e 0x28964b685ba9447) (w 0x1bbc4f34a278daa 0x1f142828a270de2 0x27342cb87cb0b46 0x198432149e78b42))) (q (q (w 0x36413888988c87 0x28a61d5854a944f 0x1d2c515c1190ed5 0x285424084a308d6) (w 0x178437986e90d1a 0x10f43948873068e 0x1efc4e689e7086e 0x16843de85a3110e)) (q (w 0x1daa4f3c5970f96 0xacc3734a2d9412 0x15ac45187b705ae 0x120424c84070e96) (w 0x10f450a8728945f 0x28b65168a31886e 0x272c3e587bd145e 0x11e405a856a945f)))) (q (q (q (w 0x28bc3e684970b0a 0xd9c3dd800f0612 0x1ed43de89e706c2 0x14842d185a10b2e) (w 0x1f142978789110e 0xe9401383a0910f 0x25b40728898804f 0x28be159829293cf)) (q (w 0xe5421e80d911f5 0x12fc50a83ab0e52 0xd843dd89cb0612 0x101c5088477068e) (w 0x168c3da87c50806 0x165c3e585a10f7a 0x1bde37b85e091f7 0x1dac35f82db0d82))) (q (q (w 0x1eec01383ab0a96 0x14bc11085050612 0x1ef42d187b50f8a 0x221c47d85970f96) (w 0x280a110c5a1139a 0xb6c0b78113024a 0x106c1d4806f0ed6 0x184c35084f70602)) (q (w 0x1afc35c86c10de2 0x141401383ab0a96 0x1eec18489ee8837 0x132c2b385230836) (w 0x14bc3e1878903be 0x168c3da87c505f2 0x27343df888711f6 0x88421e87290876)))))) (q (q (q (q (q (w 0x165c3e585a10f7a 0x1dac16d89e683bf 0x1ef42d181ff0f6a 0x16844e685970f96) (w 0x23ec0ef85210ad6 0x1312110ca1903bf 0x152c0b483ab02e2 0x1bc436d86b90c22)) (q (w 0x394213867d0d02 0x44c518876b05b6 0x14bc282848f08f2 0x165c3e585a30f6a) (w 0x1ef43dd83091396 0x77c11083610b42 0xc820efc59f0f8a 0x12fa110c3a1004e))) (q (q (w 0xc24516441b8896 0x8843e587bb0a43 0x11dc3da87bd139a 0x1f142d185a10b2e) (w 0xbfc1c4838d0706 0x77e2cf87c303be 0x5a2291c21d1141 0xe2425f461381ca)) (q (w 0x27dc22d46a1871a 0x221e44b85e08f13 0x9dc44bc1810e51 0x1b542dd88a18e0e) (w 0x1a64370866291f7 0xebc2bc84d305e2 0x1aa42a5887709ee 0x1bc434b86b90daa)))) (q (q (q (w 0x1414211867d0d0a 0x27dc39446638612 0x1a04437854a8cfb 0xc243318423075a) (w 0x199417846638a0a 0x152c35d85c68ccb 0x19243748a0a8d0b 0x1eea354c2950c93)) (q (w 0x28c433146bb942e 0x8843e687bb1396 0xe0c29b838d0712 0x14543e087870f72) (w 0x1f2c3de87c50a5e 0x19f621e867c8cc7 0x1b0436e896d0b76 0x12fc1d5854b0d7e))) (q (q (w 0xbfc1fc83fb0986 0x15343e185050cc6 0x1f140ef83c30a5e 0x16843de85a30b3e) (w 0xb920efc5970f96 0x24cc3b54663923a 0x1b0616d876a8d7f 0xbfc46d835b0441)) (q (w 0x279e48e85ca90df 0x27be1ae849108ed 0x1c1a501c17f0e0d 0x286625f8a11877a) (w 0x116421380d50e51 0x4942354a2d886e 0xbc633382f09467 0x1782333c2770e51))))) (q (q (q (q (w 0x5e41724a358962 0x25b41724a3784ee 0x1a3e34b868e9473 0x11fa291c52310e5) (w 0x39412c4a3b826e 0x281e50387c4947b 0x21b251fc88f0f89 0x1ca421e8277123a)) (q (w 0xbe44f283c10302 0x285c2618171097e 0x290e1848a069483 0x14a4293805f06d5) (w 0x19263248292948b 0x27de1d589f70981 0x2734523c48f1121 0x292e25085d29493))) (q (q (w 0x29142658873140d 0x1eec18482f908ba 0xc245044a4d8f8a 0x123c2904a4f8ed6) (w 0x168c3da8a4d0f7e 0x1eec0ef85970f96 0x14863e285a10f7a 0x11ac2f681230001)) (q (w 0x1a744f983470d2a 0xf340d587290a4e 0x10dc21e84cb09a6 0x2824503842909f6) (w 0x14543e087870f72 0x1a3407287c50a0a 0x1a9434086f30dd2 0xb6c51a86f50db6)))) (q (q (q (w 0x5441dd806a8d03 0x77425180c502fa 0x1d2c295822103aa 0x49408c83470f6e) (w 0x27cc23484670226 0x10dc21e84130e52 0x1a0451282f90f7a 0x1bc437486d50d1a)) (q (w 0xb6c51a86ef0de6 0x1f1428287bd0f6a 0x7762d1887283ab 0x14ae2f089db08d1) (w 0x1a062628401098d 0x168c2a681d50ed5 0x77c52587cd0b42 0x1efc2cb87cb0a42))) (q (q (w 0x281a0eac521148e 0xe0429384cb123e 0x1f143dd83091462 0x1a3652787c48a43) (w 0x1a32352c8d70ba5 0x21bc3dd87b50a42 0x16843de85a303be 0x75417f85970f96)) (q (w 0x292443741d58f86 0xe52290c7c31396 0x285c3dd86e98612 0x16dc36c86db0cde) (w 0x101c25f83ab12da 0x1f14282856d0806 0x13143c484be8cdf 0xbfc1c0837f0db3)))))))) (q (q (q (q (q (q (q (w 0x1ef42d187c30cde 0x149c1a385970f96 0x168429081d50aba 0x108a0eac59f03be) (w 0x1b944f3452191e2 0x464234868b0de2 0x19be3e6874b095e 0x135a345ca17097d)) (q (w 0x64411344d78326 0x163e276858e844f 0x136a2c9c4ed0b25 0x64411244db8326) (w 0x78e0c781e2844b 0x6f20f0c18f03c1 0x64411441bd831a 0x164627685908453))) (q (q (w 0x22a2111c1910445 0x13ac2a046db89da 0x144627485108a83 0x150a289c4e90a25) (w 0x13ac29e454389d6 0x14fe275853e8a7b 0x2622377c4ed131d 0x64c4c546f18326)) (q (w 0x165620385948de7 0x73226cc19309b1 0x13942bf41cd830e 0xc3e173830e8aff) (w 0x14321abc2e906ad 0x13942c0450d89c2 0x15f6272857c8b03 0x83a109c1890425)))) (q (q (q (w 0x6140d6420f8312 0xf5617583d4835b 0x72a1e9c2eb07a5 0x6140d741cb830e) (w 0x13460c584d0835f 0x134a267c18b099d 0x12c443244d38316 0x219616988a68deb)) (q (w 0x842309c2db0c25 0x1eb413c42118312 0x229e25189e484f3 0x19d2174c2e913bd) (w 0xbcc486467585d6 0x243625a8a2c9153 0x23b247ac8e711e9 0x17b400048ed920e))) (q (q (w 0x17be2f780008bdb 0x22f3c5e70001 0x18640ca40018bd2 0x186630d81948bd3) (w 0x65230dc61d0329 0x1bec2f041958c3e 0x182e34b860a8bc3 0x1832301c6610c05)) (q (w 0x1b8434c460d8cc2 0x187e37086248c3b 0x1862312c6e10c59 0x1b4c2f346198dc6) (w 0x186e369861a8bcf 0x1a6a316c6d30cc9 0x1adc00046618d6e 0x65635b81948003))))) (q (q (q (q (w 0x17b2304c6950c11 0x1a5417845ed8d2a 0x18ae32a862a85e3 0x17ba319c6550c65) (w 0x63400745ef8caa 0x6660cc800e831b 0x3a0c9c193001d 0x644007418f831e)) (q (w 0x19563b4800e8323 0x3a332c7a3001d 0x1d2400746958f56 0x1a663d7800e8d2f) (w 0x3a34dc7a7001d 0x1c0d3400f8e0a 0x2e00581a6800f 0x1342006c00d034d))) (q (q (w 0xbb426741a785da 0x134617684d2899f 0x133a0d3c4df034d 0x137c26844cf89be) (w 0x134e27384da89a3 0x184a26dc4ed0b29 0x12d45044595896a 0x1ade17d88a88c27)) (q (w 0x12fc369ca171489 0xf641fd83f90aca 0x7540ef87c305fe 0x10ec21c82f08dc3) (w 0x1bee18083a08dc7 0x11b421481630735 0x1bdc48188e90ce2 0x21da382ca0b11a6)))) (q (q (q (w 0x28c434645218a42 0x149c4e587bb0702 0x1ed43de886f0f96 0x168c2d085970aca) (w 0x77c3e186e105f2 0x1ba20eac59f03aa 0x1a943e641df869e 0x14142a5852f0a62)) (q (w 0x1a360ea87c70f86 0x28ba370c1df0f75 0x29043de46e98236 0xb742db4749897e) (w 0x1b543d1c5c90ed3 0x1e9e505887f11fe 0x1eae00580070321 0x1d2a346c3ab0d19))) (q (q (w 0x21fc4fc47af9406 0x22a615682e490df 0x1b824c4c27713c5 0x232a370c3ab0766) (w 0x1424465498b8656 0x263e0f282ce8a13 0xa9c15181e503c1 0x195a4edc009016e)) (q (w 0x21a423449df90fe 0xa3428e48698b96 0x18e62f68638851b 0x23c62dc88f10849) (w 0x1f2a4f2c3590441 0x278a4f9c5970d1a 0x27cc340817112da 0x148c43f86570d72)))))) (q (q (q (q (q (w 0x101c3e6874b0ad6 0x135c25084a307f6 0x165c3e585a30f8a 0x16844e687c305fe) (w 0x16143a4452383aa 0x1f2c2d0856d0806 0x7fc51347498b2e 0xfe4229856b0e52)) (q (w 0x1ae43a489f3097e 0x135c29181dd10fe 0x1ef42d187b50f8a 0x1f0c17f85970f96) (w 0x148e0ea85a1139a 0x7fc12c863b13f1 0x100c394856b01b2 0x12fc4b6843708a6))) (q (q (w 0x1ef426b87c5142e 0x27842cb87cb0b42 0x123c1ec86c103aa 0x1ed429187c305fe) (w 0x11c33a45238b46 0x11ac23381ab075e 0x1a3c27d854b0736 0x21ec4d686b90ce2)) (q (w 0x774469887f0dee 0x14c4282834f0612 0xe1c11087cd0f76 0x1f0c240838111ae) (w 0x1ed43e287870f82 0x165c3e587bd0b46 0x16844e6852306e6 0x7760ea87c70f7e)))) (q (q (q (w 0x1dac360c1190b29 0x116c0be874b0e93 0x1b8426284bf02e2 0x178437b83b90ce2) (w 0x1ed43e281dd10e6 0xbe42cb87bd0b46 0x1efc2d089cd0a46 0x1a320eac1d50f8e)) (q (w 0x11dc4e5855f110e 0x1f2c2d0837f0766 0x168c24888730b2e 0xbe40ea84910db2) (w 0x1f142d085970a46 0x1a3c4f4876a83ab 0x1ad44b841dd90f6 0x5ac3b545238dee))) (q (q (w 0xe8402c836e8d1b 0x7ac2a046d9874e 0x292c4e5c5d70dc3 0x148e29187c693e7) (w 0x259a504c5f10d3d 0xc0c4ad49679182 0x221c2a54a258616 0x289e24489e8910f)) (q (w 0xef4516c17f0989 0x5e44f14a2f894e 0x28d62f7867a9463 0x1b9a520c2711109) (w 0x1e22373c7c70a62 0x4cc3db4a4785f2 0x278c172874b055e 0x292e0bb876a9493))))) (q (q (q (q (w 0x11e2524c2771492 0x293e0898a4d8786 0x21f44eb4a51884a 0x7562cf81d494a7) (w 0x1b4a52aca2b08d5 0x1a1429887c70a5e 0x15bc24784810a0a 0xbfc25087cd0f92)) (q (w 0x7544bc87c50f86 0xf4417446d38756 0x1b4e36987ca94af 0x172c372891f10fd) (w 0x197c3314a59923a 0x296252dc6df0cc7 0xb9252cc7cd0ade 0x296c2db4a5d8cbe))) (q (q (w 0x177c4e685a912da 0x1414340817114b2 0x15bc24784a30902 0x12843e681d50f92) (w 0x29663e287c305fe 0x109252dc8c708d1 0x10f406a8469120a 0x22f44f14a5f8796)) (q (w 0x1f2c3698a58917b 0x171c46384668da7 0x172a463c531069e 0x24744398a59941a) (w 0x15bc25184810b4e 0x1f340ea87c90f96 0x1b4c3e182ff0942 0x298e2d289cc94c3)))) (q (q (q (w 0x2982478c0d911e1 0xbfc24786d314c6 0x28ac23446d38f86 0x21cc515ca0b1206) (w 0x16742cd87bd0796 0x1efc251874b0902 0x1f243e182ff091e 0x1daa530c6d303aa)) (q (w 0x166c4e64a6393ea 0x1f0c17f848f14c2 0x277c17246d38da6 0x46c52d85ca939b) (w 0x145c2e34a618566 0x145e47f84670aaa 0xe9a532c2b90dcd 0x299e02c80030642))) (q (q (w 0x172c374855308d1 0x1ca408c8a5e94d3 0x297e38381810ed6 0x247c394811914a5) (w 0x5c41e081810ed6 0x29ae501874b142e 0xe4c174843b0845 0x27d40b580dd01c6)) (q (w 0x11b443d8a1b0bf2 0x175a536ca0b1206 0x79c2a14a6f858e 0x29ce293852d14e3) (w 0x1ca253ac9e30f5d 0x1bb40c0865f1312 0x122415c85cb0e0e 0x1ebc4c4c1710ade))))))) (q (q (q (q (q (q (w 0x14bc2ec891c8f5f 0x285c2a582a9114e 0x21fc32b86b905ca 0x16a43e2896d0a0a) (w 0x247c53587bd0b4a 0x12fc26183ab02e2 0x1f2c36987c305fe 0x29de297854a94d7)) (q (w 0x1a0c3e685f70ba6 0xc2429084230ade 0x14c451045218a0a 0x940c646838ade) (w 0xe5c023846c9443 0x35c2f482e90bc6 0x109428587bb019e 0x286c2b9854b142e))) (q (q (w 0x221435c89030ce6 0x1f0443f8a0b10f6 0xeac1e587870f72 0x1f342e9852f04ee) (w 0x23c613888f0819f 0x169c3e285210d75 0x1aee1d583cb10e6 0x28fc53cc5a70f69)) (q (w 0x15bc0674a7b91e2 0xfac34086bb14f6 0x100c21b87cb0da6 0x1ef41e584530e52) (w 0x1f0c17f8a6b088a 0x16e2067c1d50f92 0xaa44e646bb929e 0x26243e682770bae)))) (q (q (q (w 0x5c4501874b123e 0x114c2018729019e 0x1b4c3e182ff14d6 0x33e0ea87c90f96) (w 0x253e185830305d1 0x1b5417289870b71 0x29ae34388ef0cbe 0x133443b893512e1)) (q (w 0x277c52449358ade 0x1ed406989f49493 0x6043b587290b52 0x130c0b884bf0782) (w 0x32c5314a7b8da6 0x44c53d839d1372 0xbfc1eb847708f2 0x130c0b884bf0f86))) (q (q (w 0x29ac33149b98da6 0x11e41e184250d0e 0x35413b8a530226 0x229c0c0876b0e52) (w 0x5c43e182ff0782 0x12fc4dc87bd0cfa 0x12fc50b86d30986 0x149c3e346638da6)) (q (w 0x10401386148cfb 0x198c3e5447588ea 0x185648f80cf0f7e 0x27441548a4b1399) (w 0x11e413b8a490f9a 0x114c20187290cc7 0x1efc48f861507f2 0x1b4c3e182ff019e))))) (q (q (q (q (w 0x285c48740cf8f96 0x11144834615897e 0x1f0c17f80cf0c2a 0x122453040cf8da6) (w 0x292e29a88ca9373 0x21b613b82af10d9 0x12fa530c5310a95 0xf2c3de4a638782)) (q (w 0x272e4e585d294f7 0x3642144a7d8b12 0xf2c469872911d2 0x1ed43de8309142a) (w 0x16642ce859b0f8a 0x33c22886d30f76 0x1efc48f87c305fe 0x1b4c34581d50f92))) (q (q (w 0x1f0c17f80cf08a2 0x29fe1a384768d17 0x19cc21483950786 0x364469887b11d2) (w 0x1eec1848a150e52 0x1f1422884bf0756 0x1ef42ce87b50b32 0xd845394a158b36)) (q (w 0x12fc50b8a1494e7 0x1144369891f0d16 0x1a2e3e182ff019e 0x2856244811b14d1) (w 0x1a2a50bc30909ed 0x1b4c06784510c2a 0x11a230ac7c305fe 0x1852345c1190912)))) (q (q (q (w 0x247c4c446d38b9e 0x129c46b874b0f9a 0x1f243df86150f86 0x265447a4a6983aa) (w 0x2656508861491eb 0x17042b784890cdd 0x1214234466f8e96 0x4645058a6d1206)) (q (w 0x28461258592890b 0x1f2c5348995097d 0x7fc15146d38da6 0x1bcc43949958226) (w 0x1f1a534c7c30a4e 0x1ef41e58a69118e 0x1f2c0ea87c90ade 0x18541c0838d0902))) (q (q (w 0x1f1c1a78934918f 0x169426c87c50a4e 0x1f0c1c68381118e 0x1f2c30a81d50f92) (w 0x1f142d38872918f 0x10dc3de83cb0a42 0x148626283ab0f96 0x169426c86830cf9)) (q (w 0xeac1bf83890a42 0x17042c788c7098a 0xbe40ea87c90f86 0x148621b87cb0c2a) (w 0x1294262838911e9 0xbe40ea85210f9a 0x1b4c3df87bb0c2a 0x109412985588a43)))))) (q (q (q (q (q (w 0x27643da88e90d92 0x15bc51f85a711a6 0x1f2c0ea87c90796 0x1ca452087b48cfb) (w 0x19f43de844d0b52 0x7543e4856f086e 0x28442ec467d8f96 0x13141c486838ba6)) (q (w 0x148433e87cd094a 0x1efc30a82f903aa 0xd3c4ee45218da6 0x21ce00b830e8cfb) (w 0x2722463c5730c41 0xe5247ac6830802 0x15fa439c39710e6 0x27262da85bb046a))) (q (q (w 0xe52508c59f0f89 0xdb2520c37906ee 0x94c53c4a698706 0xddc28c4a6d8ab2) (w 0x29b42124a7986fa 0x1ab62f886ac94db 0x8924b7c56f12dd 0xa9c1528a81847a)) (q (w 0x2a1609782a49507 0x2a1e23d80b707c9 0xbe4248835d13de 0x2a2e1df87069513) (w 0x1ca44588a8d897e 0x1f2c06787c30cc6 0x133c1028a08951f 0xc2420985550ab2)))) (q (q (q (w 0x10f439489f7072a 0x15bc3c387c1086e 0x1d2c1598a5893ef 0x1f2c2b78481092a) (w 0x28fc53688849413 0x23a4364867313ee 0x11ec1a388d310f6 0x2a3c1e183e5016e)) (q (w 0x33c17a858f1412 0x1f242b787bd1512 0x33e28a87cb0f9a 0x271c1c88a030a41) (w 0x15bc4dc874b1406 0x1ef43df83cb0f9a 0xa2c2e549f78f96 0x240c47f855908d2))) (q (q (w 0x12044698a0b0d92 0x33c3df83cb13ee 0x1f343e4856f0f7a 0x15bc4b240cf8f96) (w 0x282c47f87cb0f92 0x1edc3e680cf0f8e 0xabc45082e4819f 0x16da450c7cb02e2)) (q (w 0x22844e349658a8a 0x22860ea85e10cbe 0x292a4fbca430f89 0x172c504c57b0af2) (w 0x282c47f8a438b9a 0x120424a874b0566 0x1e1c3dc87c11142 0xc8c3db87cd0f96))))) (q (q (q (q (w 0x17c2450c0cf03aa 0x1a7c522852f1156 0x167c4fb84cb09a2 0xe443c387c10a2a) (w 0x1edc3de87cd0f96 0x33c0ea82f30a9a 0x2a3e50588ff1142 0xd3c298828d08d5)) (q (w 0x1f3454787c70dce 0x240c45087bf0f6e 0x1882146ca0b0d62 0x2a3c3e385311156) (w 0x23fc3db87cb0f0e 0x1f0424182f11416 0x1f3414684870f72 0x75419188a10f7e))) (q (q (w 0x280c33740cf819e 0xa363de83cb0f96 0x108a337c0e305d1 0x5f448e47b78612) (w 0x228626284bf08b6 0x11dc23d813507c9 0x14c42e488a106fe 0x15bc2488a890f8e)) (q (w 0xbe43e587cd0f92 0xa343b548a18c2a 0xe4445087bf0a42 0x282c47f80cf0f9a) (w 0x12544f3428d8f92 0xf0c33145218902 0x28fc4ec872914da 0x23a425f843708ae)))) (q (q (q (w 0x198e2b788d30d92 0x15bc50588ff0a42 0x2e44ed45218f9a 0x1ef454585209143) (w 0x1ebc3e548ab8f92 0x271c24088688f5f 0xf2c2ac81ff0f5e 0xbd42c788ab0f7e)) (q (w 0x1b2406787bd051a 0x282c47f890311a6 0x1f2c3e687c90ade 0xa3633389d8819f) (w 0x197c3e5827714e9 0x115c39481710bc2 0x7543e689c7151a 0x247451b4667819e))) (q (q (w 0x115c39487af8e96 0x178432f87cb098e 0x199c24a80cf03aa 0x21a606781d51516) (w 0x225e38387af112d 0x197c3e5849510d2 0x2842434c6670bc2 0x1ca413b85bb0a0a)) (q (w 0x21ac3e5843708ae 0x131a455c1d511a6 0x33c0ea88ab1516 0x199c43484ab1406) (w 0x33c0ea82f505e6 0x199e54581d4819f 0x152a434ca03112d 0x1ca244bc3ad0a6a))))))))) (q (q (q (q (q (q (q (q (w 0x130c457844d1492 0x178432f88690f86 0x276e3e587cd019e 0xa3621b844d0519) (w 0x120424a891d14b1 0x1f343e4856f13b6 0x21a426149db8f96 0x33c2f0828d0cbe)) (q (w 0x21a63e587cd0f92 0x129c2d289791489 0x171c3e3891d0a5e 0x282c47f896f0b96) (w 0x15bc4ed88690902 0x1f343e583910f92 0x199c2634869819e 0x33c2d088688ccf))) (q (q (w 0xe2417c8682819f 0x271c262861510d3 0x279e1e58a2a93b7 0x17dc3e38a771489) (w 0xeac28286f703ba 0x169426387c512f2 0x1efc4f387bd0892 0x129425484930e96)) (q (w 0x1f0c4ed848111ae 0x1f2c3e480cf0722 0x221417888c693b7 0x23ec13b850b12be) (w 0x21fc3c387b90f82 0x1ca4463c8d310d6 0x2dc21b83e5089a 0xe2423b847b097e)))) (q (q (q (w 0x1f2406786830706 0xdcc17c89db0f96 0x257e523861491f7 0x11343948437118d) (w 0xdcc47d86d312be 0x276c3e587c90c2a 0x11ea463ca8d0da7 0x2405b88fb86da)) (q (w 0x27424afc9e107ca 0x294a508c56d0552 0x29ac3b580d514a2 0x1ca4067817104ee) (w 0x231c21b86d308ae 0x231e3de87cb13b6 0x280c3a584850ed5 0x1ef446387bf0796))) (q (q (w 0x1f2c3e487870f82 0x2a32463c9db02e2 0x1b4e36988c70892 0xf241e880d105d1) (w 0x464234846b02d2 0x1f040c0876b0e52 0x1a3c38381710f0e 0x1d2c3df887b0bf2)) (q (w 0x235c25484930646 0x1f0c4ed86d30902 0x199c369c7c9019e 0x35c31581ac8ccf) (w 0x13ec213869f04e2 0x141418484d10b76 0x14542cf87c513ee 0x23a4369854d0f96))))) (q (q (q (q (w 0x35e469886b135a 0x1ca406b81dd0f8d 0x10dc22484570f7a 0x12a43a584810cce) (w 0x7544e384930f7e 0xb9206bc0cf0da6 0x13ee44281dd930e 0x2a340ea462b84ee)) (q (w 0x197c31546678da6 0x10dc22b87290bc2 0x1b4c0ea87cb0cce 0x18ae06b8171019e) (w 0xf344fa866f08d5 0x1dac2428119078a 0x1e1c3e08a0b1206 0x12040b883230f96))) (q (q (w 0x124c3df84a90e96 0x1b4c0ea80d70c56 0x16843de40cf819e 0x1b42067c6d3019e) (w 0x126417f40d78be2 0xe345384485893a 0x73224cc5270a5a 0x1ef224ec61b0c5e)) (q (w 0x1664067461b8b36 0xf0c1a389828c57 0x10a2333c47908f6 0x2172369c3cf01ba) (w 0x11da42ec401070e 0xabc17248c7950e 0x261e09684789307 0x72c2bb82050aad)))) (q (q (q (w 0x1e1c3e086330be2 0x276e1ae89ec8c67 0x27b629c82c50bb1 0xa8415280b50449) (w 0xbd41a388c693ef 0x2a241848615072a 0x21ec339859b0f7a 0x12fc1d5862b0f8a)) (q (w 0x1552515c7bf019e 0x18cc1e186690aea 0x152c28d84770a0e 0x1ac41a383530696) (w 0x282c29186b90d92 0x1f14266887f11a6 0x1f243dc87c10c56 0x1f1c29884bf0756))) (q (q (w 0x18ae3df87cd1456 0x1b9415c85470b99 0x12641a3839510fe 0x1f342cd87bd0612) (w 0x25e424a874b0902 0x16643e2887b0ce6 0x18ce06787bf0c56 0x18962f486250395)) (q (w 0xaec15983530a36 0x1f0437385230a62 0x1d2c24087cd0f0e 0x133450586b1092a) (w 0x16643e287c90f8e 0x18cc06787bf0c56 0xaec2498a188577 0x2a2c30a45238f7e)))))) (q (q (q (q (q (w 0xaec24984bf0a46 0x1b242aa42bb8f7e 0xf0c4e9452391a6 0x3540b484250226) (w 0x224c26281710ed6 0x12442288437118e 0x286c2fc84590e52 0x1efc3e189b710f6)) (q (w 0x33c15d844b0f7a 0x18ae01d810e8577 0x18ce17a82f90c29 0x286c21480e50ed5) (w 0x1f143da830910f6 0xaec1e585990b3a 0x33c30d80cf0f92 0x186e1e48a568577))) (q (q (w 0x1b9e37c83cb0f6d 0x11da3c3c0d302d1 0xbfa3dbc38d0706 0xadc2f84387870e) (w 0x1f06032808e8f73 0x33e06785970575 0x285215dc3470df5 0xaec2334a158566)) (q (w 0x286647788c10846 0x29cc24c82f9118d 0x22441fc88c69457 0xe841998220946f) (w 0x29261fc8890948f 0x231a346c06f0d19 0xff44484a5186b2 0x29f417f4a53880e)))) (q (q (q (w 0x296605882a294af 0x1a0a515c3611455 0x2922535c2ff0a6e 0xc4c1d04a498802) (w 0x11ec05b847494db 0x16da23ac3611122 0x3940b64a7184a2 0x29de116821094eb)) (q (w 0x15f253ec3811361 0x4d423f4a8781ae 0x39437a4a8b87c2 0x2a3e18886d8951b) (w 0x16ea548c21f054d 0xaa451c48819102 0x2a4e19684f69473 0x261a54ac31d0751))) (q (q (w 0x16442064a978786 0x2a6e0e4851e9533 0x1f2a54ec3e1130d 0x44c3464a9f8b36) (w 0x2a862a284f68d1b 0x175c2e983890dc1 0x2a8e17c85408dc3 0xe9a346c87d0d19)) (q (w 0xf2c2124315862a 0xc6453d846c90fb 0x29ee1d283a7068e 0x24ca552c3cb0845) (w 0x1ef43b58aa781aa 0x2aae2b78a3e9553 0x1bc3b581771551 0x26d41998729074e))))) (q (q (q (q (w 0x131c51786151162 0x33c3dd863311b6 0x290a554c17f0f86 0xc6451f4aad8dca) (w 0x10dc3e5845b0ade 0xe9c19981d50f92 0x1eec3e1863311b6 0x1be44864aaf819e)) (q (w 0xc04557844b0f7a 0x1eec31988db074e 0x2802486c7c3019e 0x1f2a500c0d50796) (w 0x1ef4146c44b051a 0x1ef2557c4371402 0x1f240ea8449154e 0x1efc486806f155e))) (q (q (w 0xc04476490d8e52 0xd643de83a101aa 0x10dc3e189b70896 0x241421448ed8ed6) (w 0x1be45524aa788ce 0x1c1a37cc3a70602 0x2aac3e54aa99552 0x33c3dd844b0632)) (q (w 0x1a2c3b54319886e 0xf2c552867f1206 0x1adc18083190f7a 0x131c26284370956) (w 0x33c3dd863311b6 0x1d2c3e687bf0f86 0x169451f43199552 0x112c3e5856f0f96)))) (q (q (q (w 0x1daa33fc4370f9a 0x15bc3e58459121a 0x2864372891d0b96 0x10dc33f87bd0796) (w 0x33c3dd863311b6 0x1f343df84890f86 0xc640b88aa90e96 0x1f1c4b78a9e8cff)) (q (w 0x122450588ff0a4e 0x1a843a587cd0f7e 0xe04468854d12f2 0x19fc25f8aa90956) (w 0x1eec3e1863311b6 0x230c14a48d1819e 0x26242cc87ca9187 0x12ac1c082f30442))) (q (q (w 0x18cc46d867f097e 0xc6406787bb0f86 0x23443a587cd0f7e 0x163c29043199552) (w 0x18544db85218f96 0x1eec31988db0922 0x1ef42a687c3019e 0x19fe3e68319051a)) (q (w 0x1ca41d2806f11d9 0x236c4db845906b2 0x1f0c06787bb0c66 0xbcc3c448d182e2) (w 0x198c30a47898c66 0x23443e5858f0f12 0x18cc46d867f098a 0x15343e180cf0f76))))))) (q (q (q (q (q (q (w 0x1f3418c828d0f7a 0x1bc06586be851b 0xc441d383a11376 0x33c3dd863311b6) (w 0x124430a81710f86 0x25e45158a648b1f 0x12042a68aa90e96 0x236c26384bf0b1e)) (q (w 0x33c3dd87c30c66 0x198e3e68319051a 0x1ef433185990a41 0x1854263854d0b1e) (w 0x236c14684bf0922 0x33c3dd87c30c66 0x277c3d7428d8632 0x115422b87cb0e52))) (q (q (w 0x236c25584bf0633 0x1f0c06787bb0c66 0x1f240ea82f31552 0x2aa418c4521851a) (w 0xc6614687c903aa 0x12fc263858f0a41 0x1f0c31988db0632 0x1f222c7c0cf0f76)) (q (w 0x281a331c28d0b2e 0x167c53984cb09aa 0x1f2429081d505e6 0x33c3dd8633051a) (w 0x198c3e5858f0f7a 0x2aa43a587cd14ca 0x18cc46d84bf0902 0x33c3dd83190f86)))) (q (q (q (w 0x112c24888c6851b 0x28043b54319936e 0x1ca437c806f09ab 0x235c26281710f7a) (w 0x1f0c31988db051a 0x112c22c80cf0f76 0x29aa290c43708aa 0x5c426a458f91ae)) (q (w 0x115c3948437098a 0xe9c03784490f7a 0x1eec31988db0666 0x277226ac7c3019e) (w 0xf2c1a384d50902 0x112419987bd0742 0x1eec31988db0b1e 0x148414687c3019e))) (q (q (w 0x133450344d58f92 0xe9c53d83010f8a 0x33c3dd863311b6 0x4640b5806f0f86) (w 0x5c4501874b0ed6 0x18cc46d88d7098a 0xa343e180cf0f76 0x21ec34785e10772)) (q (w 0x1b62290c5210f96 0x148417986638666 0x18cc46d84d50f8e 0x1efc3e180cf0f76) (w 0x279c3de44d58f92 0x1f2424087bf0b36 0x135425f84a90e96 0x1eec3e1863311b6))))) (q (q (q (q (w 0x2952290c28d019e 0xe841a3887b0d1e 0x235c24087bf0622 0x135425f84a90e96) (w 0x1eec3e1863311b6 0x1ef233fc28d019e 0x14843e5867f14be 0x1f2424084c70f7e)) (q (w 0x135425f84a90e96 0x1eec3e1863311b6 0x22aa26ac28d019e 0x148626a81d508aa) (w 0xee42d187490f69 0x131c0b887bf0bc2 0xa3425f84a90e96 0x135429085a10f7a))) (q (q (w 0x1eec3e1863311b6 0x164c4e844d5819e 0x1a0c2a081a103d6 0xe8a290c493136e) (w 0x231c23b842b0d1a 0x12fc290835911b2 0x124c23a84c502e2 0x18cc46d828d09aa)) (q (w 0xe8e06787bb0f86 0x16e451c856d13a1 0x1844307886b0cae 0x11d40b6876a88eb) (w 0x168c3da896d01b2 0x1f2c2628171086e 0x1ca422a84490f7a 0xccc1d3806f08ae)))) (q (q (q (w 0x124c25f83a303aa 0x18cc46d828d09aa 0x33e3e180cf0f76 0x131c262845511ad) (w 0xa361d989b683ab 0xa921d1c38500d5 0x9dc3f1447583ae 0x14860ec82a689ab)) (q (w 0x7e2319c2b90fc9 0x142c525467f838e 0x47409085ee8d1b 0x9d415b82e48d7f) (w 0xb9411a85ca8df3 0x48c2f64729856e 0x128c17f4749823e 0x1e2625f874b894e))) (q (q (w 0x1ebe155827305c9 0xa9a3dac35b10cd 0x1e323ddc2a5047a 0x1c3ed800d0016) (w 0x1f1616385d88f87 0xa923e3c07b03f5 0x2041d447cb83b2 0x22ae1fc83e290cf)) (q (w 0x28da468c23d0bad 0x2dc23b48ed86c2 0xfe423c490d88f6 0x15ac2d5491d8802) (w 0xdfc1b7496d89ae 0x11b448284229313 0x14a41c1836a920b 0x1f6c3e149dd8a5a)))))) (q (q (q (q (q (w 0x277e1dd84c48f87 0x22c24f3c21f0545 0x1fc0fd4a01945e 0x55405481589407) (w 0x28660e081bc940f 0xa8251cc1b503e9 0x1aa51fc2a5016a 0x29560a8815303d2)) (q (w 0x297e08c84b102d5 0x164a532c31305fd 0x7da535c55f07fa 0x126c23c4a7b8352) (w 0x1ac44b18666953f 0x2aa610485568ccf 0x15524a5c94b0a95 0x904112441f883e))) (q (q (w 0x2abe0d481fa9557 0xe1a558c0b10321 0xcc423f847b07f6 0x26264c483a6870f) (w 0x9b4471c8e305c9 0x16da559c5df055a 0x75c5414ab590d6 0x2ae60ed81f8956f)) (q (w 0x238a55dc1b703f5 0x7f2471c5df12d2 0x2aca55ec18f031a 0xe342a14ab382f2) (w 0x2b0618084fc957f 0xe1e1d483870749 0x13e2561c4cd0aa9 0x258c2ac4ac58a06)))) (q (q (q (w 0x2b261048256958f 0x150a565c9550b6d 0x15bc2db4acd83d6 0xf941fd847a959f) (w 0x1722569ca3b15a3 0x9dc3994ad592aa 0x804158829095af 0x14ec2ec42b185ae)) (q (w 0x2b6618988d685af 0x2b6e261828d0989 0xc8211ec23d044d 0x13342ab4add8666) (w 0x14a41c1852c95bf 0x2b8e48780ce95c3 0x12aa572c0e50849 0x51e25f84c7028e))) (q (q (w 0x2b842948acd0549 0xabc4d285e0959b 0x72c2f68630934b 0x2c003869495cf) (w 0x6340fa4ae9907a 0x2bae0058007031e 0x7e40fa80551441 0x2baa576ca3f1443)) (q (w 0x2bb41524aeb801a 0x2bac577c1cf15db 0xb543114af18ef6 0x11c41fd83e68c47) (w 0x1c005865495e7 0x2bd63bd800d0ef6 0x2bd40e7825f03e9 0x2b542db4af78ede))))) (q (q (q (q (w 0x247c1688af695ab 0x2bde311827d04f6 0x2ad637585051569 0x2be6298850515a9) (w 0x11fa57bc2d515ed 0x1bcc4ee4afb8172 0x6fe0df81f495fb 0xf8a57fc2c513ed)) (q (w 0x18fc2c943e387f6 0x17541c685408c7f 0x79c2a04b018bae 0x74429c85289607) (w 0x73c4cc82a48a73 0x164631f85909333 0x69e2f8869f034d 0xa9a31fc34f0729))) (q (q (w 0x274c1b64b0583e2 0xfec53149d388fe 0x298e17a82f907f2 0x12aa583c9a7101d) (w 0x1f4a584c4c30b9e 0x13343ee4b0b8612 0x2541c5806c961b 0xd2433a408f811e)) (q (w 0x7644ee438b86a2 0x2c3e0ec852c93bb 0x12ae17982f50955 0x764588c59f09ad) (w 0x279c05b8a3f0ad6 0x2c56298877e9627 0x120458bc4370985 0x1f1a58dc5b91633)))) (q (q (q (w 0x63c57a8b1d8366 0x63258fc1cf03ae 0x7e40fa807b00ee 0x22bc3bb4b1f963e) (w 0x2c863bd84810912 0x2c8e03d80770ca9 0x6cc592c07b03e5 0xef41df82fe964f)) (q (w 0x2676011899c9653 0x7ac0cd81a115e1 0x2cae3bd86f295e3 0x152c11983791315) (w 0x11ea4c5c5c90b8e 0x422596c3670262 0x19cc1cb4b2f807a 0x2cc6257834f10f6))) (q (q (w 0x11aa599c05d0271 0x4cc23c4b35869e 0x107e20f84f6966f 0x23c2443c531110d) (w 0x18d42f448f1887a 0xeec03f83a48c6b 0x133444686f69673 0x1fdc21e872c911b)) (q (w 0x1cac2d487329677 0x1f8c21e872a967b 0xcee19d8512967f 0x144e17a82f90781) (w 0x7d25a0c34f10a5 0x6c457a405780ae 0x12842a085dc9687 0xcf401f45dd85f2)))))))) (q (q (q (q (q (q (q (w 0x15e02b81fa968b 0x217a0e0c1c103f5 0x1e1a42fc2f306de 0x85c151478782e6) (w 0xa940eb8ab0968f 0xb4c3ea4b498546 0x2d36029806c9697 0x131a5a7c495115d)) (q (w 0x139c3784b51936a 0x1bce27386f28de3 0x22fa26cc4e709b1 0x2dc5794b53881e) (w 0xe8e02983a295e7 0x1eaa519c4b11465 0x12d457247ab801a 0x21f6256887c95cb))) (q (q (w 0x77a4f4c4af13d1 0x12c434541df895e 0x289e2578a268d17 0x1b4a44fc4b1113d) (w 0xb443d746d3896a 0x29d625a8a748f5f 0x1b9a35bc2f90d6d 0x61c57346e7895e)) (q (w 0x279617989e495cf 0x2412525c4e31495 0x12b45534905895a 0x1a36270868c954f) (w 0x2692504c4e31411 0x138428449a585a2 0xc6622883188a13 0x227a382c4b70e09)))) (q (q (q (w 0x12b455242d985b2 0x29d616d8a74913f 0x2ada10fc21f1625 0x12bc33e4aa58012) (w 0x179c2ff80748cfb 0x174239836e80eb 0xc002813886df 0x2ade1b08b388bff)) (q (w 0x13e24a2c9450ff1 0xd841c34b13899a 0x2d5e00e81ac96ab 0x149402f81e703c5) (w 0x2d6634f84d083c7 0x2d6e40983091099 0x8c13285a30479 0xd1c482423d800a))) (q (q (w 0x2162482c3a50602 0x6b25aec84d0a0a 0x1ab428641ad8c4e 0x20c04086548a1b) (w 0x1ab615986508c4f 0x2d7e2948ae10a85 0x2d86424850510a9 0x2d8e423850510a1)) (q (w 0x1c005800d0d31 0x15bc4114b659082 0xd3c28f4b67903e 0x2dae057813a96d3) (w 0x15525b6c07f0121 0x124c2ec4b6f8796 0x21c643885b696e3 0x210441e856f1089))))) (q (q (q (q (w 0x23242b78ae896e7 0x1c005800d0d32 0x8543d548c996e6 0x194e0ca865295d3) (w 0x1f845bac56f0fc5 0x2de6362878096ef 0x4d44c980b90545 0x2c46588856a96f7)) (q (w 0x28fc152805d0275 0x2dfe59f87d496fb 0x1dd43be892b142d 0x2e0628285b6942f) (w 0x2bee09a8afb0545 0x1f7a54ac0831529 0x2e0e29785311202 0xe9a5c2c1d915d9))) (q (q (w 0xae44a04b87805a 0x19540db891e9713 0x168c2ce8b789717 0x28ee1b38a3a96f3) (w 0xa9c15282c315d1 0x2bc45958528971b 0x2bc6168876f03b2 0x1952595c07b0ca9)) (q (w 0x8c0578b8f80aa 0x15541f6898a9723 0x1ae437285b50b6e 0x1acc357886b0d92) (w 0x1dc449585050a36 0x1dfc29887790ece 0x16745bc87830f02 0x141427c4b938f0a)))) (q (q (q (w 0x1dcc5018700972b 0x1ecc4308505142e 0x27e43be82d10ede 0x1df412f8267123e) (w 0x1dd421e85a30b4e 0x1e0c57b87250b52 0x175212fc6230b3a 0x10f443e45918b22)) (q (w 0x285e1628af493f3 0x2c042c88aa30b25 0x188a57bc2471547 0x296c3284b978b3a) (w 0x285a52dc5df0912 0xf2c52d87850582 0x168c3ba81b10f02 0x16a413287450eee))) (q (q (w 0x44c057812b026a 0x97c51f82a70552 0x188c10d8b970f06 0x296a50bc2d10ede) (w 0x285c48f4a5b8796 0x1dbc0978b8a942f 0x2e2a5ccc62305a2 0x1e1452d8777026e)) (q (w 0x44c1548b970f06 0x16a43ba85a30f02 0xa9c5cc87450c46 0x296e50b82d10ede) (w 0x247c16082c51685 0x188c168876f14b6 0x2d0e0118b8e94b7 0x9945a181fd123d)))))) (q (q (q (q (q (w 0x285c311825f14b6 0x296e168876f054e 0x7d25a1c97f0c2d 0x1dec1628ae90362) (w 0xb443b78a5b0c46 0x1b2c3538b949717 0x1df4578892b0aae 0x6a40d881b915d2)) (q (w 0x1dec5c586c503ea 0x1e040ff8b970f06 0x1dbc3118a5b043a 0x155a365c91f05a2) (w 0x18640d64a5b92c6 0x285c510891e95e3 0xb443b786cb054a 0xd1c23f87768d97))) (q (q (w 0x71c5518b92942f 0xb443b781d9039e 0x169c3be859d0d96 0x1dbc31182150c46) (w 0x2e441324b8b85a2 0x1b2c311825f03e2 0x258c5b78776971f 0x13e432a86a3026a)) (q (w 0x75c31181a9036e 0x7ec168876f0d96 0x2e4c2828b010ada 0x71c5c582a3171e) (w 0x16743c18781039e 0x1df449585a90eea 0x247c0ec86230b4e 0x2e2e36582d10ede)))) (q (q (q (w 0x97c0db899d04c9 0x2e2c14c891f0c46 0x2e3e168876f0d96 0x264c47789f90eed) (w 0x1aec2dc84810daa 0x2e4a35dc78516f2 0x71c0d88af50582 0xb443b781d9039e)) (q (w 0x1dba5c9c6230d96 0x1e0c21e82d10d76 0x11fa35dc6230b3a 0x285c28f4b97868e) (w 0x71c47786af13f2 0xbc0e248ef8d96 0x180436a80ff0b76 0x1d1457a817911de))) (q (q (w 0x10f435d82c70582 0x2cc074872504ee 0x1e0c5c982650196 0x73c311825f0b3a) (w 0xa6415487810efe 0x2e3c32a8b8b053a 0x247c0ec892b03ae 0xbe36582d10ede)) (q (w 0x1dd401785a70ef9 0x188c2d186230b52 0x7165068650805f 0x288212fc92b1729) (w 0xc243b946bb826a 0x1a3421d85b48d97 0x82412c48ef9496 0x283616082a2923f))))) (q (q (q (q (w 0x285e43d86730735 0x2e2e39984b50e49 0x1c9425a85a50e65 0x71c4a38650971f) (w 0x1cb415182a70552 0x166c3a0856f116e 0xd8c0118ab1167a 0xe9c1a389bb08e6)) (q (w 0x125439184810742 0x133420784930e86 0x2e3c39d85a10e7e 0x2e2c18889cf0e7a) (w 0x124439c848f05fe 0x1cd42588724916f 0x1bf245bc8b7128f 0x1c9245bc8b70776))) (q (q (w 0x22de45b8731096e 0x3400580070d35 0x73c51f469b9072 0x34003818e9377) (w 0x2c0038792971f 0x1d5a3c9c809001a 0x5ac16c8b93822e 0x2e662668828972b)) (q (w 0x1cca5c9c1251725 0x3a5cdc0e501a6 0x2e76005800d000e 0x1d12564c2d11591) (w 0x1dca5cfc11b024a 0x1d3a5d0c4af0962 0x3543ea4ba38232 0x19925d2cb9b0e56)))) (q (q (q (w 0x20d4005800d000e 0x1fa407287ce8ccb 0x1bda5d3c5a10b46 0x39412d4ba985a2) (w 0x2eb608b87869757 0x192247bc0e511ed 0x5dc172464985a2 0x1340e64baf84da)) (q (w 0x2ec616882910526 0x18821c7c38f0a85 0x63a5d9c4e5046a 0xba5dac0eb01de) (w 0x13cc5644bb785aa 0x178436a86430b6e 0x1922279c2d110fe 0x2ee63ba88df022e))) (q (q (w 0xe5c184834f108d 0x5dc3be4bbb8732 0x100c22d4bbd8e76 0x2f061848398977f) (w 0x24a461c8c308d5 0x6cc0fd4bc383da 0x2f1e3218864978b 0x2f2645f8a2b11bd)) (q (w 0xbc25e5c4370981 0x14742dd83750656 0x1e9c35a886b0af2 0xcae29886f711a6) (w 0x69a1b3c3670a59 0x2d1a0d3c56f0af6 0x8245d84b478256 0x640d74bb19116))))))) (q (q (q (q (q (q (w 0x117c1f78676979b 0x83e31a820e88bf 0x264a31ac2751495 0x2d5c27c467787c2) (w 0x152a5abc50513fa 0x290c3348bcf86f2 0x15e419385f11412 0x27f42db85bb0af6)) (q (w 0x17dc35388ff10d6 0xabc5d48a0b11a6 0x25942e44bd18a0a 0x17a430f81ae92cb) (w 0x2d5a5e9c019035f 0x2d5e2f488610c3e 0x24b25eac07f11bd 0x1ad428d492d80ee))) (q (q (w 0x2f6604081f897af 0x7ea5edc3611219 0xd840134bdd8106 0x2f8609085e297bf) (w 0xb442f88b5917a1 0x2d9c58d865097a3 0x207c2e0882111fa 0x2f4410089a49637)) (q (w 0x23f44f88b1a97c7 0x195c08b864693e3 0x5c40be82e50eaa 0xb4440c88b1098e) (w 0x205c3fd8be28c8f 0x23f40e387d50f2a 0x2f8e59c87109637 0x237c45f8be586c2)))) (q (q (q (w 0x254440e8b1b17cf 0x2c6e2cb854d1106 0x17044bc8bc90bc1 0x16644f84be985a2) (w 0x1b9415782d117d2 0x222c2fd886b0cae 0x207c10482910c96 0x1f54168881d1636)) (q (w 0x2ea258dc1c7055e 0x22ba5f4c53117ae 0x20543aa8beb82fa 0xcac3104bed8902) (w 0x2b542bd82d1110e 0x19a2195c531055e 0x1afc28e854b06ea 0x19740d586af0bee))) (q (q (w 0x2ebc471896b0cae 0xc8c3998ba502ee 0x236c4f282ff0c8e 0xcac46f88bf07b2) (w 0x14c42828ad50af2 0x1e5440c88170ff6 0xb4415787750faa 0x15ac2b68af88657)) (q (w 0x220c26b88fd0656 0x15342cf859712a2 0x2c6c28a81c7055e 0x5842f0432b8fd2) (w 0xb4447e891f05ca 0x5863ea881f055e 0x24340be805b0271 0x22fc1a38adb08f6))))) (q (q (q (q (w 0x269428e848111be 0x1ad440c85311282 0xa4444586e50c9a 0x1fa40e382af05a2) (w 0x195c5d7873302c2 0x192c44585fb1176 0xcac40f82090522 0x1f5416881c71636)) (q (w 0x5863ba87e9055e 0x16da195c0831169 0x21fc5e886d50af6 0x23f45f3850505a2) (w 0x1fec2cb89511106 0x153440e8795102e 0x17b43188bb08af3 0xa4c00c80db009a))) (q (q (w 0x222c12b891f0522 0x191e10482d10c76 0x192e48f81650525 0xb4431d888b10fe) (w 0x193640f8209055e 0x1afe46f8361117d 0x17044108b6712c9 0xeec26348e3855e)) (q (w 0x19240ad889892d7 0x11644b588df15b7 0x1ccc0b8871111c6 0x1b543728baf05ca) (w 0x1e543fd86470cae 0x8243ba82af05a2 0xb92323c7d5103e 0x193432b8bc915b6)))) (q (q (q (w 0x1dd415785c105a2 0x25e43ea881f0412 0x45c5f685cc91c7 0x19243728113024a) (w 0x9b439986bf10fe 0x14a4296852f11c6 0xabc168881912f2 0x207c104881d0eea)) (q (w 0x23f432348e38faa 0x15e62bc88e30b32 0x291c44a83630655 0x20644f282ff0666) (w 0x12fc2378be28c8f 0xf841ec88db0c8e 0x141456a856d1622 0xabc40c88210a62))) (q (q (w 0x22fc2cb881b0a2a 0x28044b548e391be 0x130c2518b289403 0x28bc4588ad5898e) (w 0x5d4388875515b7 0xb943998af982e2 0x21fc588c657175e 0xabc168881911c6)) (q (w 0x165c47e48e38eea 0x238e3ea88e31637 0x1c425d8c96b0e21 0x167c4714bd18776) (w 0x193458848e38af2 0x193615782d11032 0x6542ba867907a5 0x47409285570ab6)))))) (q (q (q (q (w 0xb44505864912c6 0x6043884195855e 0x11645e884c70cf3 0x9b4399819511be) (w 0x133432688fd04d2 0x1dd43ca88171036 0x6563ea881f0412 0x226432b815b05c9)) (q (w 0x1936168887f0c92 0xb4431d888b0c95 0x11645d8464b8412 0xb944f8873302e2) (w 0x195c36a86e5175e 0xb4432688df0c96 0x207c1048775055e 0x166447e464b8faa))) (q (q (w 0x238c0ca864b13e3 0x5863f481610af2 0x5dc399881915f1 0x22fc0928648832b) (w 0x19fa2bcc775102a 0xb440b5829500de 0x238e1d989e48cff 0x27961dc85fb0cfd)) (q (w 0x294617c849114a1 0x29ee12e806f14f5 0x2eba57cc17b0e21 0x1ccc5d2826d1322) (w 0x2b6c38849918faa 0x3842f14b119032 0x2f4616889909763 0x7fc33c8be3855e)))) (q (w 0x2f9e3f4877502c2 0xb925f6c3b31161 0x222c58dc6571636 0x2c443aa81170526) (w 0xabc0b081ff05a2 0x6545f387e90eea 0x7fc3f48be30eea 0x588c77502c2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(15,62871522074282909435568268),(19,114363102478471),(23,516126),(32,114363102093451),(43,11745411211),(58,23576488605835282509545478),(71,51989713904173907562283144),(103,11677712446),(107,205065629892642),(163,76170370389031857075880091),(167,121508719665298),(176,64684394357931081261359190),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,117653515804703),(203,92918531571846),(204,99515601338502),(211,37783396502000237628121122),(214,215507903242246),(215,3763586179589405425670),(222,1035927981128999046),(223,101716571013289),(224,128104850071694),(226,37783396492988639789695036),(229,163831125205002),(230,163834346430474),(234,1139547610224918688),(238,96723400612527874622554144),(239,100949254004974105169363023),(240,1053937981860438154),(241,130305752514731),(259,247607957310063223078268256262),(263,30225285555901250278801426),(264,4206308038458818846738),(265,11289920815357093109778),(271,9003105586046356021395),(272,8486466158589753508040),(273,1089973376620331187),(274,1089971177462849682),(275,1089973376486105234),(276,1089973376620322962),(286,57128607994349596349423751),(303,108207790133549826729885726),(316,9150125523854927757336),(326,1121521666105155791),(327,7505387856700126030729720984199195),(344,11585118260682304167978),(349,114363101438023),(363,1139531665762648237),(364,10551947470165694996494),(372,2028466290842674116885172300431366),(376,14942313105852063088706),(391,12027736550504451858438),(394,936862535436583047),(396,9187568545176204550346),(405,64685169089639385337512022),(413,136355079921832),(427,12175256455500821782538),(435,1058470171944239243),(439,1053963822531436699),(451,8412701699742960402574),(453,2028466291749516073564784185065478),(455,138554371309709),(465,111611974123661),(472,30226244908204568443682882),(474,1026937277300465809),(476,3547423),(489,12470404365078758055954),(490,12470512453668838203410),(497,995415378779332754),(524,309521584070567438007828676663),(525,136903963369680),(527,35063091988392191936053318),(547,68916704763853643288092819),(551,9335034373986998501454),(559,2028476197083329784508317662986258),(570,846779546028163211),(578,1026942225773822109),(588,1135036313882042570),(589,1139536064883155144),(590,3911160132179350274058),(597,1135028616763613340),(615,194620672491619),(616,194621209395299),(617,16242262243),(618,1116992766971658265),(619,15705358563),(620,1859799),(621,136355885326525),(633,2454458798891384118629211058929719),(637,6490997537323797552339409334370336),(644,299613227610234533880162320418),(646,36271648864116496652468258),(648,136355080093864),(649,117112015798416),(651,567652471836953652352421959925243681923154),(656,1058448728716075162),(657,4280162592940142247998),(661,3468402267056396288026),(668,1139539913509036205),(670,138554371817676),(671,138554371817644),(672,130307833036972),(673,138554371571884),(700,8043744233740648800306),(702,13724918087124272185396),(703,13724936101522781667380),(704,13724936103172250435636),(711,76473708765686172980248776),(712,9335169527061367193780),(713,1117027414004367540),(714,10551929453568162258970),(743,14497194144),(750,9335151508263267696812),(752,28991799358),(753,14351864145614343323654),(754,8486466158039661658246),(755,14647012050793696149510),(756,213311967100962),(757,34458075469069042502090770),(758,14942159955973048975366),(759,15089733908562725388294),(760,224856839192610),(761,8053899350),(762,15532964688485360787494),(763,3481969),(764,3514655),(765,3547451),(766,1117021357562339383),(767,102265051635847),(769,3547417),(772,3318043),(773,3514653),(774,3547421),(775,3383583),(777,396364600662482975),(778,13691846830),(779,1058448728514674830),(780,216060746170402),(781,2332724719933924086383570313297926),(782,3187043),(783,3186983),(784,222108060123170),(785,1491007),(786,3689610052110486093834),(787,932341339932188702),(789,65288783422205408773849233),(790,14647165200672710262850),(793,1135007165749575709),(794,309521583849156961281545543714),(795,963869287847886934),(796,11326598117525976858630),(797,3383607),(799,100949253964441708053258310),(801,3547447),(802,14315123807345938333762),(803,38219747263850193465368069184699908182),(804,423371354281492506),(805,73147908112872470187827256),(806,28411970635975798783623199),(808,14020088512500852293692),(809,174279304314914),(810,80273610948638),(815,3547457),(816,3285347),(817,70730204205267426326708425),(818,1035926881885814886),(819,1032518465439651539981880352866),(820,15052993570294320398402),(823,136128068501605072126751667825461470355474),(824,3481935),(825,3514703),(826,2028466291749516060052333485178886),(827,1094495670428459155),(828,117658549952598),(830,3948017612972844769342),(831,6369384770143068616910978374950938),(832,14295892128),(833,9335169527061367455956),(834,4612208495364770857040),(837,12765709898993713274909),(838,309521583849251543470790049826),(839,3514715),(840,247616118703174372530829410332),(842,1089951383434608754),(843,702641815480746012),(844,1116972981198831736),(845,1053941280395296874),(848,15906570445),(850,1139544861982884040),(851,3481959),(852,3468267142023601274906),(854,114852565094406981989916701),(855,3383659),(856,3416427),(858,3481963),(859,113813212414112),(861,986391134476779675),(863,129206979223647),(864,86441553801710807428620317),(866,1135043453391888414),(867,16711041110),(868,3449203),(869,927798153926205470),(873,12618090908207934595091),(876,8634058125577939419334),(877,1135043461982617785),(880,1139544861848600785),(881,122408203798455938494070850),(883,34760417753075723381891134),(884,94905288935628472513347613),(887,1117027414004408500),(888,2040035),(889,1859767),(890,10551947470165694996502),(891,28454928446),(892,11806479223652149010464),(893,114363102478407),(898,225331384312137681361747558431),(916,114859759342597480827494432),(932,122407096840658888262115334),(933,125359158263965),(948,1693419988130267197),(963,708130114515642441191771029529),(964,1026939476256555165),(966,819735405792378934),(969,927840490828922958),(971,1135006073687965820),(973,981864992377716826),(975,7822338331537795268742),(977,114861825377949682840207464),(979,37783396497499936804028478),(981,1026919683100868776),(983,1441184319908610073),(985,129205167055014),(986,1058459725644292241),(987,130306826453197),(988,1842040973782655010),(989,102816485294234),(992,6383294111765278867592),(993,819754099772031030),(994,1139540462862295197),(995,96218408689799),(997,1058449279075868826),(1069,196819561537571),(1070,125359158403281),(1071,8634058125027780444298),(1072,3383655),(1073,2629919),(1074,1396182408629731366),(1075,932356186829086859),(1076,9335169527060293624013),(1077,3449209),(1078,309521584107429387213960642585),(1079,4464575988282283245624),(1080,4464634542775094345784),(1081,6775131975356348764950071230414920),(1082,13892706439),(1083,1693419988130259032),(1084,8486484160886587252763),(1085,28723363902),(1086,12618090910408166268950),(1087,27716730942),(1088,4464580491881910616120),(1089,8053997654),(1090,4464634535077439062072),(1091,4612167960768430080062),(1092,4464634540025912688710),(1093,3383611),(1094,34760565381074805980643366),(1095,4464634540025644253246),(1096,1058466873409683663),(1097,1026940026280878283),(1098,8412692695292820635790),(1099,1657393389329047629),(1100,3468267139824309649430),(1101,792347517355601882278124781600),(1102,129204092354590),(1103,12618090910408166268998),(1104,1053958323832209555),(1105,1094477525801844870),(1106,113812742217870),(1107,118761551675549),(1108,11806195462790361382941),(1109,981904030141407378),(1110,2629947),(1111,1026941676017680538),(1112,125358889861273),(1113,1139513522008596634),(1114,963850593868234838),(1115,121506236194840),(1116,55314591967526261657600136),(1117,3449143),(1118,14056981968208718463005),(1119,14631485535),(1120,3383643),(1121,1906774311216278323433512003518490),(1122,3416379),(1123,8929215044004330766538),(1124,76171477310752275358351477),(1125,30226244885683271100694562),(1126,1026942225773895887),(1127,1139536064547512480),(1128,1139544860908757171),(1129,28186492990),(1130,1139536063943147673),(1131,139103523545288),(1132,1139531116141191322),(1133,125358554357967),(1134,138552827412575),(1135,14362984543),(1136,2629943),(1137,1035948325181448397),(1138,2810167),(1139,16980418780),(1140,3449175),(1141,2810143),(1142,73148683047312037668110543),(1143,62476251402708054862894843431422951458),(1144,36574286111353832382849049),(1145,2547999),(1146,9335169527061367455961),(1147,86743637570071885569638431),(1148,963870386218524806),(1149,70730278001249820706291850),(1150,1117010367546572857),(1151,3416445),(1152,1062978718233223343),(1153,3416411),(1154,4219253764885110406635521900691482),(1155,14362722399),(1156,15369683039),(1157,68916594074383651178070176),(1158,120960977551507),(1159,13825851487),(1160,990912328639307915),(1161,1040432130981970062),(1162,8929260079443331440723),(1163,138548934582331),(1164,1035930179346415677),(1165,1089973374874959933),(1166,120411087610010),(1167,93695994050526330485137430),(1168,136354072559711),(1169,1612355193964904486),(1170,136353267253343),(1171,136353804124255),(1172,1053905541636317214),(1173,1089999759597133854),(1174,102816082436235),(1175,113812004266123),(1176,1035930179346415643),(1177,3468267126628559273998),(1178,37783396492995787353686090),(1179,37783396456964790304768056),(1180,1040445877024571527),(1181,972895730300797011),(1182,3383667),(1183,113811198697502),(1184,1711436585058926652),(1185,37783211921947516931080224),(1186,5111627768877078357285844914798621),(1187,119856968753176),(1188,1715930838837510218),(1189,203966655561808),(1190,3039543),(1191,2028466291749552967052931537059858),(1192,7651246166),(1193,102816753819802),(1194,3121529),(1195,102816082665614),(1196,11843088951487737774106),(1197,2028448957264014187361744988487686),(1198,30225580694789332557447174),(1199,599233709292125307270466224332),(1200,13651153631026661179442),(1201,3416435),(1202,114861825377949682839814200),(1203,1562817797355700284),(1204,136349642858551),(1205,118761148645521),(1206,614092012594657280801826586802),(1207,14020088512500852416604),(1208,1630371791766306890),(1209,986402131606552718),(1210,94904920018759747295854618),(1211,1117005962520502327),(1212,16242229475),(1213,3121467),(1214,129207784136843),(1215,129207784038539),(1216,1693419987257720888),(1217,11806479191216354689056),(1218,129205167054990),(1219,990912328638898323),(1220,70730204160228680669446282),(1221,4237642504136466479389822913818292476390613026),(1222,986406529451647123),(1223,1135011022027186332),(1224,529893348547132765348819255327),(1225,990912328639144083),(1226,103366642786331),(1227,130303873360014),(1228,842269349196808334),(1229,1139531663749259406),(1230,11745288327),(1231,94904919870141509616984090),(1232,1103514963975757970),(1233,65977879126102),(1234,563001634427650090),(1235,9298086821201158496334),(1236,1026941126060925088),(1237,13872496536164938219545),(1238,3449191),(1239,125359158419656),(1240,1026942225639637192),(1241,1103507267595632840),(1242,125358889951436),(1243,136904500256972),(1244,37783211930970660580843549),(1245,846779546028318867),(1246,1693488158186733624),(1247,37782916841616125345742908),(1248,1914089222441615402),(1249,1117010369090683032),(1250,1094477526070542490),(1251,14765596832),(1252,931043344219167655751412547668),(1253,1139544861848600780),(1254,423372453860278304),(1255,1058466322915647686),(1256,139104597270716),(1257,8634062630277010899082),(1258,851278746333962378),(1259,86441406115155582617075737),(1260,37783396492988639521259576),(1261,1139539913509396685),(1262,71032730812578761746538634),(1263,120960171901073),(1264,8634067138824709456076),(1265,11806479191216153165853),(1266,1072108967994005592361813663770),(1267,1094478076094660755),(1268,104576031414278396255133725),(1269,86441664356061815668711446),(1270,1139539913106481325),(1271,129207314825421),(1272,1040449173881274425),(1273,9335151508263737663692),(1274,3468267126628559306774),(1275,8929070911221921120426),(1276,103367622207080622914215958),(1277,10588710352276196573206),(1278,1612355193965133894),(1279,1396146674501828630),(1280,8412647630705888796817),(1281,113811198886033),(1282,1896081970489475142),(1283,8117414157133615882380),(1284,37783396502004084039499810),(1285,27918057534),(1286,1139513522210095258),(1287,4612208495364099768382),(1288,139102918713405),(1289,113811131588747),(1290,63145348290970495287153816260730904605),(1291,3468343710914586329102),(1292,1049465169229701254),(1293,3514711),(1294,3468267141473241481242),(1295,36574286174413574424428624),(1296,96218677207186),(1297,15975443351874511831069),(1298,16617114724944771795730637837180223498),(1299,104576695564619044209549341),(1300,202324166148200),(1301,76171255918323485374070991),(1302,120960238985361),(1303,13758603409),(1304,11806479191216153141273),(1305,12765561280205473407007),(1306,12507189738243388162054),(1307,599234011523580212577161568458),(1308,127005338452137),(1309,1058466323049701515),(1310,93694961032856553415655455),(1311,103366643761299),(1312,12322848430735546228806),(1313,7707625170971151912696707281289250),(1314,8707921672962785788108),(1315,8486479672687237652682),(1316,1058466323519676623),(1317,37782953631507185939152930),(1318,120960977158227),(1319,120960976576539),(1320,1089991520709894349),(1321,1103511116020621519),(1322,544755278406032920444406988938),(1323,76473745623141674552754376),(1324,846779544618852499),(1325,1878064824006230066),(1326,1950092727538876448),(1327,86441553689108172293513230),(1328,1657393389530579024),(1329,117112150016144),(1330,8523422699330979070151),(1331,69521130771167260804972683),(1332,1067481768373346442),(1333,136355885244596),(1334,1040445877025063113),(1335,1139544860908806301),(1336,113643491678315715204898855),(1337,9298217483321558556876),(1338,10551929453568162258958),(1339,4206308040108220506130),(1340,1630361895557636173),(1341,767575721133716148941920321551),(1342,1026942225639629000),(1343,120960977616971),(1344,1089975025887764626),(1345,8929066404872709161106),(1346,846779545692643467),(1347,36272091640017462015459362),(1348,1090000317138518221),(1349,1094495119531794579),(1350,86441553801713007995387935),(1351,70730204196260227071967433),(1352,1094477525197996179),(1353,13208332681419164295238),(1354,1040445326933483655),(1355,990912325082046547),(1356,5111781311527836122423186156847252),(1357,13355924648406880313355),(1358,1094495670428213395),(1359,9335079442422691332250),(1360,1612348596895367238),(1361,76473708765685620539818156),(1362,8929066404873044705419),(1363,27808651550416138681237526),(1364,13651113095330338922551),(1365,1103514961828012178),(1366,8356662278288005366263019322441762),(1367,11745214503),(1368,98416425255046),(1369,28714165179367012799029270),(1370,1715937986267111480),(1371,1058466322848276625),(1372,129204361478283),(1373,100617059156103),(1374,788210208669253766),(1375,138554371711148),(1376,1612398074918617126),(1377,13651113095330943262802),(1378,1612416766616289318),(1379,1878064824006098994),(1380,11437499272096421175334),(1381,1715937986267119672),(1382,9298217483319410770074),(1383,13872514559911175979064),(1384,73148092724475682144600210),(1385,599229175598864247485581377675),(1386,1026939473034977425),(1387,963853891261874233),(1388,9335092958170114023623),(1389,1026908686508040337),(1390,1035947225669755014),(1391,13651113095330943262770),(1392,129207784546474),(1393,13825851454),(1394,12617969311018801094687),(1395,2435231450148756340742),(1396,8412557571359201657000),(1397,1026919682832433320),(1398,103366643802282),(1399,103366643802285),(1400,3689592037711708176390),(1401,133055739748507),(1402,98967590600734),(1403,626472622319213121990771024044),(1404,963858841480667222),(1405,986399381686542483),(1406,71032804599555056316268682),(1407,76473487157030168680571050),(1408,1139544861848338604),(1409,130307833036971),(1410,6899884020519520125071),(1411,9298248997517256466510),(1412,9298140916629864972444),(1413,7600878270131204579382),(1414,8486321992267675230262),(1415,1058470170803527855),(1416,73450139585821868045606998),(1417,13208386729564038815782),(1418,128651249950750),(1419,14765260889),(1420,10738180185),(1421,1020136042510721101202272518176),(1422,96218610016391),(1423,6899893027717365506078),(1424,5903651726655389679645),(1425,788210208870621214),(1426,788223404419457159),(1427,788223404620783751),(1428,125358554357905),(1429,6457018031068129869854),(1430,1058466873409249419),(1431,65289410570967669760229521),(1432,3948013103325701980174),(1433,914332989407846546),(1434,104576031423286146071388186),(1435,990912328639144093),(1436,113813010899089),(1437,9150422813659485626426),(1438,83568655515672),(1439,9150404799260976144438),(1440,9298212923638247186507),(1441,8670987630975357599883),(1442,941344690761965702),(1443,846779546430840979),(1444,6936818041062713122950),(1445,117659958689855),(1446,918845935957803149),(1447,1026941122302419098),(1448,1026938926500774048),(1449,14630510679),(1450,8670996655768945770638),(1451,1022575046256247142625810219042),(1452,224308023345251),(1453,9298194954321929101383),(1454,1135043460975263849),(1455,1135036313881641130),(1456,1117025763930816617),(1457,1117021365884239977),(1458,1116991675178483832),(1459,9298249001915302977622),(1460,13355924648408021327914),(1461,981870491076845706),(1462,7674777876003038527624),(1463,13651113095330339184727),(1464,139104060399804),(1465,1135043461781430389),(1466,9150404784419448447030),(1467,9150675031733708955702),(1468,138550746980382),(1469,990912327162749075),(1470,8043694750228364476572),(1471,9150548930945954291766),(1472,1693419988130259000),(1473,61057653792573688533327926),(1474,129205234262191),(1475,936862533154881671),(1476,1711436585058926621),(1477,117657945497624),(1478,68915671624569631903293594),(1479,8412526040113959207050),(1480,85222285762590),(1481,981870484633411611),(1482,5801308935653081399160779732934670),(1483,120410617364555),(1484,8486484121854260568154),(1485,963853886832238615),(1486,1026919682631073936),(1487,85768014356507),(1488,13825204315),(1489,6862891406993494630427),(1490,963870386016215063),(1491,1094476967924981783),(1492,28454928443),(1493,93694961032856553415557151),(1494,708130114515660468784554287129),(1495,11806195463340050079769),(1496,963137299869344482792256454666),(1497,222109201014818),(1498,968367938397724810),(1499,63),(1500,64685131795283586444574749),(1501,6774904233074746505169469876854798),(1502,126454038577185),(1503,9150688561780017922200),(1504,100949106390486919353589774),(1505,8744693534779314937998),(1506,96218609991815),(1507,1950125162796302374),(1508,9298249013467222294623),(1509,120960239009881),(1510,161635054706711),(1511,1657384043480326221),(1512,529893348547132764249240518687),(1513,3763586179589405425687),(1514,963866537256673375),(1515,1914089222441812010),(1516,113811198918795),(1517,1058466873409659027),(1518,113811198886023),(1519,1058466322915647623),(1520,963137300016918435382201303046),(1522,8670956120623520538710),(1524,4612167957469895024682),(1525,8412706209936637640857),(1526,1026940026079535257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2453953,get4 s2453953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2453953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc1a18181007d 0x90422c810d0216 0x1405880ab033a 0x88c4c8826711fa) (w 0x1dd4588864b0452 0xabc0b081ff05a2 0xb2c31b41618fd2 0x222c33f42238592)) (q (w 0x237c43f42298c1e 0x23f4172865711aa 0x1fa416888190b2e 0x2be40b088230552) (w 0x5545038a208593 0x2542165c1e703da 0xeac43843438a9a 0x22c41a184c90a0a))) (q (q (w 0xd0e29788190a6e 0x15041c48bcb1109 0x206446a88df0686 0x160c41082cb05a2) (w 0x175c3f485d90ada 0x160c47e81611046 0x12a40b088230bae 0x5844118af90592)) (q (w 0x8a61148b1a8593 0xb2e16889e50bc1 0x8a21a1c0251431 0x206446a88df05a2) (w 0x45c15681611046 0x1fa43ba82c90eaa 0xb4443f42298cf2 0x15c19581fa8593)))) (q (q (q (w 0x96c0d482c911be 0x18ec37a8815153a 0xb4417286570c1e 0x1ccc1368775174a) (w 0x1fa4154832b8faa 0x160e0b088230952 0x27d4168828b1131 0x191c25f463b85a2)) (q (w 0x22fc2cf8a9d11b6 0x1614195863b11be 0x206425485830bae 0x2e943ea826d1046) (w 0x58411487330eea 0x195c5d7432b8fd2 0x2aba2c1c2d10c1e 0x1e1c0b38ab300de))) (q (q (w 0x1d5415681170b06 0x8a43998ba50656 0x1dd43ea87e905a2 0xcae1c488b08453) (w 0x12fa2c1c17d0985 0xfc42c0460f91b6 0x187e30f85e88c77 0x206446f817d11a9)) (q (w 0x21945e9891e8c8f 0x192e155820905a2 0x178c0d580e104b9 0x71c51c85e91036) (w 0x9a408e81210522 0x193432488c50c86 0x205c3fd8a0b0bc2 0x207c10482d10f2a))))) (q (q (q (q (w 0x193411185d68c9b 0x44c52685588447 0x15e4505864912c6 0x1f5440f820905a2) (w 0x191c3ba82230ada 0x1fa43ea81611046 0xb6403781f88447 0x21ec50e85f9038e)) (q (w 0x192a2bcc12505a2 0x205c41088fd09e6 0x155c2f086430f2a 0x8241688a0b12c6) (w 0x2882279c7d5103e 0x11dc23c8525025a 0x268c40e8579102a 0x15641e184f30b5a))) (q (q (w 0xb4450589630aae 0x8242eb856d0bb2 0x208c15487d5103e 0x95a279c7e902c2) (w 0x13cc11145798352 0x1dd40b088230c8e 0x19e446a42238452 0x207c10488191772)) (q (w 0x88c3aa82ad0faa 0x1fa411481611046 0x824114881e8447 0x1dd2279c7d50fd2) (w 0x6ec0fb464797a2 0x133403781c71036 0x20740b38297116a 0xd8c1b08113025a)))) (q (q (q (w 0xb4446f847908ee 0x22643ba86f5102a 0x15b42ab85590786 0x17e446289630bae) (w 0x207c48f86410c7a 0xaa415687550452 0x1ccc5d2826d0c8e 0x1f543f482d10446)) (q (w 0x13cc3ba81611046 0x45c168895882cf 0x38402285e28447 0xb444f5816b01b6) (w 0x124c45f4045822e 0x50c02285e88453 0xa4c327860b0bf2 0x205c3fd82e504d2))) (q (q (w 0x12043ea82d10f2a 0x12a43aa8223022e 0x1d52022c2290eea 0x59c02282ad0952) (w 0x58441187e909e6 0x562022c775032a 0xb444cf4143880a 0x13142298b2882c3)) (q (w 0x79416641678986 0x88e08e8be083cb 0x36c5d844058bd2 0x13ce4db84c681b7) (w 0x182e25184a711b6 0x131426384a7136d 0x11602287bc8c7b 0x18ee2ab863b0ab5)))))) (q (q (q (q (q (w 0x17c430e86d1099e 0x15cc2ab46418bd2 0x191e34e8621099e 0x23d2325cba50ee9) (w 0x124c26284c30656 0x20542548bea8657 0x44c08b81250eaa 0x28c53b464d9032)) (q (w 0x19e616882950522 0x15fa33fc4cd0ab5 0x15fe2db85bb07ea 0x133450586b10a3d) (w 0x9dc56d873290e3 0x195c38882e502fe 0xabc168881910fe 0x2c64447488b8fd2))) (q (q (w 0x207c5b38181038a 0x1c4413b85a30e66 0x21fc3aa865713c6 0x208c15782d11116) (w 0x208440d80450fd2 0x2f22445c0450b4e 0x222c02285a312f2 0x13dc19385b492b3)) (q (w 0x81453c850908be 0x2b7c32883ef014e 0x24f447f886b1586 0x196432d88610d5e) (w 0x1b92053c4cd0cae 0x29c2e486f916ae 0x168c40f8b67099a 0x206c4ac881d0a62)))) (q (q (q (w 0xb443ca88170ff6 0x1fa441182af049e 0x29e44580451042 0x29e05385a70089) (w 0x29a22fc4951459 0x2e02053c0450b3a 0x142625485d70ada 0xaa415682dd0eaa)) (q (w 0x206c16486d50596 0x49441080a70b4e 0x1dd402287e9102a 0xb943268ad68cb3) (w 0xb4443f86570596 0xb744de89d08597 0x206c28282cb0552 0xb44053887f0daa))) (q (q (w 0x19643ba88210fd2 0xb2e3de80450b4e 0xb2e165859d0089 0xb2a326c5050ed1) (w 0xe7c2894659917e 0x514166899b17aa 0x92c1fe847908ee 0x174c34184bf0986)) (q (w 0x196424988f50bb2 0xb2c05380450b46 0xe7c25f424b8f7a 0x274445a86ef121a) (w 0x265c0f580810106 0x29445f285410342 0x1142d188df0926 0x29c32c824b0596))))) (q (q (q (q (w 0x29e022859d0f7a 0x130a125c8a71651 0xef44db42cb936e 0x59e0c08166859b) (w 0x1dd232cca110b6d 0x29e0538195832a 0x1d32445c26f05c9 0x18e4109495984de)) (q (w 0x18e60eb8a848427 0xa9a4c8c99504b1 0x4a24c7c2a3131e 0x23ba2f3c5e70c0a) (w 0x10a2245c5c90916 0x33a302c2e705d6 0x267e03781a903f6 0x84e0c480a30425))) (q (q (w 0x26f607289fb0b29 0xaf24f2c0e50e11 0x9a42f442bd8ca6 0x1c403985e68ca7) (w 0x27ee04181fc8bcf 0x13564b484d50e55 0x103c5d280d90e49 0x28660058b8e940f)) (q (w 0x28b6006800b0275 0x293638f826f0e11 0x149602f852514d1 0x29a650c8a2d054d) (w 0x2732542c12513e9 0x2a763c1876d04de 0x2ace40a80e50fad 0x297a56bc11f12b5)))) (q (q (q (w 0x1409d4af98bf2 0x2ba45064b118006 0x1eac5344b198016 0xc002813c94d3) (w 0x2c6e09287ce827b 0x18aa5abc06702a1 0xab437f462b84fa 0x2ec61048648971f)) (q (w 0x4225dcc0e90ca9 0x13f2200c4010812 0x1242f64bc98612 0xb0c15f8af49797) (w 0x2f4e298880c97a3 0x1f4a4acc9590ec5 0x9bc5b2497792ee 0xf2c2ad47c38f86))) (q (q (w 0x120423e4bd58412 0x14c4342447d868e 0x48c1aa846c97c3 0x1fc45c087f686ab) (w 0x2c003879a97c7 0x4943fb400b801a 0x209c005479b905e 0x2e7638b8b9c8017)) (q (w 0x204a5f2c0ab018d 0x2d9c2e54be797a6 0x20c25f5c8231042 0x20825f7c7f9024a) (w 0x27825f8c5a90b3a 0x17642c9853b07fa 0x904113453b8bae 0x1d3c08c87ea97e7))))))) (q (q (q (q (q (q (w 0x27ac37a875697eb 0x2fe62988a0e97ef 0x231a5fdc18f0a59 0x2ff617c835d0932) (w 0x14fc29e83891785 0xdbe1c0836e8a7f 0x2eca0f6c1ed071d 0xafc5a3438f830a)) (q (w 0x281e1278a06968f 0xa52149c2d10525 0xb4414b429585a2 0xa461688290852f) (w 0x2f02374c2d10dd1 0x12bc31f44b38966 0xd5625883548c7f 0x1e1a11ec0250479))) (q (q (w 0xb6c5d6478785b6 0x2ebe1698bae975b 0x14324f9c4a113e5 0x61c31244e189c2) (w 0x69e0c581a68a1b 0x230a312c2d11729 0x5ec50048c385a2 0x2b6e0bd8ada9403)) (q (w 0x28724dec2db1379 0x12b45dd4a1d85a2 0x81e0c48206895b 0x2852354c2d10d51) (w 0x12bc50b4a1585a2 0x2a760178a9c942f 0x247a5cac2db1755 0xb6c51e491f85a2)))) (q (q (q (w 0x12be2578b34947b 0x69a4f9c58513e5 0xbe447d41a789ca 0x23ee4e983e507f6) (w 0x99259ac1e71431 0x258c28b4bab8352 0x1b2c3be45179206 0x12fc52985128d97)) (q (w 0x124c4e886ef0b26 0x2ece06a89ea8a27 0x2eee263868108b5 0x1fa25e0c9c30782) (w 0x27645ae4bc39676 0x50c2614bff9102 0x224c46341438946 0xc244144893898a))) (q (q (w 0x300e213887d1803 0x235c46788db0cc5 0x2eea250c4a10926 0x198e4e184c70cc6) (w 0x2d7a302c6050ff5 0x124c26249c383d6 0x301e0d887b2980b 0x2d82604c21b0321)) (q (w 0x16da5ffc88117fe 0x97c3be4c0b9316 0x303603b81f284bf 0x23242db85050cc9) (w 0x3046231851c981f 0xa4a609ca4b1315 0x305e1598c15822e 0x1dda356c4890d59))))) (q (q (q (q (w 0x2ae260ccb9f1726 0x7645664ab980ee 0x30762d480a69837 0x307e15282c51631) (w 0x74e60f81d31631 0xa94151821b031d 0x35e06b857e9633 0x28821b3c1db06cd)) (q (w 0xa9a2bfc05b0012 0x11e260fc1d90436 0x4c5e54c21893e 0x1dc0fc4bcb8c42) (w 0x32611c1d70e3e 0x127c3b14c258362 0x6240c5855a984f 0x19fe1e5867e8313))) (q (q (w 0x307c0ec8191054d 0x30a60748264983f 0x13ea615c1c90529 0x2c6227dc87f0cae) (w 0x904468447588ea 0xccc19b810c8483 0x17402a85e491a3 0x30b61cf836a80bb)) (q (w 0x30be3bf84af0ee5 0x236a5d5c2671755 0x12d440e4c3187b2 0x12dc4034c338efe) (w 0x2f725d0cba10eee 0x237c4838c35836e 0x30e60a289d0986f 0x10462088417083d)))) (q (q (q (w 0xb0453582f5153d 0x17642e98683053a 0x202220bc9090452 0x202a20fc77b096e) (w 0x1cc2535c77d096e 0x16a461b4a9f82ee 0x20a4258877c986f 0x20c425887849877)) (q (w 0x1dec2588826987b 0xbcc29b86a4987f 0x177c4a2874e8a6f 0x1e1425b8812928b) (w 0x251448b89429883 0x1efc258876a928b 0x1efe0408a128ed7 0x284e1728b8f0e15))) (q (q (w 0x2e3e3be89350f01 0x206c621c935103d 0x1952622cb8f096a 0x1df2623c8b5096a) (w 0x2e3a40dc81b096a 0x25ba624c775087a 0x12d440f84cd1292 0x14c42ce89271892)) (q (w 0x120424988b711ba 0x3a423f8479068e 0x22fc2d180af0166 0x30cc61b8c471036) (w 0x107449e8ac29293 0x104443b88890daa 0x1e0449586c50823 0x107649384b50a0a)))))) (q (q (q (q (q (w 0x2e44d58bab04bd 0x199c23c86d70d46 0x97e2d184b50f02 0x1d1432f81791151) (w 0x97c4d5812d0dbe 0x4b625a85df04ee 0x7ec4cd858d1849 0xe7c1ed80c1081a)) (q (w 0x1c9445884bf11b6 0x2944484876f025a 0x249c2828c3311be 0x22fc114890d0b3a) (w 0x168c40d84b51256 0x30dc6238949120e 0xa9c5818416825b 0x237c52881350436))) (q (q (w 0x29a12fc59d117e 0x311c2d1825f025a 0x2de4208412d986e 0x141425a87811256) (w 0x1ae43728c0a84bf 0x10fc35986af10d6 0x14c4282893512e2 0x21844fe440d899a)) (q (w 0x25bc1d086e50602 0x13344868481119a 0x105e16e85c88823 0x1abc43586e50f45) (w 0x10441a389710d66 0x97c40f8b67099a 0x141409688dd0a62 0x2424619859d124e)))) (q (q (q (w 0x206c45f85a311be 0x2432096cc37188e 0x4b41b08a2b0452 0x168c4bc8c37188e) (w 0x2b4a096c8df117e 0x30ca114c009026e 0x2b4423f425f883a 0x241b1805d0823)) (q (w 0x30dc09685a3117e 0x12c4416412d91be 0x107661d8935171e 0x199e41584b10efd) (w 0x4b2351c4930a85 0x7ac29d412d8b52 0xf5c34185410342 0x12fc434849313c2))) (q (q (w 0xeec38b88da8a77 0xd7e1af84768d67 0x13343d1c4b7101d 0x1ae435789711256) (w 0x2032434c5310a96 0x1e024a4c77f096e 0xf0c56147a38f46 0xd1c35c8477127a)) (q (w 0x14142b788690a96 0x21a63d189490a62 0x25162ef82771289 0x266e41684b10f01) (w 0x24d415dc2bb1111 0x20f441c8b73099a 0x2dcc2988a1e9113 0x26ae2828839108a))))) (q (q (q (q (w 0x2b0a50fc4b50e01 0x27424a5c5311296 0x23d40d081eb0dde 0x23b42a046ef8926) (w 0x294424988f50dde 0xbe41c188c68ddf 0x284e2ef8a1291db 0x1061b1804108f5)) (q (w 0x1dba561c3df1325 0x2782568c7e7096e 0x177c436435f86be 0x1c3c25b870090db) (w 0x26d41c488f495a7 0x2ca45694b798896 0x2e3e1eb88da95a7 0x1fa63f484b50edd))) (q (q (w 0x1f4a096c5a70259 0x12de096876d096e 0x2b4a487c1d9121d 0x9bc25b4bab87ae) (w 0x10b453f89349817 0x24943d184bf086e 0x237c2d28a6b0b36 0xeac43449359292)) (q (w 0x29ac2cd8925126a 0x1eda434c8df0b4a 0x166c4da88f5085a 0x107c4348c410a76) (w 0x27ba29dc8df0b36 0x2b42216c9b5085a 0x14a40e38975121e 0x17ec2fb854b0a5e)))) (q (q (q (w 0x14142db86df0dba 0x29ac25b84790226 0x15bc60584bf0756 0x12fc20f88df1756) (w 0x21ac32c816090d3 0x196636186bd0bf6 0x1764453858d03c9 0x14bc34185290ba6)) (q (w 0xeac14386590a96 0x7742db41e5897e 0x1b0c35e865f10d6 0xa742ec41dd8bbe) (w 0x7742a5852f0a52 0x44c28281e515a2 0xeac53584b708f2 0x130c6058171097e))) (q (q (w 0x107c21688691882 0x1e8c2d2859b124a 0x2eac29d88df09b2 0x107c29d842d097e) (w 0xd644da41e591be 0x1db41378418885b 0x20d220cc12d096a 0x2224420453b9356)) (q (w 0x10dc2168835108a 0x10ac1d046598b4a 0x106c32c86c388ee 0x10b4361486983ca) (w 0x1b0e0f2886911ce 0x1b0c4e7842b1121 0x1f52215c4bf03ca 0x1b0e096876d096a)))))))) (q (q (q (q (q (q (q (w 0x241a434c4b50f01 0x310a444c9390106 0x311c444881b04be 0x29444db8927086e) (w 0x10ac61988dd1212 0x11dc1a381e51222 0x12d420c878084bf 0x106609680450fd2)) (q (w 0x237420c899304bd 0x79452889b7124e 0x228212fc42b1212 0x2e428083a7160a) (w 0x3114199833f016e 0xf94463845b068e 0x10dc20c825f07f2 0x29444db89271162))) (q (q (w 0x134c46e890903ca 0x28da12fc42b1866 0x97a19fc1e50d7e 0x24244db833f0dde) (w 0x12fc0f2842b14a2 0x29cc2d2853a84bf 0x112c4da84e71082 0x7ec30a433f886e)) (q (w 0x5f407980290857 0x14ee057812d0272 0x1cac5bb840d0fb9 0x1f843e8878b0fb2) (w 0x103609687df0fca 0xa41d983b70855 0x1e7a079c12d01e6 0x3bc08081991532)))) (q (q (q (w 0xe7421a80af01e6 0x244423c8477073e 0xeac1d9833f076e 0x252a079c1e504be) (w 0x2dcc41c88350a0a 0x236c422883d1082 0x169407983c307ae 0x3ce0f2825f0756)) (q (w 0x29cc1eb84e711b5 0x3ca080c3b31122 0xecc19f84c30b36 0x79412f81010756) (w 0x2ed40fc870681e7 0xeec29d8b370306 0xecc1db89110986 0x11dc1ce8435073e))) (q (q (w 0x236c1eb847916f2 0x79412f80f311ce 0x2d9c2b7886881e7 0xd8c114410191ba) (w 0xcfe50f87108453 0xcfa215c8690d8d 0x79412f83bb01e6 0x1db425887d681e7)) (q (w 0xaec20e41e5825a 0x30ec266856f1742 0x10dc25f425f9336 0x248445f85a504be) (w 0x2b7a12fc0f30cce 0x24f443584f914e2 0x152c35c86bd10c2 0x14c461d8505099a))))) (q (q (q (q (w 0x199c12f83ab0b4a 0x24842b781e5117e 0x26d212fc0f31336 0x21b438542bb86b6) (w 0x14bc0ec85c905c2 0x1dac3da85270a5a 0x251c36b88ff136a 0x10dc22682bb10ee)) (q (w 0xd6e5d08c3f117e 0x10763f584b10edd 0x1dac15482af170a 0x16dc36f865f05ca) (w 0xd6c260817104de 0x169461d89790a0a 0x15bc0f288bf0bbe 0x30f412f899b1242))) (q (q (w 0x169445f425f81e6 0x14ee13781e486b7 0xeec38984b10e01 0x166c0798ba104be) (w 0x23d212fc0f3117e 0xc0436c83a10706 0x260436a886113fa 0x14ec2d28c3b099a)) (q (w 0x266c45f84bf086e 0x2484333825f1742 0x3cc45f841b01e6 0x7d45da81828963) (w 0x10d420e892f0f8a 0xc04104852f0ed6 0x27f456f854b0352 0x218449e85f709f2)))) (q (q (q (w 0xff42db86d50dba 0xeac0f289cb0ada 0x233c29d88db0776 0x30fc12f83b3136a) (w 0x14144cd8667099a 0x248445f85a51876 0x166c0798ba10962 0x163a258c0f3117e)) (q (w 0x106c25f84450892 0xd6e079835a8837 0x77629781dd0a95 0x14ec0b883ab0a4e) (w 0x14144bc8b79119e 0x106c490835b1876 0x22fc61f825f0962 0x174a27cc0f31742))) (q (q (w 0x30ec282817103ba 0x233c490853b06b6 0x30fc20d83ab16f2 0x22fc5d0825f0962) (w 0x26143b541dd81e6 0x32c321891f083a 0xff42db84350dbe 0xe7c1ce81dd0ada)) (q (w 0xd6c61d850509f2 0x7944cd89210a76 0x12c420d8b7911b6 0x2e8461f825f117e) (w 0x3cc45f859b01e6 0x1b0a0eec5a101e7 0x9c623425f84de 0x9e46f8041121a)))))) (q (q (q (q (q (w 0x96c33b8a070089 0x7d404181a9188e 0x1abc28e81c703f2 0x1b7c36a89070c86) (w 0xd1c45885311302 0x9c40d88e304be 0x4b42ef859f0082 0x1b0c48488df01e6)) (q (w 0x77446e89271866 0x9c45c5435b886e 0x22c42cf881b126e 0x10dc1ad83ab0766) (w 0x1b0c48488df01e6 0x77446e89271866 0x12fc1dd833e86b7 0xd6e0ee88df06b6))) (q (q (w 0x275220dca070c95 0x24742eb896d028a 0x12c62cf83d90b0a 0x225419f807f120d) (w 0x238c25882ff0666 0x12fc262859f0082 0xd6c07988e7025a 0x236a020c1dd11be)) (q (w 0x237c02083b313e6 0x3cc1ad88e703ba 0x9a020c0f30b2e 0x242435f88911862) (w 0x3cc02081dd11be 0x9c2d088be804f 0x166c492402781e6 0x25ba079cc0b0083)))) (q (q (q (w 0x15bc2d28a6b156a 0x25242498c410902 0x3cc3d18041004e 0xacc0b2874483bb) (w 0x764568891f12ea 0x14bc29481c715c6 0x17ec47f85cb0b8e 0x16dc36f86d70c86)) (q (w 0x13642d28a6b0a0a 0x125424085df0ade 0x124c62084b70f46 0x10401380f303ba) (w 0x242c13887da8083 0x1134224842f116e 0x1e32079c12d0976 0x16b4096840d088e))) (q (q (w 0xd8c21a802304de 0xe841d3834708de 0x169424782ff0622 0x1364248849314e6) (w 0x67c0d187c282cb 0x16b40798165034a 0x104013848f025a 0x112442082fe81e7)) (q (w 0x3ac4b441658896 0xd8c21a80230d32 0xc441d083a708de 0x166c3f1884105fe) (w 0x124409680f302ca 0x3ce0208027091e 0x29cc21786590741 0x124c22585a512f2))))) (q (q (q (q (w 0x59601380410922 0x7764a2856f0f91 0x20e4607895512dd 0x68c422883d1082) (w 0x1f3219fc1a5033e 0xb3c0f082a503ba 0xd14288819d0336 0x22dc0c1807f0112)) (q (w 0xbfc2638171092a 0x12442408493067e 0xe9c0138473091e 0xd120eec3a106c6) (w 0x111c08181970a22 0x10d401181dd086a 0xe842378363074e 0xcfc24782ff0622))) (q (q (w 0x124c07984d914e6 0x131c2cd85a50902 0x9c24881650082 0xacc15187f68207) (w 0x133429889bf0552 0x21643b1884b10a2 0x8c558810310aa 0x11bc2398363086a)) (q (w 0xc441d083a7068e 0x1694539833f05fe 0x3cc0b284d90b36 0x124424984810082) (w 0x16840138495091e 0x123c20f8ad28083 0x2f82079c0270082 0x2dcc41a88390a0a)))) (q (q (q (w 0x29cc46688451082 0x3cc26c859b0b4a 0x9c24884930902 0x1062d080410756) (w 0x12543aa84b50e89 0x97a079c041004e 0x7fc2bc41038082 0x106428182a70a02)) (q (w 0x14740e381030b6e 0x1bac32186af10d6 0x14c42e386ed0dca 0x134c619834708e6) (w 0x40418989cf0742 0x4b42ef89270b56 0x124c46e86c30902 0x242417f88df119a))) (q (q (w 0x104013848f0922 0x94456083a08203 0x24f44b88557068e 0x171c37288610d5e) (w 0x26fa096c531099a 0xcd41d083470572 0x99c096856d0b7e 0x22f20b2c531099a)) (q (w 0x26a40b881dd8bbe 0x1bc45158c3302ca 0x3cc21585991036 0x1b0c24988dd119a) (w 0x123c17f848111be 0x24240138491136e 0x30cc5c481010082 0x3cc08086f11456))))))) (q (q (q (q (q (q (w 0x10446f849311ba 0x2372080c0270902 0x3cc013849303ba 0x59602089270206) (w 0x22dc36f865f1461 0x177c21b88b11302 0x5c40b28b8883bb 0x120461981dd1352)) (q (w 0x242424988dd0922 0x40c07988df004e 0x4042cf881b124e 0x288c35541658082) (w 0x29cc28284cb09ee 0x291c18089a902e2 0x206c0b28361139e 0x177c49381030b3e))) (q (q (w 0x233424988dd0922 0x10446f80271212 0x4042cb810101e6 0x25bc0968aca8083) (w 0x2e8401384810ade 0x3ce282804103ca 0x30f446b84a5151d 0x2e8445f802701e6)) (q (w 0x3ce0208667187e 0x128461e856f17c1 0x3cc1d583b3097a 0x9c24086670a0a) (w 0x266c4908c3f1742 0x10445f85a51876 0xacc5cf875681e7 0x1daa080c209052e)))) (q (q (q (w 0x404081c41d03b2 0x171c2978529038e 0x1b5c2fd88ff0ca2 0x1e2429d85b70dbe) (w 0x30f424c856f14fa 0x30fc013848111ae 0x406020850503ca 0x107456681d90e0d)) (q (w 0x15bc0bf8943055e 0x177c61e84ab028e 0xbd417980270902 0x1124263853b02e2) (w 0x24ea096c041117e 0x82448f85590196 0x51e02081e5117e 0x76429485d116f9))) (q (q (w 0x1dac0a3841d02cb 0x1b7c36a8643127a 0x1414020899b0b6e 0x1a220a3c0270952) (w 0x3e40eec4430be2 0x1b7c42d89810306 0x12a41918b530d56 0x15cc2b884e5004e)) (q (w 0xe84282812d028e 0x131c29d876b00fe 0x40418883a70892 0x13642d28c3b01e6) (w 0x2e8445f89211336 0x197c50941478082 0x5c43b5807f028e 0xe9c22484c70a76))))) (q (q (q (q (w 0x4b42548ba10622 0x3cc2d28c3b0202 0x24844cd88bf09b2 0x1daa0a3c0270082) (w 0x4b4254814702ca 0x9c08083110742 0x3cc26c899b1742 0x248445f85a51876)) (q (w 0x247c08141018082 0x9c42db86df0c86 0x14a40658bb5116e 0xd941ce852f086a) (w 0x30f424c856f0d0a 0x12e446d88cf07f6 0x141408083ab097a 0x13642d28c3b01e6))) (q (q (w 0x22fc01384811336 0x24840f28c3f1742 0x10445f85a10082 0x9e02088bf0b36) (w 0xe82020c171098d 0x10d2079c2bb085e 0x14c428e4101862e 0x20745c488228207)) (q (w 0xdfc1b6412d8eaa 0xeec38b88cc828f 0x13a414085be82cb 0x7860d2819f09da) (w 0x7961dd87171351 0x1bfa128c3890a4d 0x494234425f82ea 0x5fc3854281804e)))) (q (q (q (w 0xcd604f8210862f 0x12ba19fc2d11305 0x5d43ab434592ce 0x5dc391435b8eee) (w 0xe86257871a873b 0x25c21cec1750739 0x60426343b3869e 0x422206c3bf07f7)) (q (w 0xa4a20cc0bd01d6 0x112446b441d973e 0x9c26a89cc883f 0x1c940bc87448857) (w 0x5d43b24443873a 0x12860138a0a888f 0x2882255c1bb0f8d 0x12c6097812b031e))) (q (q (w 0x12d6097812b0325 0x1282067c027019d 0x75c0c744b79206 0xb941548aec8977) (w 0xe341c0890089b3 0x52e0a582a089f3 0x14aa1a6c34d12b5 0x97c3804503804e)) (q (w 0x14ae58388108a23 0x14ee356897b0dd1 0x5b20b4c02702d1 0x9c211416d804e) (w 0x5ae013816a8847 0x11aa0b7c02702dd 0x9c234446b804e 0x119e013846688d3)))))) (q (q (q (q (q (w 0x10a2213c027084d 0x9c2124429804e 0x11b6013846c884b 0xe621cbc027072d) (w 0x9c1ca4399804e 0xe6e013839a872b 0x27622bcc0271265 0x9c4f54585804e)) (q (w 0x192e01388988bbf 0x26e232cc02710fd 0x9c4424667804e 0x1a1601387a68cef) (w 0x234a2f0c0270bc1 0x9c43d4689804e 0x1ab601386f68d57 0x23c2357c02710e5))) (q (q (w 0x9c50e46bd804e 0x1b0e01389f48d7f 0x2902363c0271429 0x9c16446d7804e) (w 0x1b7601389a48593 0x223236fc027110d 0x9c29146e9804e 0x1bae013888e8a47)) (q (w 0x283a376c0270f0d 0x9c31246ef804e 0x71601381c48c4b 0x230a324c0270c91) (w 0x9c5d646f7804e 0x1e1e0138ba88ed7 0x21c23c6c02717d1 0x9c54e47a3804e)))) (q (q (q (w 0x1ed6013899e8f4f 0x2ec2354c0270d51 0x9c5ff47c5804e 0x1f36013886e8f8f) (w 0x300a3f4c02717f1 0x9c5fb481b804e 0x21160138bb2906b 0x1812430c0271101)) (q (w 0x9c28b4605804e 0x21a60138a848a2f 0x1aaa013c02709f5 0x286c21344fb95f2) (w 0x2e9420d876c90db 0x21be3da84b28837 0x10a237bc11b0ded 0xc24214487191d6))) (q (q (w 0x6f601281bc90e7 0x20721a1c34303f1 0x2e8a256c34f095a 0x14b237ac1690dea) (w 0x33a43dc1d916fa 0x5fc38e41f783ee 0x220619f87f490ff 0x1c72442c3bf0e39)) (q (w 0x162c58048879652 0x215c15c87608b17 0x223608b816a9113 0x256a447c1331719) (w 0x5a2448c3ef014a 0x26e06680fd0136 0x178244ac11302dd 0x196455648998772))))) (q (q (q (q (w 0x290a450c2d1055e 0x229e32c86e505c2 0x1e040ba8adb0ec1 0x128245bc71d107a) (w 0x5dc3c048bd91fe 0x5b245bc8b70e7e 0x1322343c6870772 0xdfc61644c99162)) (q (w 0xce419989ce917f 0x27ec04081908673 0x230e4c483a88103 0x233609a80b313a5) (w 0x234e0eb826103e9 0xe5246ec3cb0a05 0xf2c23648df8756 0x23c612185d691d7))) (q (q (w 0x21420f4c1e9012d 0xe041b54907899a 0x243e08984689213 0x130a48ecad90db1) (w 0x1d8a490c4a902fe 0xf2c23449258232 0x126e24d85d6924f 0x2ea499c3cb0851)) (q (w 0x1faa1b7c46f06de 0x28f2237c8350dea 0xc1c27b483583fe 0x10f406a8424926b) (w 0x250e104864a926f 0x1aaa4a2c17713ad 0x22f42e449479436 0x252e5db84a09293)))) (q (q (q (w 0x1282256c4ad072d 0xd5456b4955958e 0x240c243848308da 0x128433e830b0606) (w 0x148a181c34f0e0a 0x147a1aac4e509be 0xc0a4b3c1870316 0xf2c382835505ce)) (q (w 0xd3c25086b112ce 0x5bc1c984288607 0x29742f0435588da 0x1c162d389f08727) (w 0x1ec4b3c0310129 0x25be4e086ac92db 0x25a4bac4a716ad 0x3b445c497b80ce))) (q (q (w 0x218c0b44037806e 0x260e40c8ada9173 0x1ab2064c4090191 0x14c44a449898d6a) (w 0x266e3da825a9293 0x6f60fc81bd03e9 0xe941d3835914c9 0x2e411243b5876a)) (q (w 0x103622b840c933f 0x17aa4d2c16711ae 0x95c12d822f013e 0x178432f864305ca) (w 0x17ae11785ea9353 0x19624d5c1d909b1 0x1bc45af49b99696 0x66c38281bc8de3))))))))) (q (q (q (q (q (q (q (q (w 0x1143de81d90de2 0x268c56246f191fa 0x105a2f9c5bf0be6 0x1a244d685f30ada) (w 0x2d2c378881d0a62 0x1f5413788fd04ce 0x116441189b90dca 0x1f54136873311fa)) (q (w 0x20644d28710882f 0x1f541368733082e 0x96c4d2841a882f 0x206438886891176) (w 0x17ce3ea8b4b082e 0x106a378c1bb13f5 0x1d54388825b1306 0x195c2f089e30c86))) (q (q (w 0x105c2f988230cb2 0x105e3ea81951696 0x4b42f9c48102cd 0x1c164c18819134a) (w 0xb9413687330e22 0x14543ea81950552 0x23f65a586e50cae 0x4a22c5c1a10b15)) (q (w 0x540518749008e 0x106c0b682590d86 0xadc31086090eea 0x1ccc13682e513c6) (w 0x6543fd8795102e 0x105c02282870faa 0x178432186ab0bf2 0x20642f941299696)))) (q (q (q (w 0x14540948983025a 0x1c4441186e50cae 0x9b438287328253 0x20644d2412d8faa) (w 0x106c4c886ec8c13 0x1145a587d50eea 0x192a382c6090e66 0xaf411787338836)) (q (w 0x4b417286090e0a 0x23f409485c10e22 0x1aac2f085f90c86 0x1f540ca8795102e) (w 0x14545a58045050e 0x1932094c6e50cae 0x1964094412d8ada 0x1ecc40e41299696))) (q (q (w 0x1ef420b81a90252 0x19cc3554045808a 0xaf61a7896e8253 0x105e16182bf15d5) (w 0x18261e5834f08d9 0x1c163eb87d30fbe 0x1ddc3bf86090f01 0x22f42e646098ee6)) (q (w 0x1f564d784c28f7b 0x1b0c0b58bcb0529 0x128446286ab0bf2 0x26043ee429585a2) (w 0x4a40ef481d8fc6 0xebc1d6866883bf 0x167c2698500875b 0x46c15686a891fb))))) (q (q (q (q (w 0x7e40e386a892df 0x199e2b786669303 0xc24436c86d0d55 0x4411b895c9307) (w 0x5b407f809b01fa 0x1ef615787bc8137 0x11e24aec56f0ddd 0x22a24c8c4771666)) (q (w 0xb924d1cbb702ea 0x22e4172409b8136 0x147e4c4851e9173 0x1dda4c4c1750ebd) (w 0x26e644f84271566 0x1d3a4dfc26f0fed 0x27063a287571466 0x2edc3f5835b1135))) (q (q (w 0x270408c846a9137 0x128432f89031136 0x1d8a44dcbb70bc2 0x22dc53a49c182ea) (w 0x11e24e6c7e10f02 0x15842af82a309b6 0x82435f44db8b2e 0x109c472891e939f)) (q (w 0x1c22472c43d01b2 0x9dc136871f0b3a 0x247c470833e93b3 0x15f61fb857c91c3) (w 0x1b9415787bd0b92 0xaac2f449eb8cb2 0x27be0b180db0526 0x1b0c32582230ca5)))) (q (q (q (w 0x17842fd820713de 0xd940ed852c8ca7 0xb6e16d802e83b7 0x4324f7c0af14b1) (w 0x5ec59740398072 0x27d60be84c493e3 0x1bc4c249fb8952 0x283e04c85ee9417)) (q (w 0x41c08583411361 0x434044810a8683 0x22fe02c88be8113 0x26c622984570b1d) (w 0x2034405867f1009 0xb2a407c807101e 0xb2e3a58a2f02fe 0x2d32509c3091265))) (q (q (w 0xa340ea4385870a 0xb1416b41d5919e 0x2b7c415428d894a 0xb5e2ac83cb105a) (w 0x252a1fec3fd07cd 0x1e043be892b14b6 0x28560ec85288ab3 0xbfa50ec89905b1)) (q (w 0x287e1df83bb1012 0x18f2511c7290bd1 0x152a518c17f0776 0x109a519c3250652) (w 0x244c02e4a3781b2 0x44c0a8405b80b6 0x244e1e1842280bb 0x33a520ca9f0ee5)))))) (q (q (q (q (q (w 0xd40484a47976e 0x2460d08afe806b 0x150252cc1370d29 0x33a52dcb030122) (w 0xc6c4b94a5d986a 0x4d452c49738106 0xbd42c4849a94b3 0x162610d8c288937)) (q (w 0x224a489c3091225 0x130c602840316f2 0xeec1eb89e08807 0x13ac59a48939652) (w 0x29ae0768bb894cb 0x27ca50fc3bd143d 0x5cc42249f385f2 0xb5616a894482e7))) (q (q (w 0x2232422c17f12e9 0xbf424d488d85a2 0x14de17d85368937 0xd7a476c38d11d9) (w 0x24466435f9222 0x22a616888a8919b 0x2ff2488ca670441 0xb44434494593b6)) (q (w 0x12760c3849c90d3 0x23923dec2d10f79 0x11644d848e584e2 0x16e02a805a92eb) (w 0x224229eca5b0a79 0x103c4dc489185d6 0x16e001805a9363 0x15aa3e3c5ad0f8d)))) (q (q (q (w 0x20c5e244db89b6 0x276e137876c9373 0x84a439c0e510e5 0x237a52dc047002a) (w 0x300440a48df868e 0x248a256c4ad0732 0x1dd43c1877d0d96 0x29c61e5896094cf)) (q (w 0xda253fc7770f06 0xb5c48a436986fe 0x261216bc95512c6 0x9043d5491592fe) (w 0x245648a89dc950b 0x110a2a1c5431489 0x1f5a547c17102a6 0x1fda54cc73501a6))) (q (q (w 0x19da54ec72d04ee 0x4943f34a9f84e2 0x6f2556c773100e 0x2fd40b54ab583a2) (w 0x1641b846258c4a 0x1400480849583 0x2b1e08c874c958b 0xe5a565cb411061)) (q (w 0x8b41094acd82ba 0x2b4e157894895a3 0x1f3a56bc9db0f05 0x2e043c149bf937e) (w 0x2e7c3544ad98efa 0x2b8e137833e95bf 0x2be608982a90f95 0x245c3a782b90ff1))))) (q (q (q (q (w 0x2bfe1848422922f 0x14b2040c08103f9 0xf9a0fec52714ca 0x3943be4a658b42) (w 0x6a40fb4b058fba 0x26e023809a83ef 0x108c5728b0b1609 0x2c1621186cb084a)) (q (w 0xa4c148804d0939 0x1c9413b8782960f 0x1d14156841c9617 0x2cce1638442965f) (w 0x2f9259ac133169d 0x54e0a982a30816 0x29bc0a9812b163d 0x5c459984430952))) (q (q (w 0x54c3bd89a482a7 0x102e45e8b8882a7 0x9fc58484090221 0x26bc0e2878308b2) (w 0x1e040b3840d0902 0xec3c2877b005e 0x114c22c86da8223 0x27bc0548109020e)) (q (w 0xae408889e7043e 0x1e143bd8adb0e8a 0xb3a088cb1f0076 0x66c3bd811115b6) (w 0x1cca088c15302e2 0x9b42518b2916a2 0x2ac3b68a8f108a 0xbc1518b1903fe)))) (q (q (q (w 0x4ac00487250ef6 0x54e00281710886 0x9b429085f50d11 0x7d43b684b10352) (w 0x261444e8c0700f6 0x146a10fc287005e 0x71c2d0892b162a 0x1dfc3c284b1054e)) (q (w 0x1df425086b10366 0x106c0178bd1036a 0x22ec12b825b03fe 0x6c43b6826d0d12) (w 0x2f4410f802f0352 0xdf434841b38e4a 0x106c21e898284ff 0xaf43bb45f58eea))) (q (q (w 0x1fc3b98b35162a 0x6cc0fa81fb038e 0x110c5e8821f0efe 0xbc0b88b330f0a) (w 0xb2a0d9c7250ef6 0x1dec10fc63d077e 0x96c07d87cc8c7b 0x6a40db876d04e2)) (q (w 0x1a2445d81fb005e 0x195403d863d0f06 0x1c94017817102a6 0x3ee0d986390efa) (w 0x12ac49681530ca9 0x3ee22181b301f6 0xd143bf84f902cd 0x1ddc04484891162))))))) (q (q (q (q (q (q (w 0x44c09a80af0152 0x1dcc58f87850ef6 0x2a657a895700fe 0x71404484590f05) (w 0xa9c3c080b10156 0xbc0548b211522 0x255c58f8785039e 0x414263408995ea)) (q (w 0x2c415340a983d2 0x42453580eb11f2 0x2ca404584530182 0x255c00280890152) (w 0xaa43bd892d163e 0x22657a82c5039e 0x1d12045c8bd1281 0x2260b880fb0112))) (q (q (w 0x25ac0b3840d14f9 0x240458a40a99672 0x128447f85cd0a5e 0x103424089af1212) (w 0x24b43bd802f02ce 0x1dec05487850552 0x2c6017808a8157 0x2aa060c3850125)) (q (w 0x5c407d80890582 0x1fc4ab80c08113 0xdb2055c3bb1672 0x18e1c2806900c6) (w 0x2b044d78b7b0ca9 0x25c049803d00ee 0x1a65c2877b12da 0xda44d784530985)))) (q (q (q (w 0x18c03483bf1652 0x18e5c280ab0ef6 0x1a63bd83bf0fa9 0x1a43bb84890115) (w 0x114c4d287850572 0x1dfc3bd802f1652 0x12240584069970a 0x2e143bb877f0572)) (q (w 0x25c4d28784812f 0x24b432a40978ef6 0x1a44b6809715f6 0x3ec3a2808900c6) (w 0x674088406382e2 0x26bc262406981f6 0x1dec2f94089881a 0x18e0348062812f))) (q (q (w 0x41c06582e304b1 0x195434480311176 0x85410b823b0eda 0x30c017817103fe) (w 0x14741a38b388157 0x128415e86b10ee6 0x1e1458a877f005e 0x18c0348bd1170a)) (q (w 0xa8c0e381330eee 0x2f4431c80ab0542 0x2ae07d806300d2 0x7bc4dd8b2b0a7d) (w 0x2ac57a81cf00ca 0x2f445c281710c72 0x2182055c06300d2 0x4242828267086e))))) (q (q (q (q (w 0x12ac4ce877d020e 0x1e0c5a386550062 0x30c31c802f0b16 0x1f02058cbd1170a) (w 0x26ec32a807b0062 0x2ac31c80b115ea 0x3ec034806317a2 0xbc2fa406382e2)) (q (w 0x271c4d940698e4a 0x92a055c4a91242 0x28bc5a889b50776 0xbc49f80ce8163) (w 0xbc205877e8183 0x1e143a587450902 0x14ea061c77b11ae 0x243c29040fb8412))) (q (q (w 0x194437280cf1182 0xaa444e82a0820b 0xf2c3b7802f020a 0x11a457c8650820b) (w 0x24f434786e5019e 0x4140ff8a7f0d9a 0x1dbc2d287750796 0xbc2cc878301f6)) (q (w 0x1d144d787770902 0x167c3c0876d0e96 0x1dec46b87850b4e 0x41615c81c481f7) (w 0x1af207dc0fb0185 0x285406741078796 0x17343bf852f0223 0x1dbc4bc82b91712)))) (q (q (q (w 0x1e04355868f0d8e 0x17842fd86590dca 0x26bc3bb8481005e 0x1d2c3a288d70f0a) (w 0x16840a9c0fb0ef6 0x189c5c380808367 0x22742908a911146 0x2063b7802f019e)) (q (w 0x7a649185970f05 0x11ac0898b9f0101 0x12041108911068e 0x1a3c3a589af0eee) (w 0xbc3bd80fb0d56 0x2c8a040c1b302a6 0x1c041d68351141e 0x1bc1f583990736))) (q (q (w 0x1dec27c861705fe 0x7be3bc87670ee2 0x10742358051040d 0x1dbc1598b9f15be) (w 0x7a40d481ab03de 0x1b2c06785a30eda 0x6cc3ba80810ee6 0x1ddc24087790ee2)) (q (w 0x19cc3a58745135e 0x3ec3be86ab0d1e 0x1ab435385e10bf6 0xbc3bd88d70f0a) (w 0x299a040c0c302a6 0x1c044b5877310de 0x1a9c35586730eea 0x1684017877d0d5a)))))) (q (q (q (q (q (w 0xeac25e885d0b2e 0x1dec07d81530102 0xd1c26584988103 0x19c4353839509ee) (w 0x3ee4d580ce8187 0x6ce3bd81750eb5 0x12ba0f4c4a90a21 0xd3c1cb41ef896e)) (q (w 0xc2426689fc840f 0x43c12281088477 0x12a43ad88d6821f 0xd1604081750497) (w 0x1d4a1b4cb9317e9 0x27943614395855a 0x107609484ac877f 0x28a2234cb1b0fad))) (q (q (w 0x1b2c49944ad8a5e 0x272a25bc7770f02 0x12f617982f50b26 0x132e3b186eb0eb9) (w 0x13e65db86bb019d 0x12f41468aef0c29 0x6842ce82c513da 0x6842ce8590851b)) (q (w 0x276437e44bd858a 0xa9451f813a8a77 0x1544cb80ce8a7f 0x79c29f8bb7054a) (w 0xa342548493097a 0x8ec41441e7858a 0xa36417882b102a 0xf2c46e899512a9)))) (q (q (q (w 0x79e2d181e6897b 0x14fe3c1843d0e49 0x8422c5c24711e1 0x18340a0809d0462) (w 0x50613b8722813b 0x8c61ba837b0a31 0xdd63f984cd0fe1 0xbfa1bdcb0d0fbd)) (q (w 0xe6a19cca490672 0x228c29045918ce6 0x17ce20689ae8b27 0x2da4026830d12b5) (w 0x8c419283d10792 0x19f426684af0736 0x1ad4338834f040e 0x81e355868f0d5a))) (q (q (w 0x1c843a58323114d 0x1c5c38687030e3e 0x12a42408bb70e2a 0xedc26043c98a22) (w 0x9240aa43b788ae 0x31e0048061018e 0x29720aac5311099 0x9dc3e645f5976e)) (q (w 0x18561fc81088c1b 0x189e42682b90eb9 0x205a31cc8e71509 0x137c412883b16de) (w 0x29c4390463d89ca 0x1e1235dc7130e3e 0x1b1456c46bd94fe 0xb5e16b84a08d8f))))) (q (q (q (q (w 0x1df43bb867f0efd 0x1d040bb87828d9b 0xe8c0f685268db7 0xe8e50d842483db) (w 0x89a386cbdd019d 0xffc30a42278b46 0x89e11382648c2b 0x1cce23d805b019d)) (q (w 0x33a3e0c867019d 0x291a0edcbb703b6 0x2b74485481580fe 0x169c340840d098e) (w 0x110c0b880050776 0x1a0628885a90366 0x259a34bc1750d2d 0xe9203ec3bb00fa))) (q (q (w 0x1a5c03c809300a6 0x5c41dd868100fa 0x262a029c5110886 0x14145c0843b0c6a) (w 0x1f620687d480f3 0x30a1d2cacd08d5 0x167c3ae85050612 0x19c41d2834f0ebe)) (q (w 0x27044a586ad1206 0x110c0d989a5176e 0x165c24087450a22 0x59c26387530756) (w 0x110c0d9817112d6 0x33a061c35b0a22 0x2edc3ad81710152 0x1d141ce85110ea6)))) (q (q (q (w 0x18d64a38428874b 0x24bc067468181ca 0x9d42d98c128fab 0x1a3411786468b67) (w 0x16cc2b785b71702 0x1b94364853505e2 0x1a240e2895d0d72 0x1d443a387590cb2)) (q (w 0x1d52117c56f0fd2 0x133c29183c70b4a 0x8cc34685f10d3e 0x1d1c3ac81c512ba) (w 0x16d42b787e90ea2 0x8ce2b786eb0b72 0x132c11986590da9 0x1da2119c7630ade))) (q (q (w 0x1f437f42f18a16 0x1bfa265c75b1612 0x10fc39184cb0302 0x1b54178822f07d6) (w 0x8cc21b8659038a 0x8be3b1856f0b82 0x12043ad81670dfd 0x1abc3a94233845e)) (q (w 0x19ac33483bb06ee 0x1d6437c85f10dfe 0x19cc32b87510e8e 0x2e04220843f0d56) (w 0x5c42b786590daa 0x10f425f83ab0986 0x10dc11784810e46 0x1d8c11981410b0a)))))))) (q (q (q (q (q (q (q (w 0x8ce1378a3c845f 0x130a178c9c30a51 0x1c821bbc4c517da 0x133c291443f867e) (w 0x17b4174869d0aea 0x1e92220c351069e 0x132e0c3818b16d2 0x1544323c6d113d5)) (q (w 0xac428d86dd0be2 0x17ec3c386b50a62 0xb4415789490bc2 0xb442f886468563) (w 0x19240ad82588aa3 0x197c1348201067e 0xabc16885e10c86 0x305c092848c8c8f))) (q (q (w 0x1544349820902c2 0xb442f085fb0be2 0x191c3de8379055e 0x1a362d280a6891b) (w 0x153e50d854f0846 0x17b41cc8013084d 0x1184052835707a6 0x212c2a7855b12e2)) (q (w 0x19a4194832f0a0e 0x19cc41f88030f5a 0x1e1c35a86ab1436 0x25241fb84a112c6) (w 0x14c43de82d1055e 0x19ec33687f70392 0x29e426684e08393 0x1ad42a481c905de)))) (q (q (q (w 0x15442f887bd0f0e 0x1eb431087f70a62 0x12343c141c9907e 0x8240b081c90dbe) (w 0x20fc3d682b10aa2 0x25241fb85e10bf6 0x14c43de82d1055e 0x1e0a0e4c7f710a2)) (q (w 0x7263fb81c90c8e 0x1c7a058c17f0161 0x1942ee42b180f6 0x28bc59480ab0286) (w 0x1c72032c4a9098a 0x1012055c83d043e 0xbc45c241438f5e 0x1bc27d42d183b2))) (q (q (w 0x20b43c08175130a 0xbbe52c84b50ec2 0x11b2178c2dd0cf1 0x1a3c08f86c30142) (w 0x12140a840a18d56 0x2f408489f1010e 0xa2c109408782f6 0x96402382370022)) (q (w 0x27342ca80fd01fe 0x20041dc86030c86 0x1f8407288b7176e 0x269438e40118f02) (w 0x9a07fc83d01fb 0x1c742548921086e 0x1f2413b89ab1236 0x2edc32c8657116e))))) (q (q (q (q (w 0x4621e801082f7 0x215407f817b0e7d 0x9bc06b40ff8b32 0x1b5441d87a90a0a) (w 0x231a0bdcbb70cb2 0x2a34416849f0936 0x5ec42a88830b36 0x17841dc85c1116e)) (q (w 0xb7406b417b976e 0x167442a8b61046f 0x246c155817b0fc2 0x20ec3d48b0f0fea) (w 0x1e042e082a90f92 0x1b5407f89791092 0x8da0bdcbb70cb2 0x8de155883b0f52))) (q (q (w 0x141411b8b850fe9 0x176211bc2a90f92 0x127c1b081f70a4a 0x2a34145882d04ba) (w 0x1bc3e587f51236 0x3942ca89cd0226 0x5ec2ce88830fc2 0xee4321823710aa)) (q (w 0x2edc32c85e10daa 0x170415488b70f92 0x3fe07f88490f02 0x34c361828b04b1) (w 0x2a0a0bdc5e10c86 0x75c004852111a6 0x26743e4432f8f92 0xa4011861686af)))) (q (q (q (w 0x2ac4057852087a7 0x10163e483d30d2a 0xbbc4be432f865e 0x2edc1e98405065e) (w 0x15fc3e442ef8f92 0x984606871c865f 0x1f240eb8aa5054e 0x9b41c94261865e)) (q (w 0x2bc55882a6865f 0x25021e9c2610d2a 0xb1c42b85311822 0x1b9415481190ec2) (w 0x2edc35686b50cb2 0x124c4a08856880b 0x101441684790902 0x17e4372878102d2))) (q (q (w 0x22dc5db86ab0cb2 0x2cc177884f0196 0x2d2415483d3038e 0x1f241308695015e) (w 0x5b452d816884c3 0x982177cbb71002 0x9c412d426186ae 0xacc4c087c886af)) (q (w 0x215c3b08781022e 0x226444643d38fea 0x2edc3c083d300de 0xf4e3fa876102e2) (w 0x5aa202c43d146d 0x12162f083b91416 0x1921e9c87f07a5 0x242246c83d10fe)))))) (q (q (q (q (q (w 0x215224dc1cf03ce 0x169c424859d1702 0x15b45db868910d6 0xbbc12c44b59602) (w 0x12d43f089a901a6 0xab415a87810936 0x123439f87611236 0x22ec2fc871d134a)) (q (w 0x1ea407f86890d56 0x1f245db883d1076 0x3741aa42b58552 0x17c46142ef879a) (w 0x17c42f43558752 0xe4a190c3210bca 0x17c43dc8949046a 0x2edc4d58880891b))) (q (q (w 0x9bc25ac8b70f92 0x4a6094863e89c3 0x105a2a7c4ef12a1 0x271c5e045dd9472) (w 0x3f607e873e8c07 0x192a30bc59910a9 0x18fe36183930516 0x2734072826f1335)) (q (w 0x190c1dc854f0fc2 0x169c30b8bb70bc2 0x1d2c444454f8f02 0x2a1a30bc83d11ae) (w 0x172c1c983eb04de 0x120430b82ff0e52 0x20ec3d484c30b9e 0x1b9432b88b7107a)))) (q (q (q (w 0x1c721f5cbb70cb2 0x20f45308b61059a 0x213c1f583ab0a9e 0xb365db86590d72) (w 0x21545b084d510c1 0x153c5db845108a6 0x235c2618887086e 0x93c41e82cd10ae)) (q (w 0x1fd41548994859b 0x9b43b58baf0c96 0x1d8439f80d30dda 0x195c0bf81810f02) (w 0x2edc2f083b90cb2 0x215a166c2cd0e3a 0x235c1f5c7610816 0x20f425f87890902))) (q (q (w 0x102e166884f176e 0x120446b874b07d5 0xfae4278bb7107a 0x1bb40b6826d0135) (w 0x6043c0873f01a6 0xee443f871d0ec2 0x19642f086570c02 0x102c21b83eb098a)) (q (w 0x2edc41d88010f52 0x215204dc2cd116e 0x5fc055881f0022 0x215c4f187610162) (w 0x1cfc1368393056a 0x93c45b883d081a 0x196432b85e10136 0xf4a008c71d176e))))) (q (q (q (q (w 0x153c4bc87c905a2 0x1034197873e8137 0x22dc5db80ff0e3a 0xe4a055c0110136) (w 0x1b5413784e1046e 0x22dc5db86590cae 0x8de2a780111092 0x221405584f310aa)) (q (w 0x1c72055c83d05e6 0x102408542cd8302 0x2b8417f82cd0986 0x25e441e826103b2) (w 0x2ac3e480110a9e 0x98611b885508b2 0x16fc0e3834303e9 0x20b43b0840712de))) (q (q (w 0x173c4d7874b05fe 0x153c3e4883d0986 0x116413087f5059a 0x93c133826d0e7e) (w 0x2ae11b88550156 0xe4c25a80ff10ad 0x2edc32c86570156 0x1cfa008c011116e)) (q (w 0x26dc45888550c1a 0x153c4248bb7107a 0x27414940ab886e 0x20ec3fa891b0236) (w 0x442f085fb116e 0xe4a04ec761176e 0x10f401340ff856a 0x2edc07f411b84ee)))) (q (q (q (w 0x9dc07e40ff916e 0x167442a40fd907a 0x443f080ff01fa 0x1c740b3873e81fb) (w 0x20f442a87c704ee 0x2edc2a7843701fa 0x25042be894881ff 0x1ea424682dd0da2)) (q (w 0x3f442b88b71076 0x9cc5db86590dca 0x21fc3b042378b5a 0x116439f823713c6) (w 0x26c32b884f01fe 0x215c45b8bb70cb2 0x213a04dc4c501fa 0x20b44a0809d142a))) (q (q (w 0x12441c686e50c2e 0x2ac32c82f3094e 0x1f245db809b0902 0x3f442b854f12f2) (w 0x2ac1de871c8137 0x16743f0409b8136 0x2e243b0409d8022 0x12fc263848102fe)) (q (w 0x2745b086df0756 0x25e43e482d1109e 0x1b9404d80fd10ae 0x1c745db854f0cb2) (w 0x2ae24a84c2813b 0xb643b0882d10fe 0x7e40378781111a 0x1fd419f82f1038e))))))) (q (q (q (q (w 0x22dc3e4883b013a 0x215c35585f90136 0x17ec32c865701fa 0x465db80110bc2) (w 0x26e398873901e5 0x1ab435386fb13f9 0x1ce439888db176e 0x2762258741088a)) (q (w 0xe041c188f50e85 0x1334375809d0ade 0x10dc39d85a10022 0x2edc4da844b0e82) (w 0x26c2d2873d0e72 0x111439c873111b6 0x2765db86ea8137 0x442c787430ade))) (q (q (w 0x10dc2d087410e72 0x112c39d84450892 0x15bc4a440f38b4a 0x103c1698b3c81fb) (w 0x27f418288ca81ff 0x1bac4d682350ae2 0x1c9c07f868910c2 0xdcc21b87370e5e)) (q (w 0x141404d8739136a 0x44266844b0e82 0x1cf42d2873b0b42 0x1684008409b81e6) (w 0x2cf4104801081e7 0x1d0a11bc40f0b42 0xabc36a87230a12 0x1f1416482a9055a)))) (w 0x4c3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,981883686357368922),(6,1026919682631073939),(7,80274013634694),(8,1982578),(15,62871522074282909435568268),(19,76472675203001665087537184),(23,516126),(26,7674750837912398561415),(27,6752269527285920596103),(28,65289410679054060817121415),(32,14497218593),(34,14362787926),(41,932345738648887327),(43,11745411211),(45,7896138809287613046923),(46,8117288054694178029595),(49,842269347316768798),(50,76473192193775871242510481),(52,64684246648839161850224670),(58,23576488605835282509545478),(60,34714856927622683814002476285144458014709600763938),(62,8412701704687944147089),(64,14832697374),(67,37887440262410855085571806536318197903),(68,8412701700289897635985),(69,563008783467921468),(71,51989713904173907562283144),(72,9335142475223409205418),(75,84122371072030),(77,119311441264664),(78,66528238952536),(80,3357640721874572009491),(83,14362820694),(84,8412647638952427331729),(85,120411020066973),(88,125358755258513),(96,13892706334),(97,73450287294868146985639964),(99,4462655047742850250367179798225035),(100,995394484165582994),(103,1425470),(107,7626493056676983223133020365422626),(109,117570471175457090184601610),(121,1761394),(125,11806974655895043506208),(126,4612231017211399487548),(127,118207701049368),(128,7969961829224621981831),(129,1630371791766110250),(130,4612231017210392854557),(131,36574286205931623916429337),(135,7969808679346279465096),(136,1062978719843835966),(141,76472675203001115331526681),(148,3948013103325702045758),(150,1693488158186725437),(158,119859250946183),(160,702645112874147868),(161,53171148235782918179226918447921438726),(163,1053957225595887754),(165,8154303151577884762267),(167,121508719665298),(169,133055739658270),(170,1135033557250302054),(176,11585073225236054728730),(178,121510733422799),(179,125359090770065),(180,10551816850933027127318),(181,10551816850933027127310),(182,10551816850933027094542),(183,10551816850382935736334),(185,10551929455767118389273),(189,153523003167104309697983012889),(196,203417369329699),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14362001441),(203,92918531571846),(204,99515601338502),(211,563016481727365219),(214,215507903242246),(215,3763586179589405425670),(217,15369207841),(222,1035927981598785704),(223,101716571013289),(224,128104850071694),(226,4612231017210392854588),(228,9150639005135713271863),(229,163831125205002),(230,163834346430474),(233,76472970648196653763477643),(234,1139547610224910496),(237,129207784562827),(238,247614909629780803111612596248),(239,32342566113845914806902846),(240,1121522215793639576),(241,130305752514731),(242,986407079677386912),(243,139100771770541),(244,139103053152289),(246,9298217483318403924109),(247,3948017612972643303450),(251,93468018327591),(254,1058470170803470504),(259,156547669297411121435583051938136097832974),(263,30225285555901250278801426),(264,4206308038458818846738),(265,282270278373146871828672757766),(271,1121521662279524497),(272,8486466158589753508040),(273,117570471193471488694116358),(274,1089971177462849682),(275,56221839838157080735432850),(276,8929210537655454359691),(279,9150287690829002162204),(280,1630361895557537869),(281,11437526309087281037343),(283,968357486728208408),(285,108203325485547936780312655),(286,6973707030560253272199),(288,139102986346675),(293,139103053611036),(296,1058470171273437386),(303,85771570913311),(304,3083225876004978575409448755609624),(316,9150125523854927757336),(319,269901155141203033518137425948),(320,12765561280206010277919),(326,7261716727097430492021553269260367),(327,7505387856700126030729720984199195),(328,1414163272303001642),(329,1414163272303001626),(330,16616688734915927710245041187701604370),(331,1414162721943142426),(344,1116988924452987000),(349,8670996654669971448011),(350,3984978655114472964138),(356,3383355),(357,1121521664963879057),(360,1135036313881764015),(362,1288077324264357913),(363,4908922549543367731301987044016178),(365,516151),(372,2028466290842674116885172300431366),(375,57496048109911269118097682656053641235),(385,309519770386672096487546535967),(391,12027736550504451858438),(394,936862535436583047),(395,102265387196474),(396,9187568545176204550346),(400,4746653365566915461945483857084550),(405,76473708765682324085145753),(407,279256165937053721),(410,4206308038458818846743),(412,8670996655769617293516),(413,136355079921832),(415,1441220604195176480),(416,564567458592767445992035500180),(418,139103053611041),(422,145657470238016244339653328211612732047366),(426,8634058125027579355278),(427,93696215411453014768295958),(429,119857237147681),(431,1053963273782313099),(435,1058470171944280203),(436,981886983817388059),(439,579422739617679909790434885779),(442,8634112156672665083962),(443,1026941675212374169),(445,8634112154473641828406),(450,111611974221965),(451,8412701699742960402574),(453,2028466291749516073564784185065478),(455,222109201014823),(457,34088887451680),(458,927827290380279867),(459,1504246261309063182),(460,1504246261309030414),(461,1504245711217672206),(462,85772107784223),(464,104580717121460849666023450),(465,1932092624492707862),(466,85767141728284),(470,15052993570294656000066),(472,30226244908204568443682882),(473,13356005718149586182223),(474,69823878784447326914224270),(475,990905730965176473),(476,3547423),(479,55011437846606110389428250),(484,136354274082849),(490,12470512453668838203410),(497,995415378779332754),(509,118761215697041),(510,1103514964244193426),(512,8154420235271450837128),(513,76473598085217881895428256),(514,12618117929805699014681),(518,13490135185),(520,8929210537655118545042),(523,8412566580757211185309),(524,65289927079803932852248712),(525,117659959230487),(526,579425459663930040273724751886),(527,1139536064883138775),(529,1540279456911474758),(530,1540279456911474710),(531,1540279456911376406),(532,1540278906820018198),(533,9150404799259163983904),(534,8412701705241391390923),(543,11807051193449007480864),(544,93546610469670235823222379140397957382067596961136646),(545,10470228001),(547,1134992876326101023),(551,9335034373986998501454),(559,120410483171473),(563,1558296054712647754),(564,8043618185727237677083),(565,1558296054712582170),(566,1558295504352788506),(567,708167595791297905581151739926),(570,6936818045462168944774),(574,986403777450582091),(578,71031291772807053184327706),(581,4237653393172309381272387603001052294428246045),(582,123617277223554400372670496),(588,1135036313882042570),(589,1139543759182487725),(590,477436539572674570),(592,3407934),(597,127005338247303),(598,202326046023784),(599,12765628834750780792858),(600,842269348123074694),(601,12322888959833724805134),(603,846824135369770964976767582230),(605,842269349062525062),(606,465521976333532556917394300990),(612,8412706203892477853849),(613,1630431714076123171),(615,194620672491619),(616,194621209395299),(617,16242262243),(618,136351656902713),(619,15705358563),(620,96720965439677298788204576),(621,73450582456313818746601626),(633,1121521665501135008),(636,120409073991835),(637,3357586662186302021646),(641,414381199000584218),(644,113648361943039489184948280),(646,450391852064268298),(648,10470162465),(649,626472622208501124104784871568),(651,1032479775976032704315389599826),(655,481939041164967978),(656,1058448728716075162),(657,522480785270915134),(658,130305953980587),(661,9298276038911934242894),(667,139104597401805),(668,1139539913509036205),(669,10201727033),(670,8929291613443661979830),(671,1116976276444995614),(672,130307833036972),(673,76170997623369657875005612),(680,309521281802277600145097261090),(684,8929278100439849910302),(700,279240771163570190),(703,11745321099),(704,13724936103172250435636),(705,120960775856281),(706,4612231017210124419128),(708,6899911046515263742099),(709,139102986379445),(712,1932087675817869326),(713,73450914353572713774268550),(714,10551929453568162258970),(729,4237642504136567911243672469065987765041569826),(743,14497194144),(750,69823878649325592050483357),(751,10551803340134145040406),(752,3539006),(753,14351864145614343323654),(754,8486466158039661658246),(755,14955417426364607916704153666395979791),(756,213311967100962),(757,34458075482583139919085586),(758,14942159955973048975366),(759,15089733908562725388294),(760,224856839192610),(761,1026942225773437073),(762,13893034119),(763,3481969),(764,3514655),(765,3547451),(766,1117021357562339383),(767,102265051635847),(769,74961518347383021728104592),(770,188030850195478),(772,856727655831627959765636988954),(773,9187505490932324892829),(775,1026941675816779983),(777,396364600662482975),(778,7859263322892843270280),(780,216060746170402),(781,2332724719933924086383570313297926),(782,3187043),(783,162184676409378),(784,222108060123170),(785,1491007),(786,708167595791297905581151739918),(787,1135033560404377661),(789,65288746528717261354746001),(790,14647165200672710262850),(793,1135007165749575709),(794,391858252256100374),(795,963869287847886934),(796,1139531664017686696),(797,921139219441970303187357696050),(798,1666464917665529957),(799,18740527172059267785285654),(800,61479310120983581885907998329176211490),(801,3547447),(802,14315123807345938333762),(804,32989308665882),(805,279253966913945622),(806,1693419988130259005),(808,14020088512500852293692),(809,136123914156996099916325082968517188337670),(810,80273610948638),(812,3383358),(815,3547457),(816,3285347),(817,614088989689740372977409851544),(818,1035926881885814886),(819,37783396492986989851140125),(820,15052993570294320398402),(823,136128068501605072126751667825461470355474),(824,3481935),(825,3514703),(826,2028466291749516060052333485178886),(827,544999332492329016),(830,3948017612972844769342),(831,111829881547431942942285874),(832,3210102802481974534175),(833,9335169527061367455956),(834,4612231017761222754366),(835,12654745675335915978766),(836,3440702),(837,12765709898993713274909),(838,15503671382),(839,3514715),(840,247616118703174372530829410332),(843,5756041752418271371295),(844,1116972981198831736),(845,1053941280395296874),(848,15906570445),(849,1067474622420189356),(850,1139544861982884040),(851,3481959),(852,32989308600346),(853,3506238),(854,3473470),(855,827042477460455760500823244872),(856,3416427),(857,14228791503),(858,3481963),(859,113813212414112),(861,916151800548384049514618216498),(862,916151800548384033569820262430),(863,32438948806682),(864,86441553801710807428620317),(865,279240771163602966),(866,1135043453391888414),(867,113648325319807451179450398),(868,3449203),(869,1035941169831927838),(870,916146359718112981084990226462),(873,12618090908207934595091),(875,1504253408134668358),(876,8634058125577939419334),(877,136349643374625),(878,68723436568618),(880,1139544861848600785),(881,122408203798455938494070850),(883,34760417753075723381891134),(884,4243233078742872473638),(885,544999333499174974),(887,563013732344234046),(888,1040445325121503367),(889,1859767),(890,708157923277643610149401911318),(891,27808651491857247890653213),(892,11806479223652149010464),(898,7018293144695921571928420030791706),(902,113810594652222),(916,114859759342597480827494432),(921,544759813870330041636440072254),(932,122407096840658888262115334),(933,125359158263965),(963,3473467),(966,563008783870550058),(969,927840490828922958),(971,1135006073687965820),(973,9150566947541339070491),(975,7822338331537795268742),(977,4243233078743140909098),(979,1116992767172804638),(981,1026919683100868776),(985,129205167055014),(986,4161069071),(987,130306826453197),(988,1842040973782655010),(989,102816485294234),(991,13892706443),(992,932356186828791870),(993,9150404814659709632569),(994,517946946456313882),(995,76171255895747754084253752),(997,1058449279075868826),(998,544992185666748472),(1002,113812003971134),(1031,7505090787060779112545627602010162),(1034,13892722831),(1037,846820508149126327687409426454),(1038,113648177664763678119362614),(1050,11437787517865735675935),(1058,923324245609709713),(1069,196819561537571),(1071,8634058125027780444298),(1072,544992735422562360),(1073,2629919),(1074,1396182408629731366),(1076,409860003831472150),(1077,3449209),(1078,396364600662540310),(1080,1292580927314640918),(1081,103366957998188231465033759),(1082,13892706439),(1083,1693419988130259032),(1084,8486484160886587252763),(1085,71032730812568866141888668),(1086,12618090910408166268950),(1089,8053997654),(1093,11806461176817912307744),(1094,10551803340134145040398),(1095,68916852234211894783967389),(1096,2028471242300489109506482273075206),(1097,579424855274829801477872648337),(1098,10552235702191046967310),(1099,1657393389329047629),(1101,65893320060404834345877535),(1103,12618090910408166268998),(1104,309521583517151596751792594978),(1105,1094477525801844870),(1106,113812742217870),(1108,1441184320109936669),(1109,981904030141407378),(1110,2629947),(1111,1026941676017680538),(1112,125358889861273),(1113,1139513522008596634),(1114,963850593868234838),(1116,18740564065534770753519638),(1117,3449143),(1119,119860794843279),(1121,8634058125027579117706),(1122,3416379),(1123,8929215044004330766538),(1124,76171477310752275358351477),(1125,30226244885683271100694562),(1126,8634062628076712550547),(1127,1139536064547512480),(1128,7416487435122425118868),(1130,1139536063943147673),(1131,139103523545288),(1132,1139531116141191322),(1134,4243165518152533000218),(1135,1504317188130594886),(1136,37783174879837282938126358),(1137,1035948325181448397),(1138,36574249186331140179812377),(1139,16980418780),(1140,3449175),(1141,12765664862997775466522),(1142,1090001416650145997),(1143,62476251402708054862894843431422951458),(1145,2547999),(1146,9335169527061367455961),(1147,86743637570071885569638431),(1149,599233709255209296722970951818),(1150,1053969871657287846),(1151,3416445),(1152,1062978718233223343),(1153,3416411),(1154,4219253764885110406635521900691482),(1155,9150638968851158327395),(1158,120960977551507),(1161,12618523262569463603279),(1162,8670987648019868377263),(1163,138550948626493),(1164,1035930179346415677),(1166,5132029055486136968685132136964300),(1167,11437499272096421175318),(1168,139102717714577),(1169,1612355193964904486),(1170,9150287688078612226075),(1171,12765664863547799822362),(1172,1053905541636317214),(1174,102816082436235),(1176,1035930179346415643),(1178,13208337187768711700553),(1179,12618117929806504124441),(1180,1040445877024571527),(1181,972895730300797011),(1184,1711436585058926652),(1185,4243030392569445408790),(1186,8929282601847367581901),(1187,2809918),(1188,563013732276879420),(1189,416),(1190,3039543),(1191,2028466291749552967052931537059858),(1193,102816753819802),(1194,522480784197009458),(1196,1116992773615460380),(1197,2028448957264014187361744988487686),(1198,4612231017211466842174),(1199,599233709292125307270466224332),(1200,13651153631026661179442),(1201,3416435),(1202,114861825377949682839814200),(1204,136349642858551),(1205,118761148645521),(1208,1630371791766306890),(1209,8080642292017880490119),(1210,9335142501614775640217),(1211,1117005969499996217),(1212,16242229475),(1213,7674768860558251925640),(1214,129207784136843),(1215,129207784038539),(1217,3800425643785434152982),(1218,129205167054990),(1219,990912328638898323),(1220,1053928081825472543),(1222,986406529451647123),(1223,9298001285247925452954),(1224,8117553796211801292946),(1225,990912328639144083),(1228,842269349196808334),(1230,11745288327),(1231,1089987120515678387),(1232,1103514963975757970),(1233,1441184320109928477),(1234,139103522988177),(1235,9298086821201158496334),(1238,3449191),(1239,125359158419656),(1240,103371201177185291808202822),(1242,125358889951436),(1243,136904500256972),(1244,113811198910599),(1245,846779546028318867),(1246,26296202859679909463449626),(1247,1116994974383554617),(1248,1116978477548183583),(1250,1094477526070542490),(1251,14765596832),(1252,931043344219167655751412547668),(1253,1139544861848600780),(1255,517946396431958042),(1256,139104597270716),(1257,8634062630277010899082),(1258,851278746333962378),(1259,86441406115155582617075737),(1261,100063678767134),(1262,71032730812578761746538634),(1263,120960171901073),(1264,8634067138824709456076),(1265,11806479191216153165853),(1266,819734302857355287),(1267,1094478076094660755),(1268,104576031414278396255133725),(1271,103366643605651),(1273,139104530284757),(1274,120960238985369),(1275,8929070911221921120426),(1276,103367622207080622914215958),(1277,139102180843673),(1278,1612355193965133894),(1279,1396146674501828630),(1280,1026934525031293073),(1281,113811198886033),(1282,1896081970489475142),(1283,83568722632727),(1284,37783396502004084039499810),(1286,1139513522210095258),(1288,139102918713405),(1289,103367400792108542871592982),(1290,1062978719843836079),(1291,3357663246472329019406),(1292,1026919682631098536),(1293,3514711),(1294,3357586677029776121870),(1295,116562259484750),(1296,96218677207186),(1297,7870515857365382719099762630737952),(1298,16617114724944771795730637837180223498),(1299,104576695564619044209549341),(1300,202324166148200),(1301,76171255918323485374070991),(1302,68916815309192502525001883),(1303,13758603409),(1304,1121521665433641105),(1305,202317387866183),(1306,12507189738243388162054),(1308,127005338452137),(1309,1058466323049701515),(1310,11437373169657520209951),(1311,103366643761299),(1312,113259898847265),(1313,7707625170971151912696707281289250),(1314,8707921672962785788108),(1315,174),(1317,37782953631507185939152930),(1318,136351656837177),(1319,120960976576539),(1320,1089991520709894349),(1321,1103511116020621519),(1322,544755278406032920444406988938),(1323,76473745623141674552754376),(1327,86441553689108172293513230),(1329,117112150016144),(1330,981902930495561874),(1331,108208011476515446937927710),(1332,68916815340722098231640220),(1334,1040445877025063113),(1335,1139544860908806301),(1337,9298217483321558556876),(1338,10551929453568162258958),(1339,4206308040108220506130),(1340,1630361895557636173),(1341,767575721133716148941920321551),(1344,1089975025887764626),(1345,8929066404872709161106),(1348,1090000317138518221),(1349,1094495119531794579),(1350,86441553801713007995387935),(1352,1094477525197996179),(1353,13208332681419164295238),(1354,1040445326933483655),(1355,990912325082046547),(1356,8043600154838469697559),(1357,13355924648406880313355),(1358,1116994972370288697),(1359,4464634531777159290905),(1360,1612348596895367238),(1361,76473708765685620539818156),(1362,8929066404873044705419),(1363,27808651550416138681237526),(1364,13651113095330338922551),(1365,1103514961828012178),(1366,981897980947316763),(1367,11745214503),(1368,98416425255046),(1369,8043744286519219970071),(1370,8671005642625088069800),(1371,1058466322848276625),(1372,129204361502859),(1373,100617059156103),(1374,788210208669253766),(1375,138554371711148),(1377,990912328974688403),(1378,113259563843727),(1379,6715317454403549782043),(1380,11437499272096421175334),(1381,9298212975317508284491),(1383,13872514559911175979064),(1384,282270278373169389826809610246),(1385,563013732276879419),(1386,1026939473034977425),(1387,136351656124446),(1388,13873068562588792979486),(1389,125354862911633),(1392,129207784546474),(1393,11806479223651947700256),(1394,12617969311018801094687),(1395,2435231450148756340742),(1396,8412557571359201657000),(1397,1026919682832433320),(1398,103366643802282),(1400,3689592037711708176390),(1401,133055739748507),(1402,98967590600734),(1403,626472622319213121990771024044),(1406,71032804599555056316268682),(1407,12618036865563303231567),(1408,1139544861848338604),(1409,130307833036971),(1410,103371644007166285533864018),(1411,94904587999884968685109298),(1413,136349642858526),(1415,1058470170803527855),(1416,119857237680263),(1417,13208386729564038815782),(1418,128651249950750),(1419,14765260889),(1422,96218610016391),(1426,788223404419457159),(1427,788223404620783751),(1428,125358554357905),(1430,1058466873409249419),(1431,11585257889863207108638),(1432,3948013103325701980174),(1433,1139514622124163105),(1434,1026941124114383005),(1435,990912328639144093),(1436,113813010899089),(1437,9150422813659485626426),(1438,83568655515672),(1439,9150404799260976144438),(1441,8670987630975357599883),(1442,941344690761965702),(1447,1026941122302419098),(1450,8670996655768945770638),(1452,224308023345251),(1453,9298194954321929101383),(1454,1135043460975263849),(1455,1135036313881641130),(1457,1117021365884239977),(1458,1116991675178483832),(1460,13355924648408021327914),(1461,981870491076845706),(1462,7674777876003038527624),(1464,139104060399804),(1466,9150404784419448447030),(1471,9150548930945954291766),(1472,1693419988130259000),(1473,61057653792573688533327926),(1474,129205234262191),(1476,1711436585058926621),(1478,68915671624569631903293594),(1479,8412701704141611344079),(1480,85222285762590),(1482,11437373169657520111647),(1483,120410617364555),(1484,8486484121854260568154),(1485,963853886832238615),(1486,98967590600848),(1487,85768014356507),(1490,963870386016215063),(1491,1094476967924981783),(1495,1441184869798633497),(1499,63),(1501,9150548945242827260056),(1502,126454038577185),(1503,9150688561780017922200),(1505,9150548933144977547322),(1506,96218609991815),(1507,1950125162796302374),(1508,13208332681419566997542),(1510,161635054706711),(1511,1657384043480326221),(1513,1053955570891857998),(1514,111829881506892948957519927),(1515,1914089222441812010),(1516,113811198918795),(1517,1058466873409659027),(1519,1058466322915647623),(1521,113648177664765879021682744),(1523,1135035762783133774),(1525,940910601334199779885021052988),(1527,9298140900131283918875),(1528,12281905238),(1529,1103514962096447634),(1533,8670987639219748421766),(1538,139102919458976),(1540,842273747645841542),(1546,11584825526706189361181),(1548,119857236893723),(1549,9298217483319410811034),(1550,12483747926),(1551,71031291808897980798419078),(1552,1139531116342124698),(1553,1116995523670270072),(1555,9335169515515353694236),(1557,11585037196439035527179),(1559,104580717400684026562592794),(1564,9335151500013440573595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2453953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133427b832703b9 0x141439b87270e7a 0x15cc35686a70f9a 0x1a244358b810ae2) (w 0x103c59e896901fe 0x166c3a085a50e76 0x7a20eec5a10022 0x5c422184c30162)) (q (w 0x15bc3a181dd01f6 0x1784435865f1702 0x3fc04d87390d12 0x25a43a085a10022) (w 0x1cec2078b3d0b36 0x28443a1409b8b4a 0xcfc5c087350726 0x195c36a812502b6))) (q (q (w 0x8dc16482610c96 0x1d044b4809b0e5a 0x166c59e80110e76 0x3fc20785a10b4a) (w 0x12a4261409b8e4a 0x3fe17185b681f7 0x420eec4cd0765 0x165c00841e98b3e)) (q (w 0x273c5278954846f 0x2bdc58042618412 0xb36249891c856b 0xf2c39a843d105d) (w 0x2aaa16cc4270852 0x26a05ac0b50ac2 0x8401f42f181a6 0x8621a810d11a2)))) (q (q (q (w 0x2e6a01fc49308f1 0x1574008410d85e2 0xc1603f871e85e3 0x2cc4417434383f2) (w 0x29ec2bc438190a2 0x7ca1c1c5e10c86 0x39444142b18562 0xb6c3c1854d0706)) (q (w 0x271415381ff0fc6 0x1c7c5938b6485b7 0x1eec16d89c10586 0x308c4518783054a) (w 0x6dc15842db854e 0xa9400282db1502 0xac451f86988563 0x1ab435a81dc8707))) (q (q (w 0x12044f48782871b 0x216416385d30ec6 0xd3c28c852f071a 0x1aac34783831022) (w 0x155c2b686ad0d6a 0xb6c008884b099a 0x7fc1a186890d92 0xecc4e9882e8767)) (q (w 0xac434c80b910a2 0x173442c43b38686 0x208456184810ba2 0x2614037839b0612) (w 0x277450a83470a5e 0x19cc37283b3161e 0x212c40886ab0cb2 0x1a6416d89790686))))) (q (q (q (q (w 0xb4c1c182a90562 0xac434c821b0fc6 0xe3416888508563 0x20bc1a1881110b2) (w 0x270403984fa8707 0x156c1e88ae70f06 0x2d0c42884cd16d2 0xb1c0e987630362)) (q (w 0x1ab436486b50706 0x2104401882f0d12 0x10c4bc8811050e 0x7fc5db8aa5054a) (w 0xb6c42583430022 0x6c402b40438562 0x25c202bc84103a6 0x15c42c894108fa))) (q (q (w 0x1b9435a855b0786 0x1a2432c86ad0d92 0x10c1b38851099a 0x2edc1528aa50552) (w 0x4442581ff0562 0x148a021c2db12f2 0x1ad428c867d0b86 0x15e1a78bb70d5a)) (q (w 0xc343168a930251 0x147c0e58ae70c5e 0x4a634489ad069e 0x1212021c043054d) (w 0x1e0c4e08bb70226 0x208447b8a748397 0x1f8c3c185a51382 0x7d40d481b9176e)))) (q (q (q (w 0xa940218b650586 0x76415381ff0f76 0x10c51c898500de 0x4ac0e541b983b2) (w 0x15438f807b0d32 0x9943f141cb8372 0x74e1728a7504ce 0x1b6c42288b1010d)) (q (w 0x195c2fc81d31382 0x196435582a903e2 0x2b441082a3054e 0x274c46683df0172) (w 0x1bc0048135158a 0x72c3c18bb71082 0x1ec03b86988013 0x26004871f010f))) (q (q (w 0x2bb20e9ca910021 0xaf40e380430bba 0x4ac4d288590a62 0x1e0c42089c10db6) (w 0x20bc4088bb710a2 0x1c7c04381cb0012 0xc3c10380f28563 0x200c33e84211042)) (q (w 0xe6c00d87ad107e 0x20441a786ad0ce2 0x21641638064840f 0x81c1bc86450906) (w 0x178c2f7817f0cd6 0xc9400d81230ec6 0x17e41cd816b14be 0x1ab435585790ce2)))))) (q (q (q (q (q (w 0x1eb441f88030702 0x2144417834f1082 0xac404c871f1022 0x1bc004871f010e) (w 0xc143c18bb70396 0x6e25282cc8013 0x16840ca81750185 0x14440d9844300fa)) (q (w 0xb8c430407d82e2 0x290c285843b010f 0x25c15c86590dca 0x1d9c3c189a50f0a) (w 0x1f43a287790ee2 0x6cc5db85a1032a 0x1f62cb84430a22 0x14440d9808102cd))) (q (q (w 0x25e221807d08ae 0x19da043c50b010d 0x19a417185f10af6 0x21c1708a430906) (w 0x1d443ac86590dca 0x2241ad81750e8e 0x22c4594844706e6 0x114c04b89c1134a)) (q (w 0x5c45db807d086e 0x165c22185110366 0x1c040bb86fc80fb 0xf2c2b785228113) (w 0x4941578292812f 0x121c29a86ee8187 0x48c1a8846c8397 0xac608f82ee840f)))) (q (q (q (w 0x2c1a166c94f072d 0x4216dc20904d2 0x168c00842ef87ba 0x86610c8010860b) (w 0x42186c5870021 0x228c008430f8ad6 0xde62a684d2864b 0x421c0c5650021)) (q (w 0x153411243838ace 0xe362a683e6844b 0xf921cdc3d90021 0x15341f443b38a9a) (w 0xf4e1f08010877b 0x421ecc5690021 0x15342d543dd8ac6 0xf962af801087c3))) (q (q (w 0x268210ec21d0021 0x15344bc43e78a9a 0xfae4f9801087d3 0x257a203c54d0d05) (w 0x1534463440b8a9a 0x114e5458010888b 0x23d223ec54d1511 0x153418c44858a9a)) (q (w 0x12962a68a2a8633 0x2bca25ac54d1549 0x279c00844d38a9a 0x153e2a688c889c3) (w 0x422aec54d1545 0x1534195455f974e 0x15862a68a508657 0x27da2b1c54d17d5))))) (q (q (q (q (w 0x15343e345658a9a 0x144e2a685128acf 0x23b22b4c54d1289 0x1534114456b8a9a) (w 0x15f62a68a808453 0x42295c54d0a55 0x153447d4587938a 0x165e2a68aaa8b1f)) (q (w 0x14f22cfc54d0c11 0x1534407453d8a9a 0x168e2a68a828b43 0x25d2201c54d0805) (w 0x15342ac45ab8a9a 0x136e26d80108ab3 0x2421fec54d07f9 0x153420840918a9a))) (q (q (w 0x54e2a681528823 0xb5a25bc54d096d 0x153431e42d78a9a 0x164e2c980108bbb) (w 0x267a300c54d17e5 0x153424d46098a9a 0xad62a682b48937 0x59a008c07d0021)) (q (w 0x13345b4407d8be6 0x138425d82a48a9b 0x2edc24481ee89c3 0x1ab42668bd683df) (w 0x2edc405880d0be7 0xaf45cc851a8c1b 0x1f4a28dc6ad0d6a 0x1fc230bc7df057a)))) (q (q (q (w 0x2c4a316c7f30dd2 0x134c079462f8a0a 0x1f6c20f44d3886a 0x107c08287e4883f) (w 0x1d34240844b0fc6 0x161422684d4820b 0x107e3f18bb7086e 0x1f9422684d5004d)) (q (w 0x10dc3f18175083e 0x1db45db81050e9a 0x269438441058896 0x21f420d87db083f) (w 0x11421b86ab1436 0x18f65db81050fae 0xfe623b83f90889 0x46c2b588b10e55))) (q (q (w 0x2edc3ed87e3090a 0x18f42498105008a 0x15ac2de85d28c8b 0x18f424987db136e) (w 0x5e432245bd820a 0x15ac458872b0e9a 0x18f40828493090a 0x1db22dec5bd0fb6)) (q (w 0xf0c23c81130d86 0x11643958179084a 0x1f5c3ed89b70922 0x2edc3558a1b10fa) (w 0x1d340828045086e 0x18f622c841a82f3 0x19420bcc10502f2 0x1e2c15c82750916))))))) (q (q (q (q (q (q (w 0x1b54372874d0fa2 0x4140228b750cb2 0x1f940bc87e30b0a 0x41621b8bb70b7a) (w 0x178c1118c2b099d 0x83c15785e90c3a 0x10844b0852309e2 0x1b243e8878b0fb2)) (q (w 0x16d42f085fb0d12 0x9d42b786590daa 0x37407184370b0a 0x1f7c56987ce82f3) (w 0x108c23e83c3166e 0x83e02286231362 0x19a434887b90389 0x5e443e8425078e))) (q (q (w 0x1d2c1b9820f0652 0x113422b88b1008a 0x1f6c3e8878b0fb2 0x286c3b68105027e) (w 0x196436a85b50d56 0x5e621b86230ade 0x15bc328827f0b91 0x16140bc84d4841f)) (q (w 0x5e631184370b5a 0x9fe22a82cb0e11 0x4143ed81790fc6 0x4143ed827e82f3) (w 0x11e408982d484ff 0x24dc43e83c30fae 0x2edc35585f91436 0x1db421b8045174a)))) (q (q (q (w 0x9fc3f1872b0952 0x9fe08281790fca 0x1f6c13f80b10e11 0x5e43f2841f020a) (w 0x251c43e41058fb6 0x9fe0bb876c82f3 0xb2e3a681750ed9 0xca617c84090681)) (q (w 0x3140a68b290981 0x1f6c56d82ca829b 0x19c04684c88597 0x1c22046c03d0e96) (w 0x53408442cb8596 0x1caa0a6c0671162 0x2b5213fc2cb04fe 0x135440e42cb82fe))) (q (q (w 0x7a431186590daa 0x87c56d8b7f020a 0x1f6c16580b102fe 0x1db420d88688683) (w 0x271c5df440984fe 0x1f941578392883f 0x1c22210c7cf04fe 0xe242ec43418682)) (q (w 0x1dba211c2c713f6 0x95a22acb951592 0x9fa12bc259179a 0x12a4221448b8b52) (w 0x132420683448993 0xcb449a43458a22 0x132636486ba865b 0x20e2278c34f105d))))) (q (q (q (q (w 0x139c4048a4503be 0x16f641384eb05f6 0x5c40be89e30eb5 0x1d6c0d989e28c3b) (w 0x68c0d2819f0f2e 0xfd4193834c8367 0x10a42338517009e 0x209c1e588dd02f2)) (q (w 0x285441c81b3092a 0x82c0d587ef019e 0x139c325825b123e 0x1ff43ce84eb09ba) (w 0x1784321865f0f2e 0x1284481868911d2 0x12040d1819f034a 0x6cc072877a8367))) (q (q (w 0x19940f0861d0986 0x16743ed859b008a 0x13b427485bf04ce 0x16642f0865f0f2e) (w 0x68c0cf81a5046e 0x78616987da8367 0x96e46e81190ef5 0x92c2408493104e)) (q (w 0x8dc17b81b311ce 0x16740f0859b008a 0xd360bc88268367 0x882274c49311cd) (w 0x14641a384770972 0xf0c41c8531099a 0x1ac4404842514e6 0x1a24250898311d2)))) (q (q (q (w 0x3641a684e90f2e 0x6cc21b84590e72 0x199402287db03c2 0x8dc2cc859b0b3a) (w 0x67c17b84e7034a 0x1d6a0d9c2fb0346 0x21040e284950572 0x1fba0f0c4810366)) (q (w 0x237425e89610516 0x1b240f088270796 0x153c0e286890552 0x67c3cb81b31082) (w 0x78624081a50346 0x10ec525826b1701 0x21043fe879d0872 0x9bc33b42218366))) (q (q (w 0x19940d988410442 0x78418287db03d2 0x23fc2e3868910d6 0x68c0cf87970942) (w 0x131a110c481034a 0x16bc39c861d1452 0x210421b843d0b62 0x17dc2f0865f0366)) (q (w 0x1f32135c5c50d5a 0x6cc1a6c8410f86 0x6940cf81a30cca 0x7a43cb822104d6) (w 0xc140d2819f0346 0xc141a6422183c2 0x67c0d181e90cca 0xd360d9826b834a)))))) (q (q (q (q (q (w 0x10ec3fe879d1411 0x8842e685cb069a 0x6cc42084a111fe 0x67c0d184810f2e) (w 0x2e020f0c1e1034a 0x6cc420822184de 0x19942a7868910d6 0x16a42d280f30fb6)) (q (w 0x67c0d981e11032 0x1d6a0f0c1a50346 0x2b9434584370b06 0xf2c083873915ea) (w 0x21040d1819f034a 0x2a5c3ad41078366 0x1fbc10482b312aa 0x71c37885650f3e))) (q (q (w 0x3f4298851d0552 0x139c252883906c6 0x93c3cb82fb05ee 0x67c0d284a10d62) (w 0xbf422283470346 0x71c13087ee8567 0xacc2058529142a 0xbec2738107104e)) (q (w 0x1e5c42084eb05fa 0x1a24474854f03c2 0x67c0d284a11206 0x6cc20783e10346) (w 0x1992083c0cf049e 0x41c40c85a50442 0x6942a7868910d6 0x6cc42081a3033e)))) (q (q (q (w 0x130c30e8738820f 0x1f0c3e68437087a 0x67c0d285e10cbe 0x93c0d988410346) (w 0x7a40798665008a 0x67c3cb824f020e 0x41e0f081a50346 0x23fc2fb843900f1)) (q (w 0x128435686eb10d6 0x153c33286370d12 0x1f6c18285a70b52 0x1ff43ce84dd020e) (w 0x67c3cb81b31082 0x1e65db81a50346 0x128448189e90ef5 0x239c24082f70496))) (q (q (w 0x1e42748bb7104e 0x287c38b41079072 0x13344fe83010db2 0x67c0d285a50cca) (w 0x210417e82fb0346 0x202434489ad0366 0x13a45db8839020e 0x96c31b410780f2)) (q (w 0x68c0cf81a5020e 0x239c24082f70496 0x1e42748bb7104e 0x1bdc08887ee820f) (w 0x7f42948347038e 0x67c27381a5020e 0x175415482f70496 0x239c24084eb09da))))) (q (q (q (q (w 0x2edc03c84e9104e 0x25ac1d585bc820f 0x10dc0b88b9d098e 0x6cc420826b1116) (w 0x13ac27685d50552 0x68c07986370cca 0xc143ed819f034a 0x1e427485e10cbe)) (q (w 0x1e65db810703d2 0x2cda083c5310be5 0x1e44d24111892a 0x2ae0bf80aa833f) (w 0x1bc06588951721 0xc1411483bc8347 0x1c041dd83fa834b 0x1a244748425086e))) (q (q (w 0x32c1e18775176e 0x3d62fa80f48367 0x3d20d9c0b30366 0x16a40d940f58166) (w 0x3d621980f48367 0x2edc55e806f0af1 0x2edc07a80ed019e 0x3d60d980b30196)) (q (w 0x22aa0f0c3bd0609 0x22416583bb08be 0x7f603c80b30886 0x3b434b8a01001d) (w 0x6cc05980f503fa 0x2f62076c0790866 0x2edc06780ed00be 0x17e0768bb70f82)))) (q (q (q (w 0xe1c214806f0d0d 0xd8c18083c3176e 0x3b603c8471014e 0x1ccc076849500a5) (w 0x32c0d28363176e 0x17c21880b30366 0xeec0c084c081db 0x2cc07681e081eb)) (q (w 0x22d2076c05f0862 0x10c401580ed0c6a 0x32c5db805f0602 0x1c32015c0b30786) (w 0x3dc014805f976e 0xa6219802b0166 0xae3c189db15b1 0xe9a059cbb70fa9))) (q (q (w 0x33a076c079171e 0x1112067cbb703f2 0xbfa07bc2f906ba 0x1e446a41a580f2) (w 0x78603c88ce8367 0x22ba0fcc07911ad 0x1e44da41fd80f2 0x8a603c89b68443)) (q (w 0x32125c0791161 0x1e4003400d80f2 0x96e03c86a4800f 0xc62130c07914ad) (w 0x1e41c3426b80f2 0xbde03c87aa8567 0x2bf217dc0791651 0x1e457542fd80f2)))))))) (q (q (q (q (q (q (q (w 0xc6603c8ae885ff 0xcaa1a6c0791719 0x1e4305432b80f2 0x59e03c816686bb) (w 0x29a21c3c07915b5 0x1e451643bd80f2 0x103e03c8a1887f7 0xaea216c0790859)) (q (w 0x1e44d742bb80f2 0x10ce03c874a8863 0x105a222c079111d 0x1e45a7441780f2) (w 0x11c603c8a3088bf 0x100a250c0791125 0x1e40ea440380f2 0x129603c85aa83ab))) (q (q (w 0x87a25ec0791669 0x1e41da421f80f2 0x2a603c80a8876b 0x2c226ec07916a9) (w 0x1e430740b180f2 0xdde03c837689cf 0xce2032c07900c9 0x1e403e433980f2)) (q (w 0x13a603c84f280fb 0xca200dc0790035 0x1e4046432980f2 0x53603c814c811b) (w 0xd5a03cc0790595 0x28d41ea42cb81b2 0x260c31a83ed014a 0x1b0c02380730612)))) (q (q (q (w 0x20d415140a58af2 0x177a1abc2a905be 0x5d407289a310c6 0xb36166839887ab) (w 0x218427a81e90ef9 0x9c4165840513f2 0x190c12787250836 0xbc3558a1b0bc2)) (q (w 0xbe2d687750a7e 0x1812165c0630a21 0x1dc21ccc7fb01ca 0xb9c07987fb0d02) (w 0x18121f6cbb705d6 0x156c40182550b36 0x26b436489fd09fa 0xbb4173868911d2))) (q (q (w 0x1ffc1f68bb705d6 0xb4e16986aa85d7 0xb4c50d83990ee1 0x982169c2eb0b4a) (w 0x6c25f42eb892e 0xe661568c148037 0xbb41738a050d11 0x169c40187ff176e)) (q (w 0x1f442ce82d30fa2 0x78c59242d385a6 0xf9c1d985d314c6 0x124c01f847b0b52) (w 0xf0426241e3800a 0x271c0cf81b30846 0x48c0b542e78952 0xb5440242ed80e2))))) (q (q (q (q (w 0x2240b542d58e62 0x24ea1f3c06f00f6 0xfb627b855b0602 0x2f7a202c4950981) (w 0x946539836104a2 0x4e623d890d0271 0x222120c2410449 0x2ad2211c4430162)) (q (w 0x11c568419b8336 0x165453a825d172a 0x125e16983b90c86 0x256a275c525080d) (w 0x119c23680470dae 0x10ec21c82e9142e 0xba65db82d30796 0x6140c58bc90f41))) (q (q (w 0x13ce5db85e089db 0x5a227ac2d31449 0x9665db825911e6 0x5f420c81c30215) (w 0x17b20e1c0bd089a 0x28f412e838f0356 0xe3e5db82d301ca 0x532197cbb7065d)) (q (w 0x115c219414d811a 0x1aac33982cc88af 0x24a166c3ab176e 0x2361dd8095011a) (w 0x1aca049c45706ed 0x25626384c30946 0x1ada049c17d0126 0x2edc0b444578602)))) (q (q (q (w 0x5b65db816c82d3 0x5ba0b5cbb702d5 0x2edc172416f976e 0x9765db825c85cb) (w 0x275a251cbb70af1 0x2edc4f144fd976e 0x14a65db85848a2f 0x19622a7cbb70c95)) (q (w 0x2edc33b4579976e 0x16165db86848b07 0x1aaa2d5cbb70d11 0x2edc35645af976e) (w 0x16f616986e28b63 0x17b2000c2d30001 0xb4c2f745bf85a6 0x171e16986688b8b))) (q (q (w 0x1b0a2e5c2d30bc5 0xb4c34845e1976e 0x17b61698a4a8bc7 0x1d222f7cbb70dcd) (w 0x2edc39445f385a6 0x182e5db86f88c0b 0x2b9a307c2d31411 0x2edc374461d85a6)) (q (w 0x148e5db85228c47 0x71231bc2d311dd 0xb4c06d41c5976e 0x88e169822281b7) (w 0x1ed2322cbb70f45 0xb4c1094647976e 0x179e16985e68427 0x1f322b3cbb70acd)))))) (q (q (q (q (q (w 0x2edc430464b976e 0x9e5db80268ca3 0x140a26ccbb709b1 0x2edc37a4503976e) (w 0x11be5db846e8cb3 0x2282334cbb711b9 0xb4c14a466d85a6 0x2edc1698652852b)) (q (w 0x19de5db895c8ca7 0xec233ccbb71305 0x2edc18143b185a6 0x13ee5db84fa8607) (w 0xeb233dcbb71291 0x2edc28f43ad85a6 0xaf65db82bc8a3f 0x21b20efcbb703bd))) (q (q (w 0xb4c03a467d976e 0x10765db841c80eb 0xe4a1dfcbb7077d 0x2edc54f4393976e) (w 0x1a0e5db8a1c8d03 0x7da312cbb70c49 0x2edc51141f7976e 0x16ce16985b28d0b)) (q (w 0x8ba16bcbb705ad 0xb4c0a1422f976e 0xb4c5db84408287 0x5ee5db817a8883) (w 0x46a050cbb70141 0x2edc0e5411b976e 0xb4c5db81288397 0x12365db848c8253)))) (q (q (q (w 0x10aa343c2d31195 0x2edc31f442b976e 0x25e5db80968c7f 0x3f2158cbb70561) (w 0x2edc04340fd976e 0x1a265db888a810f 0x68a083cbb7020d 0xb4c10741a3976e)) (q (w 0x18d65db8634841f 0x5e2345cbb71285 0x2edc0454179976e 0x146e5db851a8117) (w 0x185a316cbb70c59 0x2edc12b4617976e 0x10865db842084af 0x2961698bb70149))) (q (q (w 0x22e2169cbb705d9 0x2edc1f342ed976e 0x125e5db849687cf 0x306a1f1ca6507c5) (w 0xee427946918a72 0x1efc1b182b28d27 0x15fe2bf8a4686c7 0xd8a34ac1170d51)) (q (w 0x2a422143638afe 0xb92054c1710a22 0x13cc32f857f949a 0xbb626a82ec8d3f) (w 0x1a9607288710b29 0x1f7c3f98ae310a1 0x71442846ab90a6 0xd8c5ed8bfa8d5b))))) (q (q (q (q (w 0x1ade48683630326 0x1b0e3d888430ca5 0x111a36cc2ef08f1 0x1c84125878500f2) (w 0x1b7c0bb87428dbf 0x18745b446df8f0a 0x7660ec8a468c3b 0x291a371c985148d)) (q (w 0x75c52346e7836e 0x16bc2a983a283af 0x9c406c86810a9e 0x16e42a989fe81b3) (w 0x1c427a43a384de 0x210c1b984a30cfa 0xf3c1e384370f62 0x286c2d743739026))) (q (q (w 0x8a41b98425078f 0x116421b874302ee 0x13d655d8a4686e7 0x1dd22dcc1fb148d) (w 0x6dc3d944b7896e 0x1dbc59787768dd3 0x18e425483450c4a 0x13cc2fd83b903fe)) (q (w 0x12a431287008c73 0x91c13d85d70112 0xee431c82650486 0x129c0ab424789e6) (w 0x91438080890c4a 0x16aa0abc24304f6 0x55c13281ff0992 0x1c123854303da)))) (q (q (q (w 0xfa409e807b00de 0x7442d480a70b3a 0x13cc1dc800305fa 0x8c0db80830b4e) (w 0x35437e413d8dd2 0x9f404487010946 0x1bc09e819d044e 0x6dc2d480a700f6)) (q (w 0xc1437480050046 0x1c2c36e8720827b 0x55e14281bf038e 0xf9c385828b0725) (w 0x1c13e808902ae 0x99c38084f30772 0x10fc385415780f6 0x7440ab827b0112))) (q (q (w 0x195c03d81b703ea 0x180a0abc2670af2 0x144c003814504fa 0x14e424985ff0b16) (w 0x20c03d815703c6 0x6dc2d483e90b3a 0x1e18285a7027a 0x51614b83e70edd)) (q (w 0x5120abca630765 0x2644089815902fa 0x1c2a0a2c00508f2 0x51424a89170522) (w 0x27445af806b038e 0x7fc30081a1047e 0x1c11e8265044e 0x4f41f485690006))))))) (q (q (q (q (q (q (w 0x169c27985fb0772 0x8c0db85a902ae 0x1403d8083060a 0x179a003c1b70f66) (w 0x8e50983090da6 0x1e0db800703f5 0xd4c54d406b948e 0xa4402682928107)) (q (w 0x192412985e0827b 0x55e024849c828b 0x1ada0acc5cb0bd1 0x19a20d0cbdf06c2) (w 0x3942f041b78902 0x7b629882bc83c7 0x7ee18485910b5d 0x82413880d304b1))) (q (q (w 0x5844568688844f 0x8fe1548688847b 0xb92121c04b00e9 0x8e62c082730472) (w 0x16b40e28489045d 0x8be1178764848b 0xe3203bc077148d 0x25ec11042478c2a)) (q (w 0xcc00f42538112 0xce2268040803f 0x110c0b882530081 0x884033801f0066) (w 0xcc22180890892 0x130a00fc1710082 0x224288844d0866 0x7e00f833d02e2)))) (q (q (q (w 0x7c01880b10885 0xcec0e08a46803f 0x10cc1f181008067 0x1406284c3092a) (w 0x108c22680ef0212 0x130a020c01f02e2 0x43c08480410192 0x5c421180ef089a)) (q (w 0x291a00fc01f000a 0xb8c3254041963a 0x3f2062c43700cf 0x113405540c98552) (w 0x19540bb800f0136 0x113426140ab803e 0x40624a817101df 0x54406383ff06bd))) (q (q (w 0x2cb4080808900c2 0x5c424a80ab0262 0x110c03e851080c3 0x261a030c0610157) (w 0x1841ef80ab092a 0x31e223878480c3 0x1dba080cc190f89 0x245a084c74f02ea)) (q (w 0x42413f8101033e 0x18400884430b52 0x7060e4885882a3 0x2d120a8c0b102a1) (w 0x5c407584190386 0xf020e1c44d003e 0x72622681710b9e 0xcf407982470869))))) (q (q (q (q (w 0x11340b881c90662 0x1f1416f868a8393 0x72406580f30443 0x184389870b024a) (w 0x54404485110386 0x18624581510e02 0x14420e4c1f3148d 0x1841dd80890126)) (q (w 0x22422684c680c3 0x5d4117424782e2 0x1840a8824684a7 0x54621b809c80c3) (w 0x18aa123c521148d 0xc7c26940f181e2 0x254c4b584c304e3 0x18400f81710b4a))) (q (q (w 0x2fc087810b007a 0x7c0b8819901d6 0x52c34b403d889a 0x2fe0c782250b46) (w 0x2fc075832905f5 0x130c263828302a6 0x16a4079859b081a 0x1134030801f02e2)) (q (w 0x100417d410b807a 0x131c0a980bf01d6 0x7c079840d0986 0x3c401d803d00c2) (w 0xee0b8844d0216 0x144400781c3098d 0x7c0b8844d0076 0x67c288401f8846)))) (q (q (q (w 0x1840b8842305ce 0x5d42cd822e8077 0x3cc288840d02a6 0x5c4211844d0986) (w 0x12d4523403b8076 0xec09785a9007b 0x7e00f806101e6 0x97201dc063148d)) (q (w 0x128c321806f155e 0x5c311406189e6 0x13c28f4063802a 0x82412e404d809a) (w 0x2fe4cc8a46809f 0xe4a075c1cf148d 0xabc19740f184ce 0x43e43e882e8217))) (q (q (w 0x291a0a5c7cb148d 0x136452341538372 0x290433c8bbc8333 0x1f5c56385e08373) (w 0xbc3bb41c38682 0x17145ac832c839f 0xe8c21242738716 0x9ee43588bb11d2)) (q (w 0x291a13ec06f019d 0x6d452341b18362 0x66e0cd8a46836b 0x1dda00bc01700e9) (w 0x1dd43be87730bde 0x5e440d88068507 0xa165878a4682f3 0x43a148c2dd05b5)))))) (q (q (q (q (q (w 0x13a087c8e904f6 0x15b4291404f81ca 0x15b40ff82d68527 0x1dfc1e58056852f) (w 0x1dd449487770f0a 0x195c148833e80af 0xb5e4a588c50af2 0x10dc0ad81b70981)) (q (w 0x286c0b8889f0c6a 0x13020dbc3cb0b5e 0xd043a642db8866 0xabc333823d05bf) (w 0xc7e2ca870485fb 0x1d5c417826f07a9 0x9bc31f43298fae 0xcc630f8256865b))) (q (q (w 0x58219ec0b1014d 0x5863f18859055e 0x1d340cf84d51345 0xabc11e435f8e12) (w 0x39407980a68717 0xe8e0cf870a871b 0x1fdc4df85290ff1 0xf560498b3a8767)) (q (w 0x1a321f1c905074d 0x58432785f9151a 0x17a20b0c1250fc6 0x21a4155804901b6) (w 0x82432486bf0d06 0x49441f87ad0fc6 0x27e419e865887cf 0xffe0cf872d021a)))) (q (q (q (w 0x1abc33b84630bc1 0x15242a285bd01b6 0x18842f4866b0a16 0xadc3dc81cb0b6e) (w 0xffc3fc83b30ade 0x286c36a870b05a6 0x15e41c985f90ce6 0x1fdc3e789bf0b5e)) (q (w 0x36e3f6878f0fce 0x1c2438187150ca5 0xd7e1a0835e87ff 0x1f92200c19f021a) (w 0x1f9220cc2af0d86 0x10643e28341048a 0x1c403983ff0802 0x13cc34188690cbe))) (q (q (w 0x169c06d812507ce 0x5f407743e789de 0x1cc440980a70952 0x89c1c589bd072a) (w 0x1f4c4bb8209047a 0x36c09283e71022 0x1c4a06dc4ef0b4e 0x247c4188a99033e)) (q (w 0x169c3eb826f15c6 0x20bc279865f0c86 0x96206dc0db0fd6 0x1c7c0cf84d5021a) (w 0x1f8c0b081250412 0x5fc4ef40ef8fee 0x1a9455383690902 0xc0405383cb01ca))))) (q (q (q (q (w 0x2ce41d385a5068e 0x291c38583bb00fe 0x58606d85a70f9e 0x29c38482091379) (w 0x89e0928a4d0b4a 0x2cfc12cc19f0fc9 0xf2c1f186a505fa 0x169445280a70602)) (q (w 0x89c1dd8a4700fe 0x36c0778161024a 0x113c39a40ef8b4e 0x2384472817f1062) (w 0x29c55983010652 0x1c4c03f85a5114a 0x20bc3eb826f148e 0xe442d380ef0fd6))) (q (q (w 0x39411040db81b6 0x16fc185889e81df 0x81c267869d0b7a 0xc0c04b81cb0562) (w 0xee450d868f0ade 0x67c27985af0ff2 0x1f9c3fb870b0e5a 0x25e1e587ed0f1e)) (q (w 0x58638983870e69 0x5dc04b81250441 0x25e00f819501ca 0x1fac417826f0d15) (w 0x169c13f80e5012e 0x36c00f819509de 0x72e40a808c812f 0x1aea103c70b0e5a)))) (q (q (q (w 0x29340d9891f129a 0x7c0ca81710112 0xb6a113c27f0412 0xf8c1d384370626) (w 0x291c11383bb00fe 0x3941d28207024a 0x5c41e585a704fe 0x7c0bb8175032a)) (q (w 0x89e04b839101b6 0xd6c38981cb0e69 0x5c40bb8097044e 0x277a04bc1e901b6) (w 0x16fc31840db8952 0xaac1c941cd839a 0x17ec4b182910c82 0x1f8c10484f31296))) (q (q (w 0x2162113c83f0f5a 0xb6e41f87e305ae 0xbf634482ab0661 0x128c03880730ca5) (w 0x9ee072827a8617 0x124c48b81c50ff1 0xe4a194c481092a 0x170416d435b922e)) (q (w 0x1352113c7f7044e 0xab434f839302ce 0x1c444642db8e9a 0x1aa413a85f9093a) (w 0x8f43ec84210b5e 0x8f61178917022e 0xf8e0cf8b3b004d 0x4fc105c20b0bcd))))))))) (q (q (q (q (q (q (q (q (w 0xd6c2f084a30a9e 0x394194870b07c6 0x1e3c3f387cf137e 0xe2c409432988ba) (w 0x8bc11e81170fa6 0xb6a11ec4950926 0x394196435b8682 0x29c194823d06b6)) (q (w 0x169c27782270b4a 0x89e0f480970a2a 0x11ec09c8a531871 0xd8424981e109ce) (w 0x594536413986c6 0x2a5438341e18862 0x7840d086b70776 0x68604b822706c2))) (q (q (w 0x18da0f0c1670e59 0x12540b34227840a 0x2934345870a847b 0x5dc0f0432d84fe) (w 0x65413f80e5065a 0x2ac24a85a7003e 0x1a2a0f0c1a1012e 0xcb40f0823d09aa)) (q (w 0x6542d3827f01ca 0x25c0d0801f0156 0x8241cc41a183d2 0x7863fb87e30ec6) (w 0x45c15681451345 0x5b211ec5790cae 0x1b84602435b81c2 0x51a1c5c4930806)))) (q (q (q (w 0x130c22f83f90262 0x1c22098c495098a 0x13544ac807d047a 0x169c04b8393137e) (w 0x1e3c10587e687cf 0x1a2c2a784a30bc2 0x1a84250413f827e 0x29c3858437097e)) (q (w 0x7844df8329004e 0x17642d384f30bf6 0x124c0d083e70552 0x67c086420b812e) (w 0x1d1c3ac830b0dfe 0x82c1ca82ad05b6 0x25c24985a707ce 0x1354086813e8417))) (q (q (w 0xe2c105834102fa 0x6842d3809708ba 0xb6e07e87e48417 0x245c0f083298d12) (w 0x4fc072868c83c3 0x7841a081c104de 0x195c2fd820b0d56 0x25c22e857909e6)) (q (w 0x4fe0f485a70342 0x1e2c116809f0529 0x8f41cc85df0fb2 0x245c1c98959022e) (w 0x13cc2fd85af0bf2 0x26fc1f1870a83c3 0x169c04b84930fee 0x15fa105c5a5014e))))) (q (q (q (q (w 0x6c15686570776 0xd04082874d0af2 0x13540498958872b 0xe54072823d0c7e) (w 0x4fc2d280a70416 0xed2105c1a10b4e 0x82c0f4407f80fe 0x1f3c1a081e08417)) (q (w 0x1fe20f0c5a70416 0x8f43fb87f301fa 0xeca1cac22f122e 0x4fc2d280a707aa) (w 0x82c2d381e1072a 0x9bc0e0413f8342 0x39409f863f072b 0x82c2d280a703c2))) (q (q (w 0x28c03a413f8342 0x4fc0f441e1808e 0x1a2c03e872c827f 0xe2c13f8395065a) (w 0x654072817702e2 0x4fc2d3827f003e 0x22204bc0970342 0x4fe0b8809313be)) (q (w 0x183204bc09703d1 0xab434a420b8a36 0x45c613847a865b 0x20942f443b38226) (w 0xfb21dac1250446 0x9bc17e43d5899a 0x20cc3d087dd0412 0x16ac45d85790cae)))) (q (q (q (w 0xf8e03785b885fb 0x3072111c2230bd1 0xfc41743e78c6e 0x81414a8113024a) (w 0x148c2ab83c3041a 0x16ac36487ad107e 0x20bc0bf845e87db 0x5cc08981250ec6)) (q (w 0x67c5f8874109fa 0x20fc148871f0fc6 0x17ec2d785f90fee 0x175a0b9c51509e6) (w 0x24840bf80b1083e 0x1c7c3b1819f0952 0x5cc1c988a90552 0x5ce2bc86570fee))) (q (q (w 0x147c009804b0b7d 0xa2c14485e102d6 0x1884368863b041a 0x16bc2fc82ab0be2) (w 0x20ba025c5ab0d92 0xa3c14083470766 0x8342a983f7052a 0x1b443a0863b0472)) (q (w 0x8d438f85f1033e 0x1eb441f804b07da 0x1a3c2bc865710b2 0x13342d586c90b5e) (w 0x8e402583928473 0x1ac40b98851099a 0x212c3fb88591296 0x12e04b883f0f5a)))))) (q (q (q (q (q (w 0x1bfa0b9c10d123d 0xf0c01f4239833e 0x226c1d682428503 0x1cb42a580d1019a) (w 0x14bc23786250902 0x27442eb819f1242 0x10dc38585f10baa 0x192c2b685730ae2)) (q (w 0x1ae415482dd17c6 0x16bc2fc85790daa 0x12c282878f0fda 0x2a72066c0970fe2) (w 0x334068c3930746 0x12940be80fa819b 0xa2609685d68487 0x12a438c811b0679))) (q (q (w 0x307208dc75d0e76 0x1c8c3a6864b087a 0x1b540b9811b0a12 0xaa42d588bb0af2) (w 0x2c5c013411b855a 0x46c11c84a902fa 0x2232013c2ad05ba 0x16bc2fc832d02ae)) (q (w 0x121425684c48237 0x504254892102fe 0x1cec28286fd0236 0x9d42bc86b90e6e) (w 0x8340e6414184ee 0xe640c380490026 0x17e419685df111a 0x55e27985fb0b5e)))) (q (q (q (w 0x5040ab82430471 0x12c28a80270726 0x1c62013c0cd012e 0x740d64141833e) (w 0x18bc266861909ee 0x1d1c3ac81ad8a0a 0x1920e6c9190ebe 0x90e38c806582fe)) (q (w 0x15b425f84ad0bb5 0x14143258b81086e 0x5cc0e684a90486 0x22ec2bc86d50d72) (w 0xab415485ab135a 0x192a0b9c2dd0556 0x130c0a081cd886e 0x5cc11c84a902fa))) (q (q (w 0x1cea0b9c2ad05ba 0x1cf439b8727035a 0x6a43178832835b 0x83452381f3052a) (w 0x55c0c381c700de 0x45c196888d0732 0x26b42d785f90472 0x9d427985fb0b56)) (q (w 0x12b424241f38726 0x27ec26181410a0a 0x6b40f984a902fa 0xe4c344827504ee) (w 0x12c066802702e6 0x26b42bc86b90cae 0x1c82013c0970b56 0x159c21b80cd80f2))))) (q (q (q (q (w 0x8ba0b9c91705ba 0x55c3a18721070e 0x14540b9839304ee 0x9c3fc80970096) (w 0x8c4299854a82e7 0xfd419385c6835b 0xb742b38b810be2 0x1fe42bc86d50556)) (q (w 0x13344fe87b11086 0x16ac4d6884d10a6 0x1a2413a8af083e7 0x740d681f30726) (w 0x214c266862f13fa 0x210c3d88b5d02e6 0x26b43588027109a 0x16ac4a586570d72))) (q (q (w 0x7602580970af2 0x12fa013c3390271 0x15b421b85d3095a 0x21ac2fb8b810b76) (w 0x1414172865b0cba 0x4e622680a68097 0x20bc0398ab71021 0x35409281430946)) (q (w 0x20fc2d480a709fa 0x15e432b87f70f5a 0x120402e40d5948e 0x814302814d0c92) (w 0x1d0413c80e9017a 0x1c55c869901aa 0xb5c11787e302fe 0x20fc2e0851502ae)))) (q (q (q (w 0x1b9432b871f148e 0x1fdc15783930af2 0x141c51984f6800f 0x123453c85750b8e) (w 0x14c4266808b0cf6 0x1a9c35a800710a2 0x16bc3c385f90bee 0x1eb442587f7055e)) (q (w 0x16f460e4007907e 0x26fc29a862100bb 0x1b542db85850c16 0x2742bc85050cae) (w 0x15bc3f6878f0fe2 0x188402e85b4817b 0x17627187a10a8a 0x21dc42d83f307cd))) (q (q (w 0x8bc1a0805d0a0a 0x26b436a85c102ae 0xe4c13a826f0b56 0x1b942e481c506fa) (w 0x1c2b782af0af2 0x15e437285c90a62 0x1c05e82af0ade 0xa52003c01d012e)) (q (w 0x1784324809f040a 0x3441548288803b 0x1fc42bc86d50952 0x2fbc1b480970fee) (w 0xaac07083b480bb 0x1e6413786890c7e 0x27e2bc8657024a 0x20bc04f830508d1))))))) (q (q (q (q (q (q (w 0x271c5dd409f824a 0x67c058817f05f6 0x27c02e40bd8952 0x4b44e8405d800e) (w 0x15e436a80d10552 0x25c3fb87f90fe2 0xe6c05e871e813f 0x44c42c87631842)) (q (w 0x39431f40d1822e 0x3a64ac874d01ab 0x4b608b82390e45 0x117c05e817d0df9) (w 0x29c49b839b025a 0xfc1e1800705de 0x3442d78a1b0226 0x4b6003805d013e))) (q (q (w 0x50e0fd81630149 0x204c1ac83b70349 0x24dc3a1817d0286 0xf0c1cd8347014e) (w 0x125423c847b0db2 0x4b442687b10eca 0x45c06885af1436 0x25c02e845d013e)) (q (w 0x178202ec113000e 0x27e02e80070abe 0xc12068c1410e75 0x16541af412d800e) (w 0x15e432b80f3014e 0x1c09685af0bf2 0x3ca04fc05d013e 0x34c0684141800e)))) (q (q (q (w 0x1352069c5e10fba 0x7e42734143833e 0x27c1c687e4829b 0x174003812d0bc2) (w 0x9e471802680bb 0x27e3f181450725 0x19241c980dd14ed 0x93c0a080a70bc2)) (q (w 0x20bc1578125013e 0x174003883f0fee 0x1ee03d8a4682af 0x28f409181ab0425) (w 0x1f3c4df8595172a 0x1c04b87f10fd6 0x192406e82108247 0x2b8c23487d90bc2))) (q (q (w 0x182c0968123055e 0x16ac32b85f91176 0x50405385790b5e 0x37602e800702ae) (w 0x1722091c4810d09 0x17aa0abc4e509c6 0x3941c9854f0146 0x1fb40038141014e)) (q (w 0x4b44df87cf0f1e 0x5040f180a68147 0x28e09687cf0146 0x1bc40884dd0729) (w 0x1f8c0728a75014a 0x11742e087ad1096 0x3cc05385af0bf2 0x4b405182af0726))))) (q (q (q (q (w 0x1c06e809700ba 0x374571834081bb 0x195c089811701d2 0x28c07980a70af2) (w 0x376003805d025a 0x19242f082750669 0x55c06e809f028a 0xabc2bc83930dca)) (q (w 0x1c02e812d0146 0x284c07182e8800f 0x17e42f783090562 0x16bc3478a1b0ce6) (w 0x212c509882e80bb 0x1fac157820e813f 0x10ec21c88791426 0x10dc07d8bef013e))) (q (q (w 0x56c1b48aad1036 0x1b940ba819502e2 0x17742d78a1b0af2 0x27e00f85ab0d92) (w 0x6dc1f9815f0599 0x19a450982b10bde 0x212c41788110612 0x286c2fc81950f5a)) (q (w 0x1b242ee85af0d1e 0x2ef2051c01f0b56 0x1c643ae80dd870e 0x25c00380e982ea) (w 0x50621c85b2825b 0x15bc04e8b810876 0x1c4c39a819f1062 0x654276812d00ba)))) (q (q (q (w 0x1b9436a86b902ee 0x1b242ee89ad0af2 0x27c051801f0b56 0x16120a2c097000e) (w 0x25842418505044e 0xf2c33489a71026 0x201c4058791033e 0x514520870f0fce)) (q (w 0x1b540ca809f0146 0x7c2d586c90af2 0x81a04fc097000e 0x5161b4817702e2) (w 0x2fbc0b9c56f01fd 0x1c4c39a819f0a0a 0x21e43cd8145024a 0x25c2bc86d502ee))) (q (q (w 0x1b6a0a2c09f000e 0xe720d6c9c10126 0x12040b88377027e 0x6de00f81950cd2) (w 0x67c28281731061 0x3a40db87130e6a 0x1b5404f8145035a 0x1c0bb80970af2)) (q (w 0x19e421d8674813f 0x7ec0af807300e2 0x1c600f819508da 0x2bfc31a843b0cdd) (w 0x121c241807108c2 0x1a3c2fc8a1b0562 0x7c0ca83090b5e 0xd242de89c881d3)))))) (q (q (q (q (q (w 0x1b54281846b078a 0x1a742d7868f0af2 0x2bfa0a2c6610d9e 0x1b5c03885bd08c2) (w 0x286c339869d028a 0x65418485af0d1e 0x1b5c0384145803e 0x65418484af069e)) (q (w 0x544914071803e 0x10ec209816f0cea 0x10ec043416f882a 0x2592043c01f032a) (w 0x1c620b9c2750af6 0x4404b80dd81ba 0x1c7a0d6c007013e 0x440dbc6db070e))) (q (q (w 0x10a20f9c007013e 0x81618481fb08ca 0x49410282071559 0x6540b8815b02ba) (w 0x6b404f801102ee 0x1c00f85af1436 0x38c13984b2840b 0x1c433c835102be)) (q (w 0x16bc347867309da 0x6541e685ab135a 0x31407d4207803e 0x51426840c582e2) (w 0x16bc347867300e2 0x210c2d589ad10b6 0x3144098b5b13fa 0x4400f81950a0a)))) (q (q (q (w 0x81a038c5ab135a 0x65444b835102de 0x17e42bc86b9003e 0x16ac4d6850510b6) (w 0x16bc347846b0a06 0x1c3c1c382d4828b 0x17e4008814502df 0x7cc10280710b5e)) (q (w 0x1c00f809f035a 0x5cc3434145812e 0x19c3f3843b055e 0x514243848301d2) (w 0x15e437286d5032a 0x216c04f820500e2 0x26b40d681f30a0a 0x25c003801f0b56))) (q (q (w 0x1394326815681d3 0x1b5403880e9028b 0x7cc10285790dca 0x25c003809f035a) (w 0x1c840e5874280e3 0x440bb8171018a 0x1c04f81ad03e6 0xe1c39640e980e2)) (q (w 0x184c10841cb8e16 0x19b40b983070876 0xf340e582af0186 0x15e437286d50a06) (w 0x141442d84f30bf6 0x3fa061c5ab135a 0x10ec1d8854b0b86 0x30c243848300ce))))) (q (q (q (q (w 0x1b5435c8177032a 0x14141c8801f0af2 0x81403880e9028a 0x6b404f801103e6) (w 0x1c2bc86e50daa 0x178c1f9806680e3 0x1ae404388970cda 0x582033c5050af2)) (q (w 0x27c008817700e2 0xcac42c4071800e 0x2aa04fc1710db6 0x1b7a061c0d1018a) (w 0x125411d885301ee 0x30c4268813088e 0x1c40bb8195013e 0x1c00f85ab135a))) (q (q (w 0x30c0db409f812e 0xe1c3a140c38022 0x27c00880c30e42 0x25c003807102ee) (w 0x1c0db80aa813f 0xeac20240c380e2 0x5c433c84b3086e 0x2aa068c01f032a)) (q (w 0x50404e40dd81ba 0x1ae43f68be3010e 0x13b42bc86e50daa 0x7c0ca85ab135a) (w 0xabc0ab8066810f 0x11740ca84ed010e 0x16ac4d685790dca 0x1c40038175003e)))) (q (q (q (w 0x30c04f856f012e 0x10e42f64067825a 0x2742c282750876 0x19c3c885051702) (w 0x1b540ca856f025a 0x27c003801f0af2 0x10dc20240678186 0xf0c1cd842505f6)) (q (w 0x5c4089815b08f2 0x21e24a801f032a 0x57404380d10e1d 0x237c23b408782b6) (w 0x10a421b83c3080a 0x244a04ec495084e 0xd1c2028477086e 0x57c25981fb0756))) (q (q (w 0x6540b88309013a 0x16bc50d8673003e 0x4b4043816f092a 0x286c33985f900ce) (w 0x1c055801f0b5e 0x2ac24a813f00e2 0x1664003c071000e 0x1c6039835a80cf)) (q (w 0x21e41b82d710a5 0xf0c4e587b70ba5 0x2762ab855b0ada 0x62c3d2878d0f61) (w 0x5403a409f830e 0x30e24f834480eb 0xf02068c0d90e59 0x1fda06cc4c5138e)))))))) (q (q (q (q (q (q (w 0x1fcc3f8862f0b36 0x1fac50987e681d3 0x4e207bc3c70fe2 0x147a07fc10d01ca) (w 0x1b242ad83c3172e 0x1b14554412d8b56 0x4e63b7877d1252 0x1fda0a0c4370cf1)) (q (w 0x291a068cbc301a2 0x6ec523414583a2 0x5860fa8a4682bb 0x291a0b7c1f1148d) (w 0x280c52341779202 0x6b651c8a46830f 0x291a0dbcb27148d 0x6fc52341bb9442))) (q (q (w 0x72e4ee8a46837f 0x291a0e8c2ff148d 0x2e0c52341f19672 0x7d64ce8a4683e7) (w 0x291a102cb6d148d 0x26ec5234207978a 0x8465ec8a46841f 0x291a109c475148d)) (q (w 0x307c523422786ce 0x90e2588a468463 0x291a139c4ab148d 0x1a44523427590f6) (w 0xa2620b8a4684ef 0x291a145ca15148d 0x6f4523428f970a 0x16e02d8a46837b)))) (q (q (q (w 0x291a14ac973148d 0x24b452342cd9372 0xb7648a8a4685ab 0x291a177c593148d) (w 0x126c52342d185a2 0x10e0218a4685ff 0x291a004c009148d 0x12ec52343078686)) (q (w 0xcae2708a46864f 0x291a165c2cb148d 0x18452340a98152 0x1fe03f8a4680c3) (w 0x16e20cac01f0329 0xaac06b432d8352 0x9bc2bc83930daa 0xcd6157839281af))) (q (q (w 0xab421b89210e89 0xce61c9864b0e02 0xcf61278ad70efa 0x1dbc19e83350f09) (w 0xcd6127800715ae 0x5c407d83450985 0x7363be81cd01f7 0x5cc3078bcf0d0d)) (q (w 0x23fc36a866d15b2 0x15e421c843b0bee 0x141432587871296 0xabc3be87790ece) (w 0x2b5c0e68785067b 0x1dbc19a8195049e 0x15bc5f141cd800e 0x1c3c143358ff2))))) (q (q (q (q (w 0x6ac0f041cd839a 0x1fc42ca8a75147a 0x13cc32183b90ede 0x61c38041e1830a) (w 0x7841048a3d0687 0x13cc32184550352 0x5c31a41e18722 0x13743f5811f0796)) (q (w 0x394089804700de 0x1e3c3b7859514ea 0x1141c884f30772 0x61403a4017849e) (w 0x29d40278047023a 0x93c02283910b2a 0x1d43bc829080eb 0x166c02281e1002e))) (q (q (w 0x252c4628515049e 0x73427986430772 0x1d62cd81cc802f 0x155a08ec2370399) (w 0x11ba08fc4e509be 0x5f4013876f01ca 0xee40f0826d0e5a 0x166c02281d509e6)) (q (w 0x782013c24f039a 0x17ec104811f0522 0x9c2d586c909e6 0x1454127859b008a) (w 0x44c1404027839a 0x3942ca80f70c6a 0x1f9c18484f30772 0x9c3b781d58fe2)))) (q (q (q (w 0x9e1278075008a 0x247c380819f140d 0x356279864301aa 0x165400a81850445) (w 0x3520f0ca75009e 0x47c27985fb0522 0x88e2d586c90412 0x1d402280270a2a)) (q (w 0x28bc2214027849e 0x3ec22c82290112 0x8dc0e6802700eb 0x126435b4027839a) (w 0x87a128c36104a2 0x11c4385428182fe 0x11407286590523 0x93c12887eb0b36))) (q (q (w 0x7342d785f907d2 0x6043854251804e 0xc5c48b832f0e5a 0x172c09181fc862f) (w 0x11c0118113022a 0x39453a859501ee 0x1c418b859b008a 0x195c37282510fce)) (q (w 0x16bc2bc85f91436 0x1fb43f887f90ede 0x734013824f0f1e 0x11e2cd80448047) (w 0x3fc066411581ca 0x204c11e830b0eca 0x47c16b87850f62 0x82400b85ab0d92)))))) (q (q (q (q (q (w 0x5e01385150046 0x5c4084821f0e15 0x1e145f780ee8047 0xd7409f40ef832a) (w 0xbec28840ff82e2 0x130c24a848f0213 0x5c423e822909d2 0x4943804123803e)) (q (w 0x1f14080821f0e26 0x8c09180ef055e 0x5c0b881cd004e 0x7942744017823a) (w 0x2eba013c8e30452 0x1e143a1826d02f6 0x181a080c5790cae 0x37c07381270002))) (q (q (w 0x17ec2a78649027a 0x169400b400189e6 0x35416b878481bf 0x1e0c4ed876f0ef2) (w 0x11400b81a10a2a 0xcc206ac24f01be 0xe4c56482ab030a 0x1b2408f84f30c86)) (q (w 0x115206fc2090b56 0x190c0738573035e 0x824279854f0b06 0x258407d878481cf) (w 0x39c4b18437082a 0x276c0ca894b0a9e 0x8243bc8767049e 0x13bc073c7830ede)))) (q (q (q (w 0x35606a80170342 0x35606a81e9002d 0x5e06a8599002d 0x2a206ac815019d) (w 0x39403040ff81fe 0x47617a82ea80c3 0x194a091c2690a19 0xee453a85950242)) (q (w 0x1b24104811f09e6 0x48411041258b56 0x3940278185071e 0x8240ca84f30c86) (w 0xabc17180008243 0x155c5ea81210ece 0x1b24266855b079e 0x60ca82090b56))) (q (q (w 0x11a090c2fd1095 0xa4c4e541278cfe 0x124c01f88d90786 0x11412a80e8827b) (w 0xee412785950bc2 0x5c2d589ad09e6 0x4f4089876f01d3 0x16ac3648375013a)) (q (w 0x11a09ec493002e 0x93c3b7800703aa 0xadc286413d827a 0x5ec091839282f7) (w 0x1fe4083897100a2 0x1fc41ba87f3027a 0x5c4a586b10fda 0x1c111804680a3))))) (q (q (q (q (w 0x48e00b824f0efe 0x1cec06980931261 0x133406f877d04da 0x43209ec24f0246) (w 0xc2c3af871b070e 0x5ee3bf880d047a 0x24c4136817d0e75 0x133406f877d01a6)) (q (w 0x82408f824f02f6 0x5c0c585ab0d92 0xe2c249809d027a 0x82400b85ab0d92) (w 0x24c3ae409d80a2 0x1df4136823d0e76 0x78402240d381be 0x15dc392809b027b))) (q (q (w 0xee412781010216 0x155c08f84f30c86 0x40610485ab0d92 0x1c04134859b0279) (w 0x1f448b83930afe 0x190c1dc824f0126 0x1b24104811f09e6 0x42e2bc86570b56)) (q (w 0x40209ec0070d89 0x21c06984cd0216 0x42e0288017013a 0x202c09081150615) (w 0x93c0c584cd0efa 0x16ac3648209023e 0x29d40318124822b 0x492031c4f30772)))) (q (q (w 0x1c0453a804f002a 0x40403e859b008a 0x190c1dc824f013e 0x4f4043811509e6) (w 0x1b2404381150aae 0x14410480170b56 0xda200ac10b013a 0x1c09380e90522)) (q (w 0x1fc42d586c9049e 0x1dbc3f580170fe6 0x151c1cb404f802a 0xfc41e881290092) (w 0x16bc339855b0aae 0x14cc2a685ab0d92 0x252c358834f0a32 0xa3))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,309519770386726124288301342748),(3,16644522015),(4,136351992373368),(5,981883686357368922),(6,98967590600851),(7,80274013634694),(8,10469916705),(10,8486488664487087235104),(11,15772106807),(13,9335106470617928040655),(14,284756434395002848873172688922),(15,1761313),(16,4381532852081048213366829793575056),(17,136901680381985),(19,9187514497032538153120),(20,14161666199),(21,13873068562593222656030),(23,7895891077217609244702),(25,136355079921806),(26,7674750837912398561415),(27,6752269527285920596103),(28,65289410679054060817121415),(29,102814068252702),(30,842273196212314227),(31,139102919475354),(32,11342585991),(33,9150620991289979781240),(34,14362787926),(35,16711598166),(37,76472675203009911290527776),(38,58830448975883),(39,69520872417620449802248224),(40,2332742054721878815427002032930866),(41,932345738648887327),(43,623992510004023364042332168222),(45,963884131992952971),(46,2454456319384417372527687511588895),(47,13892894855),(48,391843407506702367),(49,2332742054721399024420905887727647),(50,1139539361202938001),(51,15503671327),(52,64684246648839161850224670),(53,15772082311),(56,10551893424771143294983),(58,16980582433),(59,9731956875),(60,14496800913),(61,9731956871),(62,14698094737),(63,1040451924674601105),(64,14832697374),(65,13355924648407215857675),(67,76170960229920369300398112),(68,10201727009),(69,68726658138172),(70,7637672708778065272974),(71,51989713904173907562283144),(72,9334894774494520754291),(73,13892821145),(74,118761148645533),(75,136354945515551),(77,14429650968),(79,138554169057315),(80,409868250168680467),(81,5030607100017743308116209690730522),(82,2312449737668424247267662166745110),(83,14362820694),(84,13892812833),(85,14698119201),(88,14429692049),(89,13893066891),(90,134702389682331),(94,1139547059394945169),(95,102815948292238),(96,13892706334),(97,139103053766689),(98,1139497025508532257),(99,138548935098401),(100,851249057170874475),(102,138552961900668),(103,1392782),(104,614082943879771404801883455543),(105,69520872097857729500471328),(106,13892927633),(107,2515318406800537426772649834725408),(108,990905181410689168),(109,1139524515916914833),(110,126458534871073),(111,4243210536554540228640),(115,74960263522872464716865566),(117,12550774955),(118,8080642294217038151822),(119,623987673119747960838805708833),(120,12415631392),(121,1761394),(122,990910679170097297),(123,569518312129340214870402351126),(125,16980312097),(126,563016481593188412),(127,16711802913),(129,1630371791766110250),(130,119309226369078),(131,563013182521401386),(132,116562259574817),(134,83566574952471),(135,1042420474522404676952757035030),(136,120410617634973),(138,569514681994218156399205474336),(141,32040223834343382504955933),(142,9335174026261807407308),(143,203417369485362),(144,74961887138099276171141152),(145,76471420797392950477119520),(147,916150891418585229709686825010),(150,66194370739048437453832234),(152,70730241085243672197570675),(156,7505115550092952816782713630941214),(158,1135043458022416499),(159,120960171876385),(160,977337749827346454),(161,1139547057381580857),(162,15772000427),(163,1053957225595887754),(165,129205234262170),(166,1139529467209310408),(167,121508719665298),(168,119305132736615),(169,1117021912754765944),(170,1135033557250302054),(171,208915598712892),(172,3689583020615439302662),(174,15503515783),(176,1392806),(178,121510733422799),(179,14765203601),(180,1288047087694594070),(181,1288047087694594062),(182,1288047087694561294),(183,11476983951),(185,14021218918206747934773),(187,129758144315579),(188,846820508149536170096974290966),(195,13892894865),(196,203417369329699),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,704545),(203,92918531571846),(204,1441254696504721440),(205,129208052793517),(207,16979796113),(209,157240565883023),(210,14228750536),(211,563016481727365219),(214,15503540393),(216,12282306727),(217,139102113759385),(218,15503532199),(219,93469830946951),(220,69520835370995073591549974),(221,11409776786),(222,126456052400296),(223,12416532649),(224,9298276034512545579063),(225,8043600100958507622422),(226,563016481593065532),(228,11409866894),(229,8670987648019868377226),(231,8043744270028626124830),(232,12081004712),(233,842266599142613106),(235,12550758539),(236,15772115115),(237,129207784562827),(238,109412398879115155631464527),(239,3948067152569081397327),(241,391843406298734618),(243,139100771770541),(244,1892466),(246,563008783400951850),(247,4612167953620597448730),(248,13893189777),(249,7453326878972924764214),(250,1237127),(251,11409670183),(252,16980353224),(253,463918595677175822),(258,936862531678470280),(259,11342561415),(261,579425459663894030720105799722),(263,103366643785875),(264,13892927627),(265,846779546565034118),(268,102816485367922),(270,102816619585650),(271,136899936362641),(274,819754100241612915),(275,129207784661131),(276,16711885004),(279,1135043456009134108),(280,8670811988389457379462),(281,11437526309087281037343),(283,2039922),(284,139098691149852),(285,108203325485547936780312655),(286,265742616732360733),(287,1441255792728006688),(288,9335043393282626437235),(289,102814874558598),(290,5755947167478973161532),(291,129205167079578),(293,14564294809),(297,9298275991626826653727),(299,11438305440069220491314),(300,819739254552756278),(301,139104597409992),(302,1396146124410372118),(303,85771570913311),(304,9335174026261874442440),(309,1121516718302773363),(312,4665501443627175622582528554221702),(313,15503335559),(314,8670987648018660417692),(315,1058470169796780186),(316,9150125523854927757336),(317,127243907144467899847467039),(318,1392655),(319,12214255649),(320,16711393425),(321,69521278372140892583297054),(322,129207784521915),(324,103916399558813),(325,129758144512187),(326,7261716727097430492021553269260367),(327,15772123323),(330,986406529787338887),(331,74055340563570306096980055),(344,856757880895007686586643243027),(345,986402131404865678),(346,76473708729631534552023155),(349,1058465223873781963),(350,486447589735653418),(356,3383355),(357,102814806450206),(358,13892919431),(360,138554237534395),(361,10551947481160811274251),(362,12550545547),(364,846825948315481241548315213846),(365,76169041795563252294844470),(366,1058470171877425339),(367,12214255644),(370,175925887434784),(371,1139513520800637081),(372,31608697296444705490859237808514012121835503763462),(374,614073271218421513957027299350),(375,8670811972445465002098),(376,16443531378),(379,98968060395688),(381,14228791441),(383,139100771688563),(385,37783175096029308653264927),(386,1499250),(387,136353334771832),(389,247611886318976961277103169558),(390,134704470073458),(391,1099002567986659442),(394,936862535436583047),(396,842273747646120104),(399,470998320466051795553780915749505871372314),(400,4746653365566915461945483857084550),(402,842271545871089778),(403,102815814008966),(404,792357794184438939187734347808),(405,846779544618713202),(406,1163303),(407,32989040082969),(410,7626810007714715067179689730064440),(412,76469022666594333982195742),(413,136355079921832),(414,614087777332407459342526644254),(415,1441220604195176480),(416,12215099446),(417,13892894750),(418,139103053250593),(422,6899906535768945041562),(426,8634058125027579355278),(427,767579347320991775760293568543),(433,14698537099),(439,579422739617679909790434885779),(441,5111783779851611397373189702279190),(442,8634112156672665083962),(444,15705333875),(445,8634112154473641828406),(448,15235440754),(449,15235178610),(450,111611974221965),(451,10537345169),(453,1139539363283337331),(457,4026990624),(458,9298276034512545062967),(459,1504246261309063182),(461,120410819158130),(464,104580717121460849666023450),(466,85767141728284),(470,1837523629186359375),(476,3547423),(478,8043622688235273388188),(479,6715263409007521685530),(484,136354274082849),(489,120410684416114),(490,61484056442545548688442609629353795634),(492,14161436786),(494,134704335839346),(496,1117019165787865203),(497,1359887),(498,16443400306),(500,15436898419),(501,139103926132850),(509,8043591158639566749851),(510,1103501769634365555),(515,9335169523761758765171),(516,7896026202248860622902),(517,579422437386274564424498511987),(518,13490135185),(519,98967590625448),(520,8080637785666051260531),(525,117659959230487),(526,70730646931632084994351118),(532,1540278906820018198),(533,1116992773347049504),(534,986407629835854027),(536,14832853192),(544,1393953121746632990587091135090559083788517382),(545,10470228001),(546,8080516178031825715357),(553,986399381619105906),(555,113813212102727),(559,120407261946010),(563,1558296054712647754),(564,8043618185727237677083),(565,1558296054712582170),(566,1558295504352788506),(568,136903090479249),(574,1058466323318284403),(578,9335169523761758806131),(587,71946777681972486200700469567958466566),(593,17594266599438),(599,12765628834750780792858),(603,846820508149572248923583791126),(606,120409073909917),(613,1630431714076123171),(618,136351656902713),(619,15705358563),(621,68312389427989571186147442),(627,120960776306895),(629,626472621396740794924316057715),(630,1612415116274950179),(632,9150566911256583331915),(633,432),(634,12282085511),(636,120409073991835),(637,409845160357371918),(641,50583642456090),(646,450391852064268298),(648,10470162465),(651,1441220603993653277),(658,130305953980587),(661,9298276019114752237646),(667,139104597401805),(669,10201727033),(670,8744810645413869043827),(671,1116976276444995614),(672,130307833036972),(678,109412029908202684592807978),(679,30790016974870),(680,309521281802277600145097261090),(684,8634112118189757710366),(686,76473708729631534216478835),(688,986405980031524979),(689,940910601334073624669629104188),(690,6936818044912748806259),(691,9298194907592080949304),(693,1067473522573025395),(700,413),(702,851280397144834163),(703,11807033199946923212832),(705,66528238829624),(706,563016481660305512),(707,842273747041992818),(708,6899911046515263742099),(711,579422134970316159343226077299),(714,10551929453568162258970),(715,1103481976277581939),(719,856725237389638826925274415130),(720,7505070978810781986970028349177906),(721,6899902032168378056819),(725,420),(727,428),(728,424),(729,517290344743233387602987361946531709526050),(734,14942407690241203429452),(735,1823976541990764550),(739,1837523629186318408),(750,1666451723256750181),(752,17594266632214),(754,8486466158039661658246),(755,1825612476385536330874805383479311),(760,224856839192610),(761,14942272545964605792262),(762,13893034119),(764,3514655),(765,3547451),(766,1117021357562339383),(772,950359589014364275),(774,70730646877534465519370282),(779,70729761325728686972256298),(781,2332724719933924086383570313297926),(782,7342497225312352008643820904333318),(784,222108060123170),(785,517972787932479526),(787,1135033560404377661),(790,70730646787462470421659686),(791,13208413755560050876454),(793,1135007165749575709),(798,1121515618589655063),(801,3547447),(802,517972787932512298),(803,319503),(804,32989308665882),(805,66527366414392),(808,66527433523256),(810,80273610948638),(815,3547457),(817,614088989689740372977409851544),(818,1035926881885814886),(820,517964540790104090),(824,3481935),(825,3514703),(829,68727262240828),(830,48384350666774),(831,111829881547431942942285874),(832,544999332492271641),(836,1441218405239021600),(839,3514715),(841,287),(845,1053941280395296874),(847,1116992772810178592),(848,15906570445),(849,1067474622420189356),(851,3481959),(854,74962034455346687356141628),(856,3416427),(857,14228791503),(858,3481963),(861,916151800548384049514618216498),(862,916151800548384033569820262430),(864,86441553801710807428620317),(866,1135043453391888414),(867,113648325319807451179450398),(868,3449203),(869,1035941169831927838),(870,916146359718112981084990226462),(879,138552156323873),(881,15772115086),(883,12282290311),(889,1859767),(969,927840490828922958),(971,1135006073687965820),(979,1116992767172804638),(987,130306826453197),(989,102816485294234),(994,517946946456313882),(1034,13892722831),(1071,8634058125027780444298),(1074,1396182408629731366),(1081,103366957998188231465033759),(1082,13892706439),(1083,1693419988130259032),(1096,2028471242300489109506482273075206),(1106,113812742217870),(1113,1139513522008596634),(1119,119860794843279),(1121,8634058125027579117706),(1126,8634062628076712550547),(1137,1035948325181448397),(1141,12765664862997775466522),(1150,1053969871657287846),(1151,3416445),(1153,3416411),(1155,9150638968851158327395),(1158,120960977551507),(1170,9150287688078612226075),(1171,12765664863547799822362),(1180,1040445877024571527),(1184,1711436585058926652),(1189,416),(1193,102816753819802),(1200,13651153631026661179442),(1201,3416435),(1208,1630371791766306890),(1211,1117005969499996217),(1214,129207784136843),(1215,129207784038539),(1220,1053928081825472543),(1222,986406529451647123),(1223,9298001285247925452954),(1225,990912328639144083),(1238,3449191),(1240,103371201177185291808202822),(1247,1116994974383554617),(1251,14765596832),(1256,139104597270716),(1257,8634062630277010899082),(1258,851278746333962378),(1261,100063678767134),(1264,8634067138824709456076),(1266,819734302857355287),(1271,103366643605651),(1274,120960238985369),(1279,1396146674501828630),(1286,1139513522210095258),(1289,103367400792108542871592982),(1293,3514711),(1299,104576695564619044209549341),(1309,1058466323049701515),(1310,11437373169657520209951),(1311,103366643761299),(1322,544755278406032920444406988938),(1331,108208011476515446937927710),(1335,1139544860908806301),(1338,10551929453568162258958),(1340,1630361895557636173),(1360,1612348596895367238),(1368,98416425255046),(1369,8043744286519219970071),(1375,138554371711148),(1377,990912328974688403),(1378,113259563843727),(1381,9298212975317508284491),(1383,13872514559911175979064),(1387,136351656124446),(1392,129207784546474),(1408,1139544861848338604),(1409,130307833036971),(1410,103371644007166285533864018),(1413,136349642858526),(1416,119857237680263),(1417,13208386729564038815782),(1418,128651249950750),(1431,11585257889863207108638),(1433,1139514622124163105),(1453,9298194954321929101383),(1454,1135043460975263849),(1457,1117021365884239977),(1461,981870491076845706),(1464,139104060399804),(1466,9150404784419448447030),(1476,1711436585058926621),(1482,11437373169657520111647),(1487,85768014356507),(1490,963870386016215063),(1507,1950125162796302374),(1513,1053955570891857998),(1523,1135035762783133774),(1540,842273747645841542),(1550,12483747926),(1559,104580717400684026562592794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2453953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b41cb83ef0759 0x17c40268049095e 0xd3c02882030a1a 0x19cc02787e70a9a) (w 0x252c35885af0d1e 0xdd43f887ed0f1e 0x5c00a87eb0fe6 0x36a026c1230093)) (q (w 0x1ddc597804f82fe 0x11a028c0070e02 0x1e643bb824f00c6 0x34c0268051024e) (w 0x1b2427985fb049e 0x12410480150b56 0x8f42388756808f 0x4f409387770e26))) (q (q (w 0x1b2406984cd0aae 0x5410480870b56 0x12400b8047049e 0x1e0c56b8338808f) (w 0xc2a026c24f000e 0x168436680e509da 0x47c4d6824f008a 0x1462d586c90412)) (q (w 0x136127804d0241 0x11c026859b00a1 0x13600b80150092 0x1442ab859b0279) (w 0x8242d586c9022a 0x13400a8047010e 0x34200ac049002e 0x7c0b880230366)))) (q (q (q (w 0x1d40034047832a 0x65402382090d9a 0x16ac36481710716 0x9543164047802e) (w 0x3dc3f383090cfe 0x5c3f887f30fd6 0x65400386cc8093 0x82400b85ab0d92)) (q (w 0x11c0248075009b 0x5c2d586c90716 0x11e00a819502e2 0x8c3fb89bf0669) (w 0x542bc86d5049e 0x1c09c4049808e 0x18e00b80ff00a3 0x11c2d586c900a1))) (q (q (w 0x87c38d4051802e 0x21e0b8877f1312 0x2ac00083730199 0x2760ca817501ca) (w 0xd2c0d585071121 0x188c27b87c51282 0x1b2c04182af12e2 0x156c04e87730f0a)) (q (w 0x26b42bc86e5099a 0x47c0ca894b0d62 0x3742d586c90412 0x18c028809f010e) (w 0x11c02485ab0d92 0x20a2028c017002a 0x21c0ba83030002 0x1340ca80ef0d9a))))) (q (q (q (q (w 0x11c03182090b42 0x7c02485ab0d92 0x600b801500a2 0x1dba00ac5a50089) (w 0x2023c001012e 0x2b5a023c0470b32 0x13bc06f824f012e 0x11e00080470b32)) (q (w 0x1d4024c09701cd 0x136023800109de 0x8e3b78023000d 0x11c00084ef0091) (w 0x31c10f87208003 0xbec044404982e2 0x130c262845908a2 0x12415789410902))) (q (q (w 0x1340118001010e 0x15e4372804702e2 0x11e11b8001802e 0x13602380070edd) (w 0xcfc4218b5d01ad 0x27c00083950382 0x13400b85790cae 0x2f4156874480a3)) (q (w 0x13400387010f4e 0x93c00b800107d6 0x7a40284063808e 0x14602380630002) (w 0x3642b6838904b5 0x160c09f89c7098a 0x1e0c21b84a9017a 0x5c407d801115ae)))) (q (q (q (w 0x5c00083eb00a2 0x11e0238007049e 0x16f42e3850b0ca1 0x18841fb81a714f2) (w 0x2504277867b0be2 0x1e1419e82af02e6 0x1e0c3bf87670ef2 0x134127800715ae)) (q (w 0x1b544a588ff0d62 0x5c02881950af2 0x130c31e854e80c7 0x154424082350402) (w 0x14c40ab85cd0cf6 0x27c0248087055e 0x252c47f80630b5a 0x5c40268001049e))) (q (q (w 0x5c0238051003e 0x5e17c811c8003 0x11e06783211185 0x19241c9822d0235) (w 0x1454026c117055a 0xd043a687d90f9e 0x146000876d0002 0x24c585853f0b75)) (q (w 0xd843bb88eb173e 0x16a405385e5068e 0x1e0c282876f00d6 0x1b542d7868f0efa) (w 0x30402880070af2 0x16740284063800e 0x146028830500c6 0x21dc241843b0b65)))))) (q (q (q (q (q (w 0x31409e87850d8e 0xf2c4758467173e 0x6541a383610eee 0x1ae43bc87670f06) (w 0x1df416486e50daa 0x18e2d7868f000e 0x18c041c1f10e01 0x14401180ff000e)) (q (w 0x4028827f060a 0xc0455085188047 0x7c440a88a5068e 0x252c4d686b10e12) (w 0x1463ee84cd0b56 0x144031c237000d 0x1db400080230fbe 0x6a41a140518002))) (q (q (w 0x16ac28289ad1626 0x1c3c1877f0efa 0xc14028859d0046 0x19c3b6402380a2) (w 0x8c2d380010046 0x22402784428047 0x1db2027c1710366 0x2432028c0070002)) (q (w 0x5141a385270d46 0x6a4323816103f6 0x16a40538a6708fa 0xfa403582270caa) (w 0x1a9c003877d0ee6 0x19e01180510b62 0x19c3bf823b1839 0x1c3be87830ee6)))) (q (q (q (w 0x8c02885b10d4e 0x67c10686bc80cf 0x64184853f05d2 0x12dc0538a670506) (w 0x1d9c03387770b52 0x252c4b189030ef2 0x286c2d886a70ce2 0x1e0c38080510b5e)) (q (w 0x8c3b7877d0ee6 0x2f4c2c24019800e 0x141411d852b1026 0x72028c5b10d4e) (w 0xd043a68117055a 0x1f3c3c587d90eda 0x2c438c401d8002 0x642ce801c80cf))) (q (q (w 0xefc03e8ba48033 0x1d340538117014a 0x1db41a087d301e6 0x8c00087cf0f16) (w 0x7600c830508ba 0x6400e80630ef9 0x1340f78258803b 0x1d3438480f30812)) (q (w 0xd043e987d708d2 0x43e787d90eda 0x7600e80190046 0x1e0c585853f0c95) (w 0x103404081668047 0x6418240238046 0x1db42d38019803a 0x6200ec0070002))))) (q (q (q (q (w 0x65200cc01d0b32 0x64003877d0046 0x9fa003c0070e02 0x1c00c80010b4e) (w 0x400c827f0b3a 0x1cd4509873a8003 0x286c0bc40078e62 0x2d6c31140198b5e)) (q (w 0x200ec84d10a6 0x11cc1204023850e 0xa1443a8192809b 0x2cc1b080cf08a6) (w 0xa141f4800103b2 0x168a031c00106c2 0x264a026c001009a 0x13451f80b90ba2))) (q (q (w 0x940b0404d8002 0x14f42398406804b 0xc6c43a82950752 0x2c042ae818f0b1a) (w 0x75c075829d026a 0x41c42c40818002 0x17f456740979096 0x1f7c428885316c6)) (q (w 0xaca04ec5790daa 0x165453a811300de 0x191408383470fca 0x18244e9409f808a) (w 0x43dd82a7007a 0x29e53a8708814b 0x1bc28e83470565 0x1f744268a750a62)))) (q (q (q (w 0x1ad427983b9013e 0x1e1204fc0450b62 0x27c3be80bd820e 0x40e381330b36) (w 0x316266884c8183 0x2063c2150001 0x86400040cd842e 0x34e160800081a3)) (q (w 0x206bc2bf0001 0xc9400040d983b2 0x37609b800081b7 0x206fc1350001) (w 0xa7c00040e78266 0x3be14d800081d3 0x207bc12f0001 0xa8400041018256))) (q (q (w 0x45615280008217 0x208bc2a30001 0xa9c000411b858e 0x47e10e8000823b) (w 0x2075c0eb0001 0x86c000412183ae 0x49614c80008247 0x2093c2c50001)) (q (w 0xa7400041298586 0x2ce05980008257 0x2097c9530001 0x74c000413382ee) (w 0x4de51f8000826b 0x201ec03d0001 0x2fc00041398396 0x4f618c8000817f))))))) (q (q (q (q (q (q (w 0x20a2c34d0001 0x7cc00041579476 0x5de506800082e7 0x20bcc20f0001) (w 0x8c2f3417b89f2 0x5fe109800082fb 0x20c5c2310001 0x664000418f8486)) (q (w 0x6664c780008327 0x20d0c5870001 0x159400041a7877a 0x6be13a80008357) (w 0x20a5c14b0001 0x9dc00041b3848e 0x72e46680008383 0x20e6c4450001))) (q (q (w 0xa2c00041d38512 0x75e147800083ab 0x20ecc6e30001 0x14f400041e193de) (w 0x7ce561800083cb 0x20fdc5a30001 0x162400041fd89b6 0x24604880008403)) (q (w 0x2101c2d50001 0x79c000403b8076 0x82616e800083cf 0x2106c4bd0001) (w 0x29bc000420f9666 0x85617780008427 0x210bc2d10001 0x54c000421985fe)))) (q (q (q (w 0x10e021800082a7 0x210dc7bb0001 0xc9c00040098012 0x87e1958000843b) (w 0x2088c1110001 0xb2c000422186ae 0x8b660480008447 0x2118c2e70001)) (q (w 0x8c24b4235931a 0x8e011861c847b 0x29d2000c8b30001 0x354380424184fa) (w 0x90e166840e81ab 0x87406d83d303f9 0x2144081885881b7 0x7f643a80ce8207))) (q (q (w 0x29d412e806f03ed 0x7de32183b901ca 0x9bc2a7424783fe 0x95615a826484a3) (w 0x155212cc16b0e01 0x96e1bd87e516ea 0x157212ec9071095 0x9de0928275819a)) (q (w 0x21d402f802d1185 0x17e2cb8b00805b 0xa0e31788650fb9 0xa163ee81070fc9) (w 0xa1e19482a90229 0x4d408e81fd0321 0x2044278885083fb 0x1bc0ec42898206))))) (q (q (q (q (w 0x1f4a145c11302d6 0xa3e3ee87d70a9a 0x42a148c97d0271 0x75a149c13700be) (w 0xa34403423f847e 0xfa41e58291051b 0x1c044f284a2852b 0xa6e03788150533)) (q (w 0x4e6148803d0271 0x1832011c0a10045 0xfa409c40a197ce 0x191c2f9816a8273) (w 0x27fc432862901c2 0x190c1dc826f04ae 0x2b2c266802281c3 0x16c435a884d10a6))) (q (q (w 0x8e27983b905a6 0x49e006812702f1 0x103a0bcc0d90375 0x7360e680d70252) (w 0xaa40e284a30f09 0x1bc00480cb03c2 0x10c418883a7086a 0xfc216848102ca)) (q (w 0x7161ef823503e6 0xf820f0c9db0d8d 0x1a7a0e2c21d038a 0x6ac06782a9102a) (w 0x3b20d5c1c50436 0x21d401f83e10636 0x14743228154838b 0x7142d886b5013a)))) (q (q (q (w 0x7ec15981c7068e 0x18c0d5800510ea 0x8741ef89d28357 0xfc55f41c581b2) (w 0x7540e083df03e6 0xf40e280a503f6 0x7060d583e907c2 0x7ce24984eb08f5)) (q (w 0x7fc09689610189 0x25c19482a9022e 0x15e432b81c7013a 0x1b241e183d703e6) (w 0x3642c789d30b56 0x140d5803d03f6 0xc540d240c58382 0xe6c23c412d8d66))) (q (q (w 0x21d409641ab891e 0x135c07980db11c6 0x6ac1b1806303fa 0x55c1c082268357) (w 0x55c012821482af 0x36a012c0d903b2 0x106c2a740db8242 0xf6408e415789aa)) (q (w 0x31401284d701b6 0x16602c80ce8383 0x4740c881c108fe 0x9426b80db026a) (w 0x286c5824191818a 0xdfc25f85af086e 0xf0c249847b06da 0x51c25f41c193a6)))))) (q (q (q (q (q (w 0xe4215414788f6 0x286c582843703ea 0x66409780450b5e 0x51c24a8431029e) (w 0x16bc50d8b05086e 0xf0c00281170552 0x9400181c113a6 0x6440d580f3008a)) (q (w 0x81c2074003818a 0x644075800301a2 0x1ec14c4003818a 0x644001803980de) (w 0xe06280f3008a 0x6440018039019d 0xe06280f3008a 0x174425f82bb07c1))) (q (q (w 0x75445f82170073 0x4e40ec814b0a5a 0x1572062c3e901b2 0x50c172414f824a) (w 0x45c15481438afe 0x9dc0c8c5790cae 0x70607580c5043a 0x140c8857d00bd)) (q (w 0x3ac00180c50382 0x1df405e877e8323 0x2741948096817b 0x195c0e381170552) (w 0x20aa0e0c0c50af2 0x7ce4148831020e 0xf2c0378a7504b5 0x16bc2fc8045008e)))) (q (q (q (w 0x189a0fac5ab0d92 0x16c4353862f00ce 0x195c04b8329065a 0x19e0e3809d0af2) (w 0xf5210ac06f09f5 0x159c07084370a0a 0xa14141826f030a 0x7fc558809d012e)) (q (w 0x2f40f981f50382 0x190c0c88121038e 0x1b242d886a709e6 0x38600180c50b56) (w 0x616022841b05b1 0xc062802d01c1 0x15340aa40e18242 0x2840f9809d0416))) (q (q (w 0x16c435a8191038e 0x38600180c501c2 0x1dfc3b9854d0eed 0x195c0a141558efa) (w 0x64615481438af2 0x2720e0c0e1022a 0x15e432b81c1050e 0x3840218003018a)) (q (w 0x128c0e7876c818b 0x11c20d806f0012 0x48406c80f3005a 0x5ce0b9861681c3) (w 0x11c0cf806f0531 0x484001802d01c2 0x314079804501b2 0x7060c8821e81c3))))) (q (q (q (q (w 0x29a068c0d102ed 0x81c020804500de 0x7042d785f901e6 0x3ac06280d1081e) (w 0x67c0798068814f 0x1df43c187010ee6 0x31407080a701a3 0x11414d8046814f)) (q (w 0x36409080c501e6 0xc090802d0006 0x1c44bb402d81b2 0x3943218b95047a) (w 0x1f92070ca750c8e 0x11407087d702e6 0x3641b881c701e6 0x16bc2fc802d0242))) (q (q (w 0xc06280a709e6 0x1ddc58a82bc81c3 0x5ce3bf87850ee6 0xc053802d01c2) (w 0xb7a016c0d9038e 0x5ac53a8ab30232 0x16bc2fc80450946 0x8244bf81fc814f)) (q (w 0xc0ec811d0706 0x7f2070c0c5005a 0x289c3e941198166 0xd043ef874d0fca) (w 0x46434481c18fae 0x16bc34785790cae 0x6443d381150552 0xaa4021800301c2)))) (q (q (q (w 0xe062802d022a 0x1764040856b03c9 0xb609580d90926 0x10d2040c2850fbd) (w 0x114226831b01da 0x17840658595021a 0x2f4062c5af0bf2 0x87443a802d0102)) (q (w 0x71c001811301be 0x10bc0a6402d81b2 0x48406c88c310be 0x1bc40a825881c3) (w 0x16341f080e101db 0x3ac0898b010aba 0x16bc2fc80030256 0x112016c02d01b2))) (q (q (w 0x5ac2ca806f00ce 0x2042d785f90226 0xb405e81c701b2 0xb606c81c70006) (w 0x155404d868104b9 0xf0c21b8105089a 0x7942b587b70d42 0x124c58085d90ada)) (q (w 0x1c62033c5ab0d92 0x26e390871b020e 0x2f42f0810d00fa 0x19e03380e18102) (w 0x19a08cc35302b1 0x4ac07581c70226 0xff2033c0d90006 0xa3c3ef40b7816e)))))))) (q (q (q (q (q (q (q (w 0x2dc0ce8020829b 0xad42ae819f049a 0x9c2010c44d1602 0x2c40b3840d1622) (w 0x8404d80b1889a 0x1a3c2fc831f008a 0x53408680cb0b5e 0x1ad40aa81130bc2)) (q (w 0x4ac01680670b62 0xc0e380d901d6 0xb6001817b0043 0x19e3f182db0fbd) (w 0x6ba05bc1e10f05 0x22fc01c84bf0952 0x85c1f082bb03b2 0xe61f481d50a5a))) (q (q (w 0x16bc2fc80ed019d 0xc0acc11301db 0xa4a0e7c021035f 0x4e401082190322) (w 0x64a0f0c02d039e 0x434058871f04de 0x7042f080450196 0x840018113063e)) (q (w 0x1a3c2fc85790cae 0xb40e781390b5e 0x1b540f080b703c2 0x12a410940218af2) (w 0x4dc085813b016a 0x1a4c1458002805b 0x13cc32f823e8163 0x36418380b10eda)))) (q (q (q (w 0x238c58185d88163 0x2c4402340b58926 0x5ac2ca806f0682 0x2de02280b30226) (w 0x2c042b680b50056 0x17e409580eb01e6 0x2d62bc86d50b5e 0xe6c187830d0485)) (q (w 0x238c10e8875025a 0x3ac26b80df01e6 0xc01080b101d2 0x17e407980b6825b) (w 0xd1c04141378b5e 0x1dfc3c28b150a3a 0x1ad405a812d026e 0xc0e380210b62))) (q (q (w 0x5ec00140838162 0x20e04181ae8163 0xefc2f0819f0835 0x106c17640b5808a) (w 0x4de2ca8708825b 0x1df2058c0d90161 0x13542e8812d0096 0x2141b5819f0266)) (q (w 0x2c440ec800900aa 0x42c29b82a90236 0x44c079838305e2 0x2c414880d90042) (w 0xb3a02ac0830006 0x6ec0de8101033a 0x15406c819b03ae 0x15b401540558006))))) (q (q (q (q (w 0x15e436a89d1016a 0x604018808e8057 0x4dc0b4807b0836 0x145c3a24031808a) (w 0x2163c189db0f0a 0x17e432f802b0062 0x3cc10e85af09e6 0x8408980eb0256)) (q (w 0xc06f80dd01ce 0xf743db89e08057 0x39c4ea89d10bb2 0x12a018c49301ba) (w 0xaa43be878313b6 0x124c018810b016a 0x1f420d40318226 0x12e02283bf0bc2))) (q (q (w 0xc01080f30226 0x1d1415c8392811f 0x23c3c189db0f0a 0x3cc073802b0062) (w 0xc010808300aa 0x106c0cf81c08057 0x17e41df85e10b2a 0xc602285af0d1e)) (q (w 0x342047c02101e5 0x20c01580310042 0x23c02a80030226 0x7bc4fa87448043) (w 0x12041d580210f0a 0x1ddc61781df00d2 0x1df43c1877f0ee6 0x1a3c04780450062)))) (q (q (q (w 0x20c02a802b0b5e 0x92001c0030226 0xc00f83e102f6 0xe409c402181b2) (w 0x9fa010c02101b2 0x1c02012c1ff04a2 0x94072802b8076 0x9fc0ca81530366)) (q (w 0x4040dd40258006 0x8401280110073 0x3f2010c00301b2 0x65405e80970442) (w 0xc1c0648114804b 0x190c36f8025038e 0x9fc471809d09e6 0xc044614055803e))) (q (q (w 0x41c39040698852 0xc041aa88150e32 0x3941e58a1b0852 0x27405e81f30b5e) (w 0x20e0e3827f032a 0xc010804f00aa 0x2c611986cc811f 0x16ac0ff86430d92)) (q (w 0x23c183811d09e6 0x13c13f819500aa 0x3d202ac0210006 0x144412581f108e6) (w 0x7c47180e70886 0x3e080800e811f 0x33c43a88150a22 0x8402a808f0106)))))) (q (q (q (q (q (w 0x156001804f0166 0x25404984b90cc5 0x20e00f8171027e 0xc01081ab0022) (w 0x39c041408f80aa 0xc02a808f0022 0x42426340558042 0x23e00f81710262)) (q (w 0x9404b823b1099 0xe2c0e3809d0142 0x9fc0ca8171014a 0x1a9c27986430006) (w 0x9601080550b62 0x153404ac3031099 0x3ec04e80a103e6 0x554072810f086e))) (q (q (w 0x16ac001827f032a 0x8402a85b10d6a 0x25440540b5804a 0x9bc02886c71052) (w 0x1b5413f8195013a 0x7fc05840518af2 0x2d40e38043023a 0xc13f8195004a)) (q (w 0x16ac36484f30c86 0x39c05540258042 0x10dc07d8050813b 0x167c14a80a3160a) (w 0x1a9c0128113013a 0x16bc2d88a1b0d1e 0x1540018195003e 0x19404440218042)))) (q (q (q (w 0x960b882310236 0x1e41c384370371 0x5042614051832a 0x14438783c90e32) (w 0x9fc0ca817101ca 0x10420740118022 0xaa028c0eb043a 0x8402a80030022)) (q (w 0x1df402b87728007 0x75402682168023 0x8606c81b30a5a 0x5e00b849309cd) (w 0x5c0e3809f0e35 0x842cd88e30452 0x1c22026c07d07d2 0x16bc2fc804d0482))) (q (q (w 0x1c0403e859b008a 0x812026c00300fa 0x12fc1c28431066e 0x8a41dd8281114a) (w 0x2fc159859b11c6 0x60c060871a80ab 0x5b403780cf00aa 0x5c01385af0bf2)) (q (w 0xfa401088e30452 0xc2cd804d0836 0x71c1368192804f 0x9c3b680bd0e4a) (w 0x238c1148017009a 0x84279865f0b36 0x1c62013c00307d2 0x2842cd804510e6))))) (q (q (q (q (w 0x1f40a384930102 0xf0c2d78a1b08b2 0x2940e3803d13a6 0x112026c3e90042) (w 0x15621b844b160a 0x211a01ac0350389 0x2d6c184817d1712 0x1142c784290132)) (q (w 0x1bc04d82fb006a 0x13408685e102da 0x6242fc88ff08ba 0x10c4240894b12c6) (w 0x124c0508081091e 0x3ac24a806d038e 0x1540a38491014a 0x16bc50d89d30786))) (q (q (w 0x9c1f48021007a 0x51c24980bd0006 0x2941e181c700aa 0x16bc50d802713a6) (w 0xf41f480030042 0x20443a80c48043 0x44c0e3821d017a 0x8a400b802101be)) (q (w 0xc031859b11c6 0x5e01080df0376 0x1a82013c0df02f1 0xd60f2852504d6) (w 0x4ac01a8b7101c1 0x5c0138113038e 0x8200bc0030042 0x12fa00bc01702f6)))) (q (q (q (w 0x52c010c39f0ba2 0x84016403583b2 0xd94114803503b2 0x2b840ea8139042e) (w 0xfa400180d90a5a 0x10dc17c84e68043 0xc040fc89b104c2 0x166c02288c310be)) (q (w 0x20540538700805b 0xc2cd802d00de 0x5c01085af1436 0x1bc034402d8166) (w 0x2041e580a701ca 0x16bc50d81f3017a 0x1b3201ac0450166 0x33c0ff806f014e))) (q (q (w 0x11401a81c7023a 0x258c001802d0b36 0xf600b80211296 0x13608b82971601) (w 0x8e40cf86c10e25 0xaa408d832f000e 0x166c02280e5009a 0xc0e3814d02aa)) (q (w 0x286c2fc894b0d62 0xf400b80210b5e 0x7dc0e140078432 0x1b3401880a702c6) (w 0x4740ff859b008a 0x258c2798003000e 0xf400b80211296 0x284c04a8846800f))))))) (q (q (q (q (q (q (w 0x472026c1f30142 0x1340e384f3048e 0x286c48181c101ca 0x1c2cd80450b5e) (w 0x844a58003007a 0x1c2cd8011002e 0x5c0108003007a 0x114018859e800f)) (q (w 0xc01680318b36 0x5c010894b1206 0x352016c0070226 0x166c01a80b7038e) (w 0xb401885af0bf2 0x252c48180070226 0x8dc00b80030042 0x85c04740078006))) (q (q (w 0x130c0b280c3091e 0x110a00bc171098e 0x5c4106801708b2 0xc07f8006802f) (w 0x124170808a8043 0x130c2408075010e 0x5c010813902e2 0x86001800707d2)) (q (w 0x106c00c84570cf9 0x5c21b84590452 0x5c400183e90042 0x8dc003801f032a) (w 0x7743cb40038006 0x2c332869b0f26 0x6c40df8264800f 0x46c0698b6b034e)))) (q (q (q (w 0x7ac10b80d90216 0x76c116818b0216 0x18c18283e903aa 0x2e06c800300d6) (w 0x68411683e912fd 0xc03581d90366 0x66013801781b2 0xc00c86f30521)) (q (w 0x992005c0170016 0x6c4014801781e2 0x5fc15481cd0222 0xc2fa8363045a) (w 0xfc1ed84068033 0xccc25f40218926 0x69415983a706de 0x9941ed816f0d66))) (q (q (w 0x8742d488e30176 0x4bc1b1822d023a 0xc2fa817f0492 0xa61f1816c804f) (w 0xc01380cb04c6 0x71c01080bd0332 0x16bc2fc88e31606 0x8b408e821d0b52)) (q (w 0xc18285f506c6 0x14a00cc00b0032 0x6405e817108be 0x238c581859d0042) (w 0x4740e3821d0b52 0x17d40058363045a 0x14ea00cc003060a 0x6c40cb8201030e))))) (q (q (q (q (w 0xe4c13381d10166 0x17d415480d70252 0x9e00185f502fe 0x1c040b680cb002d) (w 0x494023806f102a 0x16bc2fc85f50242 0x84411640178552 0x16a40d88017023a)) (q (w 0x2c0f380d3034e 0x17d40bf80270032 0x85402340178006 0x71c2d481f3017a) (w 0x8bc059822d023a 0x6400585f5002e 0x16740138003060a 0x20c02940178006))) (q (q (w 0x6400b80ff0056 0xa00bc0030016 0x12141f240198b52 0x11ec0a385250ba6) (w 0x9e09089d30926 0x9e439080fd0e35 0x51a016c0f900fa 0x1ab2018c43108b6)) (q (w 0x12042b1801d1712 0xb401882f30816 0x734207822f0456 0x99c13281a90362) (w 0x15e4372824f0726 0x72c11680eb0032 0x4844e9821d07b6 0x9c001817f0552)))) (q (q (q (w 0x2aa013c4d701b6 0x5c0138171041a 0x163c18240278016 0xc0908027000a) (w 0x1600580170032 0x48c20880590b1d 0x6400281a1023a 0x16001800b002e)) (q (w 0x9e063814f023d 0x99c13280cb0051 0xa62d785f90726 0xa4107819f04bd) (w 0xc142d886b502aa 0x4154840f0362 0xc013811702ee 0x71c002800b002e))) (q (q (w 0x1cc2df402781d6 0x8ac117862109f6 0xa40d8800703a6 0x16bc2fc80eb05a6) (w 0x2842d886b50996 0xb615481c703e6 0xebc565805d0881 0x38c20e846d0146)) (q (w 0x1341e5815f02b6 0x16bc3478a1b032a 0x2842d886b50996 0x16ac36485dd03e6) (w 0x17740e3802d0063 0xb618285ab0d92 0x8740ca86e70051 0xaa401680990562)))))) (q (q (q (q (q (w 0x17e405081f3022e 0x71c2d7868f1436 0x1c42014c003060a 0xac4018402d8d76) (w 0x17e405081f3032a 0xc62d7868f1436 0x6418280290021 0xc00b8005004e)) (q (w 0x10401640298016 0xa40ff813d045a 0x6418285ab0d92 0xc0758121004e) (w 0x6c40b04027800a 0x9c0f3811d027a 0x7441140298006 0x6a40d88145048a))) (q (q (w 0x7608a82a90342 0x72403d80770459 0x4740ff802d003a 0x1b2401485a9051a) (w 0x10c2d885ab0d4e 0x5c00280270342 0xa002c0030016 0x167400240178b3a)) (q (w 0x15ac18240058006 0xc5b885410b52 0x1409580eb0016 0x11c0b78254803b) (w 0x17d410e85a9015e 0x484075800b0006 0x74002812b01d2 0x2dac01285e0804f)))) (q (q (q (w 0x186a012c1130196 0x140c19188050f2a 0x12040fc892708d6 0x211a014c5af0d1e) (w 0x82c350885102a2 0x1782016c52f0a82 0x16bc2fc816b0026 0x4c0c783448027)) (q (w 0x1b9c01685d90052 0xa342ee802504aa 0x1b2401381550b52 0x16c42d586a70d6a) (w 0x3a409081c70226 0x2c580856d0006 0x74002812b01d6 0x5aa00ec003060a))) (q (q (w 0x874373809d07c6 0x2f4002811301be 0x16bc2fc81c7003a 0x2142012c00b0006) (w 0x14440b54027812e 0x87403788150202 0x2c00185f5008e 0xa609080050226)) (q (w 0xb611782b90489 0xb408084f50439 0x5ac009806f0046 0x6401480a10062) (w 0x17e401281f3004e 0x71c08980bd0b5e 0x740058003000a 0x5ec009c003060a))))) (q (q (q (q (w 0x3bc2ae4019800a 0x68c132401d818e 0xfec0d880cf037e 0x42c069811b0032) (w 0x142d785f9003a 0xc0f3800b0026 0x1200ec003060a 0x3a011c01302b2)) (q (w 0x16c0238053102a 0x17d4011801f0056 0x640058003000a 0x462d48010801f) (w 0x44011c27d02d5 0x1408985af0bf2 0x7400c800f0026 0x222008c0030016))) (q (q (w 0x1c0cb81b7006e 0xc0a480d70252 0x3dc08081710016 0x5d4117810b000a) (w 0x6400780110056 0x16c435a801d0026 0x16c00f80ec800f 0x1408985f5045a)) (q (w 0x3e00180070026 0x2b2a009c6c50ab1 0xa5447580a312c2 0x65404e828d0b42) (w 0x3c0098011003e 0x1a9c364800703fe 0x16bc2d885ab0d1e 0x7400580050226)))) (q (q (q (w 0xe00b8003060a 0xacc13783470205 0x16c414d83930d6a 0x19c00185a5008a) (w 0x840d981170552 0xc2d2856103ca 0x249441740058366 0x3942f08181011a)) (q (w 0x19c3d3869f0d12 0xd5418081850322 0x169402282a90536 0x197c2d78a1b0006) (w 0x1a24417400789e6 0x20c2005c0670d82 0x2c15c87e50d82 0x45a005c22f010a))) (q (q (w 0x71c00281b3000e 0x5c410680a8800b 0x2b403f8a54800f 0xc24a811107b6) (w 0x88c0ba83a4801f 0xe442b0800f0023 0x3e0b880030b4a 0x461c880830021)) (q (w 0x1409081b3001e 0xe9c0198500800b 0x3e0ae831d10ea 0xc1bc8005043a) (w 0x1600181e90366 0x1a2406b80510e3d 0x17e40a180670016 0x114279865f0b5e))))))))) (q (q (q (q (q (q (w 0x169409080050b1e 0xc0d981170552 0x402885108027 0xc0c38d401782ee) (w 0x14438787130e42 0x5cc0ba822f01ae 0x45c2c78013002e 0x71c00185a5008a)) (q (w 0x4e0d980050242 0x1eb408180710231 0x25dc2fe8269107e 0x50c03383930d12) (w 0x17e40e382a90f4e 0x1ad4279865f0b5e 0x2640d980050b62 0x7b438940138026))) (q (q (w 0x5e390871b0e1e 0x1442009c013022d 0x41a2844302ce 0x5c422f80aa8003) (w 0x10dc03c80168033 0xa240ba827b045e 0x16ac0e3801902e6 0x6540d985b10d6a)) (q (w 0x14009827f0002 0x608e800303d2 0x24e40ce833b11f9 0x8940ae831d10ea) (w 0x1606c8003043a 0x1406680d9029d 0x23f2009c0eb0002 0x11e200bc3130a1e)))) (q (q (q (w 0x24c0ab40198862 0x5c00c800b0682 0x16bc2fc85a5008a 0x2e406c84f30cbe) (w 0x33420781b50026 0x40ff800501d6 0x3ac02f40058006 0x3ac13a80d9024a)) (q (w 0x702005c0d9024a 0x1142c7817300c2 0x2c2d7868f0b4a 0x71c06c8121000a) (w 0x4e001800103fe 0x7041378a3d0029 0x2e44e9828902e6 0x190c35a800b0026))) (q (q (w 0x16bc27985b10d1e 0x71c0ff8003000a 0x1606c80010242 0x42005c00b0001) (w 0xa22003c0d9000e 0x460b98a3d04de 0x7c09081c70b1e 0x1ad42798643032a)) (q (w 0x42009c0d90b62 0x1ad400980b913a6 0x1c27985b10c86 0x140ca827f0016) (w 0x48406c81c703fe 0x1600181e90002 0x86c00181ad024d 0x1842003c00503f6))))) (q (q (q (q (w 0x13fc0b0400b821e 0xc0028007042e 0x24410d82f6800f 0x2434480668023) (w 0x4408a80cf0552 0x13cc32f80050002 0x1400181ad000e 0x20540948510800f)) (q (w 0x86c06781fb001a 0x4e0028007022a 0x4a400ac2530075 0x33c0fd800d158a) (w 0x4400981150436 0x6b400380050002 0x1c22003c0050006 0x40ff84f3178e))) (q (q (w 0x33c10181a90012 0xc0b0815d031a 0x60038005026a 0x414072800b0b29) (w 0x1634359801b086e 0x162d280451602 0x1c043bb819f005d 0x3ac08980050eda)) (q (w 0x87406f85a50256 0x406c8379001e 0x78c3f140058006 0x122433440078f06) (w 0x19a004c7770f0a 0x8bc00481e30c66 0x40406f80050017 0x114003800f043a)))) (q (q (q (w 0x3641bc80030b4a 0x2a002c0010226 0x37c08080050aba 0x1694022800f043a) (w 0x4ac07581130006 0x1606c83790002 0x169402582730e01 0x44c00180df043a)) (q (w 0x169400140078002 0x11418f859e8017 0x17e434780070016 0x408980050b5e) (w 0x5d4004400581b2 0x37c080804f045e 0x44c001800f043a 0x1e0ca80d906f2))) (q (q (w 0x3ea004c1710715 0x167c072810f086e 0x260ca81130012 0x120438783a10e25) (w 0x10dc11784c300f2 0x167c072810f02ea 0x16ac3478009013a 0x65413f80070b5e)) (q (w 0x4089800502e2 0x1600181e901b2 0x8a003c1e90005 0x262d785f90226) (w 0x40048ad70325 0x26279865f000a 0x110c288819f0029 0x2400280010072)))))) (q (w 0x166400185a7000e 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h79 h95 h97 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2453953 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4097,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1236,(R u98 Z2154 98),Z3432⟩,⟨Z342,(R Z1441 u96 96),Z2329,Z3719⟩,⟨Z592,Z1746,(R Z2643 u119 119),(R (R Z3897 u8 8) u79 79)⟩,⟨(R u112 Z821 112),(R u98 Z1936 98),Z2991,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1282,Z2185,Z3495⟩,⟨(R u1 Z421 1),(R (R Z1495 u95 95) u125 125),(R u112 Z2367 112),Z3784⟩,⟨Z632,(R Z1796 u97 97),Z2732,(R Z3917 u8 8)⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),Z4005⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4150,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1323 82),Z2243,Z3578⟩,⟨Z489,Z1533,(R u112 (R Z2483 u111 111) 112),Z3830⟩,⟨Z694,(R u98 Z1840 98),(R Z2802 u120 120),Z3938⟩,⟨(R u82 Z1000 82),(R Z2060 u120 120),Z3177,(R Z4026 u23 23)⟩⟩,⟨⟨Z275,Z1381,Z2281,Z3620⟩,⟨Z529,(R u32 (R u24 Z1620 24) 32),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z731,Z1892,(R u123 Z2942 123),Z3958⟩,⟨Z1072,Z2109,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4107,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1248,(R u98 Z2161 98),Z3447⟩,⟨Z384,Z1452,Z2339,Z3732⟩,⟨Z613,Z1763,Z2655,(R Z3901 u8 8)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),Z3003,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4127,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1287,(R Z2196 u59 59),Z3505⟩,⟨(R u65 Z437 65),Z1500,(R u112 Z2371 112),Z3791⟩,⟨Z643,(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),(R Z3922 u23 23)⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),Z4011⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4155,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1331 82),(R u112 Z2254 112),Z3591⟩,⟨(R Z510 u66 66),Z1545,(R (R u112 Z2487 112) u128 128),Z3837⟩,⟨Z703,Z1854,(R u56 (R u24 Z2878 24) 56),Z3942⟩,⟨Z1043,Z2070,(R (R Z3199 u61 61) u64 64),(R Z4031 u23 23)⟩⟩,⟨⟨Z289,(R u32 Z1395 32),(R Z2299 u61 61),Z3641⟩,⟨Z541,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨Z747,(R Z1899 u97 97),(R u123 Z2954 123),(R Z3962 u79 79)⟩,⟨(R u82 Z1119 82),(R Z2116 u97 97),Z3323,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4112,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1259,Z2171,Z3463⟩,⟨(R Z402 u88 88),(R Z1469 u61 61),(R u112 Z2357 112),Z3745⟩,⟨Z617,Z1777,(R Z2695 u120 120),(R Z3907 u8 8)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,Z3013,Z3993⟩⟩,⟨⟨⟨Z172,Z4132,Z172,Z172⟩,(R u18 Z1296 18),Z2211,Z3524⟩,⟨(R u65 Z446 65),Z1507,(R u63 Z2398 63),Z3803⟩,⟨Z653,(R u98 Z1826 98),(R u56 Z2755 56),Z3928⟩,⟨Z948,(R (R Z2033 u8 8) u48 48),Z3087,Z4015⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1343,(R u112 Z2261 112),Z3596⟩,⟨Z517,(R u63 (R u32 Z1557 32) 63),Z2512,Z3849⟩,⟨Z719,Z1867,Z2921,Z3947⟩,⟨Z1053,Z2083,Z3223,Z4036⟩⟩,⟨⟨Z315,Z1404,Z2309,Z3684⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),Z2597,Z3881⟩,⟨Z777,(R Z1904 u97 97),Z2968,(R Z3967 u79 79)⟩,⟨Z1167,(R u34 Z2125 34),Z3328,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1268,Z2177,Z3488⟩,⟨Z406,Z1478,Z2362,Z3765⟩,⟨Z622,Z1789,(R (R Z2721 u55 55) u61 61),(R Z3912 u8 8)⟩,⟨(R u82 Z903 82),(R Z1983 u55 55),(R u127 (R u123 Z3049 123) 127),Z3997⟩⟩,⟨⟨⟨Z176,Z4144,Z176,Z176⟩,(R u18 Z1306 18),Z2226,Z3560⟩,⟨(R u65 Z452 65),(R u32 Z1516 32),(R u112 Z2472 112),Z3826⟩,⟨(R Z665 u79 79),(R u98 Z1836 98),Z2788,Z3933⟩,⟨Z961,Z2044,(R (R Z3094 u59 59) u64 64),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4167,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1364 u59 59),(R u112 Z2268 112),Z3615⟩,⟨Z522,(R u63 Z1569 63),(R Z2538 u97 97),Z3860⟩,⟨Z723,Z1880,(R (R Z2935 u59 59) u61 61),Z3953⟩,⟨Z1064,Z2096,(R (R Z3227 u125 125) u128 128),Z4042⟩⟩,⟨⟨Z330,(R Z1418 u20 20),(R (R Z2325 u111 111) u125 125),Z3703⟩,⟨Z565,(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨(R u32 Z789 32),(R u34 Z1916 34),Z2977,(R Z3973 u79 79)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2145 98),Z3337,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1239,(R u98 Z2157 98),Z3439⟩,⟨Z345,(R Z1442 u96 96),Z2335,Z3721⟩,⟨Z596,Z1751,Z2647,(R Z3898 u8 8)⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1937 98),Z2992,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4123,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1283,(R Z2191 u59 59),Z3496⟩,⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),(R u112 Z2368 112),Z3786⟩,⟨Z633,Z1799,Z2733,Z3918⟩,⟨(R u82 Z912 82),(R Z2006 u111 111),(R u127 (R u123 Z3057 123) 127),Z4006⟩⟩,⟨⟨⟨Z194,Z4151,Z194,Z194⟩,(R u82 Z1325 82),(R Z2245 u48 48),Z3579⟩,⟨Z497,Z1534,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3832⟩,⟨Z695,(R u98 Z1841 98),(R Z2805 u120 120),Z3939⟩,⟨(R u82 Z1010 82),Z2064,Z3194,(R Z4027 u23 23)⟩⟩,⟨⟨Z276,(R u123 Z1387 123),Z2285,Z3632⟩,⟨Z530,(R u32 (R u24 Z1623 24) 32),(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨Z735,Z1893,Z2948,Z3959⟩,⟨Z1074,(R Z2112 u97 97),Z3317,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4108,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1251,(R u98 Z2163 98),Z3456⟩,⟨Z386,Z1453,Z2348,Z3733⟩,⟨Z614,Z1764,(R u56 Z2664 56),(R Z3902 u8 8)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),Z3004,Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1288,Z2198,Z3506⟩,⟨(R u65 Z440 65),(R u32 Z1501 32),Z2380,Z3792⟩,⟨Z650,(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨Z937,Z2011,(R u123 Z3068 123),Z4012⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4156,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1332 82),(R u112 Z2255 112),Z3593⟩,⟨Z512,Z1546,Z2488,Z3839⟩,⟨Z707,Z1855,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3943 u23 23)⟩,⟨(R (R Z1044 u22 22) u23 23),Z2076,(R (R Z3200 u61 61) u64 64),(R Z4032 u23 23)⟩⟩,⟨⟨(R Z296 u66 66),Z1398,(R Z2300 u61 61),Z3651⟩,⟨Z542,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3876⟩,⟨Z748,(R Z1900 u97 97),(R Z2963 u125 125),(R (R Z3963 u23 23) u79 79)⟩,⟨(R u82 Z1120 82),Z2117,Z3324,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4113,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1260,Z2172,Z3464⟩,⟨(R Z403 u88 88),(R Z1470 u61 61),(R u112 Z2358 112),Z3749⟩,⟨Z618,Z1778,(R Z2699 u120 120),(R Z3908 u8 8)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1971,Z3015,Z3994⟩⟩,⟨⟨⟨Z173,Z4141,Z173,Z173⟩,(R u18 Z1299 18),(R u123 Z2212 123),Z3525⟩,⟨(R u65 Z447 65),Z1510,(R u63 Z2399 63),Z3805⟩,⟨Z654,(R u98 Z1827 98),(R u56 Z2756 56),Z3929⟩,⟨Z949,(R u112 Z2039 112),Z3091,Z4016⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4161,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1344,(R u112 Z2262 112),Z3602⟩,⟨Z518,(R u63 (R u32 Z1560 32) 63),Z2513,Z3854⟩,⟨Z720,Z1868,Z2922,Z3949⟩,⟨Z1057,Z2086,(R (R Z3224 u125 125) u128 128),Z4038⟩⟩,⟨⟨Z318,(R u32 Z1406 32),Z2311,Z3686⟩,⟨(R Z559 u79 79),(R u98 Z1735 98),Z2598,Z3882⟩,⟨Z778,Z1905,Z2969,(R Z3969 u79 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R u34 Z2128 34),Z3331,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1273,Z2179,Z3489⟩,⟨(R u1 Z411 1),Z1479,Z2363,Z3771⟩,⟨Z628,Z1790,(R (R Z2722 u55 55) u61 61),(R Z3913 u8 8)⟩,⟨(R u82 Z906 82),(R Z1984 u55 55),(R u127 (R u123 Z3050 123) 127),Z3998⟩⟩,⟨⟨⟨Z184,Z4147,Z184,Z184⟩,(R u82 Z1316 82),Z2231,Z3572⟩,⟨Z455,Z1519,(R u112 Z2474 112),Z3827⟩,⟨(R Z666 u79 79),(R u98 Z1837 98),Z2799,Z3934⟩,⟨Z962,(R u112 Z2046 112),(R (R Z3096 u59 59) u64 64),(R Z4022 u23 23)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1366 u59 59),Z2273,Z3616⟩,⟨Z524,(R u63 Z1572 63),(R Z2539 u97 97),Z3861⟩,⟨Z725,Z1881,(R (R Z2938 u59 59) u61 61),Z3954⟩,⟨Z1065,Z2097,(R Z3228 u125 125),Z4043⟩⟩,⟨⟨Z332,Z1423,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z572,(R u98 Z1740 98),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨Z814,(R u34 Z1917 34),Z2978,(R Z3974 u79 79)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2148 98),Z3339,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1242,(R u98 Z2158 98),Z3445⟩,⟨(R Z348 u79 79),(R Z1446 u96 96),Z2336,Z3722⟩,⟨Z611,Z1752,(R u56 Z2652 56),(R Z3899 u8 8)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1938 98),Z2997,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1285,(R Z2193 u59 59),Z3498⟩,⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),(R u112 Z2369 112),Z3787⟩,⟨Z634,(R u34 Z1800 34),Z2736,(R Z3919 u79 79)⟩,⟨(R u82 Z914 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),Z4007⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4152,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1328 82),(R u112 Z2250 112),Z3582⟩,⟨Z498,Z1535,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3833⟩,⟨Z700,Z1850,(R u56 (R u24 Z2872 24) 56),(R Z3940 u79 79)⟩,⟨(R Z1021 u88 88),Z2065,Z3195,(R Z4028 u23 23)⟩⟩,⟨⟨Z287,(R Z1388 u95 95),Z2294,Z3635⟩,⟨Z531,(R (R u32 Z1629 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨Z737,Z1894,(R u123 Z2952 123),Z3960⟩,⟨(R u82 Z1107 82),(R Z2114 u97 97),Z3318,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4109,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1254,Z2166,Z3458⟩,⟨Z392,Z1455,(R Z2351 u48 48),Z3735⟩,⟨Z615,Z1765,(R Z2671 u20 20),(R Z3904 u8 8)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),Z3010,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1290 18),(R u123 Z2199 123),Z3517⟩,⟨(R u65 Z441 65),(R u32 Z1503 32),(R u63 Z2394 63),Z3800⟩,⟨Z651,(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3924⟩,⟨(R (R Z938 u20 20) u23 23),(R u56 Z2014 56),Z3071,Z4013⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4157,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1334 82),(R u112 Z2256 112),Z3594⟩,⟨Z513,(R Z1547 u96 96),Z2499,Z3840⟩,⟨Z715,Z1860,Z2912,Z3944⟩,⟨(R (R Z1046 u22 22) u23 23),Z2077,(R (R Z3201 u61 61) u64 64),(R Z4033 u23 23)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1400 32),(R Z2302 u61 61),Z3670⟩,⟨Z546,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3879⟩,⟨Z749,(R Z1901 u97 97),Z2965,(R Z3964 u79 79)⟩,⟨(R u82 Z1121 82),(R u34 Z2119 34),Z3325,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4114,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1262,Z2174,Z3465⟩,⟨(R Z404 u88 88),(R Z1471 u61 61),(R u112 Z2359 112),Z3756⟩,⟨Z619,Z1779,Z2700,(R Z3910 u8 8)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R Z1979 u55 55),Z3017,Z3995⟩⟩,⟨⟨⟨Z174,Z4142,Z174,Z174⟩,(R u18 Z1303 18),(R Z2218 u111 111),Z3553⟩,⟨(R u65 Z449 65),(R u32 Z1512 32),(R u63 Z2401 63),Z3806⟩,⟨Z663,(R u98 Z1828 98),(R u56 Z2767 56),Z3930⟩,⟨Z950,Z2041,(R (R Z3092 u59 59) u64 64),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4165,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1355,(R u112 Z2266 112),Z3613⟩,⟨Z519,(R u63 (R u32 Z1563 32) 63),Z2525,Z3858⟩,⟨Z721,Z1872,(R (R Z2933 u59 59) u61 61),Z3950⟩,⟨Z1058,Z2089,(R (R Z3225 u125 125) u128 128),Z4039⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u32 Z1407 32),Z2320,Z3691⟩,⟨(R Z560 u79 79),(R u98 Z1736 98),Z2604,Z3883⟩,⟨(R u32 Z780 32),(R u34 Z1906 34),Z2971,(R Z3970 u79 79)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u34 Z2131 34),Z3333,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1274,Z2181,Z3491⟩,⟨(R u1 Z414 1),Z1481,Z2364,Z3773⟩,⟨Z630,Z1791,(R (R Z2724 u55 55) u61 61),(R Z3915 u8 8)⟩,⟨(R u82 Z907 82),Z1985,(R u127 (R u123 Z3051 123) 127),Z4002⟩⟩,⟨⟨⟨Z185,Z4148,Z185,Z185⟩,(R u82 Z1319 82),Z2233,Z3574⟩,⟨Z486,(R Z1525 u22 22),(R u112 Z2476 112),Z3828⟩,⟨(R Z670 u79 79),(R u98 Z1838 98),(R Z2800 u120 120),Z3935⟩,⟨Z967,(R u112 Z2052 112),(R u123 Z3100 123),(R Z4023 u23 23)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1367 u59 59),Z2276,Z3617⟩,⟨Z525,(R u32 (R u24 Z1617 24) 32),Z2541,Z3862⟩,⟨Z726,Z1886,(R u123 Z2940 123),Z3955⟩,⟨Z1069,Z2102,(R Z3229 u128 128),Z4044⟩⟩,⟨⟨Z333,Z1428,(R Z2327 u125 125),Z3716⟩,⟨Z588,(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),(R Z3895 u8 8)⟩,⟨(R u112 Z816 112),(R u34 Z1922 34),Z2989,(R Z3975 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3341,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1247,(R u98 Z2160 98),Z3446⟩,⟨Z380,Z1447,Z2337,Z3724⟩,⟨Z612,Z1754,(R u56 Z2653 56),(R (R Z3900 u8 8) u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),Z3001,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1286,(R Z2195 u59 59),Z3500⟩,⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),(R u112 Z2370 112),Z3789⟩,⟨Z640,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3920⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),Z4008⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1329 82),Z2253,Z3589⟩,⟨(R Z509 u66 66),Z1536,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3835⟩,⟨Z701,Z1852,(R u56 (R u24 Z2875 24) 56),Z3941⟩,⟨Z1023,Z2067,(R (R Z3198 u61 61) u64 64),(R Z4029 u23 23)⟩⟩,⟨⟨Z288,Z1394,(R Z2297 u61 61),Z3639⟩,⟨Z532,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨Z745,Z1898,(R u123 Z2953 123),(R Z3961 u79 79)⟩,⟨(R u82 Z1109 82),(R Z2115 u97 97),Z3321,Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4111,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1256,Z2170,Z3460⟩,⟨(R Z400 u88 88),Z1464,(R u112 Z2356 112),Z3739⟩,⟨Z616,Z1770,Z2683,(R Z3906 u8 8)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1950 98),Z3012,Z3985⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,(R u18 Z1293 18),(R u123 Z2204 123),Z3521⟩,⟨(R u65 Z443 65),(R u32 Z1504 32),(R u63 Z2396 63),Z3801⟩,⟨Z652,(R u34 Z1813 34),Z2753,Z3926⟩,⟨(R (R Z940 u20 20) u23 23),(R u56 Z2017 56),Z3085,Z4014⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4159,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1341,Z2258,Z3595⟩,⟨Z516,(R Z1552 u96 96),Z2511,Z3847⟩,⟨Z716,Z1866,Z2920,Z3945⟩,⟨Z1051,Z2080,Z3222,Z4034⟩⟩,⟨⟨Z300,(R u32 Z1401 32),Z2307,Z3683⟩,⟨Z547,(R u34 Z1719 34),Z2594,Z3880⟩,⟨Z750,(R Z1903 u97 97),Z2966,(R Z3965 u79 79)⟩,⟨(R Z1126 u88 88),(R u34 Z2122 34),Z3327,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1267,Z2175,Z3467⟩,⟨(R Z405 u88 88),(R Z1473 u61 61),Z2361,Z3763⟩,⟨Z621,Z1781,Z2706,(R Z3911 u8 8)⟩,⟨(R u82 Z901 82),(R Z1982 u55 55),(R u127 (R u123 Z3045 123) 127),Z3996⟩⟩,⟨⟨⟨Z175,Z4143,Z175,Z175⟩,(R u18 Z1305 18),Z2223,Z3559⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),(R u63 Z2402 63),Z3823⟩,⟨Z664,(R u98 Z1829 98),Z2787,Z3932⟩,⟨Z960,(R u112 Z2042 112),(R (R Z3093 u59 59) u64 64),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4166,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1363 u59 59),(R u112 Z2267 112),Z3614⟩,⟨Z521,(R u63 Z1566 63),(R Z2537 u97 97),Z3859⟩,⟨Z722,Z1874,(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨Z1063,Z2091,(R (R Z3226 u125 125) u128 128),Z4040⟩⟩,⟨⟨Z329,(R u32 Z1413 32),(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨(R Z564 u79 79),(R u98 Z1737 98),(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨(R u32 Z783 32),(R u34 Z1910 34),Z2972,(R Z3971 u79 79)⟩,⟨(R (R Z1178 u88 88) u119 119),(R u34 Z2134 34),Z3335,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4121,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1280,Z2183,Z3493⟩,⟨(R u1 Z420 1),Z1490,Z2365,Z3774⟩,⟨Z631,(R Z1795 u97 97),(R (R Z2726 u55 55) u61 61),(R Z3916 u8 8)⟩,⟨(R u82 Z909 82),Z1988,(R u127 (R u123 Z3055 123) 127),Z4004⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4149,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1322 82),Z2239,Z3575⟩,⟨Z488,Z1532,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3829⟩,⟨Z671,(R u98 Z1839 98),(R Z2801 u120 120),Z3937⟩,⟨(R u82 Z998 82),(R u112 Z2055 112),(R Z3123 u128 128),(R Z4024 u23 23)⟩⟩,⟨⟨(R u65 Z239 65),(R u123 Z1376 123),Z2277,Z3619⟩,⟨Z528,(R u32 Z1618 32),(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨Z729,Z1887,(R u123 Z2941 123),Z3956⟩,⟨Z1070,Z2103,(R u63 Z3246 63),Z4045⟩⟩,⟨⟨Z336,Z1440,(R (R Z2328 u111 111) u125 125),Z3718⟩,⟨Z590,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z2635 123),(R Z3896 u8 8)⟩,⟨(R u112 Z818 112),(R u98 Z1932 98),Z2990,(R Z3976 u79 79)⟩,⟨Z1235,(R u98 Z2152 98),Z3385,Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
