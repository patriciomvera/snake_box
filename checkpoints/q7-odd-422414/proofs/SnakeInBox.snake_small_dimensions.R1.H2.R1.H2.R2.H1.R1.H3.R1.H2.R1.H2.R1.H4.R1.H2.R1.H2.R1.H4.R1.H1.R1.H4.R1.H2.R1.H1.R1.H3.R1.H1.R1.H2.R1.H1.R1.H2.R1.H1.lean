import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128657222615126) (lf 90119) (lf 90119)) (lf 1466419) (lf 12617996332616565440534) (lf 3473719)) (node (lf 113810124955783) (lf 1414162721943142426) (lf 6376087639) (lf 3309929)) (node (lf 1253401) (lf 127007486173319) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 2214830105) (lf 12322848423588720623686) (lf 2072701) (lf 16912449571))) (node (node (node (lf 4764917767) (lf 16241279072) (lf 4764917767) (lf 4764917767)) (lf 8929061901273753084066) (lf 1794139) (lf 3227973)) (node (lf 5570224147) (lf 139100906021021) (lf 133606435250403) (lf 3424627)) (node (lf 50031738740763) (lf 15638077641) (lf 202317388120144) (lf 113260167282716)) (node (lf 160535408967714) (lf 5436465225) (lf 3162371) (lf 102266795671606))) (node (node (node (lf 2885804043) (lf 133056611369066) (lf 2885804043) (lf 2885804043)) (lf 1499191) (lf 120410617757850) (lf 3539279)) (node (lf 46731190542357) (lf 175925887434784) (lf 1612345298024710182) (lf 3416479)) (node (lf 120409073868939) (lf 129207314784459) (lf 133605831098546) (lf 119857371365406)) (node (lf 127005875364007) (lf 102157552558725185994768402) (lf 3326223) (lf 119859250413626))) (node (node (lf 918828891648401546) (lf 66524279136281) (lf 121510733455517) (lf 3244381)) (node (lf 47832447049751) (lf 56630687899719) (lf 136904835915945) (lf 12483428410)) (node (lf 10551960966121102983190) (lf 14027432139) (lf 139104664576213) (lf 13825064995)) (node (lf 129205167038635) (lf 6241820755) (lf 3309861) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 14630518874) (lf 1204359) (lf 1204359)) (lf 32439284424723) (lf 118211661586583) (lf 3391803)) (node (lf 114908697059465) (lf 12550824107) (lf 6376054815) (lf 3441003)) (node (lf 10268893333) (lf 1035945575462789254) (lf 8389501005) (lf 10201333784)) (node (lf 88521357631641) (lf 114912858300615) (lf 1711436585663037500) (lf 1425475))) (node (node (node (lf 11208351879) (lf 15436914790) (lf 11208351879) (lf 11208351879)) (lf 3825639475) (lf 50033349713947) (lf 3162439)) (node (lf 10403094675) (lf 1135011022429913260) (lf 827491) (lf 3309941)) (node (lf 85232590957988797898440714) (lf 50033081294923) (lf 64329148424243) (lf 126454307012636)) (node (lf 1876137) (lf 114912858316945) (lf 3260675) (lf 119858981978166))) (node (node (node (lf 9597722763) (lf 138554706460786) (lf 9597722763) (lf 9597722763)) (lf 1396146674501828646) (lf 68725987057755) (lf 3342675)) (node (lf 1237015) (lf 811075) (lf 127558852821190) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 120410416439435) (lf 66528306159669) (lf 126454441230366)) (node (lf 8486285992611741450374) (lf 133605092925651) (lf 3277083) (lf 126456320278586))) (node (node (lf 1216014781350232070) (lf 136901614297257) (lf 139103053717661) (lf 3408225)) (node (lf 118207768879251) (lf 56630687883271) (lf 58830516477995) (lf 14630912090)) (node (lf 88521357615255) (lf 14832771277) (lf 139104933028021) (lf 14630469667)) (node (lf 129205167022219) (lf 1745107) (lf 3309863) (lf 13825253454)))) (node (node (node (node (lf 1335443) (lf 128657491050586) (lf 1335443) (lf 1335443)) (lf 92487031319405306755432466) (lf 16711868617) (lf 3375425)) (node (lf 936828446616682632) (lf 1548349) (lf 1585320401457348640) (lf 3285391)) (node (lf 1269787) (lf 7047094345) (lf 130307900154029) (lf 136349643374616)) (node (lf 319523) (lf 936862535504150670) (lf 139104664395965) (lf 1425504))) (node (node (node (lf 13356032135) (lf 16242221170) (lf 13356032135) (lf 13356032135)) (lf 7852236853) (lf 12765570287405265141786) (lf 3162443)) (node (lf 12013723795) (lf 1499311) (lf 1876195) (lf 3424633)) (node (lf 120407060603027) (lf 58829174300683) (lf 1666395641519685682) (lf 10603487262)) (node (lf 1026919682631073954) (lf 1728595) (lf 3350935) (lf 126456051843126))) (node (node (lf 11476787339) (lf 12416639155) (lf 53332555767837) (lf 3473751)) (node (lf 30238650343447) (lf 1679561) (lf 127008761233574) (lf 3506559)) (node (lf 8117414157133615939724) (lf 1053955576194228362) (lf 68727597867061) (lf 138549069316126)) (node (lf 15637749927) (lf 133605361377491) (lf 3408159) (lf 138550948364346))) (node (node (lf 87420906365063) (lf 1531963) (lf 1135028616763703452) (lf 3539297)) (node (lf 118209782161559) (lf 118211393167559) (lf 1630361895557480490) (lf 16241524850)) (node (lf 10671546511) (lf 14832738445) (lf 206716307144808) (lf 15435874339)) (node (lf 12684992653) (lf 1810645) (lf 3326251) (lf 133054732320846)))) (node (node (node (node (lf 1543626759) (lf 827488) (lf 1543626759) (lf 1543626759)) (lf 133603213631667) (lf 16711753881) (lf 3522881)) (node (lf 1204243) (lf 68723570860085) (lf 63229100089443) (lf 3482023)) (node (lf 32437673615379) (lf 1646791) (lf 7315726417) (lf 11678220316)) (node (lf 1368227) (lf 1712209) (lf 139104060407996) (lf 15704899690))) (node (node (node (lf 110511187435657) (lf 16913309820) (lf 110511187435657) (lf 110511187435657)) (lf 16443154611) (lf 120960977617098) (lf 3359055)) (node (lf 14161436819) (lf 499769) (lf 1892455) (lf 3187075)) (node (lf 120407194820755) (lf 99740291233316286277107722) (lf 134706483585203) (lf 102265185058846)) (node (lf 1324114368157466630) (lf 63228026216531) (lf 3547567) (lf 138550679928886))) (node (node (lf 13624500363) (lf 3825655861) (lf 105180088500219139439820828) (lf 3440987)) (node (lf 47830836371475) (lf 125358554317000) (lf 66527500755017) (lf 10604380190)) (node (lf 18144022454295) (lf 5436448843) (lf 112434676557187076642734132) (lf 12215148598)) (node (lf 58827831861259) (lf 981902380739747986) (lf 3178789) (lf 786499))) (node (node (lf 113811198713999) (lf 32439015923739) (lf 6510338139) (lf 3359079)) (node (lf 118209782210711) (lf 118210990497927) (lf 129758144512202) (lf 86871619387416)) (node (lf 53328528793629) (lf 44535523139655) (lf 1693419988130267192) (lf 16241279011)) (node (lf 11745452199) (lf 1761367) (lf 3391797) (lf 14362083414))))) (node (node (node (node (node (lf 155659) (lf 133055269191766) (lf 155659) (lf 155659)) (lf 32439284441139) (lf 14430134471) (lf 3506487)) (node (lf 113811198697607) (lf 12685107379) (lf 6376087631) (lf 3342697)) (node (lf 31337759285257) (lf 127008023044231) (lf 129207784521898) (lf 113259898847256)) (node (lf 53328528777241) (lf 12322848423588720623630) (lf 68727329366109) (lf 16912769148))) (node (node (node (lf 4765048839) (lf 16643981408) (lf 4765048839) (lf 4765048839)) (lf 8929061900174174208146) (lf 51133398278219) (lf 3260741)) (node (lf 3422773267) (lf 139100905971869) (lf 1053968771944571042) (lf 3506547)) (node (lf 50031738707987) (lf 1908937) (lf 1990771) (lf 117658213859356)) (node (lf 1417379) (lf 6510223439) (lf 3187075) (lf 12214362166))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 31339772796967) (lf 1810525) (lf 3162451)) (node (lf 86321931657363) (lf 581699) (lf 128108608643271) (lf 3506557)) (node (lf 6862900449933387776138) (lf 120410282221707) (lf 2007157) (lf 10603986974)) (node (lf 127005338427527) (lf 102158438002440724053245970) (lf 3211543) (lf 12483035194))) (node (node (lf 1171471) (lf 3825639449) (lf 139103053766861) (lf 3342685)) (node (lf 47832446984199) (lf 56629748359175) (lf 1049465172316979368) (lf 1179715)) (node (lf 10551960966121102983182) (lf 14832738507) (lf 139104664576181) (lf 13825761358)) (node (lf 129204227498123) (lf 7852433491) (lf 3326245) (lf 117661569302606)))) (node (node (node (node (lf 1335431) (lf 14630559834) (lf 1335431) (lf 1335431)) (lf 63225878470707) (lf 118211594469526) (lf 3506491)) (node (lf 114909770817679) (lf 12550824091) (lf 6375989279) (lf 3457387)) (node (lf 10268893321) (lf 1646665) (lf 13429788191944845590604) (lf 15369175064)) (node (lf 88521357631633) (lf 114912858300559) (lf 1711436585662906428) (lf 13825851470))) (node (node (node (lf 13355835527) (lf 15704342629) (lf 13355835527) (lf 13355835527)) (lf 4094074931) (lf 12765570287955625001034) (lf 3211591)) (node (lf 12013707411) (lf 1532087) (lf 860261) (lf 3342709)) (node (lf 87421711769747) (lf 58829174317131) (lf 63228563054643) (lf 133051376877596)) (node (lf 1482925) (lf 114912858284177) (lf 3285391) (lf 12214599734))) (node (node (node (lf 11476770955) (lf 138555109113976) (lf 11476770955) (lf 11476770955)) (lf 1396146674501828630) (lf 53332555816989) (lf 3359063)) (node (lf 17044108140563) (lf 630857) (lf 127558852821158) (lf 3408255)) (node (lf 85837127663781805736280076) (lf 129206509461643) (lf 68727329415253) (lf 128653464518686)) (node (lf 8486322021408760414342) (lf 118211795902611) (lf 3375389) (lf 128655343566906))) (node (node (lf 87420906365067) (lf 136901614280857) (lf 139103053652125) (lf 3440993)) (node (lf 87421443301511) (lf 98530627489893313900199942) (lf 1630362445917470794) (lf 1179744)) (node (lf 10805829783) (lf 15906513101) (lf 9150688575524852891828) (lf 14631067738)) (node (lf 6862972516324592599178) (lf 14832804051) (lf 3162411) (lf 15369617486)))) (node (node (node (node (lf 89070240874630) (lf 133055537627226) (lf 89070240874630) (lf 89070240874630)) (lf 133602945179827) (lf 14430052505) (lf 3408193)) (node (lf 936836693155233932) (lf 4094124085) (lf 12986944728738600452128) (lf 3375473)) (node (lf 32437673631771) (lf 5436416009) (lf 139104127393965) (lf 138548666662936)) (node (lf 352291) (lf 114363102478478) (lf 139104597410012) (lf 1425509))) (node (node (node (lf 7305658333200028598407) (lf 16643981413) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 93091568025198314593337364) (lf 121510733439179) (lf 3195211)) (node (lf 14161207443) (lf 1499295) (lf 1908965) (lf 3449251)) (node (lf 102814874558603) (lf 58829979607051) (lf 1666395090623021106) (lf 10940039198)) (node (lf 1368103) (lf 50033618231379) (lf 3449251) (lf 128655075131446))) (node (node (lf 13624270987) (lf 100617327796375) (lf 68725987057741) (lf 3490135)) (node (lf 47830836387863) (lf 1745097) (lf 1908841) (lf 3539327)) (node (lf 8117414155484147122316) (lf 1053962173263995018) (lf 66528305913909) (lf 1425443)) (node (lf 15637881001) (lf 120410953375891) (lf 3440927) (lf 13825065027))) (node (node (lf 96216999387271) (lf 33539064487979) (lf 1135028616763637916) (lf 3162467)) (node (lf 118208171532435) (lf 127007486189767) (lf 130307900334283) (lf 16644178040)) (node (lf 720663361889681550) (lf 15906480269) (lf 1693419988130267192) (lf 15436374118)) (node (lf 15906349229) (lf 2007253) (lf 3162419) (lf 136353267253326)))) (node (node (node (node (lf 2617368583) (lf 1876064) (lf 2617368583) (lf 2617368583)) (lf 133602945163411) (lf 136353804878024) (lf 3547567)) (node (lf 1812111379) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 50029859659795) (lf 15638012103) (lf 893033) (lf 100066027552796)) (node (lf 1400995) (lf 53331750412365) (lf 1139544861982818492) (lf 16241770610))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 12685090997) (lf 990912328639266970) (lf 3440975)) (node (lf 7748434236364146507923) (lf 4094107681) (lf 1612345848116297798) (lf 3219847)) (node (lf 120407194820747) (lf 120410416455883) (lf 134156727894226) (lf 10603749406)) (node (lf 127005338443943) (lf 50033618214931) (lf 3383707) (lf 12482797626))) (node (node (lf 86321394720907) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3473755)) (node (lf 47832446984211) (lf 1630279) (lf 8121032777) (lf 1335440)) (node (lf 18144022421519) (lf 6241755211) (lf 139104933028083) (lf 12482723875)) (node (lf 1342104577679573002) (lf 1089988771796639890) (lf 3195173) (lf 15704342595))) (node (node (lf 96217938911371) (lf 1414163272303001642) (lf 6510338135) (lf 3424615)) (node (lf 118209782145159) (lf 127007083520135) (lf 129758144512170) (lf 10939990040)) (node (lf 2214846489) (lf 44535523139599) (lf 16712114409) (lf 16241680498)) (node (lf 11745452175) (lf 1540282755446358086) (lf 3359031) (lf 14362124374))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136353804124246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32439150206995) (lf 14430134423) (lf 3522871)) (node (lf 113811198828687) (lf 12685107371) (lf 6376087583) (lf 3359083)) (node (lf 10330428900450345598996) (lf 963883583378350214) (lf 1941613) (lf 117657945423896)) (node (lf 6509830173) (lf 12322848423588720590862) (lf 68727329235005) (lf 12215238710))) (node (node (node (lf 13355786375) (lf 16912449632) (lf 13355786375) (lf 13355786375)) (lf 8929061901273685835922) (lf 51133398278171) (lf 3293509)) (node (lf 5570256915) (lf 139100905906333) (lf 1089997568963535010) (lf 3539315)) (node (lf 50031738707979) (lf 15638012041) (lf 64329148555347) (lf 119857237147676)) (node (lf 1417385) (lf 6510223437) (lf 3195139) (lf 113261912113206))) (node (node (node (lf 2885902347) (lf 138554169589866) (lf 2885902347) (lf 2885902347)) (lf 31339772796951) (lf 53332555817045) (lf 3277139)) (node (lf 99516339658901) (lf 614467) (lf 128108608643239) (lf 3539325)) (node (lf 8043618172539877081226) (lf 129206375243915) (lf 68727597867123) (lf 10604027934)) (node (lf 127005875298439) (lf 102158438020455122562727954) (lf 3490073) (lf 12483076154))) (node (node (lf 43432789794827) (lf 8120639541) (lf 121510733389981) (lf 3318163)) (node (lf 84023517546404981246148614) (lf 56630687948871) (lf 1117020815994978472) (lf 13825605710)) (node (lf 10551960966121102950414) (lf 15906480331) (lf 134706483601589) (lf 14362001443)) (node (lf 129205167055019) (lf 7852499029) (lf 3162407) (lf 119860592590926)))) (node (node (node (node (lf 1204363) (lf 15369715802) (lf 1204363) (lf 1204363)) (lf 63225878437907) (lf 16711868629) (lf 3522875)) (node (lf 720655664502898824) (lf 12550758555) (lf 53332555735073) (lf 3506539)) (node (lf 10805780629) (lf 5436416071) (lf 139104127639757) (lf 126454038577176)) (node (lf 88521357598865) (lf 113813078204559) (lf 1711436585126035516) (lf 14362722390))) (node (node (node (lf 11208417415) (lf 15705350250) (lf 11208417415) (lf 11208417415)) (lf 7852171315) (lf 12765570287955625000986) (lf 3293511)) (node (lf 14161191059) (lf 1532079) (lf 893029) (lf 3252619)) (node (lf 120407194837147) (lf 58829979639883) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 1876141) (lf 114912791199944) (lf 3293443) (lf 12214640694))) (node (node (lf 13624254603) (lf 1396146674501730326) (lf 68725718605853) (lf 3408215)) (node (lf 47830433718291) (lf 696397) (lf 1044962122311188646) (lf 3441023)) (node (lf 8117288054694580748428) (lf 129207314768011) (lf 68727329415221) (lf 133051511095326)) (node (lf 12416524455) (lf 133605361361107) (lf 3490077) (lf 133053390143546))) (node (node (lf 96216999387275) (lf 136901614182553) (lf 1135028616763703500) (lf 3490145)) (node (lf 118208171548823) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 1876112)) (node (lf 10805829775) (lf 14027432077) (lf 9298276040562678857908) (lf 786467)) (node (lf 12684992683) (lf 16443416787) (lf 3244331) (lf 126457662455886)))) (node (node (node (node (lf 1105927) (lf 136354072559706) (lf 1105927) (lf 1105927)) (lf 133603213615283) (lf 16711868569) (lf 3440961)) (node (lf 936836693155233928) (lf 4094124061) (lf 1585320401457250336) (lf 3441009)) (node (lf 50029859676187) (lf 12101532530700077023240) (lf 1067481769849749676) (lf 86871887822876)) (node (lf 417827) (lf 114363102445710) (lf 139104597409980) (lf 1876142))) (node (node (node (lf 84122371432583) (lf 16644874360) (lf 84122371432583) (lf 84122371432583)) (lf 12416622771) (lf 121510733373595) (lf 3293515)) (node (lf 12013756563) (lf 1433759) (lf 1941733) (lf 3506553)) (node (lf 120407060603019) (lf 99739700883462732043010058) (lf 134706483716307) (lf 11678236702)) (node (lf 56628540137479) (lf 63227757764691) (lf 3482023) (lf 133053121708086))) (node (node (lf 11476885643) (lf 828762948696850582) (lf 53332555702301) (lf 3359067)) (node (lf 47832447000599) (lf 1876169) (lf 8121032807) (lf 10201727000)) (node (lf 8117414157133615890572) (lf 1053962173398212746) (lf 112434528969722038816768052) (lf 1425571)) (node (lf 15637749897) (lf 133605092909203) (lf 3490079) (lf 14362001475))) (node (node (lf 113809185431687) (lf 33539064487963) (lf 1135028616360984732) (lf 3309923)) (node (lf 118209782145171) (lf 113812943986823) (lf 130307900137643) (lf 16912613500)) (node (lf 1318945) (lf 8707854109071898132620) (lf 206716307144760) (lf 15704342563)) (node (lf 15906218125) (lf 16443482325) (lf 3277107) (lf 138552290541646)))) (node (node (node (node (lf 4764852231) (lf 15435874400) (lf 4764852231) (lf 4764852231)) (lf 133603213598867) (lf 117661972889752) (lf 3178821)) (node (lf 1812127763) (lf 8389107765) (lf 106994141352965631956762658) (lf 3359091)) (node (lf 32437673615371) (lf 13490512009) (lf 893009) (lf 102265050841116)) (node (lf 1466531) (lf 5436465229) (lf 1139544861982818492) (lf 16644423800))) (node (node (node (lf 1006739467) (lf 136354877866086) (lf 1006739467) (lf 1006739467)) (lf 16443220149) (lf 120960977617050) (lf 3457359)) (node (lf 46732801122323) (lf 499745) (lf 1612345848116297766) (lf 3375485)) (node (lf 120409073901723) (lf 129206509478091) (lf 134156727894194) (lf 113260301500446)) (node (lf 127005875314855) (lf 63227757748243) (lf 3211535) (lf 113262180548666))) (node (node (lf 95118293082253) (lf 3825655833) (lf 105181121531399715324264476) (lf 3490139)) (node (lf 30238650327047) (lf 47834058006599) (lf 13282196222757368004680) (lf 1425552)) (node (lf 17044242358287) (lf 6241787981) (lf 136905641320661) (lf 12483584058)) (node (lf 1342130965958639626) (lf 1089990970819895442) (lf 3227941) (lf 16241279043))) (node (node (lf 113810124955787) (lf 1414163272303001626) (lf 6510338127) (lf 3457383)) (node (lf 6715326495144419672198) (lf 127008023109831) (lf 1062978719843958954) (lf 11678187544)) (node (lf 53328528793625) (lf 44535523106831) (lf 16712114361) (lf 16643981347)) (node (lf 11745419407) (lf 1540282755446358038) (lf 3408183) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 138552827412566) (lf 1138823) (lf 1138823)) (lf 63225878454323) (lf 14430036119) (lf 3359035)) (node (lf 6420178585566483398790) (lf 103916399648939) (lf 6376054863) (lf 3391851)) (node (lf 10330428900450345598984) (lf 1035941177416278150) (lf 8389501035) (lf 119856968712216)) (node (lf 6509830169) (lf 12322848423038629232654) (lf 1711436585663037532) (lf 12483674170))) (node (node (node (lf 10134610055) (lf 15435874405) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 51133398212635) (lf 3342661)) (node (lf 5570453523) (lf 851282596235411612) (lf 1089999767986790562) (lf 3277173)) (node (lf 85232590831888008332066826) (lf 1663051) (lf 64329148555315) (lf 10469769244)) (node (lf 1482921) (lf 6510223433) (lf 3227907) (lf 117659958689846))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 30239992635415) (lf 53332555817037) (lf 3293523)) (node (lf 117108525703317) (lf 680003) (lf 127008828350631) (lf 3359103)) (node (lf 1286173) (lf 129207314800843) (lf 66528306159701) (lf 15369224222)) (node (lf 6715398561535624495238) (lf 120410953392339) (lf 3244315) (lf 15369453626))) (node (node (lf 43432789794823) (lf 8120639513) (lf 139103053766813) (lf 3375457)) (node (lf 87421443301523) (lf 47834057990151) (lf 1925227) (lf 14362476630)) (node (lf 10551960965571011592206) (lf 13758980237) (lf 139104933028053) (lf 14362632278)) (node (lf 129204361715851) (lf 6241820693) (lf 3211559) (lf 13825212494)))) (node (node (node (node (lf 1335435) (lf 126458467762266) (lf 1335435) (lf 1335435)) (lf 92487031301390908245950482) (lf 14430150809) (lf 3350935)) (node (lf 7674566190327676371080) (lf 102816351084699) (lf 1585320401457348688) (lf 3244397)) (node (lf 6789122479188201341064) (lf 7047028807) (lf 139104127639725) (lf 133051108442136)) (node (lf 88521223381137) (lf 114363102478534) (lf 139104664527069) (lf 14631157850))) (node (node (node (lf 13355901063) (lf 16241279077) (lf 13355901063) (lf 13355901063)) (lf 7852204085) (lf 12765570287955624935450) (lf 3375433)) (node (lf 10403111059) (lf 1532063) (lf 958565) (lf 3375481)) (node (lf 102814874558611) (lf 50033081278475) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 1876149) (lf 114912656949392) (lf 3326211) (lf 15369420854))) (node (node (lf 10403045515) (lf 1396146124410372118) (lf 68725987057749) (lf 3424599)) (node (lf 17044108140551) (lf 11953940565911115726914) (lf 127558852591782) (lf 3473791)) (node (lf 8117414157133615939732) (lf 981897982156300426) (lf 68727597867093) (lf 136350046027806)) (node (lf 11342766217) (lf 133604958691475) (lf 3359007) (lf 136351925076026))) (node (node (lf 113809185431691) (lf 833265998702641304) (lf 995415378645057692) (lf 3514795)) (node (lf 118207768879239) (lf 98531217821732469624815622) (lf 1630362445917274154) (lf 15436218470)) (node (lf 10671579279) (lf 15906611405) (lf 2039929) (lf 1335392)) (node (lf 15906218155) (lf 14295916693) (lf 3309867) (lf 128656685744206)))) (node (node (node (node (lf 1006706695) (lf 138553095848026) (lf 1006706695) (lf 1006706695)) (lf 133602810945683) (lf 16711852185) (lf 3506497)) (node (lf 936836693155217544) (lf 8389107771) (lf 1859683) (lf 3457393)) (node (lf 50031738724379) (lf 14027399367) (lf 1135037413527748780) (lf 10940022812)) (node (lf 811043) (lf 113813011087502) (lf 139104597278908) (lf 15436464230))) (node (node (node (lf 92919001391241) (lf 16912449637) (lf 92919001391241) (lf 92919001391241)) (lf 12685058227) (lf 120410684874907) (lf 3342667)) (node (lf 14161240211) (lf 102266796621982) (lf 2007269) (lf 3539321)) (node (lf 120409073885339) (lf 99740291179273090748661770) (lf 134706483716275) (lf 100066161770526)) (node (lf 1324087979878400006) (lf 63228026200147) (lf 3514795) (lf 136351656640566))) (node (node (lf 13624369291) (lf 1515577) (lf 68725987057693) (lf 3391835)) (node (lf 30238650327059) (lf 1745101) (lf 7047274569) (lf 10470162460)) (node (lf 1302559) (lf 1679437) (lf 112434676543674628493180980) (lf 12214255651)) (node (lf 1400875) (lf 133605361344659) (lf 3522847) (lf 14630469699))) (node (node (lf 113810124972175) (lf 33539064422427) (lf 53332690034767) (lf 3342691)) (node (lf 118208171532423) (lf 127008023060679) (lf 129207851638955) (lf 85772107743256)) (node (lf 2214846493) (lf 1695823) (lf 206716307046456) (lf 15704809578)) (node (lf 1062952877763674252) (lf 16443416725) (lf 3309875) (lf 119861129461846)))) (node (node (node (node (lf 2617434119) (lf 15704342624) (lf 2617434119) (lf 2617434119)) (lf 6863008549520194945170) (lf 136353670561944) (lf 3195205)) (node (lf 3422740499) (lf 8389107741) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 50029859659787) (lf 1712329) (lf 860241) (lf 10469531676)) (node (lf 1859747) (lf 53331750412361) (lf 3129438) (lf 16912859260))) (node (node (node (lf 1812062219) (lf 138553901154406) (lf 1812062219) (lf 1812062219)) (lf 16443154581) (lf 120960977551514) (lf 3490127)) (node (lf 29139004497941) (lf 466977) (lf 1612345848116068390) (lf 3391869)) (node (lf 120409073868947) (lf 113813212455051) (lf 134156727763122) (lf 117658348077086)) (node (lf 127004935774343) (lf 63228026183699) (lf 3244303) (lf 117660227125306))) (node (node (lf 112710479126669) (lf 8120639543) (lf 139103053766869) (lf 3539291)) (node (lf 47830836371463) (lf 56630151028807) (lf 136904835915977) (lf 12214992950)) (node (lf 10551681742394114621454) (lf 7315628109) (lf 136905641320629) (lf 1335363)) (node (lf 129204361732267) (lf 1744981) (lf 3260709) (lf 16643981379))) (node (node (lf 113811198697611) (lf 1414163272302936090) (lf 6510338079) (lf 3506535)) (node (lf 7896026205551422750854) (lf 118211393151111) (lf 129758144315562) (lf 100065759117336)) (node (lf 6509830175) (lf 43435743043599) (lf 136905574121656) (lf 16644333688)) (node (lf 96218677297294) (lf 1540282755446259734) (lf 3424567) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fcc23b83a30701 0xe0223bc823102a 0x12f2426c3a308fa 0xb62427c191032e) (w 0xc5c1c94851863e 0x1b2433c4853872e 0x173e36485ce90ab 0x1b7242bc1610c22)) (q (w 0x4840b048598752 0x1f3c23c817f10b7 0x21a42ec8150e9e 0xea41c9485f80a2) (w 0x1862431c07910c3 0x1acc35846198b72 0x219e2b9861510cb 0x1a5635886b30d29))) (q (q (w 0x107a434c1210f85 0x1284264486b863e 0x21be20982d890db 0x1b72438c5cf0d5d) (w 0x19aa439c08300ea 0x1ac635888758d66 0x21de0bf847f0929 0x1f2243cc4d50ae1)) (q (w 0x199a43dc80f0242 0x1b1c2cf487d8b9e 0x1b24357487f8b76 0x220e36486669103) (w 0x199c442c6c90d8d 0x222624a88878b3e 0x12ec42ac8550d5d 0x181a445c4d510f2)))) (q (q (q (w 0x16d433e488d8d92 0x1aba448c4c1111f 0x21e42cf8885910a 0x220644085fa9127) (w 0x139244ac3470871 0xf4421c489783a2 0x21461b088509133 0x1b24349489b872a)) (q (w 0xea41d582d8913b 0x22862dc85d6913f 0x142c31086ad0d1d 0x1b442cf450b859e) (w 0x167c2dc86d28d1f 0xb6c1cb45d78bae 0x1cd40f287389147 0x2296090816283cb))) (q (q (w 0x226c1cb48a782fe 0x11e423f87409137 0x202424287429153 0x5fc37548a99152) (w 0x22b644487c29157 0x22be0ce821d0025 0x83c2ec86b90be5 0x97c124420f8342)) (q (w 0x154414c85888be7 0x148444e86789163 0x5f406881648cf3 0x22ce11a821e913b) (w 0x22d60f681ef0b29 0x214245bc88d0c21 0x156c29f48b987d2 0x1afc36086689177))))) (q (q (q (q (w 0x22fe3b38012917b 0x18f2460c66f0cd9 0x19bc31f463d8d32 0x16ce2d985fe8c7f) (w 0x184a2ffc87d0925 0x1d02309c6bf0d82 0x4d400948c38902 0x1b2432a48c58262)) (q (w 0x182a464c667118f 0x1b0430448cb8b6e 0x19722e8c5d1119b 0x23143e048cb9196) (w 0x1dac00948cf8eba 0x233c09b812f0266 0x1dae46386bc8267 0x4a467c4671049))) (q (q (w 0x1dbc00948d18f06 0x1d763ae801291a7 0x178c16785b10c4d 0x235e17e838e91ab) (w 0x10fa46cc6cd0b3d 0x21ba46dc4630676 0x121c3fc486f881e 0x2143c848dd88fa)) (q (w 0x2143c648df8fce 0x237e46f847b0fc6 0x238639e84890fc5 0x238424584870e7d) (w 0x4e409d801291c3 0x239636485fa91c7 0x1842473c8810499 0x23ae12688e991ca)))) (q (q (q (w 0x180a476c20104f9 0x23be2ea824d0b6e 0x23c625a84b70b25 0x174c479c6b30c9d) (w 0x23de364864a91eb 0x4a47cc5b30ba5 0x97c40247598eb2 0x118c16c48fb8f4e)) (q (w 0x23fe47b866691fb 0x1752480c6c10d7d 0x97c41145b78b6e 0x16ac2fa45d58f56) (w 0x6c22d5c5df0422 0xb3a2fac7fd0ece 0x12dc2ca47678c3a 0x1e0c0d84903896a))) (q (q (w 0x16c42f147839072 0x11ec3a145b18342 0x12dc29e45e38912 0x10241cb48398962) (w 0x1f0c23d87be920b 0x1f403d878a920f 0x9f446685fc80f7 0x156c29e4909849e)) (q (w 0x243602a80129217 0x18e2487c4a109f5 0x244e33389118d92 0xe5248ac6c10cad) (w 0x230c39f491785e2 0x122424287f69187 0xd2421c48c39186 0x246e0e084ce9233)))))) (q (q (q (q (q (w 0x247614b82950e5d 0x247e38c829f0f3d 0x4a490c4d5097d 0x1d8c00949238eaa) (w 0x1fe423f873e8ec7 0x11fc3a449258bc6 0x12643a54927903a 0x207a495c74d1253)) (q (w 0x11fc410892d8932 0x11fc40d492f9256 0x11fc39949318e8e 0x12dc29d476f8ede) (w 0x144427e49338962 0x72227ec33d03be 0x19bc36841c98332 0x24d62eb81648da3))) (q (q (w 0x24de25984b70afd 0x13fa2dac5b50d2d 0x145a49cc1ed03e6 0xeba49dc4b506d6) (w 0x1a1249ec2d305ae 0x24fe35786858d92 0x250629086950aed 0x1a824a1c3010729)) (q (w 0x1b2434e46a18d66 0x251e17f8394928b 0x1af24a4c5070b19 0x4a4a5c4eb0d0a) (w 0xe524a6c0f701e6 0x22dc13e494f8732 0x16824a8c2c1116f 0x142ec89538d72)))) (q (q (q (w 0x134c2b949558342 0x25662a3857492af 0x1a7a4adc5450e9d 0x237c492469f8d82) (w 0x256c3a848dd91ba 0x168c2d0800491bf 0x168e18b83088b43 0x8042dd85fb0495)) (q (w 0xbc1ca495b8d5e 0x934440857692bb 0xe5c2d183929103 0x257e14882c08b47) (w 0x258612e825f0e21 0x10f24b1c25f0f09 0x141c2c34965827a 0x25a628384ea92cf))) (q (q (w 0x1fca2dcc5b90c19 0x9842ba496b84be 0x67c25884a492db 0x25be44686bc894b) (w 0x140a4b8c29704f9 0xe5a4b9c05500ae 0x14c2814975868e 0x13542bb497780a2)) (q (w 0x11f423f873c92f3 0x1f9c245874292f7 0x22a41a3848b92f6 0x25f62a1859292f7) (w 0x165a4a8c29512a1 0x25424bfc5430522 0x11fc38449818416 0x11fc39b49838df2))))) (q (q (q (q (w 0x82c29949858f56 0x23f622f88fc930f 0x1dbc00949898872 0x262e1f9856a8edf) (w 0xb04474c8e90495 0x190c35c85d8931b 0x11fc3c8498f8342 0x14144be49918e6a)) (q (w 0x150c2cb497d8a5a 0x207c23f874a9327 0x1a2e34c868a932b 0x265e2cc823d0b25) (w 0x1e3a4ccc20b04f9 0x1b04343499b88f2 0x267614a827e8d0f 0x190a4cfc5b904f5))) (q (q (w 0x1dc36e46438d72 0x18c635c86309343 0x268e16783350c3a 0x20604080851245) (w 0x15da4d2c3470881 0xbcc1ca49a789a6 0x26ae1e884409353 0xe5a4d6c6b30cf5)) (q (w 0xc420549af85fa 0xfc416c402d805a 0x26ce1b4831f1363 0xb624dac2ff0815) (w 0x1a7429649b78632 0x8dc153469d8b76 0x25f64be84ea9373 0xe5a4a5c94b0b19)))) (q (q (q (w 0x1bec0094085810a 0x16ec35e858c8df7 0x144a9861c8b77 0x8244aa461d859e) (w 0x23540d049538406 0x26ee1f9859291ab 0x26f63c584870f19 0x1e3a4dfc5b904f9)) (q (w 0x128a4e0c78d0902 0x11f43c844a38962 0xb5c23949c38f16 0x15c1cb447188e2) (w 0x1a6a239c07d02e6 0xfd429d49c58cde 0x27261e6843d138f 0x102a4e5c347071d))) (q (q (w 0x165c3cf49cd8632 0x16ae2d581a0939f 0x1452142c2850b29 0x14ec1b281f309e6) (w 0x12424e8c5970b26 0x110c0b089d390fa 0xf444d584390222 0x11041b1843c93ab)) (q (w 0x276614d827e93af 0x15d2263c4c70949 0x1514442c59f110a 0x2776443849093b7) (w 0x10ac4efc9150d95 0x11e422489e18b3e 0xca4197861c93c7 0xcbe250853a8653))))))) (q (q (q (q (q (q (w 0x10f421c805706a1 0x279614f82c086a3 0x9e627882790a65 0x279e21585bb0ca9) (w 0x27a61ff88ff0929 0x27ae1dd83b30c39 0x1a64367c6cf0b3d 0x1a3a33ec67d13db)) (q (w 0x12524f7c65d0cde 0x44c0b049f190fa 0x27d617e840a93e7 0xe4a4fbc449085d) (w 0x12424fcc057009e 0x18da4fdc42d1192 0x1419b85af0c1e 0x27fe28684f893fb))) (q (q (w 0x27143364a01867a 0x280e2f081a0938b 0x281624982bd0b19 0x281e26b83a70a41) (w 0xe02504c2010a7d 0x1c62505c4951226 0x150c5044a0d8896 0x283e2ba824b1413)) (q (w 0x92a508c6af12f1 0x135425d4a1391f2 0x124250bc67f142b 0x58243ac64f10ea) (w 0xe8c2904a1993e2 0x28760c287189437 0x125250fc39f0929 0x1b1c36486670746)))) (q (q (q (w 0x19ec50a4a218b3e 0x288e2cf86cd0d66 0x1c62512c17d0df9 0x1b443294a2782a6) (w 0x28a61ff86d18b3e 0x1242515c5d710b5 0x1b2c2cf4a2d8cd2 0x28c622b89dc945f)) (q (w 0x28ce39a8a2b0f0d 0x1e7c51ac2a10e31 0x273c51bc4490896 0x11244ee49cf8892) (w 0x273e22189ce9473 0x1b2a51dc17f0e69 0x167c51ec6bf0d82 0x1124520c587147f))) (q (q (w 0x290e2a185610f3e 0xb3a522c3a30925 0x5f451946278c4e 0x140a519c735090a) (w 0x19bc50b4a47892e 0x111c4fe84310cba 0x183c32483c313f6 0x33c06580050b5e)) (q (w 0x103c37e8a3302fa 0x1d4c3c4840b05b6 0x1e5c1fc83df09ce 0x1e1c39a812108f2) (w 0x3c451986fc942f 0xddc1598a170192 0x86400987910076 0x14ec29f84970436))))) (q (q (q (q (w 0x1d54206879d07e6 0x7bc5234a178a46 0x291e3ca85171116 0x135425d88550aed) (w 0x220c2fd48558f2e 0x3440be824b0922 0x102c16d88548bf7 0xe5a441c26110ab)) (q (w 0x101c00980fd00fa 0x103c37e88830162 0x125c29f87850eaa 0x10343ce83f30a76) (w 0x12ea441c78f142e 0x285e26a86798cf2 0x28cc0be89cf13b9 0xeba524c0d50e6a))) (q (q (w 0x1bf45248a4b80ee 0x1e342ae82d7082e 0x1bc1d74a498f0a 0x1e44524821b0026) (w 0xb5c3aa855d0a7e 0x2926184838f072e 0x112424788bd0b0d 0x22f62a185610f3e)) (q (w 0x95c34c86010495 0x1cd4087869701c2 0x1dc04580890a42 0xe643cb83af09aa) (w 0x22e14b87868113 0x22610085050111 0x2c4009807b01fd 0x22437e407b8eaa)))) (q (q (q (w 0x4c45780ab1466 0x22639a80e10eaa 0x224300c06f0db9 0xddc3c2807b1496) (w 0x4a03dc79d0f1a 0x1ec10d80898c02 0x22f416b87550a7e 0xe3c1cb85050732)) (q (w 0x27043c88a490612 0x250203dc78f1106 0x984300c4d50746 0x220e37e85050f0a) (w 0x220c10c80f91465 0x1e4429f86fd0f3a 0x3241f9840f081a 0x1bf2441c7970816))) (q (q (w 0x61c4f448bd882e 0x27a645e894181aa 0x120c3c283a305ca 0x5f445e4a498f2e) (w 0xacc24187351442 0x19e245ec7911492 0x194a524c4d50746 0xa5c2dd46538cde)) (q (w 0xabc2cf87870d8e 0xb9452445bb8e6a 0x28f42c64a4b8a0a 0x125c5244a3d8b3e) (w 0xb94521853b149b 0x28a2521c5050906 0x7a44574a4f81c2 0x150c2b08a4683d3)))))) (q (q (q (q (q (w 0x19f425d4a4785ae 0x288e51187968cfb 0x1b4c0908297137d 0x26fe159859f0e6a) (w 0x291c29d84971445 0x22f43ce82e50906 0x1e2c18388830f1a 0x1ee3cb878f00f6)) (q (w 0x7bc28184970cf9 0xb5c3ca851709aa 0x340f5467d8ac2 0x16e43694883843e) (w 0x163245ec59f0502 0x1e1c14d827d12de 0x80405a80130282 0x1d5446287190222))) (q (q (w 0x117c1fa879f0a7e 0x1ec22084390886 0x224c3cb407b8a0a 0x291e1578734918b) (w 0x28ba528c5431189 0xfcc29d4a538d82 0x1ec52bc4f314ab 0x21e434a852080f7)) (q (w 0x279234ac79709aa 0x15da52cc6710c32 0x181252dc6af12c6 0x92c36986058c36) (w 0x29343ce4a5d8b3e 0x10343c587910a76 0x102c4da82db07e6 0x2152526c50501f6)))) (q (q (q (w 0x9842fd873501ee 0x1bf43cb8a4d0f0a 0x1124206879d081e 0x80429d84970f22) (w 0x1e4423c83f30a7e 0xb6c1cc838e8bf7 0x1e5c282867d0d2a 0x1a562ae879d0a86)) (q (w 0xb942ae867d0f39 0x19f63cb86950f16 0x1e1a34ac18713b9 0x14fc1008219137e) (w 0x17ec3c689c10cfa 0xe3a33ec07b0f1e 0x123a42ac3930056 0x29361cc89bf910e))) (q (q (w 0x293c2dd4a5f90aa 0x112452f878b05ca 0x19f43c887850a0a 0x1e3c2fd878d1382) (w 0xe5a2fdc79700f6 0x19f64da82ff004e 0x22e39a82af0115 0xb6c3c280fb0815)) (q (w 0x1e743008a4904c2 0x10343c587910dfa 0x1e72300c67d081e 0xe5c16d89e9142e) (w 0x21541cc83af00ea 0x1e443cb82d70a0a 0xe8c4f4879c942f 0x285c3c582e51496))))) (q (q (q (q (w 0x27a63c887970f0a 0x1bf439a80d31465 0x19e250bc4170566 0xebc03a839705b6) (w 0x19e626a88550732 0x1e7433c8a430f15 0x1e444f48219142e 0x18043c6853f05ae)) (q (w 0x1ec2b0853b092e 0x18044e085050f2e 0x1e7c2b0853b092e 0x1ec3cb85050bf6) (w 0x124203dca570f1e 0xa6c13e45fb94b2 0x19e61f884388c03 0x123a03dca5700f6))) (q (q (w 0x296a4f4c521138a 0xa3c0f54a178d92 0x28ce2508a54851f 0x24c36e407b80f6) (w 0x2902521c06302ea 0x5e45134a418a86 0x4c39a80b50156 0xa4436e806f00ee)) (q (w 0x1b1c36486bd0b1a 0x289e3aa859f13ba 0x1b74524c0770e69 0x19f451383929497) (w 0x2956333848e944f 0x26fa52bc6c70d92 0x296e3c58a598746 0x21541844a27944e)))) (q (q (q (w 0x289c52d8a5f871e 0xe4c42a8088944f 0x11e45134a618eaa 0x1dc51d4a278892) (w 0x290429f4a638dba 0xdbc1b28505144e 0x112423c837306d6 0x1ec16c850d0f3e)) (q (w 0x25c36e4a278f2a 0x1440f481ea9483 0x167c50b86c694cb 0x1b243578576942f) (w 0x1e72533c59f0d8e 0x289c3c84a699126 0xa3e02a828e944f 0xd9451384390f1d))) (q (q (w 0x1e5403d82d906de 0x6f40f48882944f 0x138426484cb0062 0x140c11c81b10ada) (w 0x289c250853b0a82 0xb641b2850d0a22 0x1ee3ca875500f6 0x215452f83d50111)) (q (w 0x1ec52d87550726 0x14341b5879f0892 0xfa416c408988f2 0x14844f686969107) (w 0x220c044879093db 0x220a044c07b0f2a 0x22403d879506ca 0x125452183848113)))))))) (q (q (q (q (q (q (q (w 0x1b2435986670c76 0x11ec1fd864b0c9e 0x3840b0463b8746 0xb941d8863a944f) (w 0xdac1b98a5f0f16 0xf3416c879106ca 0x1e3c1e8878d0f2a 0x2263cb807b0112)) (q (w 0xfea31dc6d107f5 0x53438c46d185ca 0x1aa2521c17502f2 0x155c3128a6b8cca) (w 0x15dc1d2822f059e 0x1abc50385210ae2 0x6c2536c4d50d26 0xfb42af82d90a22))) (q (q (w 0x13840de84ca94df 0x220e286888294e3 0x19a424881751481 0x11242c386bf0d82) (w 0x243421f4a4188f2 0x73c520878f07ae 0xdcc2658503037e 0x13841b2836f06d6)) (q (w 0x156c53782d90f3e 0x1e543aa854307da 0x224250807b0a0a 0x134c20184c8839f) (w 0x235c3c583a313d2 0xb641ec836506d6 0x14f405c85050f2a 0x1ec04484a1039e)))) (q (q (q (w 0x1554535862c921b 0xe9c118802105da 0x161c1fd83fd0746 0x199c35e864d091e) (w 0x195432b86c90d82 0x140c193842b13ce 0xf2428b878d03de 0x112448682d707be)) (q (w 0x1e4c3c4842108f2 0xec428285230f2a 0x22425084b900f6 0x10fa486c5810ade) (w 0xdbc2888503051e 0x12841e682d906ca 0x243429e878f051f 0x1e7c04484a1039e))) (q (q (w 0x1d543ca807b1106 0x220e1f483d8839f 0xb3a0e7c1cf0f21 0x29241c946218c42) (w 0x4443c586dd1486 0x123c248842d0746 0x1b0436486690caa 0x8fc2c386bf0d7a)) (q (w 0x11e43ca85430ada 0x296a11fc79f0892 0x14f405c83d911ae 0x11e421083b1047e) (w 0x8fe3cf84490942 0x19560de81e9043d 0xdbc1b58373047d 0x1e5416c83650a1a))))) (q (q (q (q (w 0x73c044807b0a0a 0x4c1a58304847f 0x140c26484cb0062 0x24360d281ef09ca) (w 0x132c1098301038d 0x290627281b10992 0x132426583010ca9 0x295232ac1a70942)) (q (w 0x192c53086c90732 0x74426882db07f6 0x1e543aa8a410caa 0x290e250850308f2) (w 0x292626580310609 0x296e2698a558992 0x29863c583a313d2 0x6fc535c30109a1))) (q (q (w 0x290c537c34b0026 0xec42828a611482 0xfb429e878d08f2 0x8fc1e783c9121a) (w 0x22425081cf00f6 0x1252521c7550f2a 0x5343338a6182ea 0x15402586c90732)) (q (w 0x2994009864b0726 0x134416d830107f6 0x1284281865503a2 0x12e2508a4114de) (w 0xb6c34c865107f5 0x74429084d10d2e 0xe8c52a84d309ca 0x112c38c804b0f16)))) (q (q (q (w 0x1e3429e890d1486 0xf241f783ed07d6 0x1e543aa823f079e 0x128403d83b10a0a) (w 0x12e23c81cf0112 0x8fe264889709a1 0x4c2b8885514b5 0x10fc29e80550a86)) (q (w 0xdbc1eb83d1051e 0xb641b2850306d6 0x1b2435784a1079a 0x1e3423d83fb0c96) (w 0x1d54025878f07a2 0xb6c3ce807b0762 0x22425081cf047e 0x294c304404b8f2a))) (q (q (w 0xfea044c27f00f7 0x73e35f86c10c9a 0x22a025c04b0f21 0x156c2c9428f8242) (w 0x182622489be87df 0xe641b483ef0f3e 0x13fc23c80510726 0x6940e4464b867a)) (q (w 0x15f4155825503d6 0x72610d80f50a7e 0x1cd40be84150df9 0xe641c986dd00ee) (w 0x1b1c3648667091e 0x11e422489dd0b3e 0xa1445a81ea84ab 0x192c12a879f0ab6)))))) (q (q (q (q (q (w 0x95619e84ff0eaa 0x3a4142ca250e69 0x15f63aa8013129a 0x182212ac04b04a9) (w 0x1e2c1d1860988f2 0x1c640c189dc8c97 0x19361f7844308d6 0x105437e864b0f3e)) (q (w 0xb64025847904aa 0x34437e42558f2a 0x5e420a878513aa 0x4c39a89910392) (w 0x19f44fc84ff11c6 0x27643c341c98eaa 0x182c27f81d7051a 0xe8c247866d0cde))) (q (q (w 0x1e7c0e4878b1386 0x11941b488fd0e32 0xd0408884390886 0x12c12a878f13ae) (w 0x7263c8879505b2 0x9563c381210501 0x192e19e885914bd 0x167c1d1847b14ad)) (q (w 0xb6432586558f16 0x11243c6847b0f2a 0xda452f86548d2f 0x1e3c1a084390886) (w 0x1e5416c847b0d2e 0xcf452f46978f1a 0x72434b87908d33 0x270432a87908d2f)))) (q (q (q (w 0xd8c1b488fd14be 0x1a5c3cf83ef0886 0x7243c6879505b2 0x48421741c98096) (w 0xffc47f848e8cab 0xe3c1d4885e8d2f 0x19ec25d82db1136 0x1e542cf86cd0d66)) (q (w 0x3b420f46bf8cfa 0x19ec25d82db0816 0x1afc2cf86cd0d66 0xcf427c849709fe) (w 0x11e4025879505b2 0x1e443ce84d50d7f 0x14fc0d5856c90bf 0x4c09f80b503d6))) (q (q (w 0x217c3c789d700aa 0x1d5419e867d09fe 0x16043ca82d90096 0x189631282ce90bf) (w 0x178425d866505be 0x154429d81a1092e 0x19fc43c85430a9e 0x123c336866f0d6a)) (q (w 0x10e22f0c3a309aa 0x110c224878f0682 0x217c3c589c30bc2 0x1e4c3a987890f22) (w 0x1e5416c83570f2e 0x1bf2336c1c90f3a 0x125c29d467f84ce 0x21e425d85430d6b))))) (q (q (q (q (w 0x1b2435986af0cf6 0x19ee26a86c70d9a 0x14ec2a082390ad9 0xcf45268a5e90bf) (w 0x1e2422485e10f16 0x1e741ab87930ea6 0x1e443c684810f2e 0x19b43ca81c905b2)) (q (w 0x1e2c4de85e0912f 0x110c1b48a5f0f22 0x225c3c783410872 0x1e4c3a987890cda) (w 0x1e5416c83570f2e 0x1e422f0c1c90f3a 0x19ec2cf466d8d7e 0x1afe23c867b8f2e))) (q (q (w 0x1cd443f866710ed 0x1afc16d840b01da 0x19b43c583a3083e 0x1e7426a879108f2) (w 0x2622336c7970392 0xb9435f48978682 0x1e743cb864b0f16 0x1e7c44b878d0f1e)) (q (w 0x1e3c33687910f2a 0xb642f0879f112e 0x15c20e4c1c90f2a 0x5e424845e18d62) (w 0x45451a87868c97 0x112434a466d8242 0x105c1f786fd0f3e 0x12c21089c107e2)))) (q (q (q (w 0x225e337865c8d7f 0x72420686bf0f21 0x238e0a084408d7f 0x9f41ff80d30115) (w 0x186c359860d0c9e 0x1e1c2cf86d30d9a 0x10f437e81110516 0xa2e10083f1082e)) (q (w 0xa2a306c45f07dd 0xd1c3c582e5137a 0x1e5c206878d0cf2 0x1afc3c7860d0f3e) (w 0x7242ae853f0096 0x1836070824a8517 0x1e3a30dca690f2d 0xfcc0e4464f912a))) (q (q (w 0x75c14482548d67 0x28e432742558402 0x61c510464f830e 0x1e4437e864f0f16) (w 0x1e7c16b879510de 0x1acc0e483f10b26 0x47c4f5464f8096 0x1dc4f189f70e6a)) (q (w 0x297c1ca86dd064e 0x195c2478399074a 0x1b2c36486c10cce 0xb6c17082e90d8e) (w 0x1d4c3c48a230b3e 0x11243c687970f26 0x1e1c045827a85d3 0x8040eb828904aa))))))) (q (q (q (q (q (q (w 0x1e44174879c84ab 0x14ec24b88950f1e 0xfc42c9879f0c9e 0x72414586b30096) (w 0x1e2c1728a2285d3 0x1e74327878d05d2 0x14ec24b87970516 0x1ec13e428b8d66)) (q (w 0xacc0d5821e80f7 0x15405a814303d6 0x118427f84410512 0x1e42174c895068e) (w 0xba4327c78f08f2 0x1acc29f828b1386 0x7260e4804b0eaa 0x13ec27c8059069d))) (q (q (w 0xba653183928517 0x112432bc5930f3d 0x277c21646b38886 0x1b1e08b86bf8b3e) (w 0x7aa365c2e51099 0x15c2366c28703da 0x24363ce8a5509a6 0x19742c5828f13ed)) (q (w 0x182c364866f0d7a 0xa2412a87870c0e 0x72212ac44908f2 0x54c506428f9466) (w 0x4c05a80ab091e 0x199c357890d0606 0xb6c42686390d92 0xe8c3ca8755047e)))) (q (q (q (w 0x9543cf46078f16 0x14ec2a186070ab6 0x270c3aa85410d9a 0xd8c19e83670f1e) (w 0x1e4414782d90682 0x13e402c83270f2a 0x12c0e4890f0942 0x9560cf84a28393)) (q (w 0x71a111c19d0445 0x12dc2b541c78332 0x128e0cf84a6851f 0x72a0f5c19b03d5) (w 0x67411241cb8332 0x8860ce8220844b 0x15b210fc19d043d 0x12d428a44a7896e))) (q (q (w 0x138e25984e28a2b 0x145a272c4b309c9 0x6744594517896a 0x1f603e80808ad7) (w 0x772040c4b71315 0x12bc2ab41dd8326 0xbbe16182ee896f 0xcda19cc2c50671)) (q (w 0xb1419a4337858a 0x137625584dc866b 0x15522abc4af0ab1 0x6541084555895e) (w 0x6de0c881b68423 0xf021e2c2c70789 0xb1c1e143c1858e 0x76e0c981da8787))))) (q (q (q (q (w 0xbb20dcc1910371 0xb0c17542ed8586 0x12760cb849c85d7 0x127a24dc1970935) (w 0x11fc44e449f832e 0x15b6242885a8ab3 0x229a303c47913ed 0x654107463988fe)) (q (w 0x197616289fc841f 0x282a194c2c50651 0x11e451c46c988fa 0x1d5616389ea8d9b) (w 0x286234bc47b0d2d 0x11e44fd485b88fe 0x16b62d68004913b 0x122d7c5af0009))) (q (q (w 0x169c00245a58b4a 0x162d480048b4f 0x6822d4c5d90341 0x17740d045d98bb6) (w 0x6862ef81a08bb7 0xb3a119c5f90465 0x188c16745dd8c3e 0xc563178314859f)) (q (w 0x8ca2cfc6d30b3d 0x19bc2e242338d82 0x173633785cc8b8b 0x18a22efc6b90ce5) (w 0x1ae42f245f98d72 0x17ae35c85ea8bcb 0x169230fc6bb0c65 0x1aec2ec45a58d76)))) (q (q (q (w 0x177635d85dc8bb3 0x176a2d3c6ad0b4d 0x1ab431045db8d5a 0x1634880048c43) (w 0xb3a0d0c6910341 0x199431642cf8d22 0x18a633286348c47 0x16b2316c6650c8d)) (q (w 0x199431245ad8cca 0x170630785c08c4b 0x16ba2f8c60f0be1 0x66400945af8c1e) (w 0x67e0cf80128333 0x4a0cdc19b0025 0x68c009419d833a 0x183e3af80128347))) (q (q (w 0x4a317c7330025 0x1dec00946338ee6 0x191e38b80128c6b 0x4a332c77f0025) (w 0x1b6c009466f8eee 0x2e00581b08027 0x6c2007c00f0361 0xb2424e40118022)) (q (w 0x126e164849a8363 0x6c224ec2c9093d 0x12a424d41b18952 0x1276254849c8937) (w 0x289a24fc4b10945 0x122452744a38912 0x1a4648388ac8ce7 0x18ea356c5830a41)))))) (q (q (q (q (q (w 0xb6c1c746b98762 0x67418183d88d77 0x45c30046c18172 0x1b4e15c85728c03) (w 0x1b6e007800b0339 0xb0238bc87f1421 0x2e429e4733852a 0x136446a475f87b2)) (q (w 0x1dde43f86108ee7 0x248a2fbc5ad0bed 0x44c13e433f867e 0x15da3bfc2950ef7) (w 0x181412548a790ca 0x22ce4728a10915b 0x1502483c3eb138d 0x25a21f6c53d07da))) (q (q (w 0x1cd2486c6cf0d16 0x14c1a9494d82c6 0x26f61ca838f1317 0x1452091c12303b5) (w 0x27062cb89bf83e6 0x1682486c90d0f31 0x18943b385ef0246 0x10417382dd06be)) (q (w 0x13ac278842b0862 0x1a2c44b83830702 0x1e4c367868f0c7a 0x48e19687530f12) (w 0x271e06f80d90b5d 0x1dac21749d982ca 0xa6c22681170b1a 0x27ae16d823e93bf)))) (q (q (q (w 0x27de17382dd0c39 0x1ad24fdc3011245 0x125c52d46b58762 0x282e05983d893fb) (w 0x2836345849712d1 0xc9c19688d70f15 0x4400589229423 0xec429f4a19801e)) (q (w 0x133a513c201144b 0x5ca519c4d30366 0x175c0b04a358192 0x1e642838a3c9473) (w 0x25be4b7827e947b 0x248a520c3650b31 0xcd2521c0f501f6 0x294e2768a4f808e))) (q (q (w 0x44452bc3b10879 0x297e30c82c094b7 0x279a309c61313c9 0xb024f3c507065a) (w 0x58439a47778eee 0x29a60f7851694cb 0x29ce27c8a6f8a06 0xff253ac23f0f2d)) (q (w 0x14142904a7781aa 0xfc2184a798b26 0x18943404a7b8706 0x14b44fe85708d03) (w 0x21e449f896893fb 0x29d249fc5450932 0x29d63ca82db05ca 0x243411f84990f2d))))) (q (q (q (q (w 0xc9c1c48799093e 0x1e6c3ca8439112a 0x27e442a892294fb 0x142446a4a7f886e) (w 0x4ec09c89229503 0x2a1628385209507 0x159c543c9c10b25 0x18062dc86009513)) (q (w 0x195a539c34714e5 0xa3a32bc5430a8a 0xac2054a8b847a 0x1a8443289fc951b) (w 0x16624fec8c511b2 0x26fa545c5931516 0x110c35985970096 0x26fe3ca82d90ac2))) (q (q (w 0xe0c17380410ea9 0xcb409184f1109a 0x1a1c1d187530f26 0x48e347863f145e) (w 0x742ee862b05dd 0x15c4426838309b6 0x236434788650c7e 0x23242184a8f8746)) (q (w 0x1e1c39a812110ee 0xe0a464c2ab0566 0x1b74196809300c6 0xdcc286836b0f32) (w 0x18fc460848f0d66 0x2862548c3a30d1e 0x28dc2cc4a198f2a 0x128453a4a938886)))) (q (q (q (w 0xec41fd82e50f2e 0x195c4fe4a758392 0x27604e85ae93fb 0xcb42778431008a) (w 0xca453d85ae952b 0x2a5424d8533013e 0x189c33a89fd0a0a 0x110c22384450c4a)) (q (w 0x123c17282dd05ce 0x18fc46083fb07fa 0x23cc35089150d0e 0xe8c46c8a2f0d1e) (w 0x1e2c3a987890f26 0x27824fec78d0772 0xde424749e1865a 0x245446083fb0856))) (q (q (w 0x2364517868f11e6 0xbbe00e82ee86f3 0x29ee1d18383109a 0x1e4c54ac5491405) (w 0x108c2964a978ea6 0x29ec196849b152e 0x1774312862b0cea 0x1e4c29084d509b6)) (q (w 0xe8c22284470f12 0x1a3c31f88d90d42 0x123a54bc87f0d26 0x82c3c24a999182) (w 0xb6254dc2b30f0e 0x10aa54ec46908d6 0x12841d884f9064e 0x29643c84a9f8392))))))))) (q (q (q (q (q (q (q (q (w 0x2a5c1fc89fc9543 0x27f63c5879d0f22 0x141435983f31515 0x110c3c8852313fa) (w 0x29b42a18a8e93fb 0x1e243c9887f1522 0x12c3cc832d0f3e 0x1e6c1fc879d0a0a)) (q (w 0x9fc0eb890e94db 0x16e419684270f32 0x1e243c9859f151e 0x231425c8445088e) (w 0x16643c385430522 0xfe45368a930d66 0x1e6c4df82d70836 0x110c223844513fa))) (q (q (w 0x1e2c3ce87911542 0xfc44dd44278f3e 0x109c3c749bb9516 0x26fe13c8430884f) (w 0x29624fec1870581 0x9944424a6d8892 0x136c3128a030a92 0x1b3c2da83a30a42)) (q (w 0x109a547c445088e 0x2a5e536842106ee 0xc2c3c487930a15 0x1e243a98a6d151e) (w 0x23045308a970f26 0x111c3ce83a30d1e 0x21e2285ca59088a 0x23644328a7b152a)))) (q (q (q (w 0x10c401f809c94f7 0x7453d83b907fa 0x142c196884d0706 0x177431286270c56) (w 0xc2c52c8447088a 0x225c4608a61152e 0xe8c347863f0ca6 0x1e743a987890f26)) (q (w 0x142e17b84c8813b 0xcb43cc4a7b8942 0xf0c3168674951f 0xbbc1c0462d8362) (w 0x128442f42ef8706 0x10bc01f8386952f 0x130400f83290b42 0x1d9c33a849d07fe))) (q (q (w 0x2304247839b0c4a 0x23cc4d689150c7e 0xeec46c8a2f0d1e 0x1e5c17283790766) (w 0xe1e43687988653 0x12a551c4a109f1 0xbbc196879914f6 0x134c26d85dd0c56)) (q (w 0x1e243c985050a42 0x213253dc79707f2 0xa2c19382d113d6 0x2a3c1bb84a109f2) (w 0x1e543cb8a7b05de 0xe8c1fc84210f3a 0x1e243c985dd0c56 0x15dc11784b694f7))))) (q (q (q (q (w 0x29ec26a8879096f 0x109c18582cf0d4e 0x18fc46085b514c2 0x236434786cf10ca) (w 0xddc3c487930746 0x111422384210f3a 0x2743cd8a590892 0x15841e4853a884f)) (q (w 0x12de25b857094c3 0x29ee1fd84231099 0x1e5c0d88123070d 0x1e4c31286750f36) (w 0x12dc26982e50f12 0xb6c16e82cf0d4e 0x23cc432863f14f6 0x1e243c988d90d1e))) (q (q (w 0x1e342228449088e 0x27452c879d084e 0xd741ad8380813b 0x10c00c85ae8247) (w 0xf121c3c3850702 0x109e1fd83ff0142 0xfec1ff83bd070d 0x1984331862105ba)) (q (w 0x4b40b94a8f88b6 0x19220adc15b0e6a 0xffc05083c5070e 0xe7c16e83c587f6) (w 0x5d4031815a85bb 0xc2c167415b8192 0x109c1d886450392 0x1e6c3c4879307f6)))) (q (q (q (w 0xb641e681c8954b 0x2cc4914aa78f2a 0x14bc1148a029553 0x136c31286750936) (w 0x1a842a289db0ae2 0x15c2555c8d910ca 0x21b2556c5210b06 0x2aac3cd8aa505b6)) (q (w 0x1d4c3c4879309ce 0x2aae3cb88d911e6 0x76a557c2bf13b5 0x13b41988a031162) (w 0x141c55781b1121a 0x1d4c3c98aab0f32 0x19d451789010d0e 0x188431285ed09aa))) (q (q (w 0x113c55684d309b6 0x21943c4879308a6 0x125436785b511b2 0x2aae1d1868f1182) (w 0x1e243c98185151d 0xa8c50c4a8f8ea6 0x150c32b85970a1e 0x2ac60988922955b)) (q (w 0x1e1426781bd1559 0x56c1fe85290496 0x48c38c838305b6 0x2a3c221845506b6) (w 0xafc442857709a6 0x23cc2cf86050f1e 0x125431f88d910ca 0x1e7c1d1868f1182)))))) (q (q (q (q (q (w 0x29d419184c8955b 0x1e6c1e284a105b6 0x23cc3a98789155a 0xe8c347863f11b2) (w 0x2743ce878d1556 0x56c29283fc94eb 0xd6c38c838309d6 0x2214547845506be)) (q (w 0x2364479878f057e 0x125431f8a2f0d0e 0x2a3e1d1868f1182 0x116e310866108b5) (w 0x18863c48793030a 0x125c1fe83b10a75 0x1c641c184eb02b6 0x188422a835f06b6))) (q (q (w 0xb7415f88850a86 0x29d43cc8a8f0f36 0x23cc3a987890f2e 0x18fc517868711b2) (w 0xe8c34788c1092a 0x1e3c3ce878d1556 0x14941e24621813a 0xb9443c8a2307f6)) (q (w 0x1d4c3c486210972 0xe8c3c6809d0f3a 0x18fc46c886511e6 0x2a0c21f46218d1e) (w 0x258c43b81c50e6a 0x134c1c18327099e 0x22142b882db02b6 0x1c641fd83fd118a)))) (q (q (q (w 0x188422883e107ca 0x219431f88c1092a 0xe8c46c868f11e6 0x2743c7879d0f1a) (w 0x29c1e0415b8886 0x248a053c52f0a5a 0x10e421f83d3026a 0x1986077840a8c43)) (q (w 0xe141c080430671 0x23e1b3808e8673 0x9437e818f10de 0x3242d7840b0196) (w 0x58c0b0806300ca 0xe641cf848d0c4e 0x1d4c3c487930f2a 0x115c38c844f08a6))) (q (q (w 0x198437e4a75802a 0x12541c0817d05b6 0x1cd449186dd14ea 0x44409680570262) (w 0xf4421c843d064e 0x29d622b87190886 0x1e6c1d18aaf0929 0x2743c7879d14ea)) (q (w 0x18fc2cf88a102b6 0x2212547c68f1182 0x1a3c4608495057e 0x135431182ee9557) (w 0x61422d835b1406 0x195c282852109b6 0x1e243c98aab0a92 0x16d431f84430ea6))))) (q (q (q (q (w 0x23041d184950d9e 0xafc4ac42ef8d1e 0x1e741d1849505de 0x2364432815b07f2) (w 0x274547868f1182 0x3dc077828485df 0xb6c20582858afa 0x15c1d184950702)) (q (w 0xf4421c843d064e 0x18fc46082ef0f36 0x1e3c0ad84430d1e 0xd6c275409d813a) (w 0x16c4341415b86be 0x27604e8a5885df 0x15f64d5813508e9 0x1e5454b82d30391))) (q (q (w 0xb44169857c8c47 0x15f61e881c9069a 0x26aa32bc54512cd 0xb4428b4683826a) (w 0x2a8c281804b03de 0x1c40b949678942 0x1c6436e80eb025a 0x5d40c381850dfa)) (q (w 0x55c15b4a8f8e6a 0x134418d84ca9557 0x2abe1558784955b 0x1b220c6c18d0db9) (w 0x8f425346c98746 0x1cd422b864a9567 0x192e09b813d0e32 0x128455183630515)))) (q (q (q (w 0x17fe2ff8160956b 0xf6a433c8670581 0x23b21edc43f016e 0x2ade21e853f0222) (w 0x162c2a8854f1501 0x341ec4ab98b1a 0x22c45014abb869e 0xec41fd48b18a0e)) (q (w 0x13e40f08516957b 0x14242904abf8a06 0x10f41d885308a13 0x2a563128a949583) (w 0x25fe442897f0581 0x1aaa04ec09d0f21 0x230424a4ac38b62 0x2b1e5108790958b))) (q (q (w 0x18c0b980eb1551 0x10fc193834d0706 0x1c6437e812d087a 0x18f40ba8185030e) (w 0x1e4456383a30d9e 0x118416c40eb8e6a 0xdbc5344aa988ca 0x2962534c4f90a06)) (q (w 0x3ae3c880eb0886 0x176e2ed85ed03b9 0xe8c2f6c8870925 0x110c2338719030a) (w 0x3ae075878e9593 0x14ca340c68109b9 0x1e14105827d14b6 0x22c15782b30f0e))))))) (q (q (q (q (q (q (w 0xafc1244a5b8e6a 0x16243c285270366 0x22c1598a5b0996 0x1484269808b8e6a) (w 0x1a8446689010b6a 0x236451786cf0b66 0xe8c3cf87990a0e 0x1a844668a5a9597)) (q (w 0x1e5c24c88d9145e 0x2b1c3cf87991596 0x127c3c8878f0f36 0xc40e34a5b81d6) (w 0x2a6e1578a9a958f 0x10fc1d8832712f9 0x2b1c264497d887a 0xd9428a4ac78996))) (q (q (w 0x150c2cb859303e6 0x10f421f83b10a62 0x1cd45478a9b1506 0x28843cd88d90d42) (w 0x3ac3c7879114b6 0x23042838a0494b7 0x1e64517868f1202 0x28163cf84430746)) (q (w 0x2b2e26f83190991 0x3ac52d8ac91409 0x248a075c78f0f22 0x103416c4a0581e6) (w 0x1540f54a5b8822 0x2b360bf8a209593 0x142a567c4df0991 0x2b343c8450b89be)))) (q (q (q (w 0x113c24740eb81d6 0x132418c8a5495a3 0x106420b82d895a7 0xa361468ac895ab) (w 0x16621edc3db0871 0xb6249cc50f1272 0xa342814ac98a1a 0xa5c160428d9272)) (q (w 0x2b66098843c95af 0x29e6269857b14f1 0x6e24ffc34113fd 0x25043c24adb8bce) (w 0x250613682690dfa 0x2862146c28d087d 0x14742c649419282 0x16a42f581da95bb))) (q (q (w 0x2364350852c83b7 0x2b8626984c895bf 0x2b2c5644ae38a42 0x14cc2a184970b26) (w 0x2b2e3ca8a9b0a62 0x2b9628782a50b31 0x9b437e80d50f09 0x5d44af4ae784d2)) (q (w 0xa8c1528a1892bf 0x7641df85ae95d3 0x2a4c3138787137e 0x1e243c98447088a) (w 0x13ac28284f10ea6 0x26fe53680ea877f 0x299606480f914c9 0x112c38c8ae90b2d))))) (q (q (q (q (w 0x2b9438c4a938886 0x1672572c4430896 0x112c282871915d2 0xe8c52c85210886) (w 0x15ec270887f0d26 0x26fc3cf80eb09a6 0x61c44449bf813a 0xe8c04e84150dfa)) (q (w 0xe8c0c3849495d7 0x14cc34f8a2e95db 0x1e3456983b9092e 0x2b3439a8a9b15d6) (w 0x26fc3cd80eb06ee 0xee436849bf8f22 0x199c57687908da3 0x1e3420a86fd10fe))) (q (q (w 0x1e5c34786530da2 0x2743cd80eb137e 0x2b4c20181c881d7 0x1b4643684a10632) (w 0xfba4dfc3d70a81 0x2a6e26f804b156a 0x1e5402588fd07dd 0x23261d188c8959b)) (q (w 0x10e2575c1f30b2d 0xfba576c36f06ca 0x2bb452d4aef88c6 0x6145624af187a2) (w 0xe8c53c87190d36 0xb6234dc4e115d2 0x29b43c84a7986d2 0x1b44185832894db)))) (q (q (q (w 0x1e243c984e70392 0x3ac29183770ea6 0xca63c883790762 0x16dc31f8a7514b1) (w 0x1e4443f868f0cce 0xde60758a6d0f1e 0x19d431483a30671 0x18f444784bb093a)) (q (w 0x1e5c17283fb0ca2 0xec41ab83411546 0x139c0e4804b154e 0x2a1253ac78f0a46) (w 0x2af429d4a858746 0x2af63cb825505ca 0x1e6443f86931509 0x1e44269832314ea))) (q (q (w 0xde43c680eb14da 0x194c22783c494eb 0xb943478a590c7e 0x1d4c3c48ac58746) (w 0x1e5c53687910a46 0xddc0758a750da2 0x1a0253ac3790f1a 0x2964568845305ba)) (q (w 0x199c1d18a85158a 0x194c31f887f0d26 0x1e3453a87990d1e 0x1e4c3cf8a6d06f2) (w 0x148c2b787530f12 0xb763c8809d01d6 0x1054286864d0df9 0x2743c8879514b6)))))) (q (q (q (q (q (w 0x12ea1bcc0eb05ba 0x14f43288497111e 0xf6417280b907f6 0x7243cb83b107d2) (w 0xddc26983231536 0x29ea326c78d0ab6 0x1a3c194863f0ca6 0x1b443cb82e50f22)) (q (w 0x27416e84210c9a 0xde43c6837701d6 0x18dc16683388653 0x244447b8387078a) (w 0x123c34b8667019a 0x143c11d8940819b 0x33422183ef0b2e 0x15fc368879705ca))) (q (q (w 0x106419183a30dfa 0x1e34194878f159a 0x1d4c3c484e706f2 0x156c3c8852306ee) (w 0x33607582dd013a 0x1e442708a9314b1 0x3ac16e809d0ab6 0x165c4af8a90859b)) (q (w 0x15fc12b8aa10886 0x2742ad8791059a 0x21fc30880eb05ba 0x69c464821e859b) (w 0xf544f089cf1526 0x95429d853d0762 0x1e443ca8a5b059a 0x3ac16e809d0ab6)))) (q (q (q (w 0xca60668799065a 0x1acc54981a50a29 0x156c3c882cd1542 0x33407582dd013a) (w 0x194c194878d157a 0xb7404e855b0d1e 0x2bba166c0cd01d6 0xff2194ca5b15e2)) (q (w 0x239447b824b144e 0x1e140c382c10c22 0x9b457382690dfa 0x15fc12b823b1432) (w 0x165c14881f30d36 0x1e44550844307de 0x1e3c194878d0ab6 0x27407582dd059a))) (q (q (w 0x1ae429d42698f2a 0x9a43cb825505ca 0xb343c783290f1a 0x1e5416e855b019a) (w 0x16c204ec09d01d6 0x17404640cd853a 0x9a60bf8a4681d7 0x142a166c75f0a75)) (q (w 0xc9c35d42dd8942 0xee44f183fb06f3 0x193619e82e8870f 0x1bf2328c41705b2) (w 0x1a5e20a86818d2a 0x29cc53482d707b5 0x1ace0c386cc8d37 0x194c2478399070d))))) (q (q (q (q (w 0x1e3443f868f0cce 0x277415e8a3c870f 0x194620c86508d73 0x1104088816f1299) (w 0x228447b83fb0762 0x18c24886710cce 0xe3c1c982db14c6 0x1aee3c6809d0f16)) (q (w 0x1bf2368c2fd0991 0x1e2c1c384150d66 0xcec56a4387813a 0x1e540c386bb0dfa) (w 0xe644ee809d0f16 0x1a5c43f8667091e 0x1e6c3cf83870f1e 0x1ace02389a2870f))) (q (q (w 0x22521c3c3870f21 0x1a5c3c8475f87d2 0x10ac1cc8378911f 0x194c44b848f07f6) (w 0x1e2c43f868f0cce 0x23261dc8379813a 0x1e6c3c8888f0f1a 0x18c03e894c911f)) (q (w 0x19c4450889b1283 0x61c1e984030922 0x236c37e84390222 0x105420684630676) (w 0x2743c5879514b6 0x257e19d83da929b 0x106420b88fd05b2 0x223c3c7894d0d02)))) (q (q (q (w 0x1e4404e878b0f2a 0x7bc0f54387870e 0x223e50287348d03 0x253603a806f1245) (w 0x14b4299822d0aad 0x268e5318394845b 0xb624e7c94d0db9 0xb5c4af4a059512)) (q (w 0x28660b2873492bf 0x1b7234dc3470d35 0x4444a04a478756 0x29d6554843e94db) (w 0x223a523ca4711f9 0x102c064802702ca 0x2284463842b0762 0x61c24886710cce))) (q (q (w 0xd2c031886f0dfa 0x235c1ca8327067a 0x2743c5879505fa 0xfec01082ec911f) (w 0x5c450c4a7b87fa 0x2a2a0b8c0630192 0x21ba50cc2d90a1a 0x1e340c386fd0c9a)) (q (w 0x123c46489dd0732 0x230404e878b0f2a 0x1e3c3c8879b0d1e 0x140c02883928c9b) (w 0x125c34e40518696 0x123c11f83b10cce 0xe6418f89b314fa 0x1e5446282fd11ae)))))))) (q (q (q (q (q (q (q (w 0x1e6c2a2809d0f16 0x2743c583470f3a 0x22541f48a188d3b 0xa3253ec31f1366) (w 0xe3c25282f111fa 0x1e7c53e834711ae 0x2743c587950d3a 0x1d7e1f8875e8d3b)) (q (w 0x1e2c1a38a4d0d75 0x1e4434e8791013a 0x592326c64d070e 0xf2c39a89f50192) (w 0xea44a6807705b2 0x29b21e5c0630f2a 0xd1c44a843f07a6 0x1aee05b8a7e8d3b))) (q (q (w 0x29f61a38895087e 0x2dc1fd89411145 0x225421f83b10222 0xc8c11f48a3868e) (w 0xbf41c3879514ff 0x1e2c326849f0da2 0x3d44fa4a85813a 0xb6449181c7078e)) (q (w 0xc8c19d83490052 0xbf43ca88d7072a 0xc8411f4a8983a2 0x2326464878e9523) (w 0x2743c58a6313b9 0x2a6e04e878b0726 0xec421e81311439 0xbcc1fd892311fa)))) (q (q (q (w 0x1e7c4d182db0602 0x1a3c35e86530cae 0x1e643ca89dd10fe 0xd24464809d0f16) (w 0x232404e878b1536 0x162a32bc79b0f1a 0xe2421c48c98a8a 0x2a145268656943b)) (q (w 0x19341c3879d0f22 0x195e35884908c9b 0x1774011862b05d5 0xe9c1d28547097a) (w 0x1e4c51188c509aa 0x26b43cb809d0f12 0xec420546b191b2 0xc9c029842b050a))) (q (q (w 0x21ba142c38f072a 0x1bf43ca838f0676 0x151c54a4a23830e 0x23141d383a5149b) (w 0x2a163a987890f26 0x17743154a95891e 0x21fc3338a949537 0xe1c3ce87910c9a)) (q (w 0x4440b143878f36 0x3840b2464d8e6a 0x2a8628f8576952b 0xe4a54fc04b153d) (w 0xf544f1894d064e 0xa1417881c90762 0xf4417881c8957b 0x225c55e878f1446))))) (q (q (q (q (w 0x1e2c3cf83870d1e 0x1b741cc8491013a 0x2b163c88887091e 0xb62566c2f30391) (w 0x2bbe0e48ae7879e 0x1e5418082f31246 0x137c577894c95e3 0xcf4578886d072a)) (q (w 0x1e54250896700a2 0x2bce1598a3a95df 0xe5428c82db0975 0x5fc53185bb15eb) (w 0x189433a849d0732 0x1e243c983790766 0x2743c584e70a46 0x123c1d383a50922))) (q (q (w 0xba22ddc8d9135a 0x1e342dd878f068e 0x1e5c248879f158a 0x123c1cc86dd15de) (w 0x1e2c1c38791110e 0x1ad421542e9813a 0xba435c45bb92d2 0xba63ce87910f3e)) (q (w 0x12c16c833d1545 0x12843ca82dd14c2 0xe6432886fc85bb 0x221c248848f030e) (w 0x194604e878b0f2a 0x10340b8c1711135 0x1ad617e879513ea 0x1a5e3c886970f39)))) (q (q (q (w 0xbb235cc36b0d75 0x4840b38ac5803a 0x1a3c2db80e10ce6 0x2bde1b189b095df) (w 0xe541c982f313a2 0x18ac577873500ee 0xde41d883b30bba 0x156c3c487930f2a)) (q (w 0x12e41d383a50732 0x123c36e8af30f0a 0x2743c582690f0e 0x2812315c8870922) (w 0xe5446d82f311fa 0x1cd454780771506 0x9a4315878f1556 0x2743c5879515e6))) (q (q (w 0x1b741cc84910ca2 0xfba315c887091e 0x156c19d84331382 0x18ee16d863a9383) (w 0xde43c789c10722 0x14f41d880b9129a 0x1b7431582550a76 0x1e34443848f0732)) (q (w 0xba42ad86510d2e 0x1e4404e878b0f3a 0x283411f42e9870e 0x284414284130cb6) (w 0x123c0c383990dfa 0x1e5417e88870922 0x18ae2b7809d0f16 0x12844368a91111d)))))) (q (q (q (q (q (w 0x2743c582fd0f2a 0x123c1cc82848ca3 0x1e62142c667112e 0x1e7c2b786510c56) (w 0x18ae3c8838705d2 0xd2439a818713a9 0x3c452180f90dfa 0x1946064809d0f16)) (q (w 0x196e5118399091d 0x1e3c43f89dd0cce 0x1e2c3c882fd0c56 0xec41bc462b813a) (w 0x1cd2311c78d0c46 0xb6c03b83ff01be 0xe3c1c985af0d2f 0x189c2dd83270666))) (q (q (w 0xe941d385430dba 0x1a1c24785870732 0x199c35e8653112e 0x1a3c51783b30776) (w 0x1e64283837910fe 0x1d4c3c487930c46 0x1e3404e878b0f3e 0x188e1a389668b77)) (q (w 0x18c40d88a531219 0xe9c2a787670bbe 0x1a1c2478587074a 0x21fc51786670d7a) (w 0x1e3c31187990a0e 0x1e4c25c862b0b76 0x148c04e878b0f12 0xe1c174879f0ade)))) (q (q (q (w 0xaec51e45bb8f22 0x15dc1cc86dd157a 0x199c3578897091e 0x1e2c366887f0d1e) (w 0x18ae3cb84d5013a 0xb4c2be8ab108e9 0x225433e844105a2 0x15f61e883470392)) (q (w 0x15f412a8a510a75 0x1e2c315878f07a2 0xe1c174879f013a 0x23522bec5bb0f22) (w 0x123c315c3a5074e 0x21fc1d985510cce 0x1e243c98379118a 0xb6c552488f8ea6))) (q (q (w 0x123c1cc83a5071e 0x1a3c2a786670ca6 0x1e3c1a388c510fe 0x259e291809d0f16) (w 0x27a42a8854f0c55 0x259c3cc8507118a 0x13542be878d111e 0x1e4c3cf85bb0f2e)) (q (w 0xe1c3c887530f12 0x29fc436457d85d2 0x16ee17e87950942 0x21fc347828513b9) (w 0x2743c582fd0f22 0x21944b18a0e850b 0x1e14338866b0c0a 0x223c32d8490911f))))) (q (q (q (q (w 0xf444fa80c90ca2 0x1e4417e82850f1e 0x2743c5838705d2 0xb4c4f583fa850b) (w 0x196e29d82cd0762 0x134c43682f3153d 0x219432d85430ae2 0x199c33588f7118e)) (q (w 0x1e3404e878b0f2a 0x196e25084210ade 0x2bc4025833d09f1 0xe6402889a305e6) (w 0x128432d8491091e 0x1d5232dc09d0f16 0xccc1c783930d2e 0x12dc28c84eb064e))) (q (q (w 0xb3c2ef86a70362 0xe941d386dd0ece 0x194c343848f0732 0x28bc1d986670d5e) (w 0x1e641bc887f0d1e 0x1d4c3c487930cb6 0x1e2c25c85810a46 0xe3a167c78d013a)) (q (w 0x2a9c179886d0642 0xde6250834713fe 0x2b621d9ca330aed 0x1cd40bc871908ce) (w 0x196e4a6807707ae 0xf3429f80b50879 0xb6449185610d2f 0xbcc1a4833b11fa)))) (q (q (q (w 0x196c1ca83930602 0x124424783990dba 0xa14167878f110e 0x1e4404e878b0f2a) (w 0xa161c3857d05d2 0x221c2488af3142d 0xba4142879709aa 0x95c12442858f22)) (q (w 0xba65618554859f 0x2534491834b0725 0x15f62ae853a870f 0xeac1ca82f5070d) (w 0xcf4430465b929a 0x196c4a682d90d4f 0xb4434c465b8f2a 0x235c4c583948d33))) (q (q (w 0xecc126475585fa 0x1cd407c878504c2 0xbf44fa80c90ada 0x2186070856c8767) (w 0x87a443c2f11379 0x2abc3c3488f846e 0x1e3c09080e1118b 0x18c1a3816302ca)) (q (w 0x102a4b1c395071e 0xe544a683d501d2 0x262e31286a892cf 0x12524d1c2010a79) (w 0xe644e0c521138a 0x1b4426884d31512 0x281c35949c585fa 0x243434385b509da))))))) (q (q (q (q (w 0x1e4c24c8a2f0d9e 0x1e64283809d0f12 0xffc56289348b6b 0x58a359c8d911e6) (w 0x76408e84ef0086 0x17e44e386b293ab 0x113c1d386270ece 0x228434e46b388a6)) (q (w 0x125417f8671072e 0x29f41a383990c42 0x1e3c22b87190886 0x1e2c3c882850892) (w 0x27143cb4621813a 0x1e6424f85b50a0e 0x113c04e878b0c42 0xa14224878f08a6))) (q (q (w 0x18863cf879b0f22 0x25344e2c301072d 0x2dc09a893d1246 0x1a6c21f83db094a) (w 0x271e53e8895068e 0x1e1c1fd864b14ad 0x44ea85f905da 0x12541d386b30ece)) (q (w 0x110c3a987890f26 0x11243c78453089e 0x141c04e8791050a 0x194c2db887f0cce) (w 0x16d451786870d1e 0x18843c689c70f32 0x113c221809d0f16 0x1c64224878f08a6)))) (q (q (q (w 0x1e6c3c8828508ae 0x23dc45140018f3e 0x125433886671142 0x110c53e83990f22) (w 0xbb604e878b050a 0x13c2325c20b1319 0x28d41fe46b383b2 0x1b7432980770316)) (q (w 0x4b404e878b0d1e 0xec4310878d0f1e 0x1e3c221812d087a 0x115c38c80010e6a) (w 0x1e443cf82850892 0x18864a7885a8003 0xbfc4da80270192 0x4b409887351246))) (q (q (w 0xf4448c843d0222 0x1e2c22b87190886 0x11243c78001013a 0x228e3c882850f3e) (w 0xe5247bc3d715b1 0x2534321842705b6 0x1e4c1d386dd0ece 0x148c229844f0f12)) (q (w 0x1c6404e878b11ee 0x1a3c329844308ae 0x21fc33384950732 0xa14224878f0002) (w 0x1e44451878d0f3e 0x3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138550142812192),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80274013634694),(22,118211594215559),(37,1094505017351143598),(40,1058470171206344843),(61,423371354281492506),(62,113810124980367),(64,136355885498548),(66,932356186829086879),(68,423371354281426970),(69,2329670117671753594898676549035946387658511952722847342622),(71,62871706699349633019265160),(78,11677712463),(83,916177787583101432530488442964),(102,1842040973782655010),(117,6383294111765278867592),(145,12322848430735546228806),(153,707150362641645626),(173,1630361895557636173),(184,5801333711382998158084523747426336),(198,95668317446297),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,220458792681506),(209,95117554827398),(216,194621209362531),(219,161631833481222),(220,161635054706694),(227,819750800968704134),(228,1094503916161794222),(229,1035927981128999046),(231,1715923140913807430),(237,3689610052110486093834),(238,163834346430474),(242,1058439931279917086),(244,8966176068551625236614),(245,837765199746654346),(263,4206308038458818846738),(264,11289920815357093109778),(271,837769598330101906),(272,1089973376620331187),(273,1089973376486105234),(274,1089973376620322962),(278,921139219441970303187357958226),(281,126034796609696959604080660),(287,9150625517433353994438),(298,15705358563),(308,102816014934049),(316,7505387856700126030729720984199195),(322,11677712476),(325,8707921672962785788108),(326,76473229078274415552708782),(327,1117027414004367540),(358,9003105606939157643476),(359,1396217593001820198),(366,626472924476849522508379578542),(372,36272091640017462015459362),(373,12027664488512367419398),(374,8670956098625703960608),(375,198468560125986),(394,15200585535083281694728),(404,9335174031210213761239),(407,1099011915513651410),(410,12175256455500821782538),(411,12175328513094859710474),(412,6775141880085588885621298107613254),(415,7637875396051473678470),(424,8634067138824709456076),(444,76473524266718038865862830),(451,71032066680234917363851398),(473,34348745482103404401543485423035737633170294833177),(479,2268364312648779157644852073799253228896760648434318901254),(480,12470404365078758055954),(481,12470512451469814947858),(482,3813882065134348640283093646355903765662941218),(485,389321413577167477938751724826978253783072),(493,8929215044004330766538),(502,133605831123122),(503,1139547611231781084),(557,2515266406971510306941989988876316),(568,138553297944732),(569,7637843847213575487627),(571,100954456504780072543666246),(581,13825720415),(589,194620672491619),(590,194621209395299),(591,16242262243),(593,10551929453568162258970),(594,16242229475),(595,1135043461982617780),(603,113652751979878864227467348),(611,133056142303399),(622,1621361843598311496),(625,128108541313192),(626,136355079848104),(638,8670987641972487217325),(644,1657393389329055821),(645,1121523315976626377),(650,130307833036972),(651,138554371571884),(682,13724918087124272185396),(683,13724936103172250435636),(684,10551974489564368805902),(693,837771247731761298),(694,10551947470165694996502),(702,1121529913046376658),(719,3539038),(720,14351864145614343323654),(721,8486466158039661658246),(722,14499438098204019736582),(723,14647012050793696149510),(724,213311967100962),(725,34458075469069042502090770),(726,14942159955973048975366),(727,15089733908562725388294),(728,224856839192610),(729,3449143),(730,38883448325499594912215292679587266636),(731,3514655),(732,3547451),(733,74962366992199752129044654),(736,3350799),(738,3514649),(742,3514653),(743,3383583),(744,2580767),(746,136351656443961),(747,2351198),(748,216060746170402),(749,3911160132179350274058),(750,14499591248083033849922),(751,3187043),(752,194071923425384),(753,10603978839),(754,3186983),(757,3186987),(758,436900847076114464),(760,3350827),(761,1396182408629731366),(762,963869287847886934),(763,11326598117525976858630),(764,3187015),(765,37782510954696407628644381),(767,240188780772685932243049463830),(768,15975443367817631907869),(770,3547447),(771,12765709902292852490266),(772,68725987041360),(774,11437373169657520209951),(775,80273610948675),(777,1715940181263253533),(780,3547457),(781,1117019163102969950),(782,2028448957264014187361744988487686),(783,3219787),(784,512567023331530541644019613718),(785,76171292811814381572186286),(786,14942313105852063088706),(787,15052993570294320398402),(788,3318091),(789,30226724537062932370325538),(790,34458149440711615975153682),(791,711649014735487006),(792,3187019),(793,1035908187906162790),(794,1089951383434608754),(796,10551974509357457203214),(797,109407715909714),(798,3481935),(799,3514703),(801,3187027),(803,702641815480746012),(805,34758831188952601950683158),(806,86444616281037596499640334),(807,14631157855),(808,601705055714242920642851381342),(809,3514711),(810,104575551798932479471476767),(811,1697910392141611040),(813,8670924591575623418001),(814,262466865186225991416331452422),(816,968389381894381703),(818,1116972981198831736),(822,9334903777290224918555),(823,1053922586415644778),(825,47833453879327),(828,120410819150026),(829,73450729989714216137506886),(830,968389382498762887),(831,95667713155129),(832,1067455377946534026),(833,8966104026352293486731),(834,3383659),(835,3416427),(837,3481963),(839,3506270),(840,963872580207853600),(842,53332622934041),(843,9003105603640689860755),(844,8671005660219488985293),(845,76171255918323485374070991),(846,47524667760327414506084244397086195744),(847,3416435),(848,3449203),(851,1058459725644046478),(854,13577366652532061610064),(856,4665385048547804745729114527940689),(857,13355924648406880313355),(858,5801385710607340989192076457132064),(860,71636935436444397972340891),(861,8080624278169261031579),(863,423388948615282714),(864,69823509818040105039192202),(867,3468402267056396263453),(868,436892599530864672),(869,12322888965331752706122),(870,68725987041312),(871,3473502),(872,1044962122311327951),(873,1693419988130267197),(877,8412526043962317013138),(893,684627416971264024),(907,66527366463544),(921,1441184320109936669),(938,70730683825120790760251596),(940,819735405792378934),(942,837749804301860922),(943,129207314849999),(945,927821796849270862),(947,14315123807345938333762),(949,3121499),(951,711649014735487071),(953,2454431560583631633390943951290402),(955,51681073496096),(957,11584825526706189361181),(959,1414162721943052317),(961,1135006073687965820),(1052,16309330098),(1062,1504255607157899334),(1063,196819561537571),(1064,125358554357963),(1065,113813011112078),(1066,114363102478471),(1067,11843233051280771596310),(1068,114912858316974),(1069,3579028655864109285398),(1070,708176663915671796788658708502),(1071,76171477315282266889027794),(1072,86441553801713007995387935),(1073,932357836364963985),(1074,3449209),(1075,4464634540573118103584),(1076,837722313356206107),(1077,136353670635672),(1078,1094503917638443206),(1079,125358755643545),(1080,3088671),(1081,13892706439),(1082,1544788004811014176),(1083,193520556703775),(1084,206716307144807),(1085,8486484160886587252763),(1086,2892063),(1087,3383390),(1088,4464580470988974899222),(1089,119861130453138),(1090,66528238878776),(1091,70730204196260227071967433),(1092,53332622835744),(1093,544999333499256902),(1094,3383611),(1095,851282596369686674),(1096,1914086473058533414),(1097,66528238952542),(1098,1058466873409683663),(1099,3514715),(1100,1094495670428688586),(1101,1026937277166174350),(1102,3579082731498653351962),(1103,1026937277300465809),(1104,3547423),(1106,86441664500191847218667534),(1107,231455318671416),(1108,14631026783),(1109,9663946783),(1110,1950089428668399638),(1111,1094477525801844870),(1112,1000370404307681664702972649506),(1113,170982179135544),(1114,139104596893867),(1115,1445688469694595098),(1116,125358487249099),(1117,1139547611231568050),(1118,423370803921633306),(1119,963850593868234838),(1120,3514721),(1121,119861130018911),(1122,11677417526),(1123,3383643),(1124,14020088512500852293692),(1125,2842939),(1126,3416379),(1127,995415924709228640),(1128,1134987379708313724),(1129,80273610948704),(1130,30226244885683271100694562),(1131,1040449725382910154),(1132,3440734),(1133,1139531116141191322),(1134,14362468447),(1135,9298275992726473170974),(1136,117661569892447),(1137,986403780672577675),(1138,3383607),(1139,1697887849535553558),(1140,1445686270402904086),(1141,1445686270402805782),(1142,1414228693312036890),(1143,1292563883072208918),(1144,16980418780),(1145,3449175),(1146,2810143),(1147,1094495670428213395),(1148,2547999),(1149,1117010367546572857),(1150,1139536064883155144),(1151,2892119),(1152,3416445),(1153,16980418748),(1154,7933050325029493072014),(1155,133605831188693),(1156,18136064257745605194104854),(1157,1139547611231699122),(1158,8633859921557286797386),(1159,1094504467595583658),(1160,3383631),(1161,2892111),(1162,3416411),(1163,968388282987126926),(1164,990912328639307915),(1165,1044962120432017583),(1166,138548934582331),(1167,138550143320125),(1168,1612355193964904486),(1169,95667310641286),(1170,14362591327),(1171,126454441230431),(1172,8633787858466026315806),(1173,8929278060856559296542),(1174,1053905541636317280),(1175,8929278060856559296607),(1176,15369224287),(1177,16309330130),(1178,423355959239426062),(1179,16711983288),(1180,1139539913106604205),(1181,138554371612844),(1182,14295900304),(1183,4612231017211399823434),(1184,708164270802527116120000036890),(1185,1040445877024571527),(1186,3383667),(1187,968388282986643591),(1188,1711436585058926652),(1189,37782916841616125345742908),(1190,932340790176391311),(1191,113812742193233),(1192,2176968029766798254106),(1193,247607957310063223078268256262),(1194,30225580694789332557447174),(1195,1693481561117065272),(1196,1693419988063002680),(1197,1697955469567909910),(1198,936862532081139847),(1199,8929215044004330725581),(1200,136349642858551),(1201,47524667730613226158438312633931399199),(1202,990912328639144095),(1203,601703846530276988568483340433),(1204,1630371791766306890),(1205,1117005962520502327),(1206,1693419988129865753),(1207,1715904447336759322),(1208,1414199006430904346),(1209,129207784136843),(1210,1058466322848465038),(1211,129207784038539),(1212,206716307038264),(1213,129206240657503),(1214,7505387898412236316570225952514146),(1215,96723400612530075793293344),(1216,34758794281953104350126106),(1217,86871619919896),(1218,100066162106422),(1219,13651108582383788974135),(1220,9335079442422691348680),(1221,13761721485134651785282),(1223,186373932220450),(1224,11678236767),(1225,139102986403957),(1226,128653464518751),(1227,139104060407989),(1228,11585073225236054728730),(1229,119858445164639),(1230,1414162721406165018),(1231,1950091627960090666),(1232,113811131719823),(1233,134156727894067),(1234,1058466323049865370),(1235,206723823378488),(1236,1040445877025054862),(1237,1094495120404332698),(1238,3449191),(1239,1040449725315760270),(1240,125359158296776),(1241,15302631633),(1242,968389382498336903),(1243,125358554316999),(1244,851282596168302748),(1245,1139547061408858332),(1246,8634058125577939419334),(1247,1094498968963268755),(1248,3984965147615132516384),(1249,13825851487),(1250,1040445326933213319),(1252,1094498968963555482),(1253,1058466322915647686),(1254,118211594494102),(1255,113811131613327),(1256,76473561196233334103621835),(1257,1292586425678266400),(1259,120410617782426),(1260,67962582286409492337299852447543574538),(1261,563016481593081912),(1262,53332622934048),(1263,37782916783065480691146781),(1264,3948026620722459328591),(1265,563003285842837578),(1266,1441220603993653277),(1267,309517352055422027111600873532),(1270,59380607991888),(1271,2842718),(1272,1292586425678168096),(1273,86441664356061815668711446),(1274,1040449725517127830),(1275,16617114724944771795730637837180223498),(1276,114363102093451),(1277,8523328116589763641482),(1278,1441205211099496473),(1279,1139539913509396685),(1280,1139539913509298381),(1281,222108060123170),(1282,76473745623141674552754376),(1283,1657384043413250121),(1284,133604756594739),(1285,981902380739747991),(1289,1292563883072307222),(1290,1612355193965133894),(1292,626472622208501129054734942408),(1293,1657384043480358991),(1294,8117553796213345214663),(1295,12986944728737727979552),(1296,53332622827552),(1297,542282724644578735373324918817),(1298,134156727500883),(1299,134156726722611),(1300,51682885550102),(1301,3468397745861227175958),(1302,1873550777609060384),(1303,3407966),(1304,563003286043754525),(1307,6973711528656550731867),(1308,423355959239458838),(1309,95668115611681),(1311,3121246),(1312,1139531665762771132),(1314,12986944728738600443936),(1315,76472970801338835055272110),(1316,70126220951341723301773511),(1317,113811131588638),(1318,299616854830487293131156373538),(1319,12175256455500821782571),(1322,8560329705974331457736),(1324,53332622934095),(1325,136904500240588),(1326,423369154989801494),(1327,238048294404128),(1328,1139544311555875029),(1329,932340789974671393),(1330,708166688986333843892734263322),(1331,66527433572408),(1332,1135036313882042570),(1333,1040455772629418119),(1334,708164270802567650169202655264),(1335,9298226495469085360330),(1336,1121523315976364201),(1337,9298217483321558556876),(1338,8412701696994047139994),(1339,12617996332616565317657),(1340,1026942225304133832),(1341,846849518089057877544720253000),(1342,8670960626971994349742),(1343,9150634526282010607814),(1344,309517956739656724067249455138),(1345,986383986577334406),(1346,69519654639777611810324561),(1347,1139544861848600780),(1348,576949881853712245505601683623),(1349,9335169527061367455956),(1350,968389378673074311),(1351,8080457604843490779166),(1353,76473560885451966210875483),(1354,86441664482175249685929998),(1355,623996742166823858302160109778),(1356,1932097572764876880),(1357,12064621030353373036610),(1358,1139536064882999453),(1360,206716306858040),(1361,1094504467595583690),(1364,1026942225773822109),(1366,127008761258150),(1369,1135043461982617789),(1370,73450951463264434129682638),(1371,777500098112323837167787278395),(1372,7707625170971151912696707281289250),(1373,65894353330339971014951115),(1375,9298217483320551882939),(1376,111833755868118619438080050),(1379,8560329705972183711912),(1380,9335119983616638746824),(1381,503659944929257516841588671185422704861266),(1382,73450914551750342389325998),(1383,1121523315976511686),(1384,12987070831177568526416),(1385,1044962122311319758),(1386,136904500150425),(1387,1441220604195176480),(1388,990912328638898323),(1389,215511124467718),(1390,1711436584052203580),(1391,522480785271013458),(1392,127008761233513),(1393,13577844094022254952528),(1394,76473228844061388218015835),(1395,8966144556550051135635),(1396,1139514621251879069),(1397,1139544862049927341),(1398,130306826453197),(1401,100616991678497),(1402,886427939908543855137995374673),(1403,125359158288584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c4fa83e907b9 0x235c1ca80531246 0x10341ee442785fa 0x43420f48a38d6a) (w 0x19b449e815302a2 0x25044a68049063e 0xbf43c7834b072e 0x28dc3c34049884e)) (q (w 0xfcc27983b30b36 0xc7c44d823f07d2 0x181445084430f2a 0x1e7433588650ce2) (w 0x21bc37e82fd072e 0x4363ca8397067a 0x19c445088a3084e 0x1e443c7828505fa))) (q (q (w 0xece04e878b0002 0xe2c49e83dd0cf9 0x12449183b3129a 0x19c445088a3084e) (w 0xa14221844b0e32 0x1e2c00087910f1e 0xfa44354049813a 0x248c07b886f13ea)) (q (w 0x1f41cb833d0696 0x109c45180490e6a 0x2743c582fd0f2a 0x2312024c6711142) (w 0x292c1c5c8a50ab2 0xcf443780630dfa 0x1e443ca88d7072a 0xece04e878b05fa)))) (q (q (q (w 0x226c1d48acb010d 0x1ad42068a5b0762 0x21e17e879b0f2a 0x2862086c2fd0219) (w 0xc7c08683cb127a 0x2400683b3010e 0x199c45089450092 0xa1422187950ce2)) (q (w 0x1e3c04e878b0f1a 0xe2a024c7910002 0x1cd443786fd0bae 0xe5403b833d00c6) (w 0x12541cc86dd11ae 0x1e3417e87950092 0x1e443c7809d0f16 0x235c52087548093))) (q (q (w 0x199c57484950732 0x1344264887f03a2 0x112c38c8049093e 0x110c00087910f1e) (w 0x2743c582fd050a 0x2bc4fa40498f1a 0x296c0864087816e 0xe5c02b836106a6)) (q (w 0x125433888a11282 0x44404384270732 0x43ca82fd0092 0x1e343c882850f1e) (w 0x251a024c09d0f16 0x53a086c387129a 0x1bf433680c3031e 0x1dc39a838b02c6))))) (q (q (q (q (w 0x21bc33f438780c6 0x10343ce84d50aee 0xe5419e82f105b2 0x1e5408683870726) (w 0x112c38c80010886 0x1e5c04e878b050a 0xe6434785b70d5e 0x21fc33386dd092a)) (q (w 0x8c25d438b8f22 0x13ac1df8519097a 0x1264542822d0846 0x1a3c44b87970b02) (w 0x26b4517869f0d0e 0xe9c31286a911b2 0x111c22287890f26 0x1e721d9c2850f22))) (q (q (w 0xa04206852b0d62 0xbc4020843105b2 0xe542d78327067a 0x15b403180190726) (w 0x4443c3873502c6 0xe2c04c812f0256 0x189c1d98799021a 0x12541cc83a70dba)) (q (w 0x199c2db8897119a 0x1e5443f868f145e 0x43a987890f26 0x112c38c8445088e) (w 0x1e2c3c68791050a 0x1e3c3cd8049013a 0x4be53f84c88093 0x12521c5c6af0ae1)))) (q (q (q (w 0x19341c343b38bc2 0xe1e031894d00ee 0xefe3b385f914f5 0x1b7416d83870729) (w 0x194c24a83fb0732 0x21fc34786670b6e 0x4221809d0f16 0x1e44142844b0e32)) (q (w 0x1e3c3cd80490772 0xe5c4f8869c8093 0x1e4453e83470732 0x1e2c17e82850886) (w 0x29940e343cb813a 0x10f44fa802d0222 0x236c5368396884f 0xf1c1e982d90676))) (q (q (w 0x27c417e8795084e 0x2a240e883990642 0xf2c24f86d109a2 0xa14221879105fa) (w 0x2743c580010092 0x1e3417680488797 0xbcc56744278796 0x26722f0ca050a33)) (q (w 0x4e439a464d83b2 0x18c088894102c6 0x19fe1cc88888cdb 0x37c3c3864d00d1) (w 0x248c39a813f02c6 0xc042e083ff1506 0xe54313845b05b6 0x19b41cc835d074e)))))) (q (q (q (q (q (w 0x16dc32988cd092a 0x21fc3478a2f0cce 0xed448c843d0222 0x1e443c487930762) (w 0x10842c082850886 0x2743c580010092 0x109c3cc83cb0f1a 0x7cc4c940df8f36)) (q (w 0x1abc54585710a2a 0x134c11f887f05a6 0x1e542f0879d0992 0x127c00082850886) (w 0x1e2c1c7833b084e 0x1e3431d8049013a 0x1e4433f80df0796 0x13ac1cc8af481bf))) (q (q (w 0x1a1c4d684950cda 0x28bc46c86670b6e 0x1e6424c887f0d1e 0x10e421e8895064e) (w 0x1e2c14284430f22 0x37c3cb8049013a 0xd1c14643cb8f36 0x25f41cc86ba851b)) (q (w 0x199c343869f092a 0x1e6424c887f145e 0xa142218791051a 0x2743c580490002) (w 0x1e6c06f8797094a 0x147427540498796 0xdac16c40df864e 0xb7616e85ba851b)))) (q (q (q (w 0xe1c1d88acd0729 0xe641d386dd077e 0x199c2db8653092a 0x1e243c9887f0d1e) (w 0x1c6422284470886 0x402484b90896 0x2743c58791050a 0x2743c582dd0f1a)) (q (w 0xb7600080490f1e 0xb4c17881711399 0x1b720b8c7950392 0xe640b883d5021a) (w 0x156c33d879c821b 0xe4c1ca89d105b6 0x1e2c3ca86dd070e 0x40248443013a))) (q (q (w 0xe64142844b0e32 0x5320b8c791092a 0x5bc0b6807d015a 0xe1c1a5873500c2) (w 0xb6c1ca838f12c6 0x1a640b883b107f6 0x12541cc810d0f1a 0x1a3c33385b70ca6)) (q (w 0x110c04e878b10fe 0xa14572844b0e32 0xb7400080490f22 0x6c406f410d8f1e) (w 0x1d9c1c385df0726 0x12541cc83a70dba 0x28bc2db88c10d0e 0x1e2c3c487930d1e))))) (q (q (q (q (w 0x1242918443013a 0x1c6422284470002 0x1e643c882850896 0x5b6086878f0972) (w 0xbc417f833f05b1 0xfec3c68a6107aa 0xe1c1ca839305b6 0x1e540b883b10dba)) (q (w 0x12422587190886 0x2743c582850002 0x23043c884950732 0x95434785b70ca6) (w 0x4363c7810d02da 0x5b62a1855b0c35 0x23044328aa10929 0x1cd20b7c68f11b2))) (q (q (w 0x248c07b80270c42 0xbf44fa80870192 0x21c44b641718222 0x194439a878502c2) (w 0x248c20580f70192 0x107c2a180b505e2 0x954530853b0a82 0x44443786fd02e2)) (q (w 0x10f444a879d0676 0xf4419484391232 0xa1422187910f2a 0x1e2c08680010092) (w 0x1ae45764171813a 0x165c0f9851511b6 0xb761bc81c98b26 0xcec46d86bb0871)))) (q (q (q (w 0x10f42eb866c867f 0xe5436e894d07ae 0x1e5419f82d905e6 0x12400082850886) (w 0x19fc04e878b021a 0x110c3c882dd0ac2 0x4340248001050a 0x72216ec09d0f16)) (q (w 0x2743c582850886 0x5c43c6800105da 0xb740b6410d821a 0x60008049021a) (w 0x288a024c2f50729 0x16d43cb410d85fa 0xb6c339878482e3 0x1324579808b0f1a))) (q (q (w 0x233429084d3021a 0x16cc35086930d7a 0x141c46c887f145e 0x110c53e8799091a) (w 0x414284490f1e 0x127c04e878b0f22 0x11243c7844314fa 0x1e2c3c882850f3e)) (q (w 0x1e32086c79b013a 0x22c36882db0ce6 0x233429084d30992 0x16cc35086930d7a) (w 0x141c46c887f145e 0xb643af8799093e 0x1b743c283a90756 0x1234221879515e6))))))) (q (q (q (q (q (q (w 0xa14224878f0002 0x1e6c04e878b0f22 0x5c2045c10d0f3e 0x113c2218a7d021a) (w 0x11243c7879b08a6 0x1e2c3c882850f3e 0x1d7c2da410d813a 0xeac04582d90f2e)) (q (w 0x1e5436e810d0752 0x114c227809d0f16 0xa143cf84490f1e 0x27ea045c79b0f22) (w 0x4361c983950692 0x2434349849715c5 0x10e4193838910fe 0xea41d582d9079a))) (q (q (w 0x1e5436e894d021a 0x1c6447b8001091a 0x1e64283844308ae 0xa14224878f0c46) (w 0x2743c5808b0f22 0x25e43ce410d8f3e 0x236420b825710ca 0xbc16c80c7021e)) (q (w 0xcec49182f5004a 0x1e541c983950692 0x273c0c386fd02ea 0x115c38c808b11ee) (w 0x110c3cf84490f1e 0x1e2c3c88001050a 0x4360868797013a 0xf3421e812d1475)))) (q (q (q (w 0x1b741d483ab05b2 0x1c6404580010f2a 0x1e3c04e878b08ae 0x110c3c8879f0892) (w 0xff2045c10d050a 0x1814167410d8772 0xcc32f810f0366 0x4444918431006a)) (q (w 0xe5c0b98473064e 0xfec1fe82db0192 0xadc09581728067 0x16c049412b8192) (w 0x7261dc83fa82e3 0x103c16c83670125 0xb6c0e4878d05e2 0x298c3ca8393072a))) (q (q (w 0x40ba81870dfa 0x194c04e878b0f22 0x1e5443742cf8d1e 0xada16ec1870dfa) (w 0xee41fe812b0066 0x82c06382dd0f1a 0x9a43c286fd0f0e 0x40ba8af3030e)) (q (w 0xeac16c868f0ca6 0x112c38c82cf0752 0x1e3c3cd82850f22 0x298c3ca809d0f16) (w 0x2743c587910002 0xea443740338dba 0xb3e3ca82fd12ce 0xc04491812b1451))))) (q (q (q (q (w 0x5d41ca817105b6 0xb3c3c68af304d2 0x1e4400081870dfa 0x1452095c09d0f16) (w 0x164c2cb804b054a 0xea41d582d90ac2 0x298c095404b8f2a 0x112c38c804b0002)) (q (w 0xa14221808b0f22 0x252095c09d0f16 0x5b4549803714c6 0x12c09581870dfa) (w 0x112c38c81750886 0x1e2c3c88001050a 0xcc36e808b013a 0xd2449140338f1e))) (q (q (w 0x2a3c21f80e70097 0xadc0bf812d02e6 0x1bf41348af302ea 0xcc04e878b030e) (w 0x1e4400082850886 0x1e2c3c8800114c6 0x40c28719013a 0x1af455c40018f22)) (q (w 0x22e31f868c8067 0x8fa04ec1170859 0x6ac28b40e78942 0x5b60f384fe8257) (w 0x17ea0b8c3a30f49 0xe34220426988ae 0x1eda142c3d30816 0x128428142cf84ce)))) (q (q (q (w 0xe5c1d4835285bb 0xbfc21b839685db 0xfa444d42f5936a 0x16ba19fc9b505fe) (w 0xb021bcc119023a 0x162a1c3c265053a 0xe2614e82c1045e 0xe3608d811f0b59)) (q (w 0x1d621dfc33d10c5 0xf2e3d78011001e 0x109e3c280790dbd 0x26f41f883f30d2d) (w 0x3a41ea89f488e7 0x11ca20dc41f0836 0x106e20d847385ae 0x14ea1e5c00b0795))) (q (q (w 0x1e12246c3f307d2 0x128424645b5856a 0x170603f83968b77 0x19722ebc2370b2d) (w 0x148c26345fb8086 0x10fc05b8438898f 0x18861f48a0a8c37 0x229a311c36106a5)) (q (w 0x12da31dc68909aa 0x1ebc1e544b79316 0x54405481548797 0x1d403787588153) (w 0x2a8c2508a6e8c9b 0x197619182d88ca3 0x19b625085bb15a6 0x19ee3ac88af137d)))))) (q (q (q (q (q (w 0x19fe10a855f0a79 0x236c344c2f305b1 0x75c1b784fe8d1b 0x9fc44a897b05b2) (w 0x14fc446825507e6 0xb0441086110a82 0x2d408889311302 0x2bc20582f1010e)) (q (w 0x5dc492848b07a6 0x4c439382950e86 0x1a5e454813f0f86 0x9742ea84150e11) (w 0x261449286970d3b 0x162c0eb896e8d2f 0x24fc3a846b189fe 0x18ec27546b58e9e))) (q (q (w 0x126435a89bb0a0a 0x265421a83270a46 0x296c3a7826112f6 0x122c19d886f1306) (w 0x11fc49889251152 0x1adc06488ac886b 0x150c3b7896d136a 0x150429d8201016a)) (q (w 0x12e412a84350e9a 0x98421b834912f6 0x21bc4c18a5b0e9e 0x2494454848b0676) (w 0x14fa21ac47f1262 0x134c1f9857712b6 0x1344267889b093e 0x3243b7802d004e)))) (q (q (q (w 0x1d244fa808705fa 0x1d3c4c18261086a 0xd2421b8a5b10de 0x2494498897b0676) (w 0x10d623f88a90916 0x18ee20589b31439 0x19e235ac1b303fd 0x249445482d9078e)) (q (w 0x3ec4c246b79262 0x10f405784350ede 0x18ec35b83491366 0xb641e387430916) (w 0xeac45489251262 0x1dba31dc48b0752 0x1ae621d86b7815e 0x1d3c24c88df1115))) (q (q (w 0x22a433c82d88d77 0xa6c38a46799262 0x26d401383908ea7 0x218c4c8475585fe) (w 0x110233cc48b0cf2 0x102c1c8806f0d6e 0x24943aa867905e2 0x19e631d88a90916)) (q (w 0x18ec245806f0725 0xbfc03a83908d6f 0x22a41e986788eab 0x1adc3b74679924a) (w 0x122c49287550cf2 0x1d41ca46798c76 0x69c25346b785fe 0x133c24f81c70a7e))))) (q (q (q (q (w 0x1e44c847558992 0x1e1e245863b072a 0x249407a80fb0edd 0x122c178878681eb) (w 0x1adc3b740fb924a 0x1e4e15889908f0f 0xf1c21e8435130a 0x24c407d82d911fa)) (q (w 0x19e419d8743124a 0x1d3207dc48b1152 0x2d42a08a5b0d76 0xa7c38a443587a6) (w 0x10f42218aa91296 0xf4c21a89c9125e 0x249c12a876f05b2 0xb6c17e82ff05e2))) (q (q (w 0xcec19389251262 0x141c24588a90692 0x25ec4ca80fb0ea2 0x15043a644358cf2) (w 0x296c058874f127e 0x9543c383d30816 0x18ec49289310972 0x22a41a4833b064e)) (q (w 0x19e44bd89950916 0x1aee21a80fb0ea2 0x11cc20d83230ea9 0x3d4058812f093e) (w 0x1e41e9840b14b6 0x24c435b83950ede 0x106e454848b124a 0x10d420d86bb124d)))) (q (q (q (w 0x25ec19d834901f6 0x22a4245863b0cf2 0x249433e86b881f7 0x10ea20dc8a90916) (w 0xe3c1cb89b3009e 0x26cc20d44358692 0x1fc041876e8837 0x18ee1b5805088e7)) (q (w 0x19e644a89b31395 0xa9c0d281cb03fd 0x3ee07d86d88397 0x134426981b31101) (w 0x1abc4d3467d8992 0x92c01688e5099e 0x14fc10080b1033a 0x208c130867d093e))) (q (q (w 0x103c1f9840d1306 0x3d44c280c90cf2 0x3ec23f82fd086a 0x24944fa89311152) (w 0x6cc473467d8916 0x208c26782610aea 0x150c16c8a5b0646 0x3244d5853f0676)) (q (w 0x2c404380f5130a 0x9c3b780e91306 0xbf421a867d1136 0x24c445480fb08fe) (w 0x1ade245892513ea 0xb6419d841b11ad 0x1adc24f84c90646 0x27d433c84350cfa)))))))) (q (q (q (q (q (q (q (w 0x122c492893105fa 0x106c1c7467d9152 0x22a449284350816 0x1f0a20dc9310916) (w 0x92c1058991055a 0x296c41182610192 0x102c21a80f5130a 0x106c19d886f1306)) (q (w 0x11fc49888a90916 0x984459892501f6 0x3d44c28a5b1046 0x21bc4c1840b086a) (w 0x11fc410841b0676 0x249424588a901f6 0x3d633e89271262 0x226c05880270339))) (q (q (w 0x10d407a848d0a82 0x24c433c840b04aa 0x19f4454848b124a 0x9542a186b081eb) (w 0x1f0c2a0853f0536 0x1c9c3b7813f016a 0x110c1b48aa913f2 0x262421c8111104a)) (q (w 0x24c419d89d715da 0xbfc33e80fb08fe 0x249424580f505e2 0x1d7c454413f9152) (w 0x3d4178813f05b2 0x98649889250916 0xb6413082550919 0xbc433e8931027e)))) (q (q (q (w 0x4fe492848b01ea 0x1a5a130c3f10879 0x22a41f8843d0f26 0xbfc3b780fb08fe) (w 0x106e245892501ea 0x11842c5829b0e4d 0x103449244358886 0x10ec23087268cf3)) (q (w 0x263a34bc1110226 0x251413e80a7040e 0x1b1435e829b0b72 0x178c23084350e4e) (w 0x1db440c88a90842 0x15141ef80fb08fe 0x1a5c33c88231232 0x262441288e30f86))) (q (q (w 0x24c4497841b0692 0xbc433e89271152 0x2084492848b01ea 0x1d7c07d847f027e) (w 0x1baa053c48b1152 0x29c16c833b10c6 0x24c449280f505e2 0x3ec23f848b1152)) (q (w 0x11cc44d40a79322 0xf1c1e9848b1262 0x29c49284031152 0x25a441240a79322) (w 0x3ee13082d881eb 0x29e209fc0b10339 0xc5c220843f07d6 0x14ec11c821e8837))))) (q (q (q (q (w 0x188c1ca44358a82 0x122e45c839488e7 0xa5412e88eb0581 0x188e15a80a68bc7) (w 0x102c33cc319060d 0x1a5e1e885408cfb 0xf4429d82390a81 0x1ac410f85408d63)) (q (w 0x275c07d46b187a2 0x13440e881c681f7 0x61c38346b78992 0x1aee311878e8d73) (w 0x1eaa2f1c1810bc5 0xfa44da469d8d3a 0x1dbe311864e8eab 0x13e23c3c6230f21))) (q (q (w 0x3ea340c5030d02 0x188c3c54793939a 0x29a3cbc78708fa 0x3cc46e407d80fa) (w 0x21ae053879700fa 0x237203ec07d0f2d 0x1dbc03e8139050a 0x1f643580a70f2e)) (q (w 0x97c37d84150cc9 0x6144c0428584ba 0x67c3588635050a 0xa163ac875d0c8e) (w 0x188c14282f50f15 0xabc159878708fa 0x5cc09d812d0222 0xa16053807d0ede)))) (q (q (q (w 0x1e32157c2db0981 0x1e1c23d8623050a 0x11ec311878c850b 0x106c1c942f58f0e) (w 0x2414220441b872e 0x3dc49183490276 0x191e17b82d88c6b 0xa1417a86350f15)) (q (w 0x11f43b78623014e 0x1e32142c07d0f0e 0xa1409c817301e6 0x1dbc31180a700fa) (w 0x266a03ec78708f6 0x1e4405386231506 0xdbc23741398c46 0x1aea142c5970b2a))) (q (q (w 0x216416c463588f2 0xc7c3aa86230f2a 0x26d431a84370722 0x29c0b4813905fe) (w 0x82c298413980fa 0x188c09c879082d3 0x10de31186dc8273 0xf4c4a4865b0f31)) (q (w 0x247c22b8793078e 0x1c643cf87950f1e 0x62c38c879f0c26 0x4e40ba8623086e) (w 0x1f40b5878708f2 0xd2420d418b814e 0x1e4c1e9833f0df6 0x20d221bc7070e16)))))) (q (q (q (q (q (w 0x63421b4613926e 0x29c0b5818b04ba 0x11e409c807d0c46 0x2a6c175407d8f0e) (w 0xda41d7416b8586 0x1f431187848317 0x14c203ec0a70566 0x1e54523418d8d3e)) (q (w 0x110420483910c46 0x1f409c8349087e 0x3dc49186230c9e 0x1f6053862301e6) (w 0x12a079c20b0491 0x1e3c3c9841b07a6 0x1e443ca8479067e 0x12e09c862300fa))) (q (q (w 0x12c425986d11051 0x26bc24589f480fb 0x100c44d413985fa 0x12a44aa42eb87d2) (w 0x12c4e143918592 0xac33c404b8c46 0xac26843af8816 0xbdc07d44098052)) (q (w 0x188c4d040fb8816 0x12e053804b0f2e 0x29e168831f110d 0x9ea025c04b05e9) (w 0xc2214cc2030532 0x126429742f58636 0x10cc52d82cc886f 0x13ec2818597096a)))) (q (q (q (w 0x14ec29e82890506 0x19742bf42838ab6 0x122e10f856b035e 0x14f429d80b90506) (w 0xa1c10f42838ab6 0x16541b182370a02 0xa0a143c50d0b26 0x14ec05c8287091a)) (q (w 0x145a141c55b0a7a 0x15fc1378287834a 0x12d456a82d90646 0x122c144867f09f6) (w 0x14f429d80b90506 0xd94281448b891a 0x100c182462389f6 0x1c0f380510d6e))) (q (q (w 0x1b9c33986de8c6b 0x24418182db0db2 0x70c2688409004a 0x6ac0f582b50336) (w 0x18d405c8289043e 0xb441b5837309c6 0x188c144821f034e 0x134427146358172)) (q (w 0xb340f5840303f2 0x18d427c8341068a 0x15ac0d381ab0afe 0xb443118289043e) (w 0x14f429d80b90916 0xe8c37241a7891a 0x100e1d189c08513 0x1242245c0e107f9))))) (q (q (q (q (w 0xdac1d644e388ae 0x18d61d183828ad7 0x193e14b899f0b3d 0x1f1c007800b0eb9) (w 0x3c317465b8022 0x1d1c00887470016 0x195e32b85748cbb 0x134233ccaad0609)) (q (w 0x128426546bb8942 0x16541b785148da3 0x2bac2c945158b2e 0x77c28784fa8dbb) (w 0x1c6619683808df7 0x165233ec3d50cf9 0x21d408647558ab6 0x1e1e24c87b08edf))) (q (q (w 0x1d2a3c5c5431449 0x7bc32e478f8a0e 0x1e5609a843e8f23 0x1d43174797869a) (w 0x15c0a1406f80de 0x1e7e35085328f33 0x10f2414c32d085d 0x141c4f64859826e)) (q (w 0x21c6151859690d7 0x14f405c8a5b1105 0x1cd243ac4f306ca 0x11243a048818562) (w 0xc8c18c886c9107 0x18f44268742910f 0x1d0419384830d9e 0x217c28689ff1546)))) (q (q (q (w 0x222e25085bb0e8e 0x6ec10f800d0d01 0x157c0f4865d037a 0x6f6250853b0a82) (w 0x1974451c1bb0e69 0x138445184ca914f 0x228e250855f0cba 0xd2c55184a10c75)) (q (w 0x84c538865c8c77 0xd2c31d86510506 0x228c29e80b90c5e 0x2b9a31dc3010942) (w 0x78c551862f067a 0xc043a3863b03de 0xf3c317463b85e6 0x140c311834b05b2))) (q (q (w 0xc0425087470c76 0x1384265463b85e6 0x14440de865d1147 0xb64311833d1546) (w 0x18ec29d855d0abe 0xbcc18084a10e8e 0x11340e785868c77 0x1d0446181530e2a)) (q (w 0xec439f83d7016e 0x146028862e839f 0x150c253823d039d 0x1441eb80ad059a) (w 0xdac286875110be 0x2a8c282836f06e6 0x12843a382d7067a 0x2b60f3873480a3))))))) (q (q (q (q (q (q (w 0x54c38a41cf8a06 0x145c4ef81f503e6 0x2b1a226c7510a0a 0x22a60d281df09ca) (w 0x18ec02885bb05b1 0x1d1c17e830105e6 0x222c1a7405185b6 0x14439e82db0842)) (q (w 0x18ec07d87408c77 0x7ac0dd8aad060a 0x14425087470cba 0xc6c454463b80b2) (w 0x18ec0d281df158e 0x85c10d80b50162 0xc6e25080090172 0x18ee0d282b103d5))) (q (q (w 0xb342b1821f09ca 0xd3c16b86c110be 0xbec1818a550e8e 0x14402c831b0c5e) (w 0x54c3a946c18942 0x19740ef87348ea7 0x159410f863b1117 0xd0416c83cd0a76)) (q (w 0xc6c31782fb0d82 0xc6e02c84a10e8e 0x79618d827103c9 0x9c6182800907b1) (w 0xc6e18183d50c5d 0x18ee16c834104e1 0xbec14583d70c5d 0xfb418d863b05a2)))) (q (q (q (w 0x13d402c81e50a82 0x79602884a10e8e 0x1b061eb834d0c5d 0x143c45348ad9576) (w 0x14ec2a0885f0472 0xbdc17d8aad115a 0x13ec028874705a6 0x229e25081e50c46)) (q (w 0x2d405880fb0609 0x69427240fb8012 0x18bc181851714aa 0xf3429d856101f6) (w 0xfb427d8051069a 0x79431188a705b2 0x2b1a07dc4a10e8e 0x113439c82ad0432))) (q (q (w 0xfb448384fb09ca 0x12843a3862305b2 0x298429d83f7050e 0x1c02b83050792) (w 0x3ec3a0834f0906 0x13ec31188a705b2 0x12843a3832703ca 0x194207dc0510e7a)) (q (w 0x79625082d714c2 0x73e25080fb039d 0xc6c0f28ac910bd 0x3ec55184a10e8e) (w 0x9c4286885e83cb 0x7942dd84a105b2 0x2a8c0288747039e 0x158428b41cf81f6))))) (q (q (q (q (w 0x9c616b83cd0a76 0xdac143c0910db1 0x9413882d906e6 0x1443a383050812) (w 0x3ec2818aa303de 0x792138c1cf0942 0x73c13889ab00aa 0xc6425080fb0a06)) (q (w 0xbec456865081f7 0x3ec2ae805105a2 0x2a8c2708790839f 0xb6431d8a550c46) (w 0x12843a3831b039e 0x3ec2af855d00a2 0x132c01881bc839f 0x2a8c0f7865d09c2))) (q (q (w 0x7aa0dec0fb0942 0x132c01881bb03d2 0x3ec250865d09c2 0xc410d862e83cb) (w 0x1902138c4cb158e 0x54c42687150c02 0x18bc05a80ab0e86 0xc16100873d05b6)) (q (w 0xc140048881043d 0x7940f681e10e72 0xd041b183670e82 0xb6431181bd064e) (w 0x157c2ae80510e8e 0x6f6250854101f6 0x161c2c484430ea5 0x14140fa81f30d7a)))) (q (q (q (w 0x9c40ef84fb10fe 0x13ea0f0c4a1034a 0x1ce40f081e50a2e 0x18bc45780b50156) (w 0x137c17b82fb11c2 0x73c2a081bd05a2 0x14425085430abe 0x69a0dec75101f6)) (q (w 0x73e250853d0426 0xac434085bb0c75 0x14ec29e80b9043e 0x8640d341e18942) (w 0x18bc17d81cf03c2 0x14ec29e831b0172 0x1442508747037a 0x22d448741bd81f6))) (q (q (w 0x84c538865d0a1e 0x12842ad82830a7a 0x1d1c43a853a839f 0x78c27d8503069a) (w 0x128407d81cf037a 0xc5c18e828683c3 0x1340f0855d05b2 0x19740f185030c46)) (q (w 0x25dc3a3821314e2 0x128407d81cf037a 0x7a431189b683c3 0x1d1c2ae855f043e) (w 0x6f400680070942 0x69c0f080fb039e 0x78607d84a103c2 0x188c16c82f71159)))))) (q (q (q (q (q (w 0x1c02887470a06 0x150407d81cf037a 0x2b425081e107da 0x14607d81cf037a) (w 0x158c27282d10ca1 0x84c29e855f015b 0x79c0f186b70cba 0x13440e8800700b2)) (q (w 0x3ee028886d0942 0x7ac05c81c30c5d 0x157c33f853b0a7a 0x18bc0e181ea837b) (w 0x14ec29e80b9042a 0x19740de80ad03c3 0x13440e881ef09ea 0x3ec028886d0942))) (q (q (w 0x70415581ea815b 0x10ac224874283c7 0x219412f857283cb 0x1d0446181e50cb2) (w 0x70c31786c107aa 0xec40f187370e6a 0x15942b1885f0ea2 0x6f40f0874f0a86)) (q (w 0x128426887470356 0x3ec028886d09a6 0x222c0568aa3064e 0x21b425084d103a2) (w 0x13414340ad80a2 0x1cd40e1862f12ee 0x73c2728321064a 0x14443684d103a2)))) (q (q (q (w 0x3ee25080ad0a06 0x6ac0e082ad043d 0x129c29e81bd8e6a 0x13440e884e505a6) (w 0x145c0d5805110da 0x2b427d80fb0c46 0x6f41f641c18942 0x145c0e084df05b2)) (q (w 0x144268886d0e8e 0x1284056862309f6 0x157407340fb81f6 0x137c16c41bd85a6) (w 0x197428781bd10be 0x1d1c05c82170a76 0x14443684d103a2 0x1284056862309f6))) (q (q (w 0x143c25340fb81f6 0x158c28b41bd8cba 0xb6426f81bd0356 0x188c07d853d07da) (w 0x13440e880ad09f6 0x1d1c250805110da 0x2b602b814480a3 0x1b3a07dc3470725)) (q (w 0x88a0dec4991122 0x70611c85390172 0x1820e7c6930a41 0x1443a6406186e6) (w 0x7862f8863683a3 0x16620f1c8ab0db1 0xdac27f41e58a1a 0xb5c20e41e986c2))))) (q (q (q (q (w 0x101431041ed85a2 0x1be03b806e83df 0x1b6a109c4850ca9 0x122424542158022) (w 0x436240810c8433 0x2292111c47b15a1 0x122454a4271890a 0xaae23f868e850f)) (q (w 0xe4217bc47d0805 0x24cc42f42fb832e 0xc6e2568a80860b 0x276218ec4ab0ee5) (w 0x11ec53b43258912 0x72624081c88723 0x29121e4c47d0c69 0x11f452c43f788fa))) (q (q (w 0x102624189e08807 0x11362d385bf00d1 0x2a3223dc7c70cb5 0x240a14481804e) (w 0x110c21e4489800e 0x21b42508a488917 0x13d624c84bc894f 0xa2a29cc3470835)) (q (w 0x2ab427244b5896a 0x1640f5455d8996 0x13722b2c4fb09f2 0x188c28b42ef85de) (w 0x4433244dd89f6 0x161e41a800b001e 0x1fe22dfc67909a1 0x17c64108809021a)))) (q (q (q (w 0x14b2300c32d09e1 0x440cf452d8772 0x18d6258800b001e 0x15ca31dc5450f6d) (w 0x20c4e2457389aa 0x19561e8853a8ca3 0x238a32cc137087d 0xc644d8465b869a)) (q (w 0x1a7c29746798816 0x122e1d8848a8cff 0x162a360ca3f1191 0x1af436dc42d0f16) (w 0x1cd6347887f112e 0x1d2a1e2c2e50789 0x92a028c74d00a2 0x2c0cd47538416))) (q (q (w 0x2c3b147738022 0x1d8e3f58011001e 0x15fa3c5c1130e49 0xcb440447918ab6) (w 0x4843c5485f8fce 0x38406887048f17 0x4400588d290eb 0x2c0094881801e)) (q (w 0x1c52009c00f0022 0x1e9a445c1170242 0x21d643a86ff01a6 0x1e4a440c81b1101) (w 0xc8c57b479387a2 0x22461e8843d1356 0xb02452c0e10499 0x145a453c25d02f6))))))))) (q (q (q (q (q (q (q (q (w 0x8bc501437386e6 0x194c2f848ab895e 0x5a61dc81688be3 0x542456c00d043d) (w 0x18644fe48af8886 0x22d622786249167 0x17b2284c3a50a11 0x22e643f86bd15ba)) (q (w 0x2316229844f0c4d 0x268a174c22f05d1 0x114c45a48c98a86 0x23760e18a6a916b) (w 0x3ea46fc01f0371 0x1f8c37388e380f2 0x250a472c3990746 0x17940dc48e780ea))) (q (q (w 0x1a2c27648eb8b52 0x24361a3861a920b 0x168242ac34710a9 0x6ec451490f823a) (w 0x1b3a48fc4a11147 0x1dda491c507120a 0x193a3bbc47f02fe 0x1ddc3fc49258096)) (q (w 0x24be39f8297124f 0x222436688e50fed 0x1cfc02587f902fe 0x1aac2aa48e59002) (w 0x22e42d88589089e 0x1fec43f86bd0a0e 0x12c29182970eca 0x96412f87f902fe)))) (q (q (q (w 0x239439f87a7125e 0x152c32283c09173 0x48429785330342 0x28bc03d869f0232) (w 0x56416041a1852e 0x21fc03d8a5d0c22 0x93c00d89348a97 0x76408c82fb01ba)) (q (w 0x1ec0d0817f0c0a 0x12c3fc859f0c9e 0x82c14b87650ff6 0x22e4401892f04b2) (w 0x1cfc3df87a711ca 0x19160bf87f88343 0x1fdc461812100f5 0xfb41ec464f8e7e))) (q (q (w 0xad40d043d98a82 0x240448a86da8343 0x97447488a687db 0x1b6e3d3870510ea) (w 0x7fa45cc0dd0b41 0x23a60d988e583ae 0x17d615182a50be9 0x1dda497c54312ad)) (q (w 0x150c442493191f6 0x1d542ca880511f6 0x24fe2ad8930927b 0x1c8c14a81a1100e) (w 0x165a4a0c7f90f7e 0x20124a2c7f9127e 0x251e2a1855b12da 0x150c2ad88851009))))) (q (q (q (q (w 0x1844453494b8096 0x255603188e4929b 0xc9c27984eb1001 0x1fda4abc505092e) (w 0x256e0888121087e 0x249e14889270e7d 0x2b544b1c50d04a9 0x242c3c883ef09c2)) (q (w 0x1ff4493825711f6 0xec444e49278bea 0x1fdc29f87f90242 0x249c22184670b22) (w 0x12c44245918e7e 0x156c40288fb113b 0x14fa402c5970a86 0x27bc21683b1127e))) (q (q (w 0x1cfc3fb81211186 0x14fc1d886be924f 0x24fc2c7893c927f 0x119c3fb88c30242) (w 0x1efc2c888050886 0x163e0d088070e7e 0x251c29e89570b25 0x1a14432816112b6)) (q (w 0x12c30886150b9e 0x18564a585968b23 0x21d42c888a70522 0x201c3d3870504ba) (w 0x16463df81a10e7e 0x230c3fc89d30ad9 0x164422184670fee 0x1cfc3df858f10ea)))) (q (q (q (w 0x1f8a2c7c1a1100e 0x2b5417b836510c6 0x24c43c886e709a6 0x14140f982a70476) (w 0x25143fc87fd0b26 0x6844038723052a 0x1cfc2c789410f7e 0xbde46084908477)) (q (w 0x106447d45918c2e 0x249c47e85910582 0xa543fe804b0ff2 0x684403823b0886) (w 0x8ee3df858f0e46 0x178c03188e904fd 0xa542e7888d02be 0x1c1414a894d0226))) (q (q (w 0x8ec43a873f0e46 0x1cfc3d387bf0b1e 0x155e1f185568477 0x16822c7c5e50b51) (w 0x22f406b80dd0082 0x1646090856d04e2 0x23ec4ad836515a9 0x82c3fe854b00f6)) (q (w 0x178e2c987a71006 0x1ec34f81111581 0x178c2a1864f145e 0x1e9c401820b0e7e) (w 0x684403804b0f7e 0x16dc2c885a88bc7 0x10417d45918d1e 0x22f40b180d701ba)))))) (q (q (q (q (q (w 0x1fdc21e81111472 0x14bc29883b10b22 0x28bc347869f0b6e 0x82c3b287fb0faa) (w 0xa4c2cb85431006 0x1efc02585e30522 0x1cfc0d088070f4e 0x12c51742fb8476)) (q (w 0x185e13e88cd0b23 0x200c105873f0226 0x152a327c2950f4e 0x8043d387bf11f6) (w 0x14ec27089628a97 0x9b405c879115aa 0x165c15185f5043e 0x178c2a5855b07de))) (q (q (w 0x1cfc40387fd0096 0x25422a5c1a105f6 0x26e22f1c11311f6 0x156c1f7859703e6) (w 0x152c391864f0bc6 0xbec100873f100e 0x1822a5c7bf0342 0x53c0a9859d031e)) (q (w 0x2d405581ab0472 0x8861128221001a 0x54c0c781f500c1 0x3405a80ab029e) (w 0x166429b81c1086a 0xa5439182210b2e 0x1efc17d854b0522 0x200a030c1a1100e)))) (q (q (q (w 0x1efc100820b0476 0x1b6c39f41538f4e 0x97430a88068383 0x70414887a70e0a) (w 0x8860d0815300c2 0x75c3ff81c303fd 0xa0445f849900c6 0x444098880102be)) (q (w 0x10f421c8349068e 0x1cfc2b687f711c2 0x14bc29883b114ba 0x233434f85970a86) (w 0x1d4c30185fd0b6e 0xa5439182211006 0x21d412e81c10522 0x1e9c3df80610e0a))) (q (q (w 0x54c39f81a1100e 0x9f417b860a80c3 0x119c3fb87f90242 0x57e221873f0096) (w 0x16820e0c113116d 0x58c06b80dd007a 0x52c2d4811313e6 0x9f430585cd0b6e)) (q (w 0x1fec3ea82c104b2 0x44c22187a70eca 0x1cfc0af87230382 0x232c109403d8096) (w 0x168402080430502 0x5840b180d701ba 0x1fec3ea85a90242 0x1fdc3fc89d30eca))))) (q (q (q (q (w 0xa54149872308ce 0x110c39f87a7007a 0x1efc0a980610096 0x1cfc32281a1100e) (w 0x156c2cb403d856a 0x214c0c5839280c3 0x54e08c890e8297 0x12f20afc0d71171)) (q (w 0xf43c6418b893a 0x14bc2ab8532807b 0x177c355849b0343 0xa0a0e0c5a90b62) (w 0x2e410f42218942 0x89643a873e8173 0x8ee224812107d9 0xa0e3c682b10079))) (q (q (w 0x106a17bc4a10b7d 0xbee281897700aa 0x8ee09088ed0475 0x2a721f6c4990a65) (w 0x12763c880610646 0x1b4a298c21b137d 0xad43c6453789aa 0xb022a5c6450e7e)) (q (w 0x97c38d455784be 0x8462fb82108b3b 0x4a62d385c70251 0x169e16182c70801) (w 0x8460ca80a30421 0x171e0708a130945 0x16a2288c51109fd 0x19c09445cd84b2)))) (q (q (q (w 0x1384267412980ca 0xfc4191841c8bbf 0xb3c37f441d8afe 0x35437c42cf92c2) (w 0x1dca2f1c3f910ea 0x156c166400f801e 0x17de16d81c88beb 0x28e4329842507f9)) (q (w 0x20c22fec68f13ba 0x97c36f46039266 0xd3427f460b8de6 0x191619686068c2b) (w 0x189a327c8830ea1 0x1ea22ac45508a2 0x12ac2b846858402 0x3843d446d3895e))) (q (q (w 0xd6421746db8fee 0x111c51785ed122a 0x1b9e02e815086b3 0x1e82382c0cd1189) (w 0xa9437347238242 0xdd405480ac8dcf 0x1184063814c815b 0x3962e180e48e7f)) (q (w 0x1ea056c0ad02a1 0xb9426045c38416 0x1d9602085ac8983 0x1cb23b9c5070fdd) (w 0x25ac3d2459d8b3a 0xf2c12f85868f4f 0x9b4270857e8797 0xa94151847a84db))))))) (q (q (q (q (q (q (w 0x161e233859888f7 0x14ca3dfc1850e41 0x7da3f1c20b0772 0x7c40a641f780ba) (w 0x2b8450d41f18552 0xccc21847f785b6 0x10a429947ff823e 0x85400883d89003)) (q (w 0x201e10a83d8900b 0x220e3e882710ea1 0x1be245bc17913e5 0x17f245cc17f030e) (w 0x18d440340d381a6 0x1bb400945fd8022 0x1fd43b9858c8027 0x1dce1a386808ddb))) (q (q (w 0x12da10ac2151215 0x220c40b44b787ca 0x1f440908816900f 0x22fe16b841e9107) (w 0x4ba461c1350875 0x232e25c82fd00fa 0x73a470c4b30991 0x224c201887f0b06)) (q (w 0x12da0e7c3a309aa 0x224c35783a5074e 0x135443f888913ba 0x12de1d18702874b) (w 0xf6a2c1c19b0a05 0x23a616b834114d2 0x22420fac1f506e5 0x64445543738966)))) (q (q (q (w 0x178e12085e28967 0x1c62150c2a108f5 0x11fc45b447b8906 0x121624287fe8e33) (w 0xbba23ec47d143d 0x64c0ed42ef8956 0x11fe23f85fe83b7 0x1dba2ffc19512a5)) (q (w 0x11e411d476f88f2 0x11e624188288477 0xf12134c18504d1 0x141c40f43c5890e) (w 0x121e2d387d48907 0x5aa2d3c1f309b9 0x2720b5c4bd0046 0x2234463827d144e))) (q (q (w 0xa6e14d877a813b 0x137225ec11708f1 0x1f6c18d477b8336 0x29a430d431b8eea) (w 0x63c08747ff868e 0xa8c00848298186 0xe454e86e7029e 0x1152446c0c3006e)) (q (w 0x222ac3a70b62 0x5fc38a48918562 0x5fc39e48ab830a 0x23b6233843c916f) (w 0x18ba47dc17f0e91 0x643b2462f82fe 0x112c4ee47659406 0x249e233872c921f))))) (q (q (q (q (w 0x24c60ca81970a65 0x25fa1f6c3b907d9 0x175a49ec87f0c22 0x2dc2a042398472) (w 0x241c23645d7816a 0x1d1e0bf8746927f 0x8ee46682970475 0x86e10d83d50a81)) (q (w 0xf6a4a0c3430871 0x4ba4a2c2d706ca 0x25041a8412f91c2 0x4be24b812e86a3) (w 0x29a2112c5e30449 0x141c18d44338866 0x67c0d1877a8637 0x6a413789368ef7))) (q (q (w 0xa5c325426f835e 0x23861b584f88c97 0x263a4a0c9491021 0xf8c1e18389095e) (w 0x48421643c38b16 0xa5c4a449478096 0x22de45b87e69297 0x1c224a6c17f103d)) (q (w 0x27c107495182f6 0x84c3b58948841f 0x207c42f8743052e 0x5fc3a0476b9012) (w 0x25364a6874a92a7 0x13bc23c82771291 0x21fc34588970d7a 0x12c28386cf0d1e)))) (q (q (q (w 0x19a4480894a89df 0x25024abc04b0922 0x2a643614941852e 0x12c4a083a30d87) (w 0xa5c05083c29283 0x1d2c3ba856d128e 0x2284463890112ae 0x19c433386690c32)) (q (w 0x25221e1c04b0922 0x12c14b83a30d86 0xf0e4a083c3129a 0x1a1602586850e69) (w 0x12c361c2b50001 0x229c06888568e6b 0x12c425a48578096 0xb44169846c8963))) (q (q (w 0x12d602589dc88db 0x24fa4a0c9531011 0x24fe55a84a106de 0x13ba376c2970dd9) (w 0x12c4f344ef865a 0x9f4464858a92af 0x18a416f83389193 0x154455a8a03101e)) (q (w 0x162c16583a10a0a 0x240431f8ab90b1a 0x139c2218a2f0d1e 0x1f943b4880b0fae) (w 0xce640a804b052e 0x17b2314c1210d09 0x28fc37645ed8096 0x12c49f84430ddb)))))) (q (q (q (q (q (w 0x1cd41e1876a92b7 0x148c22183f912b6 0x5fc51643c3927e 0x1dae411874f0476) (w 0x207a376c04b0dd9 0x73c41d44ef89de 0xa5c4ab493f8096 0x13be277893f12af)) (q (w 0x13be27789571085 0x14f403580710339 0x162c088854302e6 0x5d44a986e91192) (w 0x28bc4ee88cd1202 0x1bb42778809052e 0xc141d881ef07aa 0x1dea0cec04b04aa))) (q (q (w 0xebc035807107aa 0x1a1408886e502e6 0x62407682970886 0x22dc11d8a2c80d7) (w 0x1f9c03580718e7a 0x1a72035c04b0886 0x12c40e87170566 0x100c41140ed8806)) (q (w 0x1d0a076c44301da 0x12c3b541738c52 0x5ce14b81728313 0x5cc36681cf11f5) (w 0x1ac076804b0312 0xce41f8841f0886 0x11b42388443033a 0x1f92035c3c307e2)))) (q (q (q (w 0x1c602587e700e2 0x5ec42b88910f55 0x1d0c38482970242 0x3b602584151012) (w 0x22e422183a30bd9 0x105439a807101da 0x25a035c44300d6 0xe8c3f24037806e)) (q (w 0x209420187f480e3 0x2022035c06b0886 0x1c0a076c04b13ba 0x12f439341738d2a) (w 0x1c9c0bb87428313 0x84c3a1419d9156 0x5820e7c81f10be 0x73a0f7c04b11de))) (q (q (w 0x11ba0e7c04b13de 0x2ad4250836f14c2 0xace1d1873c8477 0xce602586c70e4d) (w 0x1f9a1d7c88b04f9 0x28bc48a881f0312 0x1efa0c4c04b0886 0xf0e02589dd0806)) (q (w 0x1ea0c4c4430312 0xa541d888931412 0x1c9c19c881d022e 0x8ec1e1804b1046) (w 0x1ee03584430312 0xb0412f82b10f51 0x124433880010c32 0x20243928185052a))))) (q (q (q (q (w 0x12c221807b102a 0x80452e87aa80f7 0x19e429f80c901f2 0x102444283b10a86) (w 0x1f9c40d8443039e 0x1c24133804b103e 0x1c5c40e40f99046 0x1c2413380f9110e)) (q (w 0x206c4118a9d10de 0x12c035807b08d6 0x12c201817281f3 0x21bc20187ea82e7) (w 0x11ac22180f902e6 0x3b207cc06b00f6 0x2034404886f0d72 0x110c03d846b01f2))) (q (q (w 0xe8c3df407b80d6 0x3b60258491091e 0x222c1d78a270859 0x199c46386710b72) (w 0x22443d440f98096 0x19c430c89fd04ba 0xa44221849102e7 0x1ac2ad83f1050a)) (q (w 0x105438387250306 0x12c03d81891012 0x10ac459865e8307 0xec412b832d0522) (w 0x24dc416870b1206 0x206c40687eb1266 0x1ac2218183153a 0x12c03d8411082a)))) (q (q (q (w 0xb7c26b83148307 0x16c408186270742 0x52405f80c10582 0x60404e86110b96) (w 0x1c24393881d022e 0x20643ec876d0fce 0x12c14884150ab6 0x3b436180f8813b)) (q (w 0x12c148855b013a 0xa440b980ec813b 0x27440484150e0e 0xfc4142846f06ae) (w 0x1ac0c1823b0ab6 0x276025807b0886 0x27423584b11539 0x1ac03d84110306))) (q (q (w 0x1ee025800080d7 0x6ec2ef409d855a 0xc0c0e184d0817f 0x3b624188248183) (w 0xfda07cc9150b21 0x110c15a873902fe 0x12c3e187bd0002 0x12c035887f0cce)) (q (w 0x1ae02588908003 0x1e12000c09d0001 0x5fc3a74103855a 0x5fc39b41499046) (w 0x25443a141738f56 0x12c35f41839172 0x73e31a82148313 0x59412680630d69)))))))) (q (q (q (q (q (q (q (w 0x85602588a10c0a 0x58211dc04b0cad 0x12c0b241618096 0x99e02583fa82cb) (w 0x1242142c04b0929 0x12c0b143158096 0x59e025816682c7 0x10aa19cc04b085d)) (q (w 0x12c24943c38096 0x107e025848e87f7 0x10021ffc04b07fd 0x12c1fe44018096) (w 0x10ae025843087fb 0xe121c1c04b0705 0x12c1c043858096 0x10b602589348703))) (q (q (w 0x2972217c04b13b5 0x12c43f44318096 0x11be025859e88db 0x1a3a238c04b11b1) (w 0x12c36744838096 0x124602588bc891f 0x48a249c04b1471 0x12c53d41238096)) (q (w 0x12c60258888892b 0x6f225ec04b10d5 0x12c56f41bd8096 0xece02583b289df) (w 0x1b022c5c04b1125 0x12c491459f8096 0x9a602582688b97 0x2221acc04b06b1)))) (q (q (q (w 0x12c06940898096 0x170e02585c281a7 0x1c5a1d2c04b0749 0x12c27145df8096) (w 0x18a60258a6689c7 0x121a32bc04b1461 0x12c51044878096 0x5be025816e8cbf)) (q (w 0x243a33cc04b1455 0x12c49e46858096 0x1a3e32983fe8097 0x89643a82250e6d) (w 0xb36166855f1009 0xf0a2afc8f50801 0xcec46b4695864e 0x1ae60ff807a8d6b))) (q (q (w 0x53235fc87d07f5 0xad43cd46c180b6 0xe6c22383fa8d87 0x14562b485148737) (w 0x18721d6c3610759 0x1872363c3e1014a 0xfea04dc3e70136 0x1b0c3a643e79226)) (q (w 0x230420f461d82fe 0x2284237441f8906 0xca367c1670d87 0x2082019c29708da) (w 0x24042c8461d8c3a 0x1bb633184588dcb 0x1c2e18f83191395 0xe5a38bc3a30509))))) (q (q (q (q (w 0xee40c4472588e6 0x1dae08985c68313 0xd3a3dfc3b90855 0x22840b147eb86c6) (w 0x341a746418c82 0x19063208382869f 0x20163e187330e4d 0xa2e27c83610515)) (q (w 0xfea416c6a108e1 0x5ec42b486b8886 0xb8617084ba90af 0xd6c19b81e103b9) (w 0xa044a3842b008e 0x1a9435185b9112e 0x10c2023c1210a66 0x194c24141e18416))) (q (q (w 0x21d6329840086b7 0x164243fc6e50b11 0x65c278418d831a 0xdfc20048858326) (w 0x11ba444c42b02ce 0xd404a489194be 0x17c04b489380e6 0x15dc28f8284812f)) (q (w 0x174c2e788650cce 0x22ce061814c9157 0x21fa45ec68b091d 0xcec344487f8a0e) (w 0x1a2644f8393072a 0x934115809f0b55 0x186430282c10492 0x8ac2d548c988de)))) (q (q (q (w 0x6ae0d585148b57 0x1e3228ac5430a6d 0x120a01ec03d055a 0x1dc1ca45378c7e) (w 0x1e36196842a80ef 0x9fa46cc6e50b19 0x16dc24981630eca 0x1d962c888cd0906)) (q (w 0xf2401f801d0b59 0x25e43d843c9909a 0xe7431348ef8f6e 0x115c2f6439d8742) (w 0x1a3e34784828743 0xe8c3d548f585ca 0x236614b88d8921f 0x1e6621c87990879))) (q (q (w 0x13c20bbc1770e65 0x1b6c3a048bd917a 0x1f3a489c1c907fe 0x1514297492384be) (w 0x24d602185a09267 0x1f6a49bc20b0921 0x24f616282c909d6 0x211c12f816f1041)) (q (w 0x211e15887b50c3a 0x24fe41883a914b5 0xcec06886791025 0xe4c20a8a5b0e1e) (w 0x18744188847127e 0x1f3415887b500f2 0x1c3e15a874d055a 0x10f442484431295)))))) (q (q (q (q (q (w 0x3ec1d8884111da 0x44c40984010e56 0x128c43080e10222 0xac415a87b50e9a) (w 0x10061ca82db0c3a 0x23642c483e50aa9 0x155623686bd052e 0x2082395c3f71041)) (q (w 0x200c200839910ee 0x1cd43a6870f00f2 0x16a412c860c8803 0x280c1e488208e1f) (w 0x1de441787dd04b2 0x16a40af84308793 0xf24160829304ea 0x47408c843f064e))) (q (q (w 0x1de441787dd0222 0x184439a874d0c3a 0xb06241863f08da 0x16b413e82931405) (w 0x35c06e80650bfe 0x16e4450849302c6 0x110c39543c988de 0xf2409088130582)) (q (w 0x228432984010fe2 0x11bc24186670d7a 0x1de441787dd08da 0x1ed439a874d0c3a) (w 0x1f343cd86f10562 0xf2614985a88583 0x10060ae815f04fa 0x124c21881530b99)))) (q (q (q (w 0x11bc2dc85ff0802 0xd2c0f385028803 0xbee1a382fa8b9b 0x19e2047c361011d) (w 0x23fc142461d81a2 0xe8c3de46f187fa 0x1de61a388528e57 0x5823dac3991285)) (q (w 0x159c4db47cd90fa 0x227c4d445678afe 0x3842af82868aff 0x1fc6496881c8fbb) (w 0x23cc25a848b07f9 0x10dc408448b88e2 0x200e3278742886f 0x1baa3a3c7471035))) (q (q (w 0xc841d642898512 0x5d404681e28643 0x24ac33f8590875b 0x9c233fc74d0e92) (w 0xd841ca474d8d86 0x1e41ca4813872e 0x20c6231895e9043 0xe5a0e1c1c31559)) (q (w 0x210604182ff0676 0x14fa423c8ab02c1 0x6722b0c561079a 0x156c29d487d91da) (w 0x23fe1b789449157 0x23a21a8c91906a1 0x64c2ed48e993fe 0x15fe169857e8bb7))))) (q (q (q (q (w 0x1b1a069c17d01a5 0xfe448946c7858e 0x24660c286849227 0xf216ac2d50afd) (w 0xdbc3aa457f8946 0x17542b9492b8b2e 0x97c39b4573903a 0x214c1468392925b)) (q (w 0x45e08b8726851b 0x10ac1e18111115d 0x10fc099871c8787 0x4ce210844308ae) (w 0x1ea222bc46d0ccd 0x53a457c70701a2 0x4843de41f183e2 0x1ea49fc73d0fca))) (q (q (w 0x4843c641df83be 0x7ae45681ea8f1b 0x22b61ea821d0a81 0x124a027c04f0289) (w 0x5440ce494581a2 0x15cc411494782ea 0x252e496874e8ae7 0xfba491c9230f41)) (q (w 0x2b5a0f9c06103e6 0x255e40a895184be 0x22e275808b0705 0x1fd24adc3990961) (w 0x18c2ac49618892 0x2ee07480ba92c7 0x247438e829f0fa1 0x158e2b18870853f)))) (q (q (q (w 0x212248ec9610fc9 0x9fc14082970416 0x1ec4070874884ff 0x1bee37d807a9093) (w 0x22ea1a6c34d0d05 0x176a341c0b7016a 0x258613e827b008a 0xebe38a8295075d)) (q (w 0x3aa372c6e51291 0x11e2039c073006a 0x222c38e40eb81f2 0x4563c587c1022a) (w 0x1ea23cc25d0e0d 0x1c8c3d447079236 0xb9e17383fe8e47 0x208a0b5c16b0975))) (q (q (w 0x19f225dc7f30cbe 0x12842eb467d8012 0x1f2c24c87c88f17 0x1e1e3c387b29117) (w 0x246e3af870b05b1 0x120204dc3130135 0x2b5420e431387a2 0x221c16c441d8ab6)) (q (w 0x2aa444a44818b76 0xb4c29c83cd0912 0x16ee090842a8913 0x3d640f87f101e9) (w 0x202c417852d0ff5 0x1d2a296c4af0952 0xfb63a4874107da 0x17c624184b10be1))))))) (q (q (q (q (w 0x25723a5c55b1255 0x173403d47fb804e 0x5b61a5816c905f 0x2362495c07900f5) (w 0x1f724aec5ed0a3a 0x13ea3eec2db00c6 0x204c16c45a78b4e 0x14f41ea888e9027)) (q (w 0x223e030855b1156 0x1f617e807d1025 0x14fc26180b10815 0x140229dc57b0a76) (w 0x18043ba45018a0a 0x1f9a300c193032e 0x1552075c81f01d6 0x16c429385558d56))) (q (q (w 0x141c14c84ed124a 0x11bc2dc848f0d16 0x155214cc29710fe 0x56412545278b62) (w 0x9641018ad70c2e 0xa5c23786050c32 0xa6c09084588aab 0x189c1058999074e)) (q (w 0x16e42d885270cc6 0x23641ae829708de 0x232c141429b8aaa 0x14941c082670fe6) (w 0x1166329863f09d2 0x16b41c2801907fd 0x108c05283350782 0x20f422c853312d2)))) (q (w 0x1df4313830f09ae 0x194c31f88330fbe 0x1a7c247868b0906 0xa5c43f83e50b22) (w 0x1f3c0ec850711b2 0x52c6490c6e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631098536),(8,1026919682631073939),(9,98967590600848),(22,118211594215559),(25,309521583517151596751792594978),(27,7674606730971398152332),(30,14362787926),(35,2332739577330310856690096788619295),(36,936862535436583047),(37,1139531660124422176),(39,8043618172539877081231),(40,1040418382992457758),(48,1139547611231649980),(53,183),(55,932325396946477086),(56,981897974974726225),(57,52896887902251792209158279),(59,936862535235395729),(61,174),(62,69823399137573463825432678),(64,136355885498548),(66,932356186829086879),(67,1040449725315375251),(68,32989308600346),(69,32644945174223510810738702),(71,7564079388915934544008),(75,7674768860558251925640),(77,136128400686889749762659555718424179056646),(78,187),(82,2501335802328443168897222867754592196520703699106679578651),(83,1053962174002225353),(84,8117414157133615882380),(86,321263112565330333312722423503567937839244),(92,950361788171845811),(93,64987511238522682488291475),(95,1121523314097250473),(96,1040455773166362759),(102,1842040973782655010),(105,436899197472727065),(111,1630414672719790161),(114,118477903405421912725274630),(115,74962366992199753001402566),(117,8634004020802041372698),(118,138554169466976),(121,11437499272096421175334),(122,109417084888105854285119562),(124,347),(125,1058466322915647630),(129,12550848566),(134,1540294300586926102),(138,8043618172539943247899),(139,702614324535320603),(145,1504253408134668358),(148,14955417426364607916704153666395979791),(149,138554371571893),(151,136354945613923),(153,542278794823679445675146977338),(156,8523422700980246069390),(159,98416425255046),(164,136350046027809),(165,995409330659524750),(169,117570471193471488694116358),(173,1630361895557636173),(175,117570471175457090184601610),(176,1288047087694594070),(177,1288047087694594062),(178,1288047087694561294),(179,1288046537603203086),(180,111829918476942290041921591),(181,59485062437019639940397353020015870024),(182,1062978718568669323),(183,66526963499040),(184,927841585306673206),(185,100066161770529),(187,1441184320109928477),(193,10604445729),(196,517964540790104090),(197,108211921663782136115421222),(198,63779392602162),(204,91819019944070),(205,94018043199622),(206,10604478497),(207,124804368777350),(208,921139219441970303187357696050),(209,95117554827398),(211,9187577560622870315190),(213,1139547610627408053),(216,194621209362531),(219,161631833481222),(220,161635054706694),(222,517972787932479526),(224,61479310120983581885907998329176211490),(225,1040455772226838663),(227,819750800968704134),(228,1540294300586926150),(229,38219138714800128892264596842663231622),(231,76473745663674068514472104),(232,1058472916629209118),(237,450391852064268298),(238,163834346430474),(239,15772000427),(240,517946396499173398),(241,10604380193),(242,1139539913106628796),(244,129206643695786),(245,56221766037669437796352171),(246,14362976408),(247,16926990787607296603275286),(248,623988277582909994478114914452),(249,1139547611231649965),(250,16913375373),(251,8707709974640019611793),(263,4206308038458818846743),(264,282270278373146871828672757766),(265,12765561280205473407007),(266,1072108970797892674968132771862),(268,1540278906819895327),(269,1094498968694874259),(271,837769598330101906),(272,9335174031210683621558),(273,12987070831177098764368),(274,963870386419859479),(278,921139219441970303187357958226),(281,126034796609696959604080660),(284,139102986346675),(285,4464634536726974890016),(287,9150625517433353994438),(298,15705358563),(304,120410819149978),(307,188022327492678),(308,68725986754589),(310,1121530463137374361),(311,136904567079064),(312,10551947470165694996494),(316,7505387856700126030729720984199195),(319,94909975088665088936460314),(321,14362820694),(322,193520556703776),(323,10551929453568162258958),(324,13825605713),(325,8707921672962785812686),(326,8744783628215493673102),(327,1117027414004367540),(332,309521281543987131775887687714),(333,170161124071153856062449224380239581560863),(335,138550948626493),(336,1139514620849135674),(341,28723388447),(343,1612398074918617126),(345,927828391167139870),(352,16241868914),(358,5050921699085469258634026959601832),(359,136351656902713),(362,1040445326866129038),(366,1094503917571096746),(368,13208337187768711700553),(371,1540278906618298375),(372,36272091640017462015500322),(373,1026938926702125198),(374,579421832554398342737652990090),(375,4427691511731091570722),(378,1049465171377447046),(379,73450914551752541345202310),(381,8670996659618042208395),(386,9298276039463033012434),(393,1094495120403849351),(394,193520556802080),(397,8633639236378512916532),(398,299613227610234533880162320418),(400,128107132076235),(402,8296213655892576140887563882840074),(404,9335174031210213761239),(407,1099011915513651410),(410,12175256455500821782538),(411,12175328513094859710474),(412,1558296054712582170),(415,8412683685340961161351),(422,8966176086146227085451),(423,981897982156300435),(424,1053963273782313099),(428,436899196801646618),(429,343),(441,1094502817254269082),(444,123615100291544634567647238),(448,1504246261309063238),(449,1504246261309063182),(451,1441220608355901472),(452,14020966716625668972576),(453,226507516444776),(454,122407096840658888262115334),(456,12618009843415447429145),(461,12986944727088460570656),(462,15052993570294656000066),(464,563003285104230429),(466,307045703955139225257006088224),(470,711646815846465569),(471,94906506713487256041439262),(473,4464634540575601328160),(479,1058459725644292241),(480,12470404365078758055954),(481,856711332602670283501880361034),(482,465561775529117575924014466722377843097634),(484,1747451635095265314),(485,9150404814659709632569),(492,8966135553199758000274),(493,8929215044004330766538),(499,1508759207657734176),(502,7505070978810781734718419558088734),(503,1139547611231781084),(507,1585320401323024416),(509,1585320401323032608),(510,188022327492630),(511,188022327394326),(512,16616688732438838041762871605100363782),(513,6510313551),(516,481935743771099215),(525,8412701699742960402574),(526,626472924476817991813362712760),(527,6510313552),(531,113811668459574),(533,1558295504352788506),(534,17594266599438),(535,68727597850680),(536,30790016974870),(537,9298217483321692872915),(538,8966135548799832473746),(539,916146359274931756155043266610),(550,23576488605835282509545478),(554,247617327739660935304478736413),(555,353),(557,2515266406971510306941989988876316),(566,413),(567,432),(568,420),(569,70730204160228680669446282),(571,100954456504780072543666246),(572,981868287690743863),(573,12322906976431257542726),(574,1585320400450560032),(575,29319845686869884500394006),(576,1094503917571309772),(577,428),(578,12765628834200420605963),(579,188030850195478),(580,40380067302790532244005396149703917703),(581,8080367511959551344662),(582,16309305557),(583,424),(584,32438948806682),(585,17594266632214),(586,103375185313601849316196424),(589,194620672491619),(590,76473745663674069051441309),(591,16242262243),(593,10551929453568162258970),(594,16242229475),(595,73450914556265487358607560),(600,6510215200),(601,222109201014823),(602,6510313504),(603,927825092632256536),(605,136353267253280),(606,68726658236496),(608,13208332681419566997542),(611,124807925784691),(622,1135036313881641130),(625,1585335794820972573),(626,136355079848104),(631,63779392733266),(634,13208386729564038815782),(638,8670987641972487217325),(640,1058470170803388525),(644,1657393389329195085),(645,1121523315976626377),(648,1058458625931321514),(650,1693488158186725437),(651,138554371571884),(652,1121523315976560841),(659,309521281802277600145097261090),(662,1666464917665529957),(664,1094498968963309715),(667,335),(668,8670996655768945770638),(669,75264598438096210168004755),(677,14362001441),(682,562982392705753119),(683,1441218405239021600),(684,10551974489564368805902),(686,1117019716348870822),(687,1292580927314640918),(688,1139544311086096562),(689,1139544311152943261),(690,8707921672960638042284),(691,76473745614134474224230584),(693,130306155331784),(694,10551947470165694996502),(697,13873068562593222656096),(702,1121529913046376658),(703,86446092128594904578514970),(705,8670987639219748421766),(707,1139540462795194525),(709,8121122919),(711,162184676409378),(712,416),(718,1116992773615460380),(719,563016481593065532),(720,14351864145614343323654),(721,8486466158039661658246),(722,14499438098204019736582),(723,1135036313881780394),(724,213311967100962),(725,34458075482583139919085586),(726,14942159955973048975366),(727,15089733908562725388294),(728,224856839192610),(729,3449143),(730,12215115830),(731,3514655),(732,3547451),(733,12765556771658043711519),(735,8523413693231168536710),(736,932356186829086859),(737,517946946456313882),(738,3514649),(739,26296202859679909463449626),(741,68726658187306),(742,1058470171138973835),(743,3383583),(744,2580767),(746,136351656443961),(747,133605830647955),(748,216060746170402),(749,477436539572674570),(750,14499591248083033849922),(751,8121016376),(752,5132066194594120606798389492441292),(753,711652309847171095),(754,3186983),(757,3186987),(758,53332488618016),(760,8929206034047302893590),(761,1396182408629731366),(762,76473745663672971553325268),(763,1540340481685938263),(764,3187015),(765,262466865186225991416331493382),(766,73450656238788712510881960),(767,30225580726326077035724806),(768,1630431714076123171),(769,15369650290),(770,3547447),(771,12765709902292852490266),(772,68725987041360),(773,136351656837177),(774,11437373169657520209951),(775,80273610948675),(777,15369437304),(778,1062978719373934731),(779,32989308665882),(780,3547457),(781,120960977551507),(782,3357573164031870754841),(783,3219787),(784,119861130453143),(785,129207784546474),(786,14942313105852063088706),(787,15052993570294320398402),(788,8121024568),(789,30226724537062932370325538),(790,34458149440711615975153682),(791,5829828728713110102049),(792,3187019),(793,1035908187906162790),(794,124806650757288),(796,10551974509357457203214),(797,9150404784419448447030),(798,3481935),(799,3514703),(800,24181431311140196295327758),(801,3187027),(802,104576695564622343550132250),(803,8523422700980582056135),(805,37783174879837282938126358),(806,7637771781922016583734),(807,9298140884736309698590),(808,1040445326933483655),(809,3514711),(810,1099011914909573335),(811,68725986557981),(812,990912328102273181),(813,1058466323049701515),(814,810742502202261534),(815,6510207008),(816,968389381894381703),(818,1116972981198831736),(822,73450914551760238463795404),(823,1053922586415644778),(825,47833453879327),(828,409860003831472150),(829,601707171482019217629267410998),(830,8966153565948462940307),(831,73148646198826344638726174),(832,8670987639222433071242),(833,1139547611231117459),(834,53332421115933),(835,3416427),(836,69823878784447326914224270),(837,3481963),(838,626467483757186866425871523994),(839,5839044630),(840,963872580207853600),(842,1558357077675171922),(843,1094498968963571890),(844,8671005660219488985293),(845,76171255918323485374070991),(846,118209714585657),(847,3416435),(848,3449203),(851,1058459725644046478),(854,13577366652532061610064),(856,73450582456316567458594962),(857,13355924648406880313355),(858,8523382168583667310797),(859,8523413684433464967302),(860,11409866894),(861,1094503917571063974),(863,1292586425543950368),(864,66496823744058005491163275),(865,287),(867,2028471242300489109506482273075206),(868,436892599530864672),(869,12322888965331752706122),(870,68725987041312),(871,17044175241230),(872,1094503917638443174),(873,25233924197),(877,8043744286519219970071),(878,139104597278893),(882,68726658138172),(883,76472675437228434505547921),(886,123313975794438577060413468),(888,3579060208552579956758),(893,139103993348269),(898,309515236545922659105995464738),(899,127558852591799),(901,129207314800841),(903,960735165926215885232177168415),(907,193520556695584),(908,10551974491763392094230),(913,8043618185727237677083),(914,8634058125027579117706),(917,927843784329928762),(921,1441184320109936669),(922,159),(927,66196547657538609962229900),(931,15369224225),(933,1139547611231527100),(934,409860003831472142),(937,11437499272096421175318),(938,1139547611231781052),(940,819735405792378934),(942,837749804301860922),(943,129207314849999),(945,927840490828922958),(946,16616688734915927710245041187701604370),(947,14315123807345938333762),(949,215419400557778545337688121373),(951,34760196396652087761698838),(953,71032730817082911062605962),(955,53330340937759),(956,1058466322848489614),(957,1135036308512653446),(959,1414162721943052317),(961,1135006073687965820),(963,8634112154473641828406),(965,1094503917570711699),(966,104576031409769848825667615),(967,1053929182612791326),(968,1139547611231748280),(969,8966144560948835467414),(970,990912328102027403),(971,1058466873409249419),(972,66499000698567076326113426),(975,1896078671618916402),(979,1117005969499996217),(986,1040445322906624081),(991,12765664862997775466522),(998,1589788262728417302),(1006,60149335686491133622616095),(1009,111829881506892948957519927),(1013,995415378242396298),(1016,1053968764360220768),(1019,111229698818180833809653831),(1021,114363102060679),(1023,9298217483321558556819),(1024,111829881506892948152139803),(1025,1135026963468754974),(1026,11806753962473153822752),(1027,708177872841491411418101317646),(1040,936862535235526801),(1044,55616380669045303061651592),(1046,371),(1047,129207784562827),(1048,9335142492817743012045),(1052,16309330098),(1056,8080642292017880490119),(1059,36573584963912005587255318),(1060,8486322015906839584791),(1062,1504255607157899334),(1063,196819561537571),(1064,125358554357963),(1065,113813011112078),(1066,1058466322915647623),(1067,270246216292581401),(1068,990912328639144093),(1069,3579028655864109285398),(1070,708176663915671796788658708502),(1071,981897975645864011),(1072,86441553801713007995387935),(1073,932357836364963985),(1074,3449209),(1075,4464634540573118103584),(1076,837722313356206107),(1077,1585388571379499040),(1078,1094503917638443206),(1079,125358755643545),(1080,1139544860908757149),(1081,13892706439),(1082,1932092074401251350),(1083,193520556703775),(1084,206716307144807),(1085,8486484160886587252763),(1086,9335038905074752634913),(1087,68727262240828),(1088,98967590600800),(1089,9298140900131283918875),(1090,199018785882147),(1091,133606435250377),(1092,57496048109911269118111202800784588822),(1093,8634112156672665083962),(1094,5132014178744612506526785484234889),(1095,626472924476808984064419119286),(1096,4026990624),(1097,7674633752569162375303),(1098,1058466873409683663),(1099,3514715),(1100,1094495670428688586),(1101,1026937277166174350),(1102,8121122872),(1103,1026937277300465809),(1104,3547423),(1105,1121523315976298665),(1106,11437373169657520111647),(1107,1441184869798633497),(1108,614089292400864661346956189867),(1109,1139547611231699154),(1110,1094498968694907027),(1111,8043600154838469697559),(1112,1000370404307681664702972649506),(1113,66496823744058005826723980),(1114,122408351372412926619615298),(1115,113260301500449),(1116,86871619936289),(1117,1139547611231568050),(1118,58830449360938),(1119,136353200799896),(1120,3514721),(1121,8117553796212875042955),(1122,123315045737123898500644930),(1123,3383643),(1124,282280554242631612774928891936),(1125,1117019716349255887),(1126,3416379),(1127,995415924709228640),(1128,1134987379708313724),(1129,80273610948704),(1130,30226244885683271100694562),(1131,1040449725382910154),(1132,68726725247035),(1133,1139531116141191322),(1134,1040455772629491847),(1135,161635054706711),(1136,1058470171273437386),(1137,8670956117324985655441),(1138,96218408665131),(1139,1040445877024596103),(1140,8929282601847367581901),(1141,3763586179589405425670),(1142,1139531116342124698),(1143,13873068562593222164534),(1144,16980418780),(1145,3449175),(1146,56630687948822),(1147,1094495670428213395),(1148,2547999),(1149,1035914782559707169),(1150,1139536064883155144),(1151,1090001416650145997),(1152,3416445),(1153,16980418748),(1154,1914089222441812010),(1155,133605831188693),(1156,18136064257745605194104854),(1157,1139547611231699122),(1158,1058466873409659027),(1159,100060994592822),(1160,3383631),(1161,103371201177208933120139334),(1162,3416411),(1163,968388282987126926),(1164,6510305309),(1165,1058471271456170188),(1166,9298140911124588765262),(1167,9187573052624927580329),(1168,1612355193964904486),(1169,1116994974383554617),(1170,68723436568618),(1171,9335169515515353694236),(1172,8633787858466026315806),(1173,13892722831),(1174,819742001720664094),(1175,1693488165703065656),(1176,203417369329699),(1177,13651153631026661310514),(1178,117570803266390011985125382),(1179,517946396431958042),(1180,1139539913106604205),(1181,138554371612844),(1182,199027308986435),(1183,8043708259925788049435),(1184,119857371365409),(1185,1040445877024571527),(1186,247715573772009497),(1187,8117414156033902870561),(1188,1711436585058926652),(1189,1116992773749678110),(1190,128653464518689),(1191,113812742193233),(1192,11806479223651947700256),(1193,981871586695659553),(1194,96218407854095),(1195,792356586586802898517040226336),(1196,1693419988063002680),(1197,14026547232),(1198,563003285909757984),(1199,8929215044004330725581),(1200,94904587999884968685109298),(1201,10552181678238582693913),(1202,990912328639144095),(1204,1630371791766306890),(1208,1414199006430904346),(1209,129207784136843),(1210,1058466322848465038),(1219,13651108582383788974135),(1220,9335079442422691348680),(1227,139104060407989),(1228,11585073225236054728730),(1234,1058466323049865370),(1237,1094495120404332698),(1238,3449191),(1239,1040449725315760270),(1241,15302631633),(1242,968389382498336903),(1245,1139547061408858332),(1252,1094498968963555482),(1253,1058466322915647686),(1254,118211594494102),(1259,120410617782426),(1265,563003285842837578),(1266,1441220603993653277),(1274,1040449725517127830),(1275,16617114724944771795730637837180223498),(1279,1139539913509396685),(1280,1139539913509298381),(1281,222108060123170),(1282,76473745623141674552754376),(1283,1657384043413250121),(1290,1612355193965133894),(1293,1657384043480358991),(1318,299616854830487293131156373538),(1319,12175256455500821782571),(1325,136904500240588),(1328,1139544311555875029),(1332,1135036313882042570),(1337,9298217483321558556876),(1338,8412701696994047139994),(1347,1139544861848600780),(1355,623996742166823858302160109778),(1358,1139536064882999453),(1361,1094504467595583690),(1364,1026942225773822109),(1366,127008761258150),(1369,1135043461982617789),(1371,777500098112323837167787278395),(1375,9298217483320551882939),(1385,1044962122311319758),(1386,136904500150425),(1387,1441220604195176480),(1388,990912328638898323),(1389,215511124467718),(1398,130306826453197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c0ad849905dd 0x123c345851f014a 0x141c29385b111b2 0x20cc3be8a030f9e) (w 0xb2e15a874e814b 0x127c05284bd0536 0x1ec291820b1332 0x1f7c3be82990a4e)) (q (w 0xf9423785b91066 0x141c46c829710fe 0x1e72052c7cf1086 0x1f3c05285550596) (w 0x64c0cb84ec814b 0x146c28e83b28533 0xb0615682c08537 0x189a165c2fb0ee5))) (q (q (w 0x12d42588445073e 0xbbe24188c10736 0x46c24980a10855 0xe0a187c483112e) (w 0x10f4193844307ce 0x21ac21c43838882 0x19042e783270cce 0xe0e1c1811102c6)) (q (w 0x92a160c2c10f35 0x1814068849304ea 0x974448438588de 0xe7e1d183a08737) (w 0xe861dd80d91111 0x33443f822f1121 0x20c1cb40cd8b62 0x11ea117c34705fe)))) (q (q (q (w 0x9d421843b38a6e 0x9e21ddc4931122 0x119c1d8843f064e 0x151443f427991da) (w 0xfd41f5853e87cf 0x8b6354822c87eb 0x167c2e184250319 0xb02211c5450416)) (q (w 0x111c3b344258d76 0xad445c4459888a 0xb0223dc6fd0e12 0x1a5c16044bd8e96) (w 0x13a62a082c089af 0xf2292c5ff04f5 0x22ec160453781c2 0x155600083ee8a83))) (q (q (w 0x18a22ffc67d0581 0x25c2313c4db057e 0x46c1d046378242 0x82c12c89608743) (w 0xd2455488c28c83 0xf461e882c08c93 0xb0210bc2170581 0x14fc160453d8a7a)) (q (w 0x128625082c08a7f 0x127a147c523051d 0x14d4160449f8a46 0xf7629183dc8a6b) (w 0xb022adc55b0581 0xf3c16043cd879a 0xf5e1eb82c0879f 0xb021eac3d50581))))) (q (q (q (q (w 0x26ac160421d843a 0x129629184a48cfb 0xb02040c5230101 0xc1416046979392) (w 0xfbe1f782c0860b 0xb02354ca970581 0x21b416046bb94c2 0x1d2e48382c08dfb)) (q (w 0xb023b9caa30581 0x2adc16043298652 0xf6e29183da8f37 0xb023cec5231375) (w 0x123416040e781ce 0x1a6e291869a891b 0xb02409c8f70581 0x69c16046b18d62))) (q (q (w 0x19ee33d82c0834f 0xb02336c66d0581 0x129c160486b9216 0x195632a82c0894f) (w 0xb023aac7550581 0x10d416047918f22 0xdce1b982c0886b 0xb023c9c7930581)) (q (w 0x1274160406180c2 0xf661ec82c0893b 0xb02110c2210581 0x247c16042dd85ba) (w 0xcbe19782c090db 0xb02444c52311d1 0x14c4160421b8436 0x22e629188fe8a63)))) (q (q (q (w 0xb022ebc5d70581 0x226416040018002 0x17f62fe82c09133 0xb022fac5f50581) (w 0x22ac16042cd859a 0x1b4636882c09157 0x20c245dc52312bd 0x148c33f48318a46)) (q (w 0x15862b082c08cff 0xb0241cc8390581 0x7cc160457d8afa 0x1a0e34182c083e7) (w 0xb020e7c1cf0581 0x148c13f45638ac6 0xd361a682c084ff 0xb02456c8ad0581))) (q (q (w 0x221c160488f911e 0x107620e82c0910f 0xb023c5c78b0581 0x148c29644818902) (w 0x122624482c08a5b 0xb02291c5230be1 0xc4c160453b8a76 0xbde17b82c08627)) (q (w 0xb021fac3f50581 0x126448242c18aaa 0x6f43e44555891e 0x5140a845f18f96) (w 0x135427a40a98152 0x13d6031894e82a3 0x12d414984450c55 0x1ef2461c8910962)))))) (q (q (q (q (q (w 0x23de3e188e98cbe 0x10ba0b3c06702cd 0x6fc26748ff859e 0x19341ca49058606) (w 0x197c3d286df05fa 0x99422a464d8732 0x1edc44884b50962 0xa543d187570f5a)) (q (w 0x115638d81850f42 0x224425882630c55 0xa543d187570f5a 0x1c6c3d08451030a) (w 0x27422a84150dfe 0x1eac38d8185096a 0x11560c2865684c7 0x1e9232bc2d1117d))) (q (q (w 0x1e1c06f48bf8cbe 0x2814169851907b6 0x127c3d988bb0f5e 0x18aa06fc48f0d16) (w 0x1edc0b7890784ca 0x1e9445d891b01be 0x1d5c3d682850e2e 0x110c13187af0f46)) (q (w 0x1c6c22587a908a2 0x37e38d818508ae 0xb5c1a0846307b5 0x1c6c0c284b484c7) (w 0x1eaa06fc7ab01be 0x37c3dc871b08aa 0x114647f87b681bf 0x18aa086c35b0219)))) (q (q (q (w 0x15dc2b882650a8e 0x1edc3d187570f5a 0x11b433388770d5e 0x21dc28f87ab0e6e) (w 0x1cdc3d5846d0cce 0x5ce2da817286b7 0x23ba22ac2010a7d 0x89433c4457859e)) (q (w 0x2262112c1730e6e 0x11242f645778682 0x229407987388b6b 0x20162ea880490ef) (w 0x219a08bc1171011 0x237c124486784be 0x1d3439b42498496 0x1ada45dc7a10f52))) (q (q (w 0x60a323c0070c8e 0x21bc22b46b78e6a 0x21943d784630902 0x5cc22183150cd6) (w 0x175c058879288af 0x8ea058c6b109ae 0x296c3db87ab059e 0x19542a1817310de)) (q (w 0x110c4eb82550f5e 0x211a11dc3d1087a 0x1edc39b8173059e 0x4443d580c91156) (w 0x50433d80ef12ca 0x102c3d780b1087a 0x1f3427146b187a2 0x44439b86b10f72))))) (q (q (q (q (w 0x216421e89650e36 0xf4420580c902e6 0x138e3d780b10f56 0x1ebc1e889d714b5) (w 0x9404886de8d63 0x58c06480630816 0x173c39b817302c2 0xdc418a8667027a)) (q (w 0x50423a867b06d2 0xc143588111026e 0x1ebc05883d102e6 0x1ec2012c74b0886) (w 0x1edc43284cd10f2 0x22ac335832305f2 0x1eac012831511fa 0x5cc0a0867b005a))) (q (q (w 0x150c3d780b107a2 0x8ea012c4430caa 0xb401784cd08ae 0x1eac3d7879306e6) (w 0xf443a586b1060a 0x196c323823a805b 0x275c0168759055a 0x2c426b821d07a2)) (q (w 0x96012874b0f5e 0xb63d286c90f55 0x50416d867b05fe 0x226421e84e3064e) (w 0x1ebc0b980b1004a 0xb6c016402587a2 0xf440b9840b136a 0x1e9209bc899064e)))) (q (q (q (w 0x22641a3813d8e2e 0x5842e786670f56 0x3240b980f70e6e 0xf4421e8111026e) (w 0x9544a1813c8283 0x199c42d83990282 0x1cdc0b085cf0f56 0xc4c09b80c901ee)) (q (w 0x10f4088802502e6 0xcec016402587a2 0xb6c18c83f305b2 0x2bc05a840b0a7e) (w 0xc9c02b80250eb2 0x1ebc0b98899087a 0x150c22a402587a2 0x110c0b984b4805b))) (q (q (w 0x12c2012c0250f56 0x256a07bc3a302e6 0x1d6209bc7ab02e6 0x1b7c09b88e715b2) (w 0x1ebc16c83e90c92 0x1eac25a844301be 0x76419a413d82e6 0x1ec43c3855509d6)) (q (w 0xfa442c87a1027a 0x141c21080df05b2 0x110c3d7891b0f66 0x1d9c31885910d0e) (w 0x12d41ae844f074e 0x1eac1bb81730962 0x13aa09ec7a30f5a 0x1ec43c38555149e))))))) (q (q (q (q (q (q (w 0x1d9c31885070f66 0x1e8c3d6830b0a32 0x4f424f87b30f4a 0x12c41ae87a51236) (w 0x113c3d785910d0e 0x1eac36687a9096a 0x5cc25883a302e6 0x127c2f0413d8f56)) (q (w 0x1cdc16d80768283 0x246c3d480d30392 0x4dc36f814101a7 0x1bfc52d803d0886) (w 0x1e943dc87af15aa 0x11c4479813d121e 0x5cc3d584b50962 0xf409b80d28283))) (q (q (w 0x1ebc56a86ff14b6 0x11c4479890f0f4a 0x34e0b987ab0962 0x8761da83e509dd) (w 0x116c31283b90459 0x1b7c0698787043a 0x51c3d187ad074e 0x12c425a835d01be)) (q (w 0x11c435087ab02e6 0x1ebc52d803d0ade 0xb82069c141027a 0x8a418e413d8622) (w 0x18ec217852f0ae2 0x1e1c10e813d08b6 0x1e8c3ab87ad0f62 0x12d41ae80df028e)))) (q (q (q (w 0x21943d581730962 0x1edc23886a1135a 0xc4438283e6827b 0x1d5c3d6863b0ae2) (w 0x5063db87ab0f46 0x1eca10ec3b90929 0x1b343d4891b0282 0x12c425a87a50f5e)) (q (w 0x11c443287ab02e6 0x147c2b8414181a6 0x1e8c3d6845b07ca 0xd742388865028e) (w 0x12d406f84b1074e 0x8a60b987ab0f6e 0x8a422c85f90439 0x12d43d187ad007a))) (q (q (w 0x12c41d3847111e6 0x1162114c7ab02e6 0x1ea4067811f0b42 0x1cdc48d842d02c6) (w 0x1bfc24f809900c6 0x232c326839500ee 0x50411482fd10de 0x34c2db83a70dbe)) (q (w 0x12d424184b1026e 0x1e8c3ab87ad0972 0x1e943d587af02e6 0x1d5c3d6890680ef) (w 0x1edc22284b10f46 0x5cc3d584b501a6 0xc4452641378f52 0x1eb409b8629113a))))) (q (q (q (q (w 0x111c25887a30eae 0x1eac25a80d30f6e 0x116a09bc7a902e6 0xb3c4ac86290622) (w 0x51c3d187ad08a2 0xd74238886501be 0x5cc3d584b50962 0x246c09e40df8f6e)) (q (w 0x10843d7837700ee 0xf445f80d3026e 0x5cc3d587af10de 0x4dc21080d301be) (w 0xcec43186de80ef 0x1e14069c0f70f4a 0x1efa06fc7ab00ee 0x8406c8767126a))) (q (q (w 0x1d342228121061a 0x37c3d48913021a 0x164425888f3122a 0x1eb401e84b508e2) (w 0x1eac0b987a30eae 0x1e8439b807706ae 0x22f43d940218206 0xa0421586a70a56)) (q (w 0x10402186df0f4a 0x2454466812100ca 0x5cc3a680630b22 0x16bc177844c81bf) (w 0x19e406780cb01be 0x1e8c3ab87ad0e9a 0x1cdc03b87ab02e6 0x105437f81030f42)))) (q (q (q (w 0x34c3d440218042 0x1e1403b87ab0042 0x863c282b506b6 0x5cc3d2865f0f55) (w 0x6242c2818c80ef 0x32e10583b90b86 0x1eba067c5070aa9 0x15142c540d38562)) (q (w 0x3de23382a681bf 0x180a081c2570c25 0xac40d788390172 0x97c0b7413780f6) (w 0x240c07b88f0827b 0x1d1a07bc1ad035e 0x5bc40d4141856a 0x6a40d783cb106a))) (q (q (w 0x9ba0c4c1ad0482 0x34c1208189082a 0x1972069c7fd0282 0x110c15a876f01c2) (w 0x6b40d781a911e2 0xac43d781411036 0x34c07b880d026e 0x50403d40d380f6)) (q (w 0x2b5c2ab810281ef 0xa5c03587af01ee 0x11b430880d30f06 0x6bc0d481ad0f8e) (w 0x234a069c07b055a 0x15c0a640f78c5e 0x21d4241404d809a 0x4de0c786c08207)))))) (q (q (q (q (q (w 0x221401f81190899 0x1a1c249842d090e 0x164434886d90ca6 0x1ec15681e30906) (w 0x2cc07f80150192 0xc9c3fd839906ee 0x3fc013802f072e 0x207a0a0c06b0166)) (q (w 0x3240f181410de2 0xbc4ba803d0762 0x3fc3fd8399004e 0x227a013c06b0166) (w 0x3fc3fd802707d2 0x1884069806b0166 0xbe12f83ba804f 0x1360ba804d0339))) (q (q (w 0x1264238820b0f3d 0x2ce33786330eba 0x9e39a8405004d 0x34c203840f1135) (w 0xb5c1a083da81ff 0x62606982d88283 0x21ba0d4c0d310a1 0x34c4d941ad81a6)) (q (w 0x8a606988fc835f 0x226a116c0d3047d 0x34c354423b81a6 0x460698010847f) (w 0x296a005c0d30015 0x34c502426f81a6 0xa9e06983288503 0x2b5216cc0d31551)))) (q (q (q (w 0x34c07342e181a6 0xbbe0698a9c81cf 0x4e217cc0d3067d 0x34c20d413981a6) (w 0xc16069898885ff 0xbaa188c0d30cd9 0x34c34642eb81a6 0xc8e0698792863b)) (q (w 0x3a194c0d30939 0x34c53a400f81a6 0xcfe06985fc866b 0x227a166c0d30599) (w 0x34c17d435b81a6 0xdc6069856685f7 0x73a146c0d30519 0x34c34441cf81a6))) (q (q (w 0xf2e0698538876b 0x12021edc0d30839 0x34c16543e781a6 0x101606984888597) (w 0x2232203c0d31235 0x34c058441b81a6 0x34e07684ea8163 0x1b9444883e505d1)) (q (w 0xec42a042e990fe 0x10c4329820107fa 0x1eaa06ac0d50906 0x1c2418c80d50e0e) (w 0xfc417087f90312 0xdbc3c8825704de 0x1d0a18cc0610eaa 0x3841a9807b010a))))) (q (q (q (q (w 0x87c218800d01d6 0x150410082510f56 0x1d2c1f582570986 0x6243fc83db022e) (w 0x137c0d5826f05de 0x110c3e188090632 0x216030875506de 0xd74082809b020d)) (q (w 0x1f5407084868137 0x45e15a873a820b 0x94616382c9130d 0xc6616382c50b75) (w 0x5fc3ec4353822e 0x9421f5c73b06df 0x3e418c4251905a 0x1e221f8c7d701f3))) (q (q (w 0x225c18c441d855a 0x1eec05883f08633 0x1e241208255055a 0x6241df86e287e3) (w 0x1e24057840b05e2 0xf544d283d507e2 0x1eec07c87d70ebe 0x183a223c3f1083a)) (q (w 0xf44576816d045e 0x3e43eb8407088e 0x1e241f8841d0f76 0x1e2207cc789022e) (w 0x384081416d856a 0x3e43ea816d0e76 0x1eea07cc2c70586 0x3e40b6c41d04a2)))) (q (q (q (w 0x416082811681f3 0x123c31e884d0fb1 0x3e43e982c50586 0x1e2c1eb89a481f3) (w 0x1c7c1488586822f 0x1cec1b781770aae 0x9463c4825f056a 0xfac3ec851d0bd9)) (q (w 0x1f7c1f782b50886 0x1a2c49e850504a2 0x1eec237848f0c32 0x1cea128c789083a) (w 0xad424187bb0632 0x2c408242b5855a 0x225c32983530fae 0xab43dd84a10906))) (q (q (w 0x9043c480f902da 0x94415a87d681f3 0x123c34589690fc2 0xb140b680f90fb6) (w 0x1e8a07cc7890592 0x3e63c480f90562 0x235a082c45f0501 0xdac55f416d835e)) (q (w 0x15f2128c4a10ee6 0xd2c25342b5879e 0x157427280310332 0xc62508517034a) (w 0x666032811f02c5 0xb0e1f984690b35 0xb1638489450e85 0x29cc1a388e110a9)))))))) (q (q (q (q (q (q (q (w 0x9861e38260858f 0x50e21f861b0285 0x19f2164c6bb0311 0x1b1c1fe4319868e) (w 0xd4e24685f48697 0xb6c17e86730079 0x6060c0873286df 0xf9a1e7c92f0a79)) (q (w 0xfae25083d793fe 0x714073857b034d 0xc0c44386fd084a 0x6ec00740e78942) (w 0x15e20d3c8a90aca 0x219413d84771246 0x199c33585b91222 0x12c41141bb8ce2))) (q (q (w 0xa440dd82850baa 0x75c04881e50512 0xb44454404b8c46 0x5d40fd804a8123) (w 0x3c0ea81d3021e 0x1b4426980910aca 0x2ac16d8543034e 0x102c1978201042e)) (q (w 0xf54456821b09d2 0xd8c160819b0cae 0xd8419e8367068a 0x188c2868773064e) (w 0x12841f583e705a2 0x123411f404b81ce 0x1ea048c4a107aa 0x2440cd80ab83ce)))) (q (q (q (w 0x12841f3862301ce 0xf9c05586228123 0x6940f540ab8942 0x1b4410b81f9038e) (w 0x22b410d853b09d2 0x244055819b07aa 0x12841f3862301ce 0x32409c404b8096)) (q (w 0x2ae26c85708123 0x1dc2087c2a503ed 0x69e0c881970982 0x5820ddc0f913ed) (w 0x26ba0e3c24b11f2 0x105446541d388e6 0x796270890483ab 0x101c44a836901f5))) (q (q (w 0x2bc26b85ff04aa 0x12c2057c0b7016a 0x16b205ac68f06fa 0x183412784b3036a) (w 0x272a0f5c0f901c2 0x192a0fbc3cb0fba 0x5ee12e80d102f6 0x1dfa05ac0b50859)) (q (w 0x60210bc7190ba2 0x3e4002418184ba 0x86e07c85ac800b 0xc92144c0f90b5d) (w 0x3e43b342c181f2 0xcbe07c85dc864b 0x169219ec0f90b41 0x3e41c6434581f2))))) (q (q (q (q (w 0xde607c837886c3 0xf121bec0f91169 0x3e4462438d81f2 0x57e07c815e878b) (w 0x8420a9c0f902a5 0x3e4094421181f2 0xe9607c83a48253 0x1d92019c0f90065)) (q (w 0x3e420043d581f2 0xe7607c839c87d7 0x18aa1f8c0f90899 0x3e438243f381f2) (w 0x107607c85248803 0x2352223c0f908b1 0x3e4461444d81f2 0x26e07c809a88a3))) (q (q (w 0xb644e802d0861 0x1a1207cc1570229 0x44c044411582f2 0x265c0e5859882f3) (w 0xc1411483c7051a 0x15409a82ad10a6 0x1c1a489af00d6 0x1eb41ea41cb80fe)) (q (w 0x81c106873702e6 0x17c430b85c3032a 0xbec0ff82db0366 0xa7c08885c1094a) (w 0x1ac02a82ad0396 0x4ec03f8349135e 0x4ac10f428d826a 0x95423a84ff07ea)))) (q (q (q (w 0xa3444c80b106d2 0x3402a81350396 0xd244d782ad0726 0xd2417f806b00fe) (w 0x6bc1a8412b80fe 0x157c25141cb87d2 0xec436c86df01c2 0x6241ad83690872)) (q (w 0x170416d88530396 0x4ac035803d0726 0x674088834900fe 0x7fa09dc1350276) (w 0x4ec17d82dd098e 0xd2403f85a30b82 0xbfc095800700aa 0x1afa02ac34900fe))) (q (q (w 0x1fe0fb82870732 0x160a02ac05500f5 0x1540cf8055121a 0x5fc3a8412b8c36) (w 0x10f20e5c8250277 0x20c17c41f787a2 0xc341ae86c68107 0x15d4294824a83ff)) (q (w 0xcc4359421f84be 0x2f410282328497 0x176414982650aa6 0x6dc2f38345065e) (w 0x9ec022827c817b 0x185c1228492836f 0x8ce09c8282840b 0x1d34146c0410bb5)))))) (q (q (q (q (q (w 0x26a14fc259126e 0xc541428017023e 0x230408381610ab2 0x3440be85c50b6e) (w 0x26e19e85a8802f 0x41e42a83470255 0x10d20b0c73503c5 0x5fc39c417d8942)) (q (w 0x1741528154855b 0xbe62e1817280bb 0x185217dc3a30705 0x166440141e783ce) (w 0x3440e3432f8886 0xd2602083f08663 0xd4625584ad1435 0x15b4033834501c9))) (q (q (w 0x2692072c19904e2 0x1ea1c1c3d30262 0x174008406d80da 0x82c0c640118186) (w 0x3fe07f813880bb 0x15da0c6c37d1405 0xdb404643c785b2 0x23ec40e43e9812a)) (q (w 0xab615687c287eb 0x6740f18035012d 0x60c39a8175035a 0xd40c140978e6a) (w 0xfa201ac73502c2 0x6b401a81750056 0xae39a81e30306 0x10d639a86610305)))) (q (q (q (w 0x52422ac2bf0bbd 0x115e39a8183082a 0x22c42f832d12a5 0xa427284cd092e) (w 0xaa41f481a500c6 0x5344a680c50a0e 0x5d41ee81450096 0xc7c0ce80350732)) (q (w 0xd6c45b836d082a 0x1c0e581e3081e 0xdac2c9845707ea 0x10d40048097035e) (w 0x60c07781ad0056 0x4bc27740298e6a 0xfd401488990a8a 0xec42c981cb08ae))) (q (q (w 0x5240d7802b086a 0x6b41b581a9082a 0x1cd404b8183081e 0x134c236838a8053) (w 0x10540a481bf099a 0x102c29a87350306 0x2c2c583f50606 0x8f4559828f054a)) (q (w 0x3bc0ce80290a86 0x60c20784150292 0xf0a014c09d0e6a 0x25341968483112e) (w 0x102c1d883dd04a2 0x250422a83f50606 0x3bc00485990cb2 0xdac0d484150292))))) (q (q (q (q (w 0x78c207835b116e 0xdb40ba81af0052 0x60c0ce8097035a 0x174491402b8e6a) (w 0x10d40e283b102e6 0xfd42698303099e 0x10bc2a284550ae2 0x166c23681cb0d5e)) (q (w 0xac05488990102 0xdac0148155018a 0x6b40a481a906da 0x6740d78415081e) (w 0x1c39a80970306 0x4c421d402982ea 0x1e5407b402b87a6 0xd60ce80290056))) (q (q (w 0xd402ec4650359 0x72a01ac19d0306 0x6741e9813110fa 0x62401c808c8103) (w 0x14c1a180c70117 0x3dc233805b009a 0xa40ba80810396 0xd40f1819d0306)) (q (w 0xd0c39f808a809b 0x60c0ba805b00a6 0x7c2029c1e3033a 0x2ec02e814f046e) (w 0x14c07b80c307a6 0x6740c1802902ea 0x4c407b40538b02 0xd40268053026a)))) (q (q (q (w 0xd639a8029033a 0x622026c35b0725 0x2944254053939a 0x170c15d81e080bb) (w 0xdb445983dc8103 0xeca045c2d706d2 0x22dc01a89410732 0x10ba046c73505b6)) (q (w 0x12c3ce81cb057e 0xdac0a4808d129a 0x3c40d781ad082a 0xa418387350306) (w 0x31c09b408d862e 0x22c05b83dc812f 0x1a8440083808117 0x120c23889370c7e))) (q (q (w 0x82c0d681e903ae 0x15ac14584970942 0x2340b983b3129a 0xa416d8317060e) (w 0x250415681830732 0x23639a88b7006a 0x1a2c4a682990899 0x12bc2a8854f0a36)) (q (w 0x18a424786270096 0x52412f8423113a 0x29614b8183082a 0x294054c06b02e5) (w 0x25040e5845507ea 0x2de0c184150292 0x2ee0a4845507e9 0x8b2062c183082a))))))) (q (q (q (q (q (q (w 0x2dc06285930a6a 0x6740ba840b0116 0x103c0d784150826 0x60c0d6836b06ae) (w 0x53402783ac8117 0x22c08580e90212 0xab40ce803502ea 0x6b41b681af011a)) (q (w 0x6b2027c7350306 0x1cd40c181e30752 0x1cd405d404f809e 0x1cd420a81828117) (w 0x2940b9408b8116 0xd5c03d81cb0562 0xbbc0c482ad1282 0x103c0748735006a))) (q (q (w 0xf84316408d8116 0x1a1c19c842b09d6 0x14142418591112e 0x25341aa832d06ea) (w 0x26400684b90f16 0x26645b89410222 0x26403d82b105f1 0x4440438291055a)) (q (w 0x23402f814d02aa 0x5d41fc84130312 0x103c0278735006a 0x1cd40f180c30116) (w 0x3da01ac735033a 0x78c014803500da 0x3dc02d80930e6a 0x5d401a819d03c6)))) (q (q (q (w 0x60c02787350052 0x1c0a014c09d0e6a 0xa420a869d0cbe 0x13e28683ee806b) (w 0x113202dc2eb0815 0x107a036c54f0a12 0x15c403683a70d5a 0x18a434986af04b6)) (q (w 0xc04176406d88da 0x2532003c00711ce 0x740de40878e6a 0x82c127408b8036) (w 0x26605f807a811b 0x1c9a052c2970735 0x87c1fe40b788ce 0x2fe43285b311e6))) (q (q (w 0x7401f835d0695 0x10b425a8653061a 0x2024241868f0926 0x4343b4880b0a46) (w 0x1fa43b081fe8187 0x7405a84b50962 0xff4249842d007e 0x1a3c062c4830ca6)) (q (w 0x1f9c06283fe818f 0x31624188f50ca6 0x3143f680b51039 0x3c600e83f0818b) (w 0xc3410e85f9088d 0x12d425886530392 0x190c19241098906 0x6e410d85e88217))))) (q (q (q (q (w 0x4de4348808825f 0xd643df85fb02c5 0x51624188970b6e 0x1d4c0a6c2b90c81) (w 0x55630285b9029f 0x53a046c0e10119 0x20643e187ab01c2 0x11bc3028591119a)) (q (w 0x1d3c4a5816e829f 0x82c15e827a8353 0x18440a68ad6835f 0x6f62c888cd08da) (w 0x205c3dc88610fa1 0x72608487aa837f 0x14b40e480e10219 0x72601e85910d3e))) (q (q (w 0x1c6a005c00b0b7d 0x38436d87ab022a 0x3e607c82830926 0x1ec43d683a50f6d) (w 0x7c614b82e883d3 0x206441281ff903e 0x7c4408421d8eda 0x200c14b86e4843f)) (q (w 0x200c4ae423d8396 0x124a12dc75104a3 0x7c43d9427b81c2 0xa2e3d687570f42) (w 0x922147c0e100ed 0x1b4c41942498b1e 0x1c6c08a87a88533 0x19143e541158f56)))) (q (q (q (w 0xdec30442a98f86 0x2b6c12642b98c0e 0xae43b685d5068a 0x384367816700ca) (w 0x11bc302812102e6 0x16dc2c889150742 0xa42a584830ca6 0xb74311834e8573)) (q (w 0x22410081d707b2 0x12c14142bb8c6e 0x24215ec0c901c2 0x7641f5409180c6) (w 0x19e43a6893701ba 0x1ef449f87ef0f4a 0xbae0ab87e90ec2 0x24633c80910e99))) (q (q (w 0x16a2176c6cd0f55 0xa4c02082f982be 0x12443a686790607 0x1df43db820b0c2e) (w 0x5ba183c1211066 0x197c3f983178f4e 0x1941f5433980d6 0xd1606e874d0687)) (q (w 0x1db440c820b038e 0xce43f387ab0baa 0x71e03588f70242 0xd2e3f2865f1011) (w 0x5bc3e141c7838e 0x2441a7c7cf1246 0x71c1bb84b90392 0x4f43d4409180d6)))))) (q (q (q (q (q (w 0x1ac04888151012 0x5cc07080808123 0x55c156813700d6 0x244014817f0a96) (w 0x1d3403180fe8123 0xd5632f87c2838f 0x1eac448815f0791 0x197c3b688190baa)) (q (w 0xd543a6867900ca 0xc5c3f3435780d6 0xd2c03583570fe6 0xe9c222844c8697) (w 0x74c00680fc86af 0x1e4003813901fe 0x36035834e800f 0x1bcc07ec3bf07cd))) (q (q (w 0x3fe048834b00f6 0x182c414818f0835 0x1b3408a80c90f72 0xb3c12f82570cf2) (w 0x97c3ac878b0baa 0x237407f800d00d6 0x244250834b0b9a 0x74e0b787aa822b)) (q (w 0x8043688865079d 0x21842e381b30ba6 0x12840e982bd03de 0x1ea0f7c2830242) (w 0x3fc46581ef022a 0xd2c04884a1001a 0x38411940ff80d6 0x1d3433c80630192)))) (q (q (q (w 0x71c16741158f6e 0x1ec00386ea838f 0x55c17e81c702de 0x12c41ac8356800f) (w 0x9943d68757096a 0x5be090825f0baa 0x5bc0e980e10cf1 0xd2c08a80070506)) (q (w 0x1e00680ff00d6 0x1b6c37480790271 0x97c1dd807b0192 0x1c3e088150f52) (w 0xbda003c34b00d6 0x22941ec81b30012 0x11bc21886050402 0x38404884a10baa))) (q (q (w 0x1c014854b02e6 0x11740d8815a8013 0xa241f086750cc6 0x1e3415c80650436) (w 0x3ac1d086cf02ce 0xab409b876d129a 0x3840ce8147116e 0x11bc450854b02e6)) (q (w 0x1a1c24188970ca6 0x12e401481570b22 0x5fc03580090122 0x1c0ab8941000e) (w 0x78c07e807a8013 0x1c004809102ae 0x22f424b84e881fb 0x12140ec83330762))))) (q (q (q (q (w 0x6c241889707e2 0x18141008209114a 0x2534367846f0862 0x250409b876d0baa) (w 0x3840bf8157055a 0x3f4014854b02e6 0x1c004837700d6 0x86c2f740078122)) (q (w 0xa4c124400983ba 0x82c07ec5570123 0x1ac07fc7ab0baa 0x11b423786110c0a) (w 0xce43b688191046 0xfaa08ac4b911ee 0x10b40b3c06500ce 0xa0c14780b482df))) (q (q (w 0x1284003806b0162 0xaf40b740b5822a 0x1db440c806b0f56 0x2d608a8355016a) (w 0x4fc368897306e5 0x12c07384d704a6 0x4f43d240e78942 0x2d43f987e700d6)) (q (w 0x2fe07080be816b 0x1ea08ac4430969 0x45409581b18ca2 0x233c39341c7868e) (w 0xa0c070876b0c96 0x1ec328812b02da 0x1f0c3d585d50416 0x2d41a3806b038e)))) (q (q (q (w 0x45c0cd416d800e 0x128416e82cb11ba 0x2d41a3805502da 0x38401740b5800e) (w 0xc40d28564805f 0x7142128aad0aba 0x39c340877b0682 0xc615884a10a62)) (q (w 0x119c18580330395 0xce0ce844305b2 0x5cc2ea80e103c1 0xa4156854b00d6) (w 0x2d4073c15702fe 0xbcc1d5838e822f 0x119c219823e82db 0x696250819d08c2))) (q (q (w 0xc625083d70061 0xb6c15b81c30459 0xa3c0be83b10206 0x1e5c40988d30062) (w 0x6742a58007034a 0x2d4014817f02ae 0x4aa018c1170942 0xb2c0b6865105b2)) (q (w 0x45c2508031068e 0x1c0ab819d03c6 0x82c3bf4031816a 0x2d63e787b70e5a) (w 0x45e1af87f70245 0x1e943bb820b0121 0x197c3f487610f4e 0x24625c84710b66))))))))) (q (q (q (q (q (q (q (q (w 0x2443b6881901fd 0x18442d984bb11ee 0x12e4035846d08e2 0x444245409181ce) (w 0x48e07084a301ff 0x120c2db88230f6e 0x5f61ef83f282db 0x11b43578299076a)) (q (w 0x99436f892b0962 0x2fc0d2c75703a6 0x82c30640bf88e2 0x5b405f87ab0baa) (w 0x11c42d9806b069e 0x127c00388cb0506 0x24607380910062 0x44c14a820502ed))) (q (q (w 0x12ea05fc46d0c22 0x1eda073c1570292 0xc4c3da416d817e 0x204c088866510b6) (w 0x32402a846711da 0xa0a0bbc3d113ea 0x120c0bb85b70246 0x39c0b6872d00ba)) (q (w 0x1f3c411806b0f6e 0x24401881570292 0x3740b240e7800e 0x59609e80248247) (w 0x594141802f00ed 0x39c0488007001a 0x125c125416580d6 0xa4c50180b10436)))) (q (q (q (w 0x37406b82830d0e 0x5bc01785911122 0x20643f387ab0baa 0x59440f87c30eda) (w 0x39c0488031000e 0xb9c0dc416580d6 0x120c32985a90bca 0x10c42d98203114a)) (q (w 0x1db440c85d508e2 0x22dc0bf817301c2 0x594014854b055a 0x59625c815700d6) (w 0xb207fc0ff0925 0xf4412f89f50192 0xbc141402d804a 0x1ac0d2402d805a))) (q (q (w 0x4f4073800702ca 0xb43d5402f81ce 0x1ac0b2802f0f86 0xb6003809101ce) (w 0x125c2b0832701a5 0x6cc268835b072e 0x93418088e700ea 0x8042d9868711a6)) (q (w 0x10c423885911026 0x1db440c85d50066 0x25340bf817301c2 0x152c156819d03c6) (w 0x154035802d0052 0x24401880e702ca 0xed2003c157000e 0x97c02e402d80f2))))) (q (q (q (q (w 0xfc05183f0805f 0x246075880880eb 0x222069c29502f1 0xbac3f240e78222) (w 0x596472807a81d7 0x4440898927087d 0x44c13c872682db 0x1ac3db41738222)) (q (w 0x5e6035807682ef 0x16a20d2c3071029 0x55c49f815306a2 0x58c4aa89368373) (w 0x6cc0c8801f0372 0x155c2f983bb0526 0x82c03d81a504be 0x1a4c30881790482))) (q (q (w 0x16cc24185b708da 0x15242ed417988e2 0xac43d58573126e 0x208c3f3819900f6) (w 0x5e440481371032 0x120c2db846d0d5e 0x3640a24179800e 0x26020800881b3)) (q (w 0x1ac3db893701ae 0x2174090874d0032 0x16dc0ab877d102a 0x2ac0b541458906) (w 0x1244222852b0a52 0x10c02082130856 0x120c44b846d0d5e 0xcda0b5c471135a)))) (q (q (q (w 0x1a418785bd0c3e 0x6406c816b07e2 0x13543a6867906b2 0x1eb43ab87a90e46) (w 0x16a2034c0070f62 0x36609081531016 0x58c49b806302c9 0x6cc0c8801f01b2)) (q (w 0x155c2f983bb0526 0x1ac034820b04be 0x16dc2368611028a 0xddc23885b30906) (w 0x24dc2a4828c803f 0x1d3403587ab0ae6 0x202409b88191046 0x11b43578179003e))) (q (q (w 0x3600684e7000e 0x57c0a9806502c5 0x37444882930b52 0x1ac3db816f029a) (w 0x1f3c3be88330fe6 0x11bc2dc84830b6e 0x75c49b8176803f 0x7c1a3850302da)) (q (w 0x7e27384a50f9e 0x1484370839911c5 0x13e4282846d0d26 0x135447482cb068e) (w 0x3400f84a50f92 0xa4c4754065800e 0x5bc2ab85f301ba 0x209c3b887b10416)))))) (q (q (q (q (q (w 0x16cc23686110fda 0x197c18b406988e2 0x1c006801f00d6 0x1e408883ca828b) (w 0x57e3d886ef126e 0x41c03c84670dad 0x1354290839901f6 0x75c069806b02be)) (q (w 0xd1c27c85030a0a 0x11b434981450596 0x3400f84a500ca 0xe742904065800e) (w 0xa442cd85b10a0a 0x119c2a185490a8e 0x1eac40285730aae 0x1db43f3807b0562))) (q (q (w 0x7c40e84d51032 0x1abc3498611001a 0x1e6003806508da 0xe643938467020d) (w 0x14140eb852101a6 0x1e41a384f90a06 0x207423684d50d26 0x129400f80650f86)) (q (w 0x3aa006c00d000e 0x7e006806b0cbe 0x35c49b81d907e1 0x1edc090874d01ba) (w 0x1df440a884310ba 0x19624185b702ae 0xec193830f07e1 0x18c1bb8725072e)))) (q (q (q (w 0x285404582db00f3 0x1d5c3d487871176 0x26b40ab87b30f62 0x1ac1a7806508e2) (w 0x1c006801f06ee 0x1ac1a78065027a 0x7e006801f06ee 0xc3c19e83b70649)) (q (w 0x92c3c682df02b6 0x225c3f3809110be 0x1db440f88090906 0xb6c01180791032) (w 0x207450a874d02a2 0x207c3e1876d1046 0x7c3f88809026e 0x16443438471135a))) (q (q (w 0x2f200fc007001a 0x2854125815b0046 0x1e1c0a8847d07ee 0x199c3d987a50f5a) (w 0x1354427868708da 0x1a409e8471135a 0x164403588f70976 0x2a1a011c007001a)) (q (w 0x150c1d884390676 0x82c233852f0a66 0x210c3db80b50932 0x16e423886a1107a) (w 0x97c07e406588de 0x209c3b887b10416 0x11c42d9846d0c22 0x256c410807a80d3))))) (q (q (q (q (w 0x1b7c3c38a1505b6 0x1c23889ad00d2 0x1ac1a78065027a 0x7c003800d0046) (w 0x1ec47284f08047 0x19603187e706fe 0x1e63d584a30505 0x19403d82b100b6)) (q (w 0xb6c0d980c900c6 0x28540a8849302c6 0x1f0c411881d02e6 0x7c01187f1103e) (w 0x16dc4d686a10d0e 0x3424184710b22 0xc0c13f400d800e 0x19e403587b90aae))) (q (q (w 0x220c41b8781100e 0x11b43088157102e 0x11bc2dc84830b6e 0xe0c117875c803f) (w 0x37c3e4402380aa 0x1dea032c7cf0fa2 0x1a6c1658055045e 0x197c3fa801f0ffe)) (q (w 0x7e03284a51096 0x22e41981bd02ed 0x1ac2a2858b00d1 0x1c032801f0116) (w 0x1eaa00fc4e7001a 0xa5c03d88670562 0x2074412854509aa 0x1c00f87c31046)))) (q (q (q (w 0x4f43dc401f801a 0xf12034c84b00d6 0x334283808b940e 0x20f442189490123) (w 0x1af434988330efa 0xa6c2c440b588da 0x1a414b80b50a8a 0x1c032846d0d7a)) (q (w 0x1132032c01f001a 0xe1c055815b07c2 0x184435786870b3e 0x11b42c8829709de) (w 0x208c40e88250a8a 0x207c3e1876d1032 0x3400f80650fe2 0x10c10d400d800e))) (q (q (w 0x124c0b188bd0032 0x684106827504e6 0xa4c2d88a030d56 0x11c435084830b6e) (w 0x10e28a8596803f 0x185c04f820707a9 0x1f141d240658926 0x1c00687c90f9e)) (q (w 0x10e148804280d3 0x362034c0690f85 0x155c1dd829301ba 0x1844090876904be) (w 0x1ac39140ab88da 0x1a409088150156 0x1edc1f882868157 0x199400a807b0562))))))) (q (q (q (q (q (q (w 0x47436587f300aa 0x16dc193877d0232 0xa0c41184830c7e 0x1cb423381f71026) (w 0x44441e884b02da 0x23b439340158226 0x2f607083ba816b 0x7da069c5d50f56)) (q (w 0xac40f440d9822a 0xa0c24580e100f6 0x34055811101b2 0x1ac06940d9800e) (w 0x36405a83d10506 0x2ac08880690226 0xe9441f40b5801a 0x5405a8825106e))) (q (q (w 0x3400380ab00d2 0x1a649185de802b 0x1c3e487cf00d6 0xd6c48b81888157) (w 0x62435386f2816b 0x366064805b05e2 0x23c33285d70835 0xfc405a804d0076)) (q (w 0x103c031877d0106 0x1ec379818f0fe6 0xd0c3f980d904aa 0x1cb43888283081e) (w 0x38406b80dd00c6 0x1d3405f861d0192 0x205403587b70926 0x1c419877d1096)))) (q (q (q (w 0xee0558015001a 0x197c3f687e90749 0x1abc021881c8107 0x1eac23686110aae) (w 0x120c2db80790002 0x34003806b0106 0x2d2021c0150076 0x344353870d081e)) (q (w 0xb2203cc7b10dde 0x1e450a84971402 0x26b402d82db05e2 0x16dc0b1806308e2) (w 0x1e624980c90906 0xd9c1b1818f0159 0x1ca4386829106ca 0x3442ab835b009a))) (q (q (w 0x55c3d886ef017e 0xe92026c46d0c22 0xb6c0268a150952 0x26b4053805b0312) (w 0x1aec064806308e2 0xec006807904aa 0x58c24980430156 0x1c03584830b6e)) (q (w 0x128c0f4404d802a 0x54006804d0506 0x1c03584830b6e 0xfc40208490809b) (w 0x24843d580d7048e 0x3241bb805b05b6 0x1354427801900c6 0x124c24185b702c6))))) (q (q (q (q (w 0x16e40e8471135a 0x13402d80d30505 0x54003804300d6 0x1fd201dc03b0156) (w 0x1d343c088370686 0xe40c44043902e 0xd6c049809500be 0x1bd4207818f0086)) (q (w 0x344141872f0e26 0x1ac3dc81bf017e 0x124c03180190b6e 0xec40b874d0906) (w 0x1f2201cc0ab002a 0xee00387cf00d2 0x2264029834104a9 0x119c20783d10162))) (q (q (w 0x34439682830e22 0x3243db80bf01c2 0x13cc16180528087 0xc1414887990682) (w 0x2bc2ab82550452 0x940588323139a 0xe943d5404d87a2 0xa0c25188490f5a)) (q (w 0x55c01d8043009a 0x11b4308800d0072 0x16dc0b180630192 0x1c03584930906) (w 0xf1c0d6403b802a 0xf4405889cd04aa 0x34439782830e26 0x1f443dc80bf01c2)))) (q (q (q (w 0x1ac24980c90076 0xe400a800d000e 0xe61a08304802b 0x168c36f840506b5) (w 0x814448403b81f6 0xd8450140438f6e 0x47c0da8210809b 0x248c25188a50c1a)) (q (w 0x1c3e487c10f42 0x1b343e14053801a 0x255a02dc0150f82 0x1ea2034c7230242) (w 0x10400c83f101ca 0x58c1028195013e 0x1a424986170112 0xa5c56b82cf0202))) (q (q (w 0x120c2db83f900b6 0x1ac00a846d0c22 0x1f3c1c3805280b7 0x128c17687a880a7) (w 0x16c141805300d2 0x11c430885b70b66 0x54035846d0906 0x12bc256858880a7)) (q (w 0x10b4051812880b7 0x160423a81470862 0x1ef406487a10eb6 0x275c12a831904c2) (w 0xf44058832303ee 0x14c2108015000e 0x4440358923001a 0x10c405185aa80d3)))))) (q (q (q (q (q (w 0x1a414180e11122 0x1e843ad87c5001a 0x124c034c06b1246 0x2264232871c80f3) (w 0x6b43e1834104d2 0x95403c80d10e02 0x5400680070162 0x1ac49187a100a6)) (q (w 0x20e13d828280f3 0x1ac3d0806900f2 0x3bc074866480d3 0x1674088834d0646) (w 0x2fc4a8820504aa 0xa5c44880250162 0xba03cc46d0c22 0x23d403187f30796))) (q (q (w 0x20f43db80e1050e 0xa0c24185b70b02 0xa5c44882cf00f2 0x1c00a806b00d2) (w 0x99a044c00d00a6 0xb041d883c5061a 0x122c221815d087a 0x1d5c06983150962)) (q (w 0x44408e808912a2 0x194c2db86670c22 0x11b435e805b0906 0x224416780790506) (w 0x14c0358069052e 0x14e003800d002a 0x185c2498265041d 0x16c0298043040a)))) (q (q (q (w 0xa5c23688910d7a 0x3400a806b00d2 0x44403183ca801b 0x10e2518287002b) (w 0x55c00680070175 0x21f41d883fc801b 0x120c32980290a96 0x14e0ac811102ae)) (q (w 0x5ba034c1370589 0x12da03cc7ab068a 0x23dc03480710c3a 0x55c20a806b0042) (w 0x1ac0104069801a 0xa0c06180e10113 0x1e4404406980d2 0x1f0c3b688190fce))) (q (q (w 0x1a403584b100f3 0x1f042da87d080d3 0xa4442b8702811f 0x20c0008061082a) (w 0x1c439581210746 0x1054041409382e2 0x21414888570e12 0x20e11081370f56)) (q (w 0x1ac04180930961 0x1fd448e895c8107 0x132042c72b0746 0x19c091404d8712) (w 0xaa415e847e80cf 0x231c4808067009a 0x199c33486191142 0x1e8422483fb0ce2))))) (q (q (q (q (w 0x1f143ad87d10f7a 0x24e36687b8809b 0x19e406884150e25 0x3840b740958b6a) (w 0x1e0441b80950506 0x24c2da87f50b6a 0x1360418085009a 0x1f04405876902dd)) (q (w 0x21415e821e810b 0x202c3b4800d0ade 0x1f9440b87c10f52 0x340348083009a) (w 0xaf40ff404d80d6 0x202441287ab0cf2 0x1343e1876d1032 0x15bc034808300d6))) (q (q (w 0x13c137404d801a 0xa4c020809a8107 0x1e944cc893701ae 0x6432f87e90ec2) (w 0x16e433c874d0242 0x1c4258404188de 0x1ac47b8041010b 0x24e36687f48083)) (q (w 0x1ee441b87810685 0x19e43a686cd0032 0x404180938126 0xa0c1478678812b) (w 0x10404288e9012a 0x6fa042c06b001a 0x1b3424185b706a6 0x223c04940958506)))) (q (q (q (w 0x25447482550002 0x223c40b409384aa 0x5bc0f884430db6 0x1f943d488110bda) (w 0x24c3b4880b00e2 0x21412a804111d2 0x1ac026800d0ade 0x10fa020c06b00f2)) (q (w 0x1e040e0407194d2 0x1664289876280f3 0x57406240858356 0x20ac0de88448127) (w 0x67c0f28634812b 0x104401c826e813f 0x125c24f85330762 0x28e4ff826e8073))) (q (q (w 0x19c1a1837902c5 0x212053c4830b6e 0x142c3b18281054a 0x15a443840859146) (w 0x1c84233807b010a 0x82c01c80a30cbe 0x11c43508021017e 0x34020806b11ee)) (q (w 0x38406382828073 0x1ac01c82830042 0x2a1c57685928073 0x14bc29985430762) (w 0x28c3f78499010b 0x197c3f6872108ce 0x8447b80bf0416 0x1ac02084710d42)))))))) (q (q (q (q (q (q (w 0x2ae0068039094a 0x22fc14380930945 0x120c2db80ab0506 0x1e0201cc06b0072) (w 0x64c0cb87750b96 0x5ec20a87028127 0x22432f87bd0fea 0x31a044c00d0072)) (q (w 0x6c1f840ab81c2 0xa0c0558076815b 0x22a044c06b0112 0x2444ae408b819a) (w 0x1ef43b087f5037a 0x8432f87ed0fd2 0x216a048c46d0d26 0x1c044eb80d10222))) (q (q (w 0xf44395841504de 0xd441a140af804a 0x16dc03382fb0126 0xf4423684830d26) (w 0x1fba033c4a1054e 0x1fa43b087f503e2 0xa9c25080af00ce 0x1042b780250162)) (q (w 0x19e006808900d6 0xa0c03b80e101fd 0x19e035804100ce 0x94141828f11e9) (w 0x4ba03bc7b10f4a 0x82c08c824f0322 0x10b427a84b0815f 0x1c02063c36f0177)))) (q (q (q (w 0x105403188af04e2 0x38406882830272 0x103403e40c98192 0x16dc064407d8972) (w 0x13a2066c483085a 0x672013c027027e 0x1c2c16c40d188ce 0x36612b860c81a7)) (q (w 0x26a06fc3410621 0x14cc29780a10462 0x16e423886a104fa 0x114c085409b88de) (w 0xf8c0f589490782 0x33c21b853304ee 0x16cc35e820b0932 0x46408e84710d42))) (q (q (w 0x281c090880b0ed2 0x28623686930a0e 0x76429784af0135 0x1a8410589370932) (w 0x26e24980dd08e2 0x24dc06b81930011 0x1b3441f40098032 0x10141844019901e)) (q (w 0x33e3bc89750312 0x1fe1d8844300fd 0xe6448684430bd9 0x1be4ba89cb00de) (w 0x1cf2072c72b011d 0x104403e40e98cbe 0x21ac05c88aa81d7 0x3be0fc807a8173))))) (q (q (q (q (w 0x1ea07dc1fb00f5 0x13f403d40fd83fa 0x406431807a81ff 0x1ea083c3bf00f5) (w 0x85403d410b90da 0x47e451807a8227 0x1ea060c0c100f5 0x210403d41239126)) (q (w 0x1ce039807a8253 0x1ea097c22f00f5 0x79c03d413991ba 0xb6016807a827b) (w 0x152a011c02300f5 0x18d4005407b8052 0x126c10589328017 0x19d445884b900a2))) (q (q (w 0x136c35e86a106fa 0x100c036846d08e2 0x1d443a287310e7a 0x1f8c250406d8e9e) (w 0x6cc484413f892e 0x9044a585de828b 0x1cd4006874f0e92 0x566004816282a3)) (q (w 0x12940adca0104dd 0x18340da807482bb 0x1ce43e484a3050e 0x64423786051142) (w 0x1d4c17085e280eb 0x11bc302887700ea 0x3c4081415f86ee 0xf2c3e0811b0772)))) (q (q (q (w 0x384088803f00c6 0x1d6c39c84a3050e 0xf41bb846f1142 0x64405640f18482) (w 0xa1c046803f0232 0x90401e83770946 0x2b43a2814c815b 0x57401e815f01e2)) (q (w 0x139c12084a51402 0x18144508591119a 0x9ba081c15108de 0xc5434e4119897a) (w 0x110c08c82911122 0x46623686670106 0x1d6c3e280751191 0x2f425a874280eb))) (q (q (w 0xa44030844300ea 0x2ec09b40759122 0x44403182db0796 0x128c14380e10ce6) (w 0x1a6205dc46f1142 0x1be414282e10732 0x1d412e80bb0e86 0xddc0818119007a)) (q (w 0x54423686670482 0x1294051804080eb 0x3a43a140bb82a2 0x2ee03a80bb0207) (w 0x40c08dc039029d 0x139c12080bb007a 0xa9c00040bb80ea 0x38406240018106)))))) (q (q (q (q (w 0x2ec000803d0206 0x60a8824100ea 0x1d634c8369009d 0x3840408053026d) (w 0xb82029c07b02fe 0x6ba041c92b0d4e 0x1b2c193850303ae 0x14c3a180830e7a)) (q (w 0x60c0f1807b094a 0x18fc2c888cd055a 0x54400083f50906 0xb84235804e80a7) (w 0x40c1819d00a6 0x14ba000c73502a2 0x11ea027c4af0952 0x1e44170825701aa))) (q (q (w 0x1cd439c405380f6 0x23c0be80b48177 0x1b8401181071256 0x27943bb871d053a) (w 0x18443e887c50eb6 0x1054380402388da 0x224078802304ba 0x54400087c30e72)) (q (w 0x54c0ac40238e6a 0xeec14980dd0b52 0x13c23788a10eee 0x23e10584710d42) (w 0x1d443c08825029a 0x16e4350804f037a 0x4273846f08e2 0x4aa011c0230416)))) (q (q (q (w 0x2d61a382c714d2 0x1402011c7350045 0x278c46c81d7064e 0x4843a18803124a) (w 0x1ec4a083b90196 0x251a062c20b0396 0x14140fa88d90886 0x75c08884fb0b4e)) (q (w 0x72c14b89250b86 0x129400082ad0416 0x124a011c7350046 0x1d4440388830012) (w 0x2284350804f037a 0x26105846f08e2 0x1f4409781330969 0x10c01e40cb868e))) (q (q (w 0x16dc12080cb0087 0x1f02065c0010906 0x43e880cb0d9a 0x32e3e1873911d2) (w 0x1541c1812f11a1 0x1d4405f872f0086 0x10e23788a10482 0x5610280150859)) (q (w 0x1d0c36c82af00dd 0x90c12280150e92 0x2b5c02d825912c2 0x2d424b8043052e) (w 0x11b435e861109ce 0x11c44d6846f0b72 0x2b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139539913777561655),(2,1805962143481282566),(3,136354945515551),(4,5111707018198229673814347408138272),(5,69823362217048873356296358),(6,16644522015),(7,98967590625448),(8,5131994377749018893908951772061841),(9,98967590600848),(10,5111749121460000309641360485834784),(11,8701401337294232373236341236031513),(12,9298194960917522554912),(15,168799994745464305431037859481015132880927),(16,12214755382),(17,1058472368752451639),(18,986406528108871734),(19,8338860649461973041266),(20,1761313),(21,8117553798961654112403),(22,1040451924674601105),(23,9298276034512545062967),(24,1117021915707818015),(25,547235691882478100279399301153),(26,9187446935889153302552),(27,7674606730971398152332),(28,76472158986916422754762783),(29,2620650656996872815352320560933972695300587574),(30,14362787926),(32,981897980946939935),(35,2332739577330310856690096788619295),(36,936862535436583047),(37,1058472920454709362),(38,8523377660034759786527),(39,203417369485362),(40,1040418382992457758),(41,76473745614121274043719713),(42,14698537099),(45,208915598712892),(46,9298276034512545579063),(48,1139547609687883890),(50,284756434395002848873172688922),(51,8523323605838142373919),(52,8043708259922901991455),(53,183),(54,5111781308202773348376331862597662),(56,9298217483321558515866),(57,6383294111765815763079),(58,626472924181679089984504176754),(59,569518614360795155363147464735),(60,61481906279317881103339232891016478770),(61,704545),(62,9187518998432672448654),(63,2620638406831602814324314530653114042662772750),(64,4243016879569996300310),(65,1121525513724305553),(66,916152102263339167538985320498),(67,15704342561),(68,7600896291127454597151),(69,61147023374733977664174641367400857632),(70,93695994163116321102151711),(71,2332739577026898693059485710417951),(72,623991300635355827689006833696),(73,16913350691),(74,76170960229920369300398112),(75,66498779098929819039178891),(76,136904701427881),(77,2332742054720365988726834637037594),(78,187),(79,616563963405992304086214656138),(80,318540519436469499767315842607278624858139),(81,9335174026812033032407),(82,562982392705581081),(83,1012665178195782736859827011615),(84,442401),(85,7600495455364637261855),(86,6288255143519657888316463230746655),(87,51509917566327511716459643920892116998),(88,8338914727845095194738),(89,4746653355892999837050313785360439),(90,1135036313882026191),(91,1139532216457232412),(92,76473745587089785239273586),(93,12482723870),(94,3209999211993493667871),(95,265742616732360733),(96,127008761372807),(97,65894352893422625760731158),(98,5111749120251037375838562650873889),(99,571990866776062466296035663894),(100,389324404664698830578083149166215768039447),(101,71032878242389766410002464),(102,41376907145228375982598264272934133774),(103,39050737872673166026963666435117793394),(104,1139532216457740321),(105,1058467423165472925),(108,11437814539463432749087),(111,71032915284527497791234162),(114,76170370343981559700733984),(115,85216178167850),(116,927828391166738462),(117,1121523315238363278),(118,138554169466976),(119,1400999),(121,11437499272096421175334),(122,109417084888105854285119562),(123,711649014735487009),(124,65894353213230434427863071),(125,1400975),(126,1368207),(127,1058470171139219629),(128,113813212446865),(129,113260301123614),(130,76473745623136726280667336),(131,129206509478033),(132,284757040333823350210137014304),(133,1121525515335049330),(134,63228026216470),(135,9335115445928258150545),(137,130872492118500487259742230),(138,14831853600),(139,911224822743391332763997691981),(140,76473745627638124803670048),(141,5131959717241823938827237017780255),(143,136904701657257),(145,936836693692129415),(148,986406529787338887),(149,8670960626971927199878),(155,981886979790856219),(156,127008761307271),(157,1134993975838253089),(158,129758144454795),(159,916146661986501892092209881143),(160,8670960626972396986483),(161,66499000662538279307149450),(162,50474866843942231130456086),(164,136350046027809),(165,995409330659524750),(166,94904920068321883453857847),(168,136354878406711),(170,130870463201857101401350166),(173,9335174026812032999631),(176,1179681),(179,247611886318976961277103169551),(180,111829918476942290041921591),(183,247611886318976961277103169558),(192,1441184320042803225),(193,10604445729),(196,14228750536),(197,108211921663782136115421222),(198,37782621648672199597785122),(205,94018043199622),(206,10604478497),(209,95117554827398),(211,1612415116274950179),(212,9150404802560047448094),(213,1139547610627408053),(214,14430077081),(216,127007486197895),(219,1414163272303001611),(221,2028456387322359838346022978994186),(222,37783175091530654948974624),(223,5801393134317497750423480742182943),(228,4422095186943246298197933257130015),(229,138549069316129),(231,9335173996571838972018),(232,1058472916629209118),(234,1040455773166624921),(237,450391852064268298),(238,163834346430474),(239,15772000427),(241,10604380193),(245,51509958133631061579194127011230662666),(246,14362976408),(248,309521281802273096545469743136),(249,1139547609687761010),(258,18136064266755552825303066),(267,3578934090167539179542),(268,1540278906819895327),(270,76170960252442767966822432),(272,9335174026812368273522),(273,12987070831177098764368),(274,64684246675877801239207990),(276,139103053766856),(284,139102986346675),(285,116562125701262),(286,76170370127765344327311390),(292,767553655654936990042514931746),(296,623987672086734786415093350430),(298,15705358563),(301,76170370127759846769164318),(305,9335110967620351402099),(310,1121530463137374361),(311,16711868620),(320,9335174026261874442440),(323,10551929453568162258958),(325,579412160151347907671460593696),(332,25234964581),(335,19109802622441665846501988808920391706),(336,1139514620849135674),(339,1139547609620996210),(341,28723388447),(342,102265185058849),(345,927828391167139870),(346,1121520566324584562),(349,234984163611756619906168451888676577853507117722624026),(350,71032915135853724371771415),(358,616562451916671906465533198450),(362,1040445326866129038),(366,1058472919582457970),(368,16711778457),(372,309521281802273096545536852000),(375,139103053611165),(378,1049465171377447046),(380,30225174866419711819833354),(383,986402131404865678),(386,1139531116342493384),(397,8633639236378512916532),(398,76473081472792229632860314),(400,128107132076235),(404,9335174000970690699378),(407,8707845090874372104222),(408,16926990841650492131721241),(410,986399382491603098),(415,8043744285425212391538),(420,2877885748975572738054),(429,116562259992721),(440,9335174025161289031864),(450,18438295717155610491609113),(454,56831271426894235342286922207321514018),(456,12618009843415447429145),(461,32989040082969),(463,563003285037121565),(471,94906506713487256041439262),(474,8523382166934332252302),(477,2176968032515577339926),(485,1058466322848104590),(486,120410819158130),(493,76473745564587181741637746),(501,2028387053913787259697558139781126),(502,7505070978810781734718419558088734),(504,2877845207782632013830),(506,126454441230369),(512,37782621648672199597858850),(513,6510313551),(515,129207314800844),(516,481935743771099215),(526,777456570030584209828567138310),(531,113811668459574),(534,17594266599438),(536,30790016974870),(552,30226724568576034462777376),(566,413),(567,432),(568,420),(572,981868287690743863),(573,10200817688),(577,428),(591,15705333875),(592,129208120270962),(593,10551929453568162258970),(600,6510215200),(602,6510313504),(606,1139547608681250930),(622,1135036313881641130),(645,1121523315976626377),(648,1058458625931321514),(651,138554371571884),(652,1121523315976560841),(659,309521281802277600145097261090),(667,963870379506655255),(685,139104933027954),(689,1139531664151781490),(694,10551947470165694996502),(703,86446092128594904578514970),(712,416),(725,34458075482583139919085586),(728,224856839192610),(731,3514655),(732,3547451),(735,8523413693231168536710),(749,477436539572674570),(757,3186987),(763,1540340481685938263),(768,1630431714076123171),(770,3547447),(774,11437373169657520209951),(779,32989308665882),(781,120960977551507),(782,3357573164031870754841),(785,129207784546474),(794,124806650757288),(795,11585118278274758623263),(796,10551974509357457203214),(799,3514703),(807,9298140884736309698590),(809,3514711),(814,810742502202261534),(815,6510207008),(825,47833453879327),(831,70730646661362233630933022),(833,1139547605325471858),(835,3416427),(842,1558357077675171922),(843,1017933926604423282),(848,3449203),(851,1058459725644046478),(858,8523382168583667310797),(859,1245217),(860,11409866894),(865,287),(878,139104597278893),(882,68726658138172),(883,76472675437228434505547921),(886,123313975794438577060413468),(893,139103993348269),(903,960735165926215885232177168415),(907,193520556695584),(914,8634058125027579117706),(922,159),(938,1139547610761625714),(940,819735405792378934),(942,837749804301860922),(956,1058466322848489614),(957,1135036308512653446),(966,104576031409769848825667615),(967,1053929182612791326),(968,1139547610493157490),(973,777500097263769101223275757627),(991,12765664862997775466522),(1009,111829881506892948957519927),(1013,995415378242396298),(1016,1053968764360220768),(1027,708177872841491411418101317646),(1046,371),(1047,129207784562827),(1048,9335038907277064642675),(1062,1504255607157899334),(1077,1139547610090455154),(1080,1139544860908757149),(1081,13892706439),(1083,767579045237236939775961128998),(1085,8486484160886587252763),(1088,98967590600800),(1089,9298140900131283918875),(1090,199018785882147),(1092,8670987648570161209459),(1093,8634112156672665083962),(1096,4026990624),(1099,3514715),(1102,8121122872),(1104,3547423),(1107,1441184869798633497),(1115,113260301500449),(1116,1067473522573025395),(1118,58830449360938),(1132,68726725247035),(1133,1139531116141191322),(1141,3763586179589405425670),(1146,56630687948822),(1158,1058466873409659027),(1161,103371201177208933120139334),(1164,6510305309),(1170,68723436568618),(1172,8633787858466026315806),(1173,13892722831),(1174,819742001720664094),(1176,203417369329699),(1179,517946396431958042),(1180,1139539913106604205),(1181,138554371612844),(1184,119857371365409),(1189,1116992773749678110),(1190,128653464518689),(1198,563003285909757984),(1200,94904587999884968685109298),(1201,10552181678238582693913),(1204,1630371791766306890),(1209,129207784136843),(1227,139104060407989),(1234,1058466323049865370),(1238,3449191),(1279,1139539913509396685),(1280,1139539913509298381),(1283,1657384043413250121),(1332,1135036313882042570),(1347,1139544861848600780),(1385,1044962122311319758),(1387,1441220604195176480),(1398,130306826453197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1bd438986a70359 0x6fc031861d007a 0x43a88807102e 0x10e23788a10482) (w 0x146c00ec01d097d 0xfc43d852707e2 0x11c44d6842d040a 0x96435e829700b6)) (q (w 0x1be236861115ae 0x82403782510e85 0x25840ca8243048a 0xa5c56b805b04b2) (w 0x139c1bb80150086 0x32c01180010ade 0x16e423686bd0c22 0x1fd200ac15108de))) (q (q (w 0x1fb2021c8250cbe 0x5bc1f8851b003a 0x16c23889ad0a4e 0x47421682590d7a) (w 0x11b43088ad7040a 0x9141218195052e 0x16e412c89610412 0x16c3088ad708de)) (q (w 0x7614b846d0d7a 0x1d0c037c7170e79 0x139c021801d01ab 0x15bc00a846d0cce) (w 0x32c01181510002 0x10fc031807e802b 0x761a383cb134a 0x60a00ac7350029)))) (q (q (q (w 0x540a881e30106 0x88c1c640438e6a 0x1fe03d817f0566 0x1fc065c6730e85) (w 0x18fc23686670842 0xb940e584830ca6 0x26b445b81a707ea 0x100a03fc07b08e2)) (q (w 0x1fc065817f0c9e 0x41fa88b705ca 0x10c00a807b0046 0x44400e40018e6a) (w 0x97419840158946 0x20fc07088f48047 0xe1445340438ea2 0x18443a8871304ba))) (q (q (w 0x142e4407f88da 0x6dc06d80e3024e 0x11bc2dc84310c2e 0x32e0d48742800b) (w 0x90400080310e6a 0xa4c0c8824881e3 0x11bc302889101e6 0x82c23886a1009e)) (q (w 0x1a84027814d01e7 0x82c23784710b72 0x15244758876824f 0x10c444e860501c6) (w 0x2432071c20b08de 0x12e407140d381a6 0x1d3c49680f100f6 0x1d1439887390482))))) (q (q (q (q (w 0x3c639a80010062 0x742096c12d0669 0x3c400080310e6a 0x46c2db80148063) (w 0x3c627382410556 0xc4051811b807a 0x3cc39c412f8482 0x425c812f0267)) (q (w 0xc40ad8038825f 0xf407080c28073 0x4cc01cc0390482 0x30e00084b9025e) (w 0x3c4097c2e10df1 0xc405189ff007a 0x2b43e040f18482 0x16dc1bb86050392))) (q (q (w 0x904155806908de 0x3a2056c0010972 0xe437c82e11402 0xc4061825d01e2) (w 0x30e13780308073 0x50c0158939013d 0x118c1a0813d132e 0xc400080c30a1a)) (q (w 0xac120811a8057 0x12e4079409f8072 0x30c12e812e8187 0xac131809f0e72) (w 0x27e01c80310002 0x1a4066806301d5 0x1a601880010482 0x2b2061c46b10e1)))) (q (q (q (w 0x3ca056c09f00d2 0x12e420a86f904ba 0xb842868594819b 0x262078c5690546) (w 0x1a5427f40998bee 0x143c0ef82a5065e 0x1be407880990c6a 0x194c44b83af0722)) (q (w 0xee435286a30b72 0x82c066803d027e 0x27c05687390e82 0x90401880010072) (w 0x5bc20387e68073 0x28c4ff803d01c2 0x1db43e180310482 0x3f4267409f9032))) (q (q (w 0x8a426f82f30ef2 0x1f9c1a381b10256 0xac01e80e102de 0x9040188001013e) (w 0x1d0c40c876d0f86 0x3c407c402b8072 0x47c37d8881082a 0x1c2400080310482)) (q (w 0x1f0c10581370046 0xee40b780468047 0x125c034803d01c2 0x82c01588090046) (w 0x1f0c3b688190e86 0x8e12084e70072 0xdc2015c4e115a5 0x138426584c9039a)))))) (q (q (q (q (q (w 0x8e39a80228073 0x674078817f0cb9 0x1cd408f86fb0306 0x11e01180010062) (w 0x1a6014826305c1 0x18d428781df021d 0x4fc35186530132 0x67407880691282)) (q (w 0x1cd415681e30306 0x8c03d80010062 0x27e17086b68133 0x11a051c5690186) (w 0x1bec44040478132 0xa4444809e8133 0x265c02c87ea815b 0x14343118a0109f2))) (q (q (w 0x280401c4059813e 0x2b402c80990056 0x8c01480010062 0x1a40c1402b808e) (w 0xe601180310e6a 0xe4404882d027d 0x402387c30056 0x1f0a011c02300f6)) (q (w 0x1e2015c7390156 0xac105804f037a 0x15bc00084b909ce 0xc423886a10046) (w 0xe4137803c8073 0xc401180b50482 0x60c09185be8073 0xe40ba802903c6)))) (q (q (q (w 0x3c26582270642 0x13e439a811f01de 0xc405a84dd0a2e 0x66a007c0010046) (w 0x29a430d89730182 0xd04311888900e2 0x3e0118001001e 0x14cc08883b10881)) (q (w 0x11c4350820b126e 0x1f0c04487388073 0x1ce41568014808f 0xe439a80158f86) (w 0x22841a384ff03ae 0xab4015405988de 0x1d4405588248057 0x13c01184e7037a))) (q (q (w 0x11c4350802b0416 0x75c27b80388057 0x34c0ce4039892e 0xac170818280d3) (w 0x145c24b80590e6a 0x8c007826f007a 0x11a02cc0310482 0x3ec0a54079855a)) (q (w 0x13fc08381b10256 0x26600080590682 0x11c1cf812d0e39 0xe43e187d10f7a) (w 0xaa01cc0290046 0x5042328735033a 0x13fc04c8039007a 0xd04168800f0482))))) (q (q (q (q (w 0x1cd4023402b80b2 0x1a84299820b0073 0xa435a83b108e2 0xac45c893b15da) (w 0x3c24b80230002 0x139c004400f80b2 0x1cd4015c0230013 0x26639a80c480b3)) (q (w 0x26409f87351281 0x1a84011800100b2 0xb84380405988e2 0x1f0c3e083b90722) (w 0x3c241865300b2 0x904018826f007a 0x26639a82ac80b3 0x8c00480e50f85))) (q (q (w 0x1cd403c40098e6a 0x31409f8940813f 0xac37040ab80f6 0x1cd40078059020e) (w 0x16602c810702c2 0x423886a10155 0x2404f87350046 0x3e00780590013)) (q (w 0x1cba00ac6c30029 0x740708131042e 0x1b1200ec8d90ea2 0xa5c070858d02aa) (w 0x7440c88250e86 0xf422180150416 0x9bc39a81a30256 0x13fc28881b10a0a)))) (q (q (q (w 0x139c1208055068e 0x77c01180310002 0x72439c4015801e 0x1b84083873504de) (w 0x425c82410f82 0x7600a83770062 0x1cd400e80150055 0xe42738126802b)) (q (w 0x5600080150972 0x6c439a80690345 0x3c000834700aa 0x9642ed401d802a) (w 0x249430b8005008a 0x72c3988745052e 0x108403d84e70e6a 0xae105817f030a))) (q (q (w 0x7743a185eb0e1d 0x82c03d84e70e6a 0x11430288190eda 0xa5c492846f0c2e) (w 0x27c105802b104a 0x7600e80150046 0x61c23d808303c5 0x51435c402b8e6a)) (q (w 0x1d0c49580e1026e 0x2640ef807b03c6 0xac41282970e6a 0x8c01880990416) (w 0x3e00e8015001e 0x26007801d0011 0xad416680ff0311 0x20bc3bd80270096))))))) (q (q (q (q (q (q (w 0x146405a810b0272 0xc4007c2210942 0x5600080090482 0x1f9a00ec0670f85) (w 0x10b43b6881902ce 0x5400e82bd00ce 0x400484e700a2 0x75c07340158e6a)) (q (w 0x88406f82dd00e2 0x24014800f0942 0xc400a82410002 0x250409b82ba8047) (w 0xa5c23785b90046 0x139c02881cb02fe 0xa400784a10442 0x90400080310012))) (q (q (w 0x639a80150132 0x26120800d0195 0x21200ac2d30209 0x11c43508929022a) (w 0x9e094826e8047 0x9bc168833b0609 0x1b84080826e8057 0xac3e88969064e)) (q (w 0x222c3e5875d07a6 0x15400085910d0e 0xf4c0594031804e 0x1c2201cc0010762) (w 0x29446c870d0116 0x1a4c04a807f0a0e 0x1a84105804f08da 0xac20a809308e2)))) (q (q (q (w 0x401380310072 0x76a013c0550012 0x22f40eb811304b2 0x44401f82ff064e) (w 0x38414384a300c6 0x1f1444587cb0e72 0xf4000846f1142 0x122015c241004e)) (q (w 0xbd41b8403190e6 0x18340318257072a 0xe6120803d050e 0xe43a480230e85) (w 0x540c4831f0062 0x11bc30288a11062 0x82c01380090002 0x6c1f540238056))) (q (q (w 0xa1c251808d023a 0xf423786051142 0x1a84105804f0482 0x281c0c6403188e2) (w 0x1d443c7895d0a9a 0xc43a487430cfe 0x13c23686930126 0xc623886a10416)) (q (w 0xa1c251811d07d5 0x82c027846f1142 0xc201cc4710d42 0x4013802b0046) (w 0x2dc3f880848047 0x1a840818089017e 0x403c820b08e2 0xcac1f086ec804f))))) (q (q (q (q (w 0x3d446c80a70a66 0x3b441287e70fe2 0x90404880bf0eda 0x13c21085910d0e) (w 0x423886a10416 0x25403c80270206 0x40118079004e 0x1c0412e80168047)) (q (w 0x120c3e2875b082a 0xee410c40178f82 0x194c1208017007a 0x1f0c39c87c10906) (w 0xa7a00bc0230012 0x1dd404788110242 0x11c4350820b009e 0x48420a8478804f))) (q (q (w 0x126400f80651122 0x1a84105804f0ade 0xd2200fc58108e2 0x18e449b80d701ba) (w 0x7c407887b0ada 0x4013846f1142 0x1da421489368057 0xac0c98931110a)) (q (w 0x1a1c23886a1004e 0x207a013c0010b22 0x9c3b6881d003e 0xe200fc00106ee) (w 0xa1c046801b0322 0x2284120801f007a 0x1be200fc46f0c0a 0xf420a845104ba)))) (q (q (q (w 0x1d0c3a0873107da 0x8c0048241003e 0x1a8400b820b009e 0x220a00fc00108e2) (w 0x4049809b0142 0x18dc40440198032 0x16e404a8019104a 0x82c011800108de)) (q (w 0x1d0a00cc01f002e 0x5c00f801904b6 0x10408140178046 0x20200bc023002e) (w 0x2340c881eb023a 0x1ec237860501c2 0xafc00240198416 0x1f8c00c8731052e))) (q (q (w 0x126429983bd0a5e 0x1ec10584710d42 0x72c06880848033 0x51c3f189410032) (w 0x2640ce84990416 0x5c03d894d07ea 0x1cd400084710d42 0x47400d80ae802f)) (q (w 0x23407082870946 0x5c00380ba8033 0x1f44b187008037 0x127c39c804703aa) (w 0x423788a1002e 0x142c39a801f8f86 0x6c00b8001093e 0x20c411482808047)))))) (q (q (q (q (q (w 0x38428c810d0f82 0x424f8739008e 0x1cd4120803d002e 0xa0200dc01b0046) (w 0x1cd44a540239062 0x12e40798241000e 0x1f449586d4804f 0xd4015c50b03aa)) (q (w 0x12e4079825d0482 0x6c0138001093e 0x4243a04031802e 0x82c02783771062) (w 0x90401e84710d42 0x1d0c37c82e100de 0x904018803d0032 0x1814450846d0cce))) (q (q (w 0x12e4079825d08de 0x1cd400b801b004e 0x252c39880e28037 0x12e412080070292) (w 0x82c027807b002e 0x11c4350801b0132 0x15c04b835a800f 0xb6c1cb83950e4a)) (q (w 0x146417780231226 0x6740c1892b000e 0x5c24f824103c6 0x120c329807b0052) (w 0x1b9a011c0010036 0x38444080810222 0xc603d817502fe 0x1b9c039813501ed)))) (q (q (q (w 0x28c00880310cba 0x78c0ba894101a2 0x6ea008c183033a 0x1d0c092884d022e) (w 0x1e3406d87bf07ca 0x434300832d0812 0x47c00883b902d2 0x127c0438007116e)) (q (w 0x11b4349807b002e 0x1a1c24188970c7e 0x264105804f0b22 0x423886a10036) (w 0x31a003c7350046 0x7c008c03d01c2 0x9043e180790a32 0x1ce40068001093e))) (q (q (w 0x6dc17c401b802e 0x20943f3829702de 0x16e400b80670eda 0x1a84105804f08de) (w 0x11b433380d508e2 0x105c1da401f84b2 0x1be4495895d0c9e 0x643a886d90e86)) (q (w 0x90400f802b007a 0x11bc30288a1093e 0x3cc12e80070002 0x5c00d80270972) (w 0x108411e40178e6a 0x1ec15f860d000a 0x6740a3846f0c0a 0x72c4928193052e))))) (q (q (q (q (w 0x1c00080870416 0x1e39a80170132 0x6aa00bc00d0175 0x90443580b9046e) (w 0x3e200cc0070002 0x9b425e88db0542 0xe6c38082e1082a 0xf200dc55b0482)) (q (w 0x12f413783db01b2 0x15fa00fc24100c2 0x6c3808111082a 0x11bc45082410736) (w 0x13b400181da8037 0x7c282822b0b56 0x7400d82910eaa 0x18143e587c50eb6))) (q (q (w 0x125c2c8868708de 0x400b801904aa 0x12c2001c0bb000e 0xba425a8401074e) (w 0x1d6c3e180170ade 0xc3e880070f8a 0xe04c80010f96 0xbbc23584df00a5)) (q (w 0x2639a8008802f 0x2a1c2c983650201 0x6e49582d505de 0x197200ec89d0a86) (w 0x158c02f836b006e 0x5d454386dd0b26 0x7445b84030886 0x5244a5889d0a86)))) (q (q (q (w 0x6740f181830e86 0x1c0a887350482 0x7600680010012 0xeec01e82a70191) (w 0xc0038241017a 0x2284000801904aa 0xa8c009401f88de 0x1e4419484e1054a)) (q (w 0x954003801f04ae 0x156c00d80010032 0x1c000801904aa 0x1bdc20a80108027) (w 0x90405f801f04ba 0x400c82550006 0x6412a80670026 0x1baa008c01d0002))) (q (q (w 0x6412a855b0036 0x405f8727000e 0x4e008801d0006 0x1f9c153853702dd) (w 0x1db440c8013009a 0x95400182410022 0x7400380010032 0x4e20b802c8023)) (q (w 0x24640c087410df2 0x18442ad801b0e2a 0x1b64074873508da 0xc00887430e6a) (w 0x400c82550e6a 0x2a008c01d000e 0xca426282a50546 0x5c0f9400b8f22)))))))) (q (q (q (q (q (w 0x9b4005826b039e 0x6740f181830036 0x156c39a80110052 0x7400c8255000e) (w 0x1cd43a8400b8002 0xb41e6879a8023 0x8f40f182970066 0x1cd423785b90276)) (q (w 0x21c14c85750a86 0x24c017846d0d5e 0x34004815100ba 0x400380030016) (w 0x5e39a87428013 0x1d0a004c00d0012 0x544004873500da 0x26006800b0006))) (q (q (w 0xc0ab807f082a 0x10640c440198016 0x44434b82ff0676 0xa1c25181bf00c6) (w 0x241208019007a 0x11bc4508255000e 0x2c001815700fe 0x10c01e40198002)) (q (w 0x6402087f50162 0x95400580070482 0x12fa00cc1570002 0x146c41d81b505c6) (w 0x113c2ed841d0636 0x24c4ae852703e2 0x11c44d6846f0b72 0x96435e829700b6)))) (q (q (q (w 0x6e236861115ae 0xa5c56b8205023a 0x15bc00180070032 0x2c23686110012) (w 0x2c00840198002 0x90c0c540198032 0x6dc28d86771076 0x6c29385b103e2)) (q (w 0x26b423785b90126 0x1af414b805b08e2 0x11b43088ad704b2 0x2c00180070032) (w 0x66004856f0002 0xf40df80130de9 0x55c033807f082a 0x6400480030482))) (q (q (w 0x44005846f1142 0x147425840118016 0x16c2b780930a4e 0x96414b846d0d7a) (w 0x400580071122 0xc00882970012 0x2c0018007043a 0x46004856f0002)) (q (w 0x12009c7350395 0x112415f85270406 0x5fc04985070dca 0x1af414b805b030a) (w 0x21c009807b08da 0x80c3068016800b 0x3b4412852704b2 0x1814002876d1032))))) (q (q (q (q (w 0x15bc008807b08de 0x1c000800b0012 0x9bc1ed40018006 0x8d411b8239097a) (w 0x1cda001c86b0172 0x1cd4006800100d6 0x1ea4224895c800b 0x43d087ab0f72)) (q (w 0x1ac0008020800f 0x1ea417082248013 0x1e8408c8075019e 0x4004800304aa) (w 0xe0008427000a 0x1c01283470075 0xa2c00080030012 0x1ee400480050ade))) (q (q (w 0x421380010006 0x52001c73500d6 0x1a0c3ac400785ae 0x1c11d8301063a) (w 0x9b40f6400780aa 0x2a1c38d82a3067e 0x110c225806103e6 0x3ac00387a9096a)) (q (w 0x109c2ad80010f56 0x140018009001e 0xa2c3dc40078002 0x24007856f000e) (w 0x1ac00080050006 0x1600080a88007 0xe00080a90005 0x439b80890f55)))) (q (w 0x1da003c06b0006 0x1cdc3d5804100ce 0x1c03580030002 0x4e80050e6a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h95 h97 h108 h112 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4119,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1235,(R Z2196 u59 59),Z3577⟩,⟨Z344,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3799⟩,⟨Z565,Z1791,(R Z2751 u125 125),Z3924⟩,⟨(R u32 Z789 32),(R Z1979 u55 55),Z3177,Z4015⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4138 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1283,Z2276,Z3635⟩,⟨(R u1 Z421 1),Z1536,Z2525,Z3837⟩,⟨Z634,(R u98 Z1837 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3949⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u56 Z2017 56),Z3317,Z4034⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4159,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1341,(R (R Z2328 u111 111) u125 125),Z3688⟩,⟨Z472,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨Z664,Z1886,(R (R Z2964 u123 123) u125 125),Z3971⟩,⟨Z961,Z2086,Z3390,Z4055⟩⟩,⟨⟨(R Z296 u66 66),Z1404,Z2362,Z3745⟩,⟨Z531,Z1754,Z2682,(R Z3902 u8 8)⟩,⟨(R Z747 u31 31),(R u98 Z1932 98),Z2997,Z3993⟩,⟨Z1058,(R u34 Z2122 34),Z3495,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4124 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1247,Z2211,Z3591⟩,⟨Z386,(R u95 Z1484 95),(R u63 Z2401 63),Z3805⟩,⟨(R u108 Z595 108),(R Z1796 u97 97),(R u56 Z2767 56),(R Z3931 u112 112)⟩,⟨Z804,Z1985,(R (R Z3199 u61 61) u64 64),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1290 18),Z2294,Z3642⟩,⟨(R u65 Z437 65),(R Z1548 u96 96),(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨Z643,Z1854,Z2922,Z3955⟩,⟨(R u82 Z909 82),Z2041,Z3323,Z4040⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4166,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1363 u31 31) u59 59),Z2332,Z3706⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨Z694,Z1893,Z2969,Z3975⟩,⟨Z966,Z2093,Z3446,Z4059⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z1429,Z2374,Z3759⟩,⟨Z542,Z1766,Z2719,(R Z3908 u8 8)⟩,⟨Z751,(R u98 Z1942 98),Z3004,Z3997⟩,⟨Z1069,(R u108 (R u98 Z2145 98) 108),Z3505,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1260,(R u108 Z2257 108),Z3614⟩,⟨(R Z402 u88 88),Z1500,(R (R Z2458 u44 44) u64 64),Z3823⟩,⟨Z618,(R u34 Z1811 34),Z2789,Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2006 u111 111),Z3222,(R (R Z4025 u23 23) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1306 18),(R Z2302 u61 61),Z3661⟩,⟨(R u65 Z446 65),(R u127 (R u95 Z1597 95) 127),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z651,Z1868,(R (R Z2935 u59 59) u61 61),Z3961⟩,⟨(R u82 (R Z916 u66 66) 82),Z2064,Z3328,Z4044⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1368 95),Z2342,Z3721⟩,⟨Z518,(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨Z721,(R Z1901 u97 97),Z2978,Z3980⟩,⟨(R u82 Z1000 82),Z2102,Z3462,Z4064⟩⟩,⟨⟨Z331,Z1447,(R Z2378 u112 112),Z3764⟩,⟨Z548,Z1777,(R (R Z2726 u55 55) u61 61),(R Z3915 u8 8)⟩,⟨(R u95 Z767 95),(R u98 Z1949 98),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4005⟩,⟨(R u82 Z1119 82),(R u108 (R u98 Z2154 98) 108),Z3525,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4133 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1274,(R u108 Z2269 108),Z3619⟩,⟨Z406,Z1507,Z2499,Z3830⟩,⟨Z630,(R u108 (R u98 Z1827 98) 108),(R u56 Z2871 56),(R Z3943 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,(R (R Z3227 u125 125) u128 128),(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z185,Z4152,Z185,Z185⟩,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3680⟩,⟨(R u65 Z452 65),(R u32 (R u24 Z1617 24) 32),Z2594,Z3866⟩,⟨Z657,Z1877,Z2948,Z3965⟩,⟨(R (R Z940 u20 20) u23 23),Z2076,Z3339,Z4049⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1395 32),Z2351,Z3737⟩,⟨Z525,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2655,(R Z3897 u8 8)⟩,⟨Z725,(R u34 Z1906 34),Z2991,Z3984⟩,⟨Z1043,(R Z2112 u97 97),Z3488,(R Z4085 u112 112)⟩⟩,⟨⟨Z336,Z1464,(R u63 Z2385 63),Z3784⟩,⟨Z557,Z1781,(R (R Z2747 u119 119) u125 125),Z3919⟩,⟨Z781,Z1959,(R (R Z3097 u44 44) u64 64),Z4011⟩,⟨(R u95 Z1166 95),Z2170,Z3564,(R Z4115 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4121,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1236,(R u108 Z2198 108),Z3578⟩,⟨Z345,(R u95 Z1474 95),(R u63 Z2396 63),Z3800⟩,⟨Z579,Z1792,(R (R Z2752 u119 119) u125 125),Z3928⟩,⟨Z790,(R Z1982 u55 55),Z3194,Z4016⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4139 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1286,Z2281,Z3637⟩,⟨(R u1 Z423 1),Z1545,(R Z2537 u97 97),Z3840⟩,⟨Z637,(R u108 (R u98 Z1839 98) 108),Z2912,Z3950⟩,⟨(R u82 Z902 82),(R u56 Z2019 56),Z3318,Z4036⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1343,Z2329,Z3697⟩,⟨Z486,(R u34 (R u1 Z1663 1) 34),Z2623,Z3878⟩,⟨Z665,Z1887,Z2965,(R Z3972 u112 112)⟩,⟨Z962,Z2088,Z3424,(R Z4056 u112 112)⟩⟩,⟨⟨Z300,(R u32 Z1406 32),Z2363,Z3749⟩,⟨Z532,Z1756,(R Z2696 u120 120),(R Z3904 u8 8)⟩,⟨(R Z748 u31 31),(R u98 Z1936 98),Z2998,Z3994⟩,⟨Z1059,(R u34 Z2125 34),Z3496,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z388,(R u95 Z1485 95),(R u63 Z2402 63),Z3806⟩,⟨(R u108 Z600 108),Z1799,(R Z2778 u22 22),Z3933⟩,⟨Z805,Z1988,(R (R Z3200 u61 61) u64 64),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4143,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1293 18),(R Z2297 u61 61),Z3644⟩,⟨(R u65 Z440 65),(R u127 (R u95 Z1592 95) 127),(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨Z645,Z1855,Z2932,Z3958⟩,⟨(R u82 Z910 82),Z2044,Z3324,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4167,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1364 u31 31) u59 59),Z2333,Z3716⟩,⟨Z513,(R u34 Z1719 34),(R (R Z2642 u119 119) u123 123),Z3882⟩,⟨Z695,Z1894,Z2971,Z3976⟩,⟨Z967,Z2094,Z3451,Z4060⟩⟩,⟨⟨Z328,Z1436,Z2375,Z3760⟩,⟨Z543,Z1768,(R (R Z2721 u55 55) u61 61),(R (R Z3909 u8 8) u112 112)⟩,⟨(R u95 Z756 95),(R u98 Z1943 98),Z3015,Z3998⟩,⟨Z1070,(R u98 Z2148 98),Z3517,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4130,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1265,(R u108 Z2258 108),Z3615⟩,⟨(R Z403 u88 88),(R u32 Z1501 32),(R Z2459 u64 64),Z3826⟩,⟨Z621,(R u34 Z1812 34),Z2799,Z3939⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2008 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z139,Z4149,Z139,Z139⟩,Z1311,Z2307,Z3663⟩,⟨(R u65 Z447 65),(R u127 (R u95 Z1598 95) 127),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z652,Z1872,(R (R Z2938 u59 59) u61 61),Z3962⟩,⟨Z917,Z2065,Z3333,Z4045⟩⟩,⟨⟨(R u65 Z233 65),Z1381,Z2343,Z3722⟩,⟨Z519,(R u98 Z1736 98),Z2647,Z3886⟩,⟨Z722,(R Z1903 u97 97),Z2981,(R Z3981 u23 23)⟩,⟨(R u82 Z1011 82),Z2103,Z3463,Z4079⟩⟩,⟨⟨Z332,Z1452,(R Z2379 u112 112),Z3765⟩,⟨Z551,Z1778,Z2732,(R Z3916 u8 8)⟩,⟨(R Z772 u111 111),(R u98 Z1950 98),(R (R Z3093 u59 59) u64 64),Z4006⟩,⟨(R u82 Z1120 82),(R u108 (R u98 Z2157 98) 108),Z3553,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4134 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1277,(R (R u108 Z2270 108) u112 112),Z3620⟩,⟨(R u1 Z411 1),Z1510,Z2511,Z3831⟩,⟨Z631,(R u98 Z1828 98),(R u56 (R u24 Z2872 24) 56),Z3944⟩,⟨(R u82 (R u65 Z862 65) 82),Z2013,(R Z3228 u125 125),(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,(R u82 Z1325 82),(R Z2324 u111 111),Z3683⟩,⟨Z455,(R u32 Z1618 32),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨Z659,Z1880,(R (R Z2959 u123 123) u125 125),Z3967⟩,⟨Z950,Z2077,Z3341,Z4051⟩⟩,⟨⟨Z275,Z1398,Z2354,Z3738⟩,⟨Z528,Z1746,(R u56 Z2664 56),(R Z3899 u8 8)⟩,⟨Z729,(R u34 Z1910 34),Z2992,Z3985⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z2114 u97 97),Z3489,Z4093⟩⟩,⟨⟨Z340,(R (R Z1469 u31 31) u61 61),(R u63 Z2388 63),Z3787⟩,⟨Z558,Z1782,(R (R Z2748 u119 119) u125 125),Z3921⟩,⟨(R u32 Z783 32),Z1962,(R u108 Z3111 108),Z4012⟩,⟨(R u95 Z1169 95),(R (R Z2191 u44 44) u59 59),Z3572,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4122,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1241,(R u108 Z2200 108),Z3579⟩,⟨Z346,(R u95 Z1475 95),(R u63 Z2398 63),Z3801⟩,⟨(R Z588 u44 44),(R Z1794 u97 97),Z2753,Z3929⟩,⟨(R u32 Z793 32),(R Z1983 u55 55),Z3196,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4140 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1287,Z2283,Z3639⟩,⟨(R u1 Z424 1),Z1546,(R Z2538 u97 97),Z3841⟩,⟨Z638,(R u98 Z1841 98),Z2920,Z3951⟩,⟨(R u82 Z906 82),(R u56 Z2025 56),Z3319,Z4038⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4161,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1344,Z2330,Z3703⟩,⟨Z497,(R u34 (R u1 Z1666 1) 34),Z2624,Z3879⟩,⟨Z670,Z1888,Z2966,Z3973⟩,⟨Z963,Z2089,Z3437,Z4057⟩⟩,⟨⟨Z315,(R u32 Z1407 32),Z2364,Z3756⟩,⟨Z536,Z1763,(R Z2699 u120 120),(R Z3906 u8 8)⟩,⟨(R Z749 u31 31),(R u98 Z1937 98),Z3001,Z3995⟩,⟨Z1064,(R u34 Z2134 34),Z3498,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4126,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1254,(R u108 Z2252 108),Z3596⟩,⟨(R Z400 u88 88),(R u95 Z1487 95),Z2450,Z3808⟩,⟨(R u108 Z604 108),(R u34 Z1800 34),Z2787,Z3934⟩,⟨Z808,Z1997,(R (R Z3201 u61 61) u64 64),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1297 18),(R Z2299 u61 61),Z3649⟩,⟨(R u65 Z441 65),(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z648,Z1866,(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨(R u82 Z912 82),(R (R Z2058 u112 112) u120 120),Z3325,Z4042⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1366 u31 31) u59 59),Z2339,Z3718⟩,⟨Z516,(R u34 Z1723 34),(R Z2644 u123 123),Z3883⟩,⟨Z719,Z1898,Z2972,Z3978⟩,⟨(R u82 Z998 82),Z2096,Z3456,Z4062⟩⟩,⟨⟨Z329,Z1440,(R Z2376 u112 112),Z3762⟩,⟨Z545,Z1769,(R (R Z2722 u55 55) u61 61),(R Z3911 u8 8)⟩,⟨(R u95 Z758 95),(R u98 Z1944 98),Z3017,(R Z3999 u112 112)⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3521,Z4108⟩⟩⟩,⟨⟨⟨⟨Z88,Z4131,Z88,Z88⟩,Z1268,(R u108 Z2259 108),Z3616⟩,⟨(R Z404 u88 88),(R u32 Z1503 32),(R (R Z2460 u44 44) u64 64),Z3828⟩,⟨Z622,(R Z1824 u44 44),(R Z2802 u120 120),Z3940⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2009 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z172,Z4150,Z172,Z172⟩,(R u82 Z1316 82),Z2311,Z3668⟩,⟨(R u65 Z449 65),(R u127 (R u95 Z1599 95) 127),(R u98 (R u82 Z2586 82) 98),Z3863⟩,⟨Z653,Z1874,Z2946,(R Z3963 u23 23)⟩,⟨Z937,Z2067,Z3335,Z4047⟩⟩,⟨⟨(R u65 Z237 65),(R Z1391 u123 123),Z2344,Z3733⟩,⟨Z522,(R u98 Z1737 98),(R u56 Z2652 56),(R Z3895 u8 8)⟩,⟨Z723,(R Z1904 u97 97),Z2989,(R Z3982 u23 23)⟩,⟨(R u82 Z1012 82),Z2106,Z3465,Z4081⟩⟩,⟨⟨Z333,Z1453,(R Z2381 u112 112),Z3773⟩,⟨Z554,Z1779,Z2736,(R Z3917 u8 8)⟩,⟨Z777,Z1955,(R (R (R Z3094 u44 44) u59 59) u64 64),Z4007⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),Z3559,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4135 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1280,(R (R u108 Z2271 108) u112 112),Z3632⟩,⟨(R u1 Z417 1),(R u32 Z1513 32),Z2512,Z3833⟩,⟨Z632,(R u98 Z1829 98),(R u56 (R u24 Z2875 24) 56),Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),(R u56 Z2014 56),(R Z3229 u128 128),(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4156,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3684⟩,⟨Z469,(R u32 (R u24 Z1620 24) 32),(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨Z660,Z1881,(R (R Z2960 u123 123) u125 125),Z3969⟩,⟨Z952,Z2080,Z3384,Z4053⟩⟩,⟨⟨Z287,(R u32 Z1400 32),Z2355,Z3739⟩,⟨Z529,Z1751,(R Z2671 u20 20),(R (R Z3900 u8 8) u23 23)⟩,⟨Z735,(R u34 Z1916 34),Z2994,Z3986⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z2115 u97 97),Z3491,Z4097⟩⟩,⟨⟨Z341,(R (R Z1470 u31 31) u61 61),(R u63 Z2390 63),Z3789⟩,⟨Z559,Z1789,(R Z2749 u119 119),(R Z3922 u23 23)⟩,⟨Z784,Z1965,(R u108 Z3113 108),Z4013⟩,⟨(R u95 Z1172 95),(R (R Z2193 u44 44) u59 59),Z3574,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4123,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1242,(R u108 Z2205 108),Z3589⟩,⟨Z347,Z1478,(R u63 Z2399 63),Z3803⟩,⟨(R Z590 u44 44),(R Z1795 u97 97),(R u56 Z2755 56),Z3930⟩,⟨(R u32 Z796 32),(R Z1984 u55 55),(R (R Z3198 u61 61) u64 64),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1288,Z2285,Z3641⟩,⟨(R u1 Z426 1),(R Z1547 u96 96),(R Z2539 u97 97),Z3847⟩,⟨Z640,Z1852,Z2921,(R Z3952 u112 112)⟩,⟨(R u82 Z907 82),(R u56 Z2028 56),Z3321,Z4039⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1355,Z2331,Z3704⟩,⟨Z498,(R u34 (R u1 Z1668 1) 34),Z2636,Z3880⟩,⟨Z671,Z1892,Z2968,Z3974⟩,⟨Z964,Z2091,Z3445,Z4058⟩⟩,⟨⟨Z318,(R u32 Z1413 32),Z2365,Z3758⟩,⟨Z539,Z1764,Z2700,(R Z3907 u8 8)⟩,⟨(R Z750 u31 31),(R u98 Z1938 98),Z3003,Z3996⟩,⟨Z1065,(R u34 Z2135 34),Z3500,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4127,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1259,(R u108 Z2253 108),Z3613⟩,⟨Z401,Z1490,(R (R Z2456 u44 44) u64 64),Z3813⟩,⟨Z612,(R u34 Z1802 34),Z2788,Z3937⟩,⟨Z814,(R (R Z2005 u111 111) u119 119),Z3220,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4147,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1303 18),(R Z2300 u61 61),Z3652⟩,⟨(R u65 Z443 65),(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z650,Z1867,(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨(R u82 Z914 82),(R (R Z2063 u112 112) u120 120),Z3327,Z4043⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1367 u31 31) u59 59),Z2341,Z3719⟩,⟨Z517,(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨Z720,(R Z1900 u97 97),Z2977,Z3979⟩,⟨(R u82 Z999 82),Z2100,Z3460,Z4063⟩⟩,⟨⟨Z330,(R Z1441 u96 96),(R Z2377 u112 112),Z3763⟩,⟨Z547,Z1770,(R (R Z2724 u55 55) u61 61),(R Z3912 u8 8)⟩,⟨(R u95 Z764 95),(R u98 Z1948 98),Z3071,(R Z4000 u112 112)⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3524,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4132,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1271,(R u108 Z2265 108),Z3618⟩,⟨(R Z405 u88 88),(R u32 Z1504 32),Z2488,Z3829⟩,⟨Z628,(R u98 Z1826 98),(R Z2805 u120 120),Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2010 u111 111) u119 119),(R (R Z3226 u125 125) u128 128),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z184,Z4151,Z184,Z184⟩,(R u82 Z1319 82),Z2320,Z3670⟩,⟨(R u65 Z450 65),(R (R u95 Z1600 95) u96 96),(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨Z654,Z1875,Z2947,Z3964⟩,⟨(R (R Z938 u20 20) u23 23),Z2070,Z3337,Z4048⟩⟩,⟨⟨(R u65 Z238 65),Z1394,Z2345,Z3735⟩,⟨Z524,(R u98 Z1739 98),(R u56 Z2653 56),(R Z3896 u8 8)⟩,⟨Z724,Z1905,Z2990,Z3983⟩,⟨Z1023,Z2109,Z3467,Z4083⟩⟩,⟨⟨Z335,Z1455,Z2384,Z3774⟩,⟨Z556,Z1780,Z2745,Z3918⟩,⟨(R u32 Z780 32),Z1958,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4008⟩,⟨(R Z1126 u88 88),(R u98 Z2163 98),Z3560,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4136 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1282,(R (R u108 Z2275 108) u112 112),Z3633⟩,⟨(R u1 Z420 1),(R u32 Z1516 32),Z2513,Z3835⟩,⟨Z633,(R u108 (R u98 Z1836 98) 108),(R u56 (R u24 Z2878 24) 56),Z3947⟩,⟨(R u82 (R u65 Z866 65) 82),Z2016,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4033 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4157,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3686⟩,⟨Z471,(R u32 (R u24 Z1623 24) 32),(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨Z663,Z1882,(R (R Z2961 u123 123) u125 125),Z3970⟩,⟨Z953,Z2083,Z3385,Z4054⟩⟩,⟨⟨Z288,(R u32 Z1401 32),Z2361,Z3741⟩,⟨Z530,Z1752,Z2681,(R Z3901 u8 8)⟩,⟨(R Z745 u31 31),(R u34 Z1922 34),Z2995,Z3991⟩,⟨Z1053,Z2117,Z3493,Z4099⟩⟩,⟨⟨Z342,(R (R Z1471 u31 31) u61 61),(R u63 Z2392 63),Z3791⟩,⟨Z564,Z1790,(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨(R u32 Z787 32),Z1971,(R (R Z3119 u123 123) u128 128),Z4014⟩,⟨(R (R Z1178 u88 88) u119 119),(R (R Z2195 u44 44) u59 59),Z3575,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
