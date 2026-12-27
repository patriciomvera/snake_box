import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 12175328511995280900106) (lf 2007157)) (node (node (lf 43432789811215) (lf 1982659) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446957) (lf 1080978823360118984) (lf 3408159)) (node (lf 46731190542357) (lf 100617327796375) (lf 136354006221012) (lf 3162467)) (node (lf 1288081172555055126) (lf 175926223011896) (lf 66528037642281) (lf 12214255640))) (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 5436448781) (lf 136905641238745)) (node (node (lf 96217938927759) (lf 128657222615126) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607917) (lf 8929188018558074372242) (lf 3522863)) (node (lf 47832447049751) (lf 94300641405253634983526424) (lf 121510666338508) (lf 3408241)) (node (lf 105563922088080) (lf 1630403) (lf 1630362445917470762) (lf 10940022812))) (node (node (node (lf 1138699) (lf 12483076154) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 44535523106831) (lf 7315628093)) (node (node (lf 44533509398543) (lf 1982693) (lf 44533509398543) (lf 44533509398543)) (lf 133602945179827) (lf 14832803989) (lf 3375425)) (node (lf 1269787) (lf 1414163272303001626) (lf 1859683) (lf 3391869)) (node (lf 1482921) (lf 56630151028807) (lf 132507057873101) (lf 102265185058846))) (node (node (node (lf 13624369291) (lf 131954281152576) (lf 13624369291) (lf 13624369291)) (lf 792729753094504590) (lf 5436465225) (lf 3547567)) (node (lf 1812127763) (lf 16443154611) (lf 118761685827734) (lf 3490127)) (node (lf 8043618171440365453450) (lf 4094124077) (lf 1612345848116297766) (lf 105562780467216)) (node (lf 100616656707719) (lf 5973286983) (lf 132506789224625) (lf 12482723875)))) (node (node (node (node (lf 1597575) (lf 16643981347) (lf 1597575) (lf 1597575)) (lf 12416589993) (lf 120410282221707) (lf 136905641320661)) (node (node (lf 25840603750407) (lf 14631419982) (lf 25840603750407) (lf 25840603750407)) (lf 91882494582086001678942224) (lf 1080978823225868432) (lf 3522847)) (node (lf 116560313360530) (lf 101167352037526) (lf 14698569931) (lf 3424615)) (node (lf 88521357615255) (lf 106115557171361) (lf 132506789404873) (lf 1597464))) (node (node (node (lf 13355786375) (lf 12214640694) (lf 13355786375) (lf 13355786375)) (lf 8633913990596238000266) (lf 14832738507) (lf 136905574121656)) (node (node (lf 113810124955787) (lf 1785957) (lf 113810124955787) (lf 113810124955787)) (lf 132503030800529) (lf 6241853525) (lf 3408183)) (node (lf 118209782145171) (lf 136902151184567) (lf 778327) (lf 3506545)) (node (lf 417827) (lf 11953940565911115726914) (lf 15906726059) (lf 13087506460))) (node (node (node (lf 2885804043) (lf 131953878499386) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 12322848423038629232654) (lf 208914457788476)) (node (node (lf 114909770817679) (lf 131956831289446) (lf 114909770817679) (lf 114909770817679)) (lf 6863008549520194945170) (lf 48934106488855) (lf 3506497)) (node (lf 87421711769747) (lf 12685107371) (lf 8929260084949279064226) (lf 3408255)) (node (lf 1876149) (lf 127007486189767) (lf 1080994218402152620) (lf 117658348077086))) (node (node (node (lf 9887797121270329483274) (lf 13826023502) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96218677297294) (lf 7583965261) (lf 3244303)) (node (lf 5570256915) (lf 16443220149) (lf 5973401673) (lf 3359063)) (node (lf 10478164998020038606860) (lf 4362575901) (lf 128108608413863) (lf 117657408552976)) (node (lf 127005338427527) (lf 14564270279) (lf 132506722107568) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 14631157806) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 8043708269824413548682) (lf 1103514964915290292)) (node (node (lf 81605370723237347941498886) (lf 128656685744206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849709) (lf 133605092925651) (lf 3162407)) (node (lf 17044108140551) (lf 31339772813337) (lf 990912328639266970) (lf 3342697)) (node (lf 87971601793166) (lf 106115490054320) (lf 136905372803273) (lf 827416))) (node (node (node (lf 11208417415) (lf 16241836086) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 15906513101) (lf 1990891)) (node (node (lf 113811198697607) (lf 16107913328) (lf 113811198697607) (lf 113811198697607)) (lf 8855234388183685070992) (lf 14564368595) (lf 3522871)) (node (lf 118209782145159) (lf 864792845495992488) (lf 6376054815) (lf 3252619)) (node (lf 1466531) (lf 1679561) (lf 15772246187) (lf 126454307012636))) (node (node (node (lf 9597722763) (lf 13087801408) (lf 9597722763) (lf 9597722763)) (lf 26941189349391) (lf 113813078204559) (lf 3195139)) (node (node (lf 6493974569610265067656) (lf 16242262122) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852171315) (lf 12617996333166656798742) (lf 3195205)) (node (lf 120407060603027) (lf 12550824091) (lf 893029) (lf 3539327)) (node (lf 56628540153895) (lf 127008023109831) (lf 62129722499121) (lf 126454441230366))) (node (node (node (lf 918820095555379338) (lf 1786051) (lf 918820095555379338) (lf 918820095555379338)) (lf 62125695688749) (lf 7583965201) (lf 3211543)) (node (lf 12013723795) (lf 30239992635415) (lf 8120901717) (lf 3318163)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 8486322021408760414342) (lf 15638077641) (lf 16443662515) (lf 14362632278)))) (node (node (node (node (lf 1006706695) (lf 131953073193006) (lf 1006706695) (lf 1006706695)) (lf 102816082665643) (lf 5436448843) (lf 66527500640313)) (node (node (lf 113809185431691) (lf 14631485526) (lf 113809185431691) (lf 113809185431691)) (lf 106114751783057) (lf 133605361377491) (lf 3408175)) (node (lf 47832447000599) (lf 66524279136281) (lf 761933) (lf 3457387)) (node (lf 106113677910173) (lf 581699) (lf 9150666052578913616040) (lf 16107044888))) (node (node (node (lf 13745036271623) (lf 13087752250) (lf 13745036271623) (lf 13745036271623)) (lf 11879686315) (lf 15906480269) (lf 1925307)) (node (node (lf 7600842263877932630150) (lf 15705350250) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 32439284424723) (lf 14832836821) (lf 3473723)) (node (lf 7896026205551422750854) (lf 1116998273120764072) (lf 193520355475544) (lf 3539321)) (node (lf 1384611) (lf 1876173) (lf 7315742765) (lf 136349911810076))) (node (node (node (lf 10403045515) (lf 12885729344) (lf 10403045515) (lf 10403045515)) (lf 1360113478899384334) (lf 114363102445710) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 16644980856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852236853) (lf 119311441649815) (lf 3162443)) (node (lf 120407194820755) (lf 35738222026797) (lf 1941733) (lf 10939924496)) (node (lf 56628540137479) (lf 7896134315035445444742) (lf 1657386792527724592) (lf 136350046027806))) (node (node (node (lf 25839664226315) (lf 15705071722) (lf 25839664226315) (lf 25839664226315)) (lf 35737416622097) (lf 114912858284177) (lf 3391773)) (node (lf 14161436819) (lf 1396146124410372118) (lf 8120901657) (lf 3473761)) (node (lf 8117414155484147122316) (lf 851282596235411612) (lf 66528037642343) (lf 10469212184)) (node (lf 3825606697) (lf 15638012041) (lf 16309313715) (lf 15435874339))))) (node (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 120410416455883) (lf 8121131093)) (node (node (lf 43433863553039) (lf 16643981379) (lf 43433863553039) (lf 43433863553039)) (lf 35737416572945) (lf 941365585509941392) (lf 3440927)) (node (lf 99516339626131) (lf 101167352135846) (lf 136354006221000) (lf 3309923)) (node (lf 1288081172555055118) (lf 175926223011888) (lf 108807751456828358694338600) (lf 12482723864))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 129204361715851) (lf 7315628109) (lf 136905641107641)) (node (node (lf 113810124972175) (lf 131955757547606) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 8929206032956583854226) (lf 3178801)) (node (lf 84023517546404981246148614) (lf 106115288719541) (lf 121510666338460) (lf 3441009)) (node (lf 105563922071696) (lf 1663171) (lf 1630362445917274154) (lf 100066027552796))) (node (node (node (lf 1006739467) (lf 15369453626) (lf 1006739467) (lf 1006739467)) (lf 11879686285) (lf 12322848423588720623686) (lf 208914994790492)) (node (node (lf 10035389090457605750796) (lf 16643981413) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 102816619585683) (lf 16443416725) (lf 3408193)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 13060754226330580041762) (lf 3416479)) (node (lf 1876137) (lf 56630687948871) (lf 132507057873069) (lf 105563719991326))) (node (node (node (lf 13624500363) (lf 16241918016) (lf 13624500363) (lf 13624500363)) (lf 96768768688294) (lf 7583965263) (lf 3383707)) (node (lf 3422740499) (lf 12685090997) (lf 118211594469526) (lf 3539279)) (node (lf 8043618172539877081226) (lf 4094124061) (lf 1612345848116068390) (lf 9664225296)) (node (lf 127005875314855) (lf 5973352521) (lf 132506990739664) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 129207314800843) (lf 136905641320629)) (node (node (lf 43432789794823) (lf 13825253454) (lf 43432789794823) (lf 43432789794823)) (lf 91882494649641645356941328) (lf 1728595) (lf 3178789)) (node (lf 116560313417877) (lf 100617260679318) (lf 120410684874907) (lf 3457383)) (node (lf 88521357615247) (lf 106115557105825) (lf 132506789404841) (lf 13825064984))) (node (node (node (lf 10134610055) (lf 126456051843126) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 15906480331) (lf 136905573990584)) (node (node (lf 113811198697611) (lf 1876186) (lf 113811198697611) (lf 113811198697611)) (lf 132504104607889) (lf 7852466261) (lf 3424567)) (node (lf 100615985488007) (lf 136901614297257) (lf 778319) (lf 3539313)) (node (lf 811043) (lf 1646787) (lf 130307900137643) (lf 113260167282716))) (node (node (node (lf 5033287691) (lf 16241868858) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 114912858300615) (lf 3129438)) (node (node (lf 114910844559501) (lf 16242229350) (lf 114910844559501) (lf 114910844559501)) (lf 8929061900174174208146) (lf 12617996333166656897094) (lf 3522881)) (node (lf 87421711769739) (lf 12685107355) (lf 8929278099347788546210) (lf 3441023)) (node (lf 1026919682631073954) (lf 113812943986823) (lf 1067481769849749676) (lf 14631026718))) (node (node (node (lf 95117487743115) (lf 14362001475) (lf 95117487743115) (lf 95117487743115)) (lf 1450033) (lf 5436448785) (lf 3326223)) (node (lf 10403094675) (lf 16443154581) (lf 8120901719) (lf 3424599)) (node (lf 103914654638235) (lf 4094074909) (lf 127008828350631) (lf 14630912016)) (node (lf 127005875298439) (lf 15638012103) (lf 1085497268139327664) (lf 13825064995)))) (node (node (node (node (lf 1597587) (lf 15369355310) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 8634004080183119200394) (lf 1117027413064843444)) (node (node (lf 81605370723245044522893318) (lf 131955220676686) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 106114751783081) (lf 118211795902611) (lf 3211559)) (node (lf 30238650343447) (lf 35737953558553) (lf 1810525) (lf 3359083)) (node (lf 87971601760398) (lf 106115490054304) (lf 136905372803241) (lf 1875992))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 14027432077) (lf 1990875)) (node (node (lf 113811198828687) (lf 1982682) (lf 113811198828687) (lf 113811198828687)) (lf 8855301943827363070096) (lf 14832804051) (lf 3326265)) (node (lf 819742003734659206) (lf 1116998273120780468) (lf 6375989279) (lf 3375481)) (node (lf 1859747) (lf 1745097) (lf 1062978719843958954) (lf 128653330300956))) (node (node (node (lf 10403029131) (lf 113262583201856) (lf 10403029131) (lf 10403029131)) (lf 26941189316623) (lf 114363102478534) (lf 3227907)) (node (node (lf 7674638247921714299016) (lf 136355146301546) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094107701) (lf 12617996332616565440534) (lf 3293509)) (node (lf 102814874558603) (lf 846779546229620890) (lf 958565) (lf 9663873040)) (node (lf 30239724199943) (lf 118211393151111) (lf 62129454063665) (lf 128653464518686))) (node (node (node (lf 918828891648401546) (lf 1876163) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622121) (lf 132505178595533) (lf 3424537)) (node (lf 14161207443) (lf 1396146674501828646) (lf 5973385241) (lf 3375457)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 127558852591782) (lf 131951059927056)) (node (lf 8486322024707295297670) (lf 14027399305) (lf 134706483716307) (lf 1785891)))) (node (node (node (node (lf 1543626759) (lf 16241770542) (lf 1543626759) (lf 1543626759)) (lf 96218878664843) (lf 6241755211) (lf 1693419988130267224)) (node (node (lf 87420906365063) (lf 14362124374) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 120410953375891) (lf 3440943)) (node (lf 30238650327059) (lf 35737953542169) (lf 761885) (lf 3539307)) (node (lf 106113677910161) (lf 614467) (lf 1925227) (lf 1982488))) (node (node (node (lf 40133852274697) (lf 113262180548666) (lf 40133852274697) (lf 40133852274697)) (lf 12684992683) (lf 8707854109071898132620) (lf 1794235)) (node (node (lf 7600842271574514024582) (lf 16107044965) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11289650596080848748562) (lf 16443449557) (lf 3506491)) (node (lf 31337759301641) (lf 1531963) (lf 193520355475536) (lf 3187075)) (node (lf 1417379) (lf 1876181) (lf 7584194637) (lf 10603487262))) (node (node (node (lf 11476787339) (lf 15369502784) (lf 11476787339) (lf 11476787339)) (lf 1360112928808026126) (lf 113813011087502) (lf 3449251)) (node (lf 1204243) (lf 12416622771) (lf 118211661586583) (lf 3342667)) (node (lf 102815008776331) (lf 35738222026781) (lf 2007269) (lf 95667175669776)) (node (lf 88859811120682653817520134) (lf 8486430125394151096454) (lf 1657386792259289136) (lf 11678277678))) (node (node (node (lf 17043571204103) (lf 16107044931) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446959) (lf 132505178595473) (lf 3490077)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 136903762043093) (lf 3490145)) (node (lf 8117414157133615890572) (lf 1581121) (lf 62129454243913) (lf 10603446296)) (node (lf 3288670217) (lf 8560262142083443769480) (lf 16309182643) (lf 15436374118))))) (node (node (node (node (node (lf 1204359) (lf 1982499) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 129206509478091) (lf 8121131061)) (node (node (lf 25840603750411) (lf 16644595832) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446953) (lf 1080978823360118928) (lf 3473695)) (node (lf 117110136348821) (lf 101167352135830) (lf 136354006204616) (lf 3359079)) (node (lf 1288081172555022350) (lf 175926222979120) (lf 108807751488355205353373736) (lf 12885426200))) (node (node (node (lf 9597689991) (lf 113261912113206) (lf 9597689991) (lf 9597689991)) (lf 6862972516324592599178) (lf 7315496973) (lf 136904835801273)) (node (node (lf 113811198713999) (lf 16242098262) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 1744981) (lf 3162419)) (node (lf 100615985488019) (lf 136901614297269) (lf 121510666272924) (lf 3457393)) (node (lf 319523) (lf 1728707) (lf 1630361895557480490) (lf 102265050841116))) (node (node (node (lf 2885787659) (lf 126456320278586) (lf 2885787659) (lf 2885787659)) (lf 15906250925) (lf 12322848423588720623630) (lf 208914994790460)) (node (node (lf 10035389090457605750792) (lf 16644874360) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 133603213631667) (lf 9003002018649834406036) (lf 3440961)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 133606435250403) (lf 3359103)) (node (lf 1482925) (lf 98530627489893313900199942) (lf 132507057627309) (lf 13087522846))) (node (node (node (lf 7453250302387237781643) (lf 136352327729216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688270) (lf 5436465169) (lf 3244301)) (node (lf 5570224147) (lf 12416622741) (lf 1777753) (lf 3162451)) (node (lf 51131384569877) (lf 4362575925) (lf 1612345298024710182) (lf 13087408144)) (node (lf 100617059360903) (lf 7047159881) (lf 132506990739632) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 105564793733166) (lf 1335435) (lf 1335435)) (lf 12416524425) (lf 120410416439435) (lf 136905641074869)) (node (node (lf 43433863667727) (lf 15369617486) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783085) (lf 1522262859110170642) (lf 3309861)) (node (lf 1237015) (lf 1515577) (lf 14698569883) (lf 3539303)) (node (lf 88521357582479) (lf 106115288670369) (lf 136904835915977) (lf 14362001432))) (node (node (node (lf 11208351879) (lf 128655075131446) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 13758980237) (lf 1121530463204868280)) (node (node (lf 96217938911367) (lf 15436824678) (lf 96217938911367) (lf 96217938911367)) (lf 7084346957107568115856) (lf 7852499029) (lf 3473719)) (node (lf 118208171532423) (lf 136902151184565) (lf 778271) (lf 3309941)) (node (lf 1368227) (lf 1679555) (lf 15772442827) (lf 117658213859356))) (node (node (node (lf 2885902347) (lf 136351925076026) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 114912858300559) (lf 3162371)) (node (node (lf 114910844559497) (lf 136354877866086) (lf 114910844559497) (lf 114910844559497)) (lf 1482805) (lf 103366625961301253300994070) (lf 3547567)) (node (lf 102815008792731) (lf 102816351084699) (lf 827491) (lf 3473791)) (node (lf 1368103) (lf 127008023060679) (lf 1080994217999302828) (lf 10604027934))) (node (node (node (lf 112709673787531) (lf 14362894422) (lf 112709673787531) (lf 112709673787531)) (lf 35737416622125) (lf 7583965257) (lf 3490065)) (node (lf 12013707411) (lf 9002857885867424759956) (lf 5973401625) (lf 3490135)) (node (lf 103914654638221) (lf 106115557187765) (lf 127558852821190) (lf 15369109520)) (node (lf 6715398561535624495238) (lf 13490512009) (lf 16443662563) (lf 13825761358)))) (node (node (node (node (lf 873787397950750854) (lf 126455514972206) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831894059) (lf 8634058123378647646346) (lf 2039929)) (node (node (lf 87420906365067) (lf 16242032718) (lf 87420906365067) (lf 87420906365067)) (lf 97318524493969) (lf 133605361361107) (lf 3162411)) (node (lf 47830836387863) (lf 66524816023607) (lf 761941) (lf 3391851)) (node (lf 87421510402190) (lf 106115489988768) (lf 8855486620552901755048) (lf 15435874328))) (node (node (node (lf 13356032135) (lf 105565599039546) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 15906611405) (lf 1990843)) (node (node (lf 6420178585566483398790) (lf 16644784248) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1466419) (lf 16443416787) (lf 3359035)) (node (lf 963857191810515078) (lf 1116994424628740264) (lf 6241853521) (lf 3424633)) (node (lf 434221) (lf 1876169) (lf 1941613) (lf 131951865233436))) (node (node (node (lf 11476770955) (lf 117660629778496) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 936862535504150670) (lf 3293443)) (node (node (lf 7674638256168252850316) (lf 16242311280) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852204085) (lf 119311441748167) (lf 3342661)) (node (lf 120407060603019) (lf 1548349) (lf 1876195) (lf 85771570872336)) (node (lf 56628540203047) (lf 127007486173319) (lf 1657386792527921232) (lf 131951999451166))) (node (node (node (lf 918828892453707914) (lf 15435874371) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189333009) (lf 114912858316945) (lf 3490073)) (node (lf 12013756563) (lf 1396146674501828630) (lf 8120901705) (lf 3408225)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 127008761233574) (lf 16241524752)) (node (lf 3288670247) (lf 15638143177) (lf 134706483585203) (lf 1786019)))) (node (node (node (node (lf 2617368583) (lf 136351119769646) (lf 2617368583) (lf 2617368583)) (lf 129204361732267) (lf 7315497035) (lf 1693419988130136120)) (node (node (lf 96216999387271) (lf 15369683030) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849681) (lf 133605092909203) (lf 3457327)) (node (lf 47830836371475) (lf 66524816023605) (lf 121510733455517) (lf 3309933)) (node (lf 106113677893777) (lf 680003) (lf 59930565173291) (lf 16643981336))) (node (node (node (lf 92368641532038) (lf 117660227125306) (lf 92368641532038) (lf 92368641532038)) (lf 11611234445) (lf 1695823) (lf 133056612221114)) (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 102816619602099) (lf 14564368533) (lf 3522875)) (node (lf 10330573028832560988180) (lf 33539064422427) (lf 193520355442768) (lf 3219847)) (node (lf 1482915) (lf 1026937276964864194) (lf 7584194605) (lf 10940039198))) (node (node (node (lf 13624270987) (lf 126456722931776) (lf 13624270987) (lf 13624270987)) (lf 97318524510375) (lf 1712209) (lf 3482023)) (node (lf 1543675923) (lf 12685058227) (lf 118761685926086) (lf 3359055)) (node (lf 120407194820747) (lf 4362575931) (lf 1892455) (lf 100065222246416)) (node (lf 100617059377319) (lf 8486466154191170060422) (lf 132507057856721) (lf 12214255651))) (node (node (node (lf 25839664226311) (lf 16107724912) (lf 25839664226311) (lf 25839664226311)) (lf 62125695688721) (lf 132505178579089) (lf 3522845)) (node (lf 1220629) (lf 101717107957911) (lf 136903762043081) (lf 3514795)) (node (lf 1302559) (lf 35738222010417) (lf 62129454243881) (lf 286744)) (node (lf 7046832169) (lf 1663051) (lf 133605898215603) (lf 15704342563))))) (node (node (node (node (node (lf 1335431) (lf 1982627) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 113813212455051) (lf 13724918087123332661300)) (node (node (lf 43432789794827) (lf 117661569302606) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446929) (lf 1080978823360086160) (lf 3490079)) (node (lf 98966516703378) (lf 828762948696850582) (lf 14832853203) (lf 3408231)) (node (lf 10551960965571011592206) (lf 106115557171377) (lf 136905372803303) (lf 548888))) (node (node (node (lf 11208302727) (lf 14631223350) (lf 11208302727) (lf 11208302727)) (lf 8633913991695816810658) (lf 14027432139) (lf 136905574121688)) (node (node (lf 96217938911371) (lf 136353804124246) (lf 96217938911371) (lf 96217938911371)) (lf 132504104607913) (lf 5973385299) (lf 3359031)) (node (lf 118208171532435) (lf 106115288719529) (lf 121510263619740) (lf 3482023)) (node (lf 352291) (lf 1859779) (lf 15906726115) (lf 105563585773596))) (node (node (node (lf 1812062219) (lf 128655343566906) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 12322848423588720590862) (lf 208914994659388)) (node (node (lf 97317584773263) (lf 128658296356966) (lf 97317584773263) (lf 97317584773263)) (lf 133602945163411) (lf 1761367) (lf 3473729)) (node (lf 32437673615371) (lf 12685107379) (lf 8634112179769926238370) (lf 3383707)) (node (lf 1876141) (lf 118211393167559) (lf 1080994218402152652) (lf 113260301500446))) (node (node (node (lf 15944059559947) (lf 13825065027) (lf 15944059559947) (lf 15944059559947)) (lf 96768768655502) (lf 62127843434513) (lf 3211535)) (node (lf 3422773267) (lf 16443187381) (lf 5973401685) (lf 3342675)) (node (lf 10478164998020038606868) (lf 4362575917) (lf 128108608643239) (lf 113259361976336)) (node (lf 127005875364007) (lf 14027399367) (lf 132506990543024) (lf 12886237248)))) (node (node (node (node (lf 1597579) (lf 13087653934) (lf 1597579) (lf 1597579)) (lf 15637881001) (lf 129206509461643) (lf 1117027414004498612)) (node (node (lf 81605370651179753903570950) (lf 126457662455886) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 97318524526737) (lf 120410953392339) (lf 3326245)) (node (lf 17044108140563) (lf 35737953558581) (lf 14698504347) (lf 3309929)) (node (lf 87971601793174) (lf 869298094524989600) (lf 136904835915945) (lf 1785880))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 14832771277) (lf 136904768684216)) (node (node (lf 113810124955783) (lf 15705260138) (lf 113810124955783) (lf 113810124955783)) (lf 8855301943827497320616) (lf 7852433429) (lf 3506487)) (node (lf 118209782210711) (lf 136902151184553) (lf 6376054863) (lf 3342709)) (node (lf 1400995) (lf 1745091) (lf 15772442795) (lf 14631010332))) (node (node (node (lf 5033385995) (lf 12885450816) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 114912858267791) (lf 3187075)) (node (node (lf 114910844690577) (lf 131957099724906) (lf 114910844690577) (lf 114910844690577)) (lf 3825639475) (lf 12617996333166656897046) (lf 3178821)) (node (lf 120407194837147) (lf 12550824107) (lf 860261) (lf 3506559)) (node (lf 30239724216359) (lf 118210990497927) (lf 1974385) (lf 15369224222))) (node (node (node (lf 95118293049483) (lf 1785923) (lf 95118293049483) (lf 95118293049483)) (lf 26941189365777) (lf 5436416017) (lf 3522833)) (node (lf 10403111059) (lf 1499191) (lf 66526426882073) (lf 3539287)) (node (lf 121506840682637) (lf 106115557187757) (lf 127558852821158) (lf 126453501706256)) (node (lf 8486285992611741450374) (lf 14564335817) (lf 16443662547) (lf 14362001443)))) (node (node (node (node (lf 1105927) (lf 128654538260526) (lf 1105927) (lf 1105927)) (lf 90068884532266470469812234) (lf 1679437) (lf 66528306077785)) (node (node (lf 96216999387275) (lf 136353267253326) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849705) (lf 133604958691475) (lf 3359023)) (node (lf 30238247673863) (lf 31339772715033) (lf 6241820701) (lf 3441003)) (node (lf 88521357631633) (lf 106115221553312) (lf 9150634525732254580904) (lf 15704342552))) (node (node (node (lf 7305658333200028598407) (lf 12482797626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234829) (lf 14832738445) (lf 1925339)) (node (node (lf 7600770206283894702214) (lf 15436914790) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 32439284441139) (lf 14295916693) (lf 3391803)) (node (lf 963870385950048390) (lf 1116998273120780456) (lf 1585318752055656528) (lf 3449251)) (node (lf 10773348927599370633250) (lf 1745101) (lf 7584194667) (lf 16241623068))) (node (node (node (lf 13624254603) (lf 14631305280) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417102) (lf 114363102478478) (lf 3326211)) (node (node (lf 7674638256168252850312) (lf 136355548954736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094074901) (lf 119311441748119) (lf 3211591)) (node (lf 102815008776339) (lf 35738222026805) (lf 1908965) (lf 86871082516496)) (node (lf 56628003266567) (lf 127008023044231) (lf 1657386792527921200) (lf 16241639454))) (node (node (node (lf 1171471) (lf 15436636262) (lf 1171471) (lf 1171471)) (lf 62125695688745) (lf 132505178595529) (lf 3522841)) (node (lf 14161240211) (lf 1396146674501730326) (lf 5973286937) (lf 3440993)) (node (lf 8117414157133615939724) (lf 864795044787683500) (lf 1908841) (lf 136349106503696)) (node (lf 3825541159) (lf 14564270217) (lf 16309313747) (lf 1876131)))) (node (node (node (node (lf 4764852231) (lf 102266795671606) (lf 4764852231) (lf 4764852231)) (lf 129204227498123) (lf 6241787981) (lf 1693419987324829752)) (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 8043744303020015894674) (lf 3506479)) (node (lf 30238650327047) (lf 66524816023577) (lf 121510733389981) (lf 3375473)) (node (lf 88521290514576) (lf 811075) (lf 1630362445917470794) (lf 86871887822876))) (node (node (node (lf 109962438189190) (lf 14631256122) (lf 109962438189190) (lf 109962438189190)) (lf 15906218155) (lf 44535523139655) (lf 7852499005)) (node (node (lf 26939175854089) (lf 1982565) (lf 26939175854089) (lf 26939175854089)) (lf 100617462112403) (lf 16443482325) (lf 3350935)) (node (lf 10330573028832560988168) (lf 1414163272303001642) (lf 193520221225040) (lf 3375485)) (node (lf 1417385) (lf 1630279) (lf 110016382146554406048989228) (lf 95668115193886))) (node (node (node (lf 11476885643) (lf 128655746220096) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 5436465229) (lf 3514795)) (node (lf 1812111379) (lf 12148170901) (lf 118761685926038) (lf 3457359)) (node (lf 120409073901723) (lf 4094124085) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 127005338443943) (lf 5436416071) (lf 132507057660081) (lf 12215148598))) (node (node (node (lf 25840603766799) (lf 1982531) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605713) (lf 132505178546321) (lf 3359007)) (node (lf 15944596496403) (lf 101717107859607) (lf 119311374647496) (lf 3539297)) (node (lf 17044242358287) (lf 1441187618913452080) (lf 66528037642313) (lf 1335320)) (node (lf 7046897705) (lf 12175202411205714526218) (lf 1099011914909499570) (lf 15704809578))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203613e82871019 0x20343ad827b0ec1 0x236e2958442901b 0x115a46ec3ef0779) (w 0x1c1246fc45b07ce 0x1d1c33f48e18e8e 0x238e39b869a8cff 0x15e4472c4f90f29)) (q (w 0x23a63a386c091cf 0x23ae46b84f90f31 0x23b6052847508ad 0xe14365c6610d95) (w 0x233647288cc91df 0x1a1c1c2865f0d91 0x23c639b873491cb 0x1cdc39146c58d8a))) (q (q (w 0xfbc28247238e6a 0x23d63a3869691e7 0x1cd639a87370ded 0x14b429e48f78a7a) (w 0x23ee2bc861a91f3 0x61447ec67f0de5 0x198c3a2864a91ff 0x240e3a387449203)) (q (w 0x14f4482c64b0de6 0x23864708732920f 0x1dba35ac7470d69 0x1d5a484c8c908e2) (w 0x1c2a485c7d508e2 0x240c399490d8cba 0x1a5e47486969207 0x1162487c2070b31)))) (q (q (q (w 0x109c46e49118056 0x1c7a48ac4591227 0x24663a289178e8e 0x11d623a84790779) (w 0x1a2248dc4070779 0x1bf4336491d8cc2 0x247e0ea82548cdb 0xe12490c8f50e3d)) (q (w 0x1d3c325492384f6 0x192c3308750924b 0x1c9c34246898d12 0xd6c3da49278d3a) (w 0x24ae1df84589253 0x2262496c4710a79 0x245422d492f8a52 0x24c629687ca922b))) (q (q (w 0x1f04499c21504ad 0x13e43c647bf8f7e 0x22b249bc4eb126b 0x1a9249cc89907a2) (w 0x6dc15d868b0e76 0x1a9609781948577 0x24ee1f585690b2d 0x24f6239840708a5)) (q (w 0x184a1bfc35d06fd 0xd7c322493f85ce 0x10c42f249418c0a 0x9c01f49438bd2) (w 0xf9c1f784e0804f 0xd41e681ee928b 0x1c1648b8704928f 0x16dc2bc85630baa))))) (q (q (q (q (w 0xf6c23983bc922f 0x44c0c2494987ce 0x253635a86c09297 0x253e1ae8381067e) (w 0x1bd24a8c5870bc9 0x6424a9c7410e86 0x1fc400a49558166 0x1bf437d495790da)) (q (w 0x1b7a4adc6c912b3 0xa9c1cb46df8e4e 0x1b8637e86e092bb 0x14ea4afc65b0d55) (w 0x1d0c361496191fa 0x1d0c35b49638e82 0x524b3c68112cb 0x523fac8710fea))) (q (q (w 0x523f3c8510fce 0x1b523f1c8390fc6 0x20e634783a90cb2 0x192a4b4c3d108a5) (w 0x9141ca474b8e96 0x25b60f3826292d7 0x25be40880b31111 0x25c63fa80a91111)) (q (w 0x9644b9c65d0d39 0xc3417b49758d8e 0x1fde3fb801492ef 0x1d1c3534979877a) (w 0xbdc4bec6c112f7 0xbdc32f86ae92ff 0x1cdc37549818d0e 0x260e3a386e88dd7)))) (q (q (q (w 0x26162ed86610e55 0x1f7e41187df0029 0x192c34e87270e99 0x1a82411c2590d3b) (w 0x262612c89878cc2 0xe524c5c21b04c9 0x79c185498d851a 0x26464c186f2931f)) (q (w 0x1a1a3a0c7430e81 0x81c0e546878cbe 0x1ba647486e89327 0x197e32f86fb0a75) (w 0x72a4cac0a90321 0x2cc1324997851a 0x22743f881ca9333 0x227636783a88fe3))) (q (q (w 0x19660db86590d1d 0x265a347c0a70321 0x182c4c949978526 0x6b4315862f0ab6) (w 0x266e26d845a9327 0x267612c88f50de5 0xc2a4cfc95b0705 0x1fd24d0c1ad0362)) (q (w 0x268e0af815b02ae 0x56c4d2c0a70329 0xe841d284e2934f 0x26ae05981949353) (w 0x63a4d6c29b0721 0x56400a49af82b2 0x1b763a386dc9363 0x1a124d9c4470de6)))))) (q (q (q (q (q (w 0x1aaa4dac4470dbe 0xa841ca48e391c6 0x6b40d88302936f 0x114c02e80b49373) (w 0xe841ee49bb88b2 0x205c48b8814937b 0xb7418148179032 0x205e40b881c937f)) (q (w 0x26e40f389bf132d 0x26fe0f385729373 0x18c4e0c1e704d1 0x2ac22c845707ba) (w 0xe0c47487449387 0xd6c3d847458c96 0x18d443148e9908a 0xe841d38574938b))) (q (q (w 0x27262bc8562938f 0x52472c8e50309 0x523edc7db101e 0x52407c9a91342) (w 0x1f5a3f6c8690fda 0x88413249a18a5a 0x249c0c249cb8156 0x25242f449cd84b2)) (q (w 0x7be0d681ee939f 0x179c2f283f10b2d 0xb842f882ca93a3 0x774149826693a7) (w 0x1d3e37e874e93ab 0x18a24ebc6890309 0x17a24ecc5570ab6 0x12224edc3ef07ea)))) (q (q (q (w 0x116422d83ef084e 0x277e32e872493bb 0xfee23b858907f5 0x27862ac84310b99) (w 0x278e1d983b70911 0x187a389c7470e25 0x1162391c5d50e46 0x8541a1474787aa)) (q (w 0x70419949e586c6 0x71419a4333866e 0x9e41c24337837e 0x9e44ba838493cf) (w 0x179421885ca92eb 0x27a60e1820f0bd2 0x28c0ea89750ed5 0x14ac444885712de))) (q (q (w 0x754456496f80ee 0xb8c1bc4975904e 0x27b6399861e93d7 0x172a4f7c45d08b1) (w 0x15e439149f18ab2 0x25341a047238b6e 0x1cec326494d8702 0x6dc000868b13e7)) (q (w 0x1f04051875e93eb 0x13e430e49f79076 0x27ee10a825a93f3 0x1a5e12b86970705) (w 0x27fe13c89fd86ba 0x1936327864d0001 0x14fa327c3e71379 0x1d043904a0189f2))))) (q (q (q (q (w 0x281601984589407 0x193e22d864f08ad 0x1a62503c2390451 0x1e7234cc6b70e86) (w 0xe4235bc313062a 0x282e1538a0986f2 0x2072506c1bf0382 0x2252507c84d042a)) (q (w 0x14ac4444a118a56 0x285623b83bc9427 0x1af250bc1d504b5 0xd8c32346618cc2) (w 0xc644fc46bd8a36 0x6cc2aa854893f3 0x286635a873e8a93 0x116a50dc0af0325))) (q (q (w 0x14a44434a1d8816 0x287e295892f0816 0x1cd629f87350c3d 0x2886238827d0bb5) (w 0x1b1a511c5790c3d 0xd6c4a64a258cba 0x1c965128724929b 0x289602f805b0321)) (q (w 0x99238cc7270e31 0x992393c23b0482 0x1d0c38a4a278402 0x28a619383908e2b) (w 0x178a515c661067d 0x248412b4a2d8b12 0x10f405789709243 0x55c41f49719426)))) (q (q (q (w 0x1cec3724a2f82b2 0x1cd2518c6cf0dcb 0x1b6239ac4710af2 0x22144d846d98e76) (w 0x9e43b949b1916a 0x93c13d8a339032 0x28ce4068a32946b 0x218a51bc5b70c91)) (q (w 0x219251cc8570c66 0x16dc2ec4a3b8632 0x1c2639b8708947b 0x28fe0f782030609) (w 0x115a520c3d108b5 0xd8c3d34a4380b2 0xc401a84e2948b 0x292625c83bc948f))) (q (q (w 0x114a525c0b308ad 0x142426e4a4d878e 0x29460e282b2949f 0x9542b0859d0bad) (w 0x179c105859694a7 0xf4c2714a558bc6 0xbdc471825494af 0x2966057845a91c7)) (q (w 0x184252dc4b30779 0x2976313862f05ce 0x14424c4c9890e71 0x100c22a499b9336) (w 0x15dc300862694bf 0x1c7c39f85d70c86 0x298e2bb862e94c3 0x1c7c34d870b14a5))))))) (q (q (q (q (q (q (w 0x1ab4331865b0cba 0x15e417b86a70d56 0x165232dc1d50632 0x1976313862b041e) (w 0x1aae2ed87050ac5 0x196a382c20b0c5d 0x88c134465b84fa 0x2784124896a8e17)) (q (w 0x2786059845a92d7 0x26260ea89891445 0x7ba350c9850d41 0x28fc18549858406) (w 0x1e243bf8014947f 0xe5c17183948eff 0x44f986ce8f13 0xec01c86cf8752))) (q (q (w 0x4f409f810101fe 0xee0dc80148073 0x297207fc27d1311 0x642080c6270ab6) (w 0x15dc31441b9812a 0x20e641c81b693e7 0x294e46581d51035 0x1b0433186a705ee)) (q (w 0x15542a34663870a 0x1a9e1f483d88a8f 0x14924cfc99f0a71 0x1ca2291c523076e) (w 0x126426f45258dfa 0xbd44be838494cb 0x10bc21b80d285eb 0x14c408a818092fb)))) (q (q (q (w 0x29a6191899694cf 0x29a4535c2bf0609 0x240c30e4997932e 0x241429c49038c96) (w 0xfc41f3857294d3 0x172e21a85ca94db 0x29be26d84d90989 0xfa2cfc5b70b3d)) (q (w 0x834014c02907da 0xfb62c385e8841b 0x29c626889910a79 0x172a539c5770bd1) (w 0x29d62f485e3048a 0x179453bc5c50779 0x18c42514a7993b6 0x23f429e4a7b8c6e))) (q (q (w 0x29fe0a1818094fb 0x15e427c88f70c3d 0x354012803e9503 0xf44271402581b2) (w 0x289e51382689507 0x2a1622c802d1375 0x1162521c0611485 0x149437d4a878146)) (q (w 0x15ec23685d48a4b 0x1bee0a7819088db 0x175253eca7d0301 0x118429e4a8988c6) (w 0x2a3627c85389517 0x1344325874f0dd9 0x1d263a4864a8e9f 0xea2547c51b14d1))))) (q (q (q (q (w 0x1cfc32246d58daa 0x258e4b186489523 0x1d3a376c6fd0dd9 0x19843a8474f8242) (w 0x2a5632583451527 0x137a358c6cd0d61 0x114a54bc4dd0066 0x137254cc457005e)) (q (w 0xf7254dca9707b6 0x60a1eec4531532 0xc40f74a9d91fa 0x60254fc303060a) (w 0x24643254aa18242 0x2a8e19383029233 0x15ba552c0f30609 0x190a553c58f03c6))) (q (q (w 0xf62554c5d51406 0x2aae2b6856f006a 0x15d2556c3d50ae9 0x189a487c56d121e) (w 0xb422c4aaf8b0e 0x2ace10385949563 0xea255ac50509b9 0x28c41d446d38da6)) (q (w 0xd04549864a9463 0x2ade1e884dc9527 0x60a55cc5870bc5 0xc4c1c24abb8102) (w 0x2044da8182957b 0x2afe194862a936b 0x9a2a4c3a70a91 0x6cc2a34027840a)))) (q (q (q (w 0xb2e0d882ca8a8f 0x7ca0f6c1ad03d9 0xe9424f41f3835a 0x18462ad8610893f) (w 0xf622a5c1b30a95 0xe9425143d98742 0x8960d782248947 0x8a2113c1af044d)) (q (w 0xe8c2084229835e 0x12861d284a08823 0x24ea0f8c1ad03e1 0xe841ed493b8aae) (w 0x183e2ad860e87b7 0x24fa164c1b10591 0x156c309493f8ab6 0x10561d184148c27))) (q (q (w 0x244a209c3a30825 0x155c2ca49138746 0x16662ab85988b2b 0x171a2e6c5590b99) (w 0x15642e445c78ab2 0x165e2ab85968b93 0x28ca4e9c1b113a5 0x25c44984a3386f6)) (q (w 0x281e0d78a0692e3 0x29ea353c3a10d4d 0x6b44a34a7b874a 0x10061cd8400928f) (w 0x85a1ffc39b07fd 0x153c2c14217834e 0x16162a785848b07 0x16fa303c5530c0d)))))) (q (q (q (q (q (w 0xe7424645bf8aa2 0x76e0d281da873b 0x150a1e2c3990789 0x14b44a5448d8356) (w 0xfee1e483fa8a87 0x25224a5c0a70e15 0x202c4d849498742 0xaee0d482ba9363)) (q (w 0x265a4dcc3871371 0x3c4e149978022 0x25be4b789309387 0x29f2538c52914e1) (w 0x14cc4da4a7d8a5a 0x273e1d089ce936b 0x2560c4710a7d 0x195c00046558caa))) (q (q (w 0x194632880008caf 0x6da000c6530001 0x1a340db46538d16 0xea636883a8836f) (w 0x192a345c7510c95 0x1d0c33c464b8e9a 0x19ce39b86728cf3 0x19ea33ac6fd0ce9)) (q (w 0x1b34337467b8dfa 0x19de36686768cdf 0x1c0233ec6cd0cf9 0x1cec348468d8e76) (w 0x1a5639d86948d23 0xea2328c73d0ca1 0x1cc400043a98e7a 0x195637886548003)))) (q (q (q (w 0x19aa366c6f10da5 0x1afc359466b8d7e 0x195e35f86568d67 0x520d6c1ad0029) (w 0x6cc00a41bd837a 0x6be0d780148367 0x520d8c1b10029 0x1ef400a41bb8376)) (q (w 0x1b463fd80148d7f 0x52369c8070029 0x1e8400a46f19006 0x1c0640580148dfb) (w 0x52398c7ff0029 0x1c0e540158eb2 0x3600681ca800f 0x72a008c0110395))) (q (q (w 0xe7c24641cb8fd2 0x21cc3fb448d8a9a 0x1cee1d385468e6f 0x24ea2a5c5550a95) (w 0xe9c0d9473d840e 0x72e43981ca8367 0x1b4235fc7c50d7d 0x220436946d190ee)) (q (w 0x1bc643e86f08da7 0x1c0237ec7a90df9 0x21e43984701910a 0x563b280148e63) (w 0x270a3a1c5311541 0x14c43a7474d8006 0x6fc2cb85e88a63 0x6c23a7c9f1048a))))) (q (q (q (q (w 0x179a3a8c00d000e 0x24043604759886a 0x1ea648c85d88f43 0x10523dec4d70609) (w 0x116422987c580ba 0x17a412289f08fd3 0x47432b47f78bc6 0xd9e1b386588ff7)) (q (w 0xe523ffc609155d 0x258c1c1480386ea 0x202e079849e900f 0x1b161c286c50c3d) (w 0x582373c6570dcd 0x4941824873800a 0x161c53a4877858e 0x16d4135880690f3))) (q (q (w 0x201e2c385e30bd2 0xc0a3d4c5b70f51 0xf5c27148858402 0x249434381809277) (w 0x270e39f864692c7 0x179a550c7a10701 0x2b0e13586490b6a 0x17400189bd08b1)) (q (w 0x2b1e08684e0958b 0x6b2564c119099d 0x1b343874acb805a 0x16fc366871c959b) (w 0x1c7604d81928b7f 0x24ae26880771255 0xe5c1c982410561 0xa841b78394959f)))) (q (q (q (w 0x2b4e48c85d495a3 0x18aa56ac5b70ba9 0x3ac0844ad78c02 0xe2075c17b02ee) (w 0x138a01cc7390cee 0x3cc2514739877e 0x15b256cc4e109ba 0x6da56dc3cd0b12)) (q (w 0xaac1ca4add8b72 0x2b861e6856c95bf 0x2b8e2f383f10bc9 0x110a572c2ab0bd1) (w 0x195a573c41f0836 0x111c221804b0036 0x1344072839c95d3 0x18cc40d40e58996))) (q (q (w 0x392575c8110997 0xdcc0064a319462 0x110c025840095db 0x4c449d4401888e) (w 0x1c4632c87108887 0x24ee32389530a71 0x2bbe1c0895b0a71 0x2bc62ba83eb0add)) (q (w 0xe12579c3d709c1 0x3d41824af58d82 0x2be61ae874495ef 0x275a57dc5b50bd5) (w 0x16ec2ea4afd822a 0xecc1f38ad895ff 0xec42c487f69603 0x2c1616283029607)))))))) (q (q (q (q (q (q (q (w 0x147628f851d0779 0x18a228fc2ab072d 0x191c1868b078c02 0x1bd436587410702) (w 0x201c22e853b0dfe 0x1b6444e48078b0e 0x197c49244018802 0x1b6619483908cbf)) (q (w 0xd8c29d89530c91 0xd40f649538a36 0xb2a584c56f0ada 0x2c2e185830905b6) (w 0x244a586c12b03d6 0x16441de49138962 0x13f427d83bc961f 0x2c4e2c6856c9623))) (q (q (w 0x2bca570c58d15c1 0xfa45554b158262 0x12fc52e4b178ada 0x12e421788dc9633) (w 0xecc2c88a5c91bb 0x2c76308862a9637 0xe0a58fc35d0701 0x195c36d4b2186ba)) (q (w 0x2c96161830a9647 0x1842593c3250c55 0x17a2594c5950382 0x182c5934b2b88ba) (w 0x2cb61ae8806964f 0x602581c3ef1605 0x118c56a4b2f8226 0x2cc61b7839095ab)))) (q (q (q (w 0x194a599c54515c1 0x65c0c84b358d1a 0x17041de4b378146 0x2ce61e8856c8b83) (w 0x138259dc0a30321 0xef2488c3d31222 0x2643ed4b3d896a 0x161c0f74b3f813e)) (q (w 0x13b45644b418b26 0x1804186862c9593 0x2d0e29285d88c5b 0x2b661d983c715b1) (w 0x2a0a5a2c05b08ad 0xea436b4b478252 0xa0414286588753 0xa1616782ba8503))) (q (q (w 0xe4a167c3fd08ad 0x1cb430346d78652 0xb64255872d8d9a 0x2d261f5845285b3) (w 0x2d2e24e812909bd 0xb6632482d90c85 0x25a45a6c42b0bc5 0x13fa5a7c4730b0e)) (q (w 0x10142294b518c12 0x2d4e2398a14880b 0x137a526c4771499 0x18cc20a4b55893a) (w 0x2d6622e865e96af 0x11625adc2090bd1 0x1f161e889690f8a 0x116c5aec0610321))))) (q (q (q (q (w 0x2d861e387e896bf 0xe523a7c42b0e9d 0x2d343fb4b638492 0x1d3e3a78a54969b) (w 0x1fda5b2c1990729 0x18cc31887e907d6 0x296a5b3c4770762 0xefc26844298852)) (q (w 0x2da6292853c94b7 0x2ce25b5c4eb0a79 0x11442884b6d8b0e 0x7ac5564b6f89c6) (w 0x7ac1ea8572955b 0x2dce25884a296e3 0x2ada5bac4fb0945 0x2dde1e884e101e6))) (q (q (w 0x2de607b80ef1505 0x2dee2b683f5121d 0x176a589c3c91625 0x11c44968b7d8a4a) (w 0x2e06092818e96ff 0xd0a5c1c2b50605 0x161c2b64b858cc2 0x2e26197862e970f)) (q (w 0xe425c5c5b30c79 0x12ec3084b8d84d6 0x24b25c8c629171f 0x18a25a1c4711686) (w 0x146c49d4b9385d2 0x2e5605181929277 0x14425cbc42d00e5 0x2b5c3234b99896e)))) (q (q (q (w 0xc407981ac95af 0x2e761e984e09737 0x2e7e1b4851b133d 0x14da5d0c31f1065) (w 0x13e43c049b39366 0xd8c3244ba39066 0xf4c285845a974b 0x12c448a4ba794ae)) (q (w 0x2ea652b83d309c2 0x2bba392c7251479 0x195a577c4f9063e 0xe025d5c145028e) (w 0x194a18ec31d06ca 0xe025d6c26d04e6 0x99a5d7c3570636 0xa741324bb1813a))) (q (q (w 0x2ed62d882649767 0x20c25dbc29104c9 0x2eee4138bb98c66 0x2ef651381f104d1) (w 0x2efe1338a0704d1 0x99a5e0c22904c5 0x16a42f34bc3853a 0x2f1e0598458978b)) (q (w 0x1052405c4b11015 0xecc2814bc9884e 0xa7c40145018a02 0x200e1b983928a07) (w 0x1b125e5c0a504cd 0x158a362c27b0af2 0xc7c2bc861f11c2 0x8441fc802491c3)))))) (q (q (q (q (q (w 0x81c0f8402581b2 0x64c01784e08423 0x2f360cd839687f3 0xd0a5e7c3550705) (w 0x18cc4d04bd186aa 0x286451b49319262 0x11524d0c36313ca 0x1af250cc3d3013e)) (q (w 0x11625e9c6b50e7e 0x14425eac3d3013e 0x114c22d88dd00b2 0x2c6431348dd881a) (w 0x2974594865c9633 0x2ca627c86c494bb 0x2f5e26e8b9b09c1 0x2f660df829113a1))) (q (q (w 0x9625edc6250b2d 0x85449046a18d42 0x18cc5084921947a 0x109c2414bdd9426) (w 0x49c0ac819497bf 0xbd618982f497c3 0x13825f1c97f0709 0xf4c52b8be596e6)) (q (w 0x2fa607881b097cf 0xc44f08a1f177d 0x24c4001812d0066 0x7c40df8228943f) (w 0x17c5f5cbbf177a 0x2f2422c4bed977a 0x2fbe19481a29793 0x23b61db88ed0a0a)))) (q (q (q (w 0x2fc62f2823f0021 0x2efa5f9c38d0345 0x13825fac26900be 0x2fde22c89139226) (w 0x2fe61e98a5713c2 0xe025fdc5b90c89 0xd6c189897f92fe 0x27841e88bbc86b7)) (q (w 0x2ff60c8806100be 0xf6a4d7c127135d 0x138c26f8bff87d2 0x8b611689f49803) (w 0x1c9614387251641 0xc2239ac4f90e69 0x10bc2884c0383ce 0x17844f184890942))) (q (q (w 0x99c2a580cf0ade 0x26f40f386370c66 0x10344f08a4b07ce 0x494095886d12ae) (w 0x6540c88529025e 0x12864988bdd0166 0x2c25081370329 0x30164988bdd0166)) (q (w 0xa6c0d188c10a39 0x136c288842f0912 0x99c0678c050c66 0x3c05981950322) (w 0x10344f08a4b07ce 0x25fa602c93117ba 0xc7c391497f8d6e 0x20b43c0882b105e))))) (q (q (q (q (w 0x2122391c8331746 0x23a4423884d122e 0x28e4391897f06ba 0x2c642f283790722) (w 0x70c10185cb0a3a 0x88c10d825d0382 0x8440f8863b0a22 0xf4426d84d9177a)) (q (w 0x2cc0ca810d0c66 0xf9c22e83bf001e 0x73420689e11496 0x1c8c31988a48e47) (w 0x24c45ee8529180a 0x14a445244a18942 0x6b413447238c66 0xe8c4f04833835e))) (q (q (w 0x2f8441948e98742 0x23a405984a10e46 0x287a250c93117ba 0x2cc0ca84a10c76) (w 0x2782250cbdd1262 0x1c8c1e98a570a16 0x5740ac8833143e 0x23a405984a102be)) (q (w 0x2fe2250c93117ba 0x2fba285c0b3025a 0x10b4106850501a6 0x10545038305076e) (w 0xf1c22585b117d6 0x238419289b08b63 0xa7414788b10022 0x265c51c81a30f1e)))) (q (q (q (w 0x2ef413281cd060a 0x13942d88269144e 0x22b427184df077e 0x2de40a480f501ee) (w 0x268c0c980610fea 0x226428580b3032a 0x2f7425088ab0a52 0x265c0d145b19262)) (q (w 0x245e5de8265019e 0x68c470847b1161 0xefc52581931472 0x5242d889e11272) (w 0x65407b84df09ca 0x22644988bdd0166 0x2386250878f0a52 0x66c1918bf10911))) (q (q (w 0x2c444d8859711c2 0x7740e6825d11da 0xf1c474830b060a 0x3d407b84df122e) (w 0xf443fa81950292 0x64c2d88a4b13c2 0x22ac29488990a16 0x24c45ee80b30942)) (q (w 0x23b631888b291c3 0xf444d188e117da 0x22ac28585b113c2 0x24c45ee80b3032a) (w 0x238629484a11132 0x278c2ca86290a09 0x33c5f981a30536 0x268c5f9830513a6))))))) (q (q (q (q (q (q (w 0x289c0a5800b078e 0x142c4f083d1177a 0x128445585291132 0x238402f8265019e) (w 0x64c2d88a4b032a 0x245e4988bdd0166 0x278c4bfc29b0345 0x52c00585fb0946)) (q (w 0x64c5258265019e 0x654470805f0b62 0x137c4988bdd0166 0x14a42508899122e) (w 0x245c5f98304922f 0x17c5de8265019e 0x292c1e888e10296 0x64c0ca85b113c2))) (q (q (w 0x14a444c850b0166 0x24c45ee84a11156 0x7c41e889e08b63 0x99c132820300c6) (w 0x18c5de48e18166 0x245e22c845707a2 0xacc17385e10c4d 0xe3410483330662)) (q (w 0x2b743224333819e 0x7440ec865506ba 0x1d042ff82f70c02 0x1b0436188b312f6) (w 0xe1415a82b70572 0x1fcc454831305ea 0x209c3c7810d10de 0x88441f88ad0082)))) (q (q (q (w 0x23a41118547115e 0x2ef403189e109b6 0x49c3fa80b3025e 0x24c45ee88ab0a16) (w 0x14a425088990b62 0x13e401c8a2283a3 0x105c31788b50632 0x1ebc24488b10b2a)) (q (w 0x28e40cc82930536 0xf1c26c833303a2 0x2ef410d806313c2 0x21bc3f988a9115a) (w 0x104413878f021a 0x245c067876b04d6 0x16c409781270fea 0x14a444c88ab0a16))) (q (q (w 0x12844988bdd0166 0x13742fb8b388073 0x12244ee8b0107e2 0x4bc48b80cf0536) (w 0xf444f084070166 0x16c409387f50072 0x22ac29488990a16 0x7465ee89310942)) (q (w 0x28e417ac31317c5 0x18c13481cd03a2 0x9ac01c83d113c2 0x209c3c7810d0166) (w 0x16c409387f5025e 0x22ac29488990a16 0xe64988bdd0942 0xbdc4bd86c1163d))))) (q (q (q (q (w 0x209c3c7810d0626 0x2cc13381cd107e 0x142c3fa80391396 0x4bc0938bdd1156) (w 0x128444c89310b62 0x66450441d18a52 0x7c40e081d11472 0x86c03189e107a2)) (q (w 0x272c133826511c2 0x1fd409780b30072 0x226428585b1024e 0x2f7425088ab0a52) (w 0x49c3fa8bfd1262 0x226428585b1025e 0x2f7405984a11156 0x2d7a01cc9310a52))) (q (q (w 0x49c3fa41d18152 0x2de44b84333825a 0x7441998193031e 0x24bc50983d11262) (w 0x15d410381ec8943 0x11ec3b541ed8ada 0x142e13d82791162 0x1e3a2d8c0f712e1)) (q (w 0xd6c3d748e18626 0x268c3c7814b107e 0x64c0c8810d0666 0xf4c48bc37b12de) (w 0x245e096891692df 0x64c0c785b109c5 0x754470896f122e 0x20444978a131262)))) (q (q (q (w 0x16c625088ad0072 0x25c405780f5147d 0x24c40978193031e 0x12844978a130072) (w 0x17a407f88b091c3 0xcbc104820f116a 0xde41c940ff861a 0x3fe0e081bf01fe)) (q (w 0x15942a085ff1165 0x4434d82e90e12 0xe4c13582a104b2 0x204456781d5072e) (w 0x19c28b86ce922f 0x14fc3c78417022e 0x256458882f70186 0x1a7c45a895f0cda))) (q (q (w 0x9644c4857b0d36 0x21c4238827d0d42 0x75443787f31152 0x188c309406789ca) (w 0x22cc2ff84bb05ce 0x30e38485650a82 0x9641358bdb0bd1 0x19c45880c30d36)) (q (w 0x139407f8917061a 0x137c1df83c7089e 0x3d407b87af09c6 0x1dac0c789a30292) (w 0x28c057833301b6 0x24c403b80a912e2 0x7544978a131156 0x128445680391022)))))) (q (q (q (q (q (w 0x238441385b11472 0xe542e189ea80cf 0x1dac2d9827d1162 0x8342b280d10a82) (w 0x9ac45781d1077e 0x52c50b8259042a 0x644030805f00a6 0x1ab44868973107e)) (q (w 0x64c086830d05ee 0x2f441ca40c383aa 0xe5207fc26b04a2 0x25ac2e185df13d6) (w 0x95410a88af0b66 0x15942a0883f01fe 0x30c52181d1077e 0x1aa44b9890d12ca))) (q (q (w 0x75418682f70d5a 0x5040c9810d1022 0x644030805f0296 0x95434c83428187) (w 0x22cc31888af042a 0xe5c1c9826b06aa 0x5044d1883f0186 0x64c0c8812d0666)) (q (w 0x7542d88a3900ce 0x128445688e1104e 0x284c01c89311022 0x12c42704067925e) (w 0x1692061c3d314ae 0x2bc3a340ff8a82 0x946093818e822f 0x1dfa20bc3f50ae5)))) (q (q (q (w 0x15d2250c78d024e 0x1c8c033451787a2 0x15ee1e881ec8acb 0x18cc05480af0da5) (w 0x24c40338565135e 0x16c603386331422 0x64c0ae812d0da5 0x15944d785b10322)) (q (w 0x19e49880670c66 0x5642b2c6330da5 0xb2c18245b182ba 0x2c2c0f781c10406) (w 0x1dac0cd8a388bbf 0x2e92309c27d04f6 0x17942da866d8a36 0x66c3b5827d1162))) (q (q (w 0x9ac28585771472 0x243439f82550ac6 0x24c435c86b512e6 0xefc01c881100ce) (w 0x8544f284c71272 0xe44088141115e 0x24e40ea86310a17 0x1842638a4308b6)) (q (w 0x20fc0a587af1022 0x24c40ad80390b62 0x13e428d853e8d33 0x2564194878f116a) (w 0xd144a686bb1472 0xc2c18482b5061a 0x22bc2858215039a 0x290c22d845d0c62))))) (q (q (q (q (w 0x1ebc40880610282 0x209c0ad883f0296 0x19c0c485b10d32 0x1fd445989310072) (w 0x22ba285c9310b62 0x2f4c4f2469991da 0x151c45985ff0c02 0x20443d786990b36)) (q (w 0x28bc0a480f501ee 0xe42d8850b16f2 0x24c40c489a90282 0x149429f450b80ce) (w 0x22ac5d44525947a 0x24c40c4850b1352 0x6242858ba700ce 0x2452285c0671262))) (q (q (w 0x24c22a3c4d909f6 0x23122d8c50b032a 0x280c2ed469993b2 0x18bc30085770d7a) (w 0x21c42a346b98c56 0x18e42db88ae8a8f 0x18042bb883f1552 0x151c315862f0d72)) (q (w 0x1ebc3b5851b08e2 0x16ca35cc1990336 0x103c3c6c6310a92 0x298451e85b5115e) (w 0x84c356897b13be 0xc3447182f70a8e 0x1ebc28d83330d72 0x66c3b584710332)))) (q (q (q (w 0x184c3c782f51472 0xc6439a4547821a 0x1ae42a388b48d73 0x66c3d7876b0a36) (w 0x75417a8a390332 0x22ac40886130f1e 0x4342ae80670072 0x151e498850b032a)) (q (w 0x85c1b586950ca5 0x189c30086bd0c8e 0x15f42de807909ca 0x96429f854f0aee) (w 0x1d045108a3d0bb2 0x1aa44ef897312b2 0xbdc0d386ad0d5e 0xdae0ea847111c6))) (q (q (w 0xea61cc83a90789 0x1aac2a885bb00fa 0x18042bb8aa90d42 0x13dc279862b0c5e) (w 0x85a1e2c47109ca 0x18a434a86010d7a 0x153c2bb85bd0ca6 0x28842ec81a700f2)) (q (w 0x277c3a0825504b2 0x1bfc37c86f5130e 0xc441e2853f0a4a 0x7541b5830d062e) (w 0x10f426384cb08e2 0x1e413e84ca80f3 0x25da03cc10d0072 0x149439583c50d62))))))))) (q (q (q (q (q (q (q (q (w 0x66431b87b3147a 0x75413e82f51472 0xe423880790996 0x43421e84c700ce) (w 0x18cc3ba40799262 0x9ec17a42178336 0x75410b8a3906d7 0xe403c84cb042f)) (q (w 0x1e6498810d00ce 0x1d0451b86370f2d 0xf1613d83830d86 0xf141ae863b0f05) (w 0x1e4319879a878b 0x85c13e82f480f3 0x66451c87db03aa 0x266c206877f0dfa))) (q (q (w 0xe403c85130a36 0x4b4093810d00ce 0x151c498850b032a 0x85e217848880f3) (w 0xbd622d8457078e 0x266c1b58a390336 0x1e7440e840d03aa 0x173c03380390e02)) (q (w 0x6540968127021a 0x1e42a389310a16 0x16ee17a899a8997 0x1dfc398865b0029) (w 0x16ec205840d0fb6 0x173c03380390336 0x6540968127021a 0x132c2a389310a16)))) (q (q (q (w 0x1f6c594877e8b77 0x7541b583c48b7b 0x18cc4cd85131036 0x28e435b85bd081a) (w 0x151c03c84cb0b76 0x6540868127025a 0x2eec28580391262 0x1e6498850b0d4a)) (q (w 0x22da1e2c98704a9 0x132e2aa85571672 0x29040f6840d0365 0xc4c331454787a2) (w 0xbd40cd8a3904f6 0x2054415810d0b9e 0x10344cd86330f2a 0xe435285470da2))) (q (q (w 0x1e40ca8be1025a 0x16ee285893100ce 0x2ada2dec27b1579 0x66c4ee86138bee) (w 0x1c6c36585bd1472 0x18d441f82150b4a 0x19c3c783fd0b9e 0x103c2a588af0a82)) (q (w 0x4b40f681270fea 0xf44498850b0d4a 0x22b452083a30072 0x20420f6c0790b76) (w 0x244c541465b8072 0x1164413865b03da 0x16ec45683d11482 0x142c35280790996))))) (q (q (q (q (w 0x2fdc54140799262 0x24520f6c3d11482 0x285226ac4b109aa 0x16ee0078459127a) (w 0x25241de840708ad 0x3c2dd83d1078e 0xe7c2a689f48b77 0x107459183fe873f)) (q (w 0xe7c2d285a10736 0x1f610a8a1700fa 0x85403e826f04a9 0x1dac4598631115e) (w 0x6a415c8a390336 0xbe418983170622 0x261c358871505ee 0x7542b1870d0e0e))) (q (q (w 0x10f41df83d1115a 0x196c28586a5104e 0x1043c78067021a 0x16c409681270fea) (w 0x22ca020c5771262 0x16ec02084dd0922 0x16c409681270fea 0x22ac03c88b11262)) (q (w 0x1f61508b308083 0x20fc188c6351165 0x22d2020c041062f 0x107618683190c5e) (w 0x27e445a86091165 0x75417b897b0e66 0x180425a8ab7115a 0x1fd42dd810d0cb6)))) (q (q (q (w 0x22ac03c88b1024e 0x4b43c78041083a 0x24c435288270b62 0x117429f46638a16) (w 0x124426287f70a26 0x4f407e88ed1166 0xbdc357867512b2 0x1fd42dd83b7021a)) (q (w 0x22ac03c88b1024e 0x1a94413812d083a 0x189c45a84f90a16 0x16c43c780410cc6) (w 0x24e42b9441d9262 0x10740e681d5115a 0x142c3528827098e 0x106020865b1262))) (q (q (w 0x75445683d10ae5 0x95220ec65b039a 0x20fc10a8a17017e 0x19d409f88b30c6a) (w 0xbdc35686af12e6 0x1394086865b03aa 0x16ec27d88b50632 0x1a94413878f1156)) (q (w 0x116c20788af0a16 0x24c409681270fea 0x136422c847b0ed6 0x1e445885b10082) (w 0x187c2bb841c817f 0x1c5c35888f105ee 0x20fc10a85a50e36 0x15ec2a0854b0c6a)))))) (q (q (q (q (q (w 0x103c45780bf115a 0x22d422d831907fa 0x10427d84e509b2 0x209c45580390b76) (w 0x22c432d850b0d4a 0x3c3c7810d00f2 0x16c409681270fea 0xd6c51c40419262)) (q (w 0xbd428e819b0f6a 0x19c45e87991092 0x18ec498810d00f2 0xe8428580411336) (w 0x280203cc45b078e 0xc6417b86af12b2 0x158c46540bf8a26 0x15dc17b86ad121a))) (q (q (w 0x23643158627061a 0xefc4a484bf017e 0x5bc03240bf88ba 0x71c1dd82270a4e) (w 0x1e6a0b7c0670072 0x151c0868079017e 0xe43528127025a 0x115c26c86331262)) (q (w 0x142c020899b08b6 0x18cc352883100f3 0x18ec22b842f02de 0x142c4cd89310c6e) (w 0xe452940bf8082 0x4b42a380bf1062 0x24c401c86a5024e 0x2fe28580410c66)))) (q (q (q (w 0x1cdc36881d500f1 0x151c05f87db0fbe 0x1a940208127025a 0x1e601c89310a16) (w 0x18cc03c840d0da5 0x24c40208127025a 0x106498850b032a 0x1e61fa83eb09c1)) (q (w 0x1a2020c04117b9 0x1ed2034c0010cca 0x92c03240bf86c6 0xbc5ff416f847e) (w 0x2c2a17ac4e309be 0x15d21adc5df005a 0x27fa20ec02d005e 0x15944b8450b842a))) (q (q (w 0x1045ee80af0152 0x11c446a45279262 0x1dd453a853f0a8f 0x25642b185771182) (w 0x285c34d869f0e12 0x2f740518077042a 0x75428989310082 0x18ec425863311a2)) (q (w 0x18cc01c881b0c66 0x62c5b786331196 0x2f74271844f077e 0x149c24d84df09ca) (w 0x19c4988041031a 0x142c421453f9772 0x1474409876d1172 0x14141948a390346))))) (q (q (q (q (w 0x12e41e3853f0612 0x18ec5b784e309be 0x62c03b80390936 0x28c033818d1352) (w 0x149c498804117ba 0x159628284de8a7f 0x16c624984b909bd 0x16ee1d8894516c1)) (q (w 0x3ec25d82eb0215 0x18a445a40fb8bfe 0x15dc179830d0632 0x1a6c4af87090ac6) (w 0x42e32d81d5142e 0x17c408582c7104d 0x6643c780fb056a 0x137c1df89ff1472))) (q (q (w 0x854459849d09c6 0x19c0c6818b00ee 0x1dac32d873b0a4e 0x24c40208bdd0146) (w 0xc5c29f88af115a 0x18dc47640fb8a7e 0x22ca07dc0fb0217 0x17dc0d982eb8936)) (q (w 0x3ec1e88a830aea 0x2bc0548067031a 0x3ee498804117ba 0x6b4541849d1165) (w 0x26a45ee80af0152 0x3ec0338931031a 0xb1c45942f38082 0xe417981f3147e)))) (q (q (q (w 0x2bc05480fb035a 0x19c498818d1352 0x233a179c04117ba 0x21243b988190a16) (w 0xd7456089f6862f 0x23d44ac86c10706 0x144c21e817d0d3e 0xc5c51984df09ca)) (q (w 0x14741bc83911472 0x28fc15f81bf078e 0x16c44e7820303e6 0x81c271820116de) (w 0x126c54181ef0386 0x6b4179863b0c6e 0x26a405780a901f6 0x2f74051818d0316))) (q (q (w 0x19c02080771262 0x11c440b450b8072 0xc5c28582590eb6 0xde41c88a391466) (w 0x273c308851d0c52 0x70c10182070402 0xf1c51f82bf037e 0x7cc0f785b1077e)) (q (w 0x18cc5418b6f09c6 0xbcc24d863b0c6e 0x2bc07d81cd035a 0x26a45ee80a90146) (w 0x10403b818b031a 0xe603380391262 0x106095812512ad 0x19e001800b026d))))))) (q (q (q (q (q (q (w 0x24ba07dc0410329 0x2e0a01cc0390e46 0x198412a833f039a 0x4ac5f441f3930e) (w 0x1162179c3090606 0xc5e23b87f707d6 0x282223bc5870add 0x704285c1bf0402)) (q (w 0xc14181812b03de 0xadc1af833e8a3b 0xf261e484168a4f 0x3220bc3eb1379) (w 0x16dc322453f849a 0x194434981da8b63 0x198e1f489bc8cb7 0x1d5a332c14b0321))) (q (q (w 0x1d9a349c083011a 0x1a4e34987c700fe 0x176a34ac3c3088d 0x2344eb469b88ce) (w 0x1f1c0a187aa8d43 0x146c29c46a99076 0x1ab6515868a8d57 0x1abe3ba829910c5)) (q (w 0x230400680070da5 0xa4c14680068d73 0xa4c14687508d7b 0x1c3611d82288e0f) (w 0x6bc131471784c6 0x6b40e5800d000e 0x1f8a38dc00d000e 0x1c8e421800d000e)))) (q (q (q (w 0x2b2a38dc1cb0e35 0x1cae132826300b2 0x1c6a391c0110e45 0x3435f471b8022) (w 0x1f3c00887cf000e 0x1cde21889f08e6b 0x6f23adc5e50bd2 0x6ba3e7c0a7015a)) (q (w 0x98c133821b015a 0x2cc0f747db8522 0x2bc41ec4811805a 0xc2c07a8b809027) (w 0x205e2a28574902b 0x2066104820304c5 0x2efa40ec4b3093d 0x224a415c269043a))) (q (q (w 0x9a2470c46508e2 0x110c17a48e383ca 0x1ee427c877891db 0x22d427c878e921b) (w 0x245e03c85969227 0x104c497c5110c79 0x24c62388a808827 0x7c249cc44f09c5)) (q (w 0x99413180ad0406 0x25360a48250927b 0x9424b5c49d1801 0xd45f2425182ae) (w 0x4bc407496f948e 0x25de0f2830a92e3 0x4bc04a809b101d 0xbc5f288ec8137))))) (q (q (q (q (w 0x56c0af880f015e 0x25ee0bc81a291db 0x128a4c4c5230875 0xbc0ca49978c6a) (w 0x2fa405c81949337 0x266e096899a9347 0x138c27084b1132d 0xedc2518564932f)) (q (w 0x146c3d745658762 0x272e27c879a9363 0x1ca4e7c2930395 0x10de0b88175086e) (w 0xe5a4f0c0310325 0x13e45a149f7865e 0x10740f4826693ff 0x18d42a5856e9403))) (q (q (w 0xc41334a078c72 0xfd45594a098056 0x18ba508c6290c56 0x184425d83b31566) (w 0xec42434a139422 0xedc2414485890a 0x26404f86be890f 0x285e231853a942b)) (q (w 0x2064133805b0451 0x20661048203037e 0x29a250fc5790bad 0x164c5ad4a238072) (w 0x28be23f83bc9457 0x2b4a477c26b11dd 0xfd42cc4a4b8b6e 0x1682529c625041e)))) (q (q (q (w 0x1840b14a61842a 0x2af631b87d29553 0xc0a560c3291661 0xd45eb4acb8652) (w 0x2b761f8859895a7 0x2c063bf84ef0e01 0x2c660e3824913a1 0x1e72591c3290c5d)) (q (w 0x2052594c4eb09da 0x3e41654815824a 0x9a22fac2e10bea 0x17841324b5b8602) (w 0x6b25afc3f10b2a 0x229a5b0c15902ba 0x221a49acb29126a 0xc0a5b7c78b09da))) (q (q (w 0x203c4ab4b8385c2 0x2e9e09486be9747 0x2ee626e83eb1535 0x1e6a5e8c4ed0f2d) (w 0x2f6e4528bd389da 0x98a5eec00d0359 0x3c41654be180b6 0x27425f1c3090606)) (q (w 0x8ec124826303ce 0x2f841334beb837e 0x2f8c1a3830297c3 0x82c103826697db) (w 0x56c0ab8ba297df 0x11625f8c12f0d4a 0xc5a20bc41716be 0x105446f43178762)))))) (q (q (q (q (q (w 0x164c3ad4bf38762 0x13741f5862e97ef 0x29c61e18a7097f3 0x2ff6272862f1269) (w 0xeec2ab84ff0c4d 0x1cca5ffc3b50ab6 0x209247dc8fb1202 0x1d2602c82f08c6)) (q (w 0x1804176407580ae 0xd0432380fd056a 0x19e44b2874102ce 0xe9c2a5467986c6) (w 0x2e6e1d28b9a8a97 0x2e5a405c4d71015 0x15642e54b9780ae 0x2ace2ab8ab28b97))) (q (q (w 0x10259fc0a5167d 0xe942144041825e 0x28560518a148853 0x25da3a8c0110ea1) (w 0x14cc55d49778262 0xed61da8b1a9577 0x3ea58dc52d1249 0x6ac1cf40fb8d4a)) (q (w 0x2fe627e8bf8873f 0x1cb2586c0051619 0xe9426a472d8aa6 0x28464ec8a1089ab) (w 0x29e25fbc1bf17ed 0x3c46e4a79838e 0x2ea60048ba891bb 0x2b223a8c1cb0ea1)))) (q (q (q (w 0x13f456c45298a52 0x265e31d89969593 0x2f6250bc52b142d 0x289c20b4ad9838e) (w 0x1c8e4218722882f 0x10da386c70d04c1 0x2c1b981030292 0xcb45c98392886f)) (q (w 0x21ce00188729087 0x842513c3370721 0x301e01a8bd98ad2 0x30263aa84650f55) (w 0x18c605c23f0451 0x2f8460545ab8b56 0x18cc3e54c0d84c6 0x30461918390981f))) (q (q (w 0x29aa609c3b113e1 0xb741824a6b824a 0x305e4a987ac982b 0x3066165800503dd) (w 0x179260dc2dd17da 0x107260ec5570ab2 0xac1844c1f8bf2 0x304e60985969843)) (q (w 0x2e02611c63310ad 0x79c50841498292 0x309e163830a984b 0x18c3274c29824a) (w 0x30b60e581ac9857 0x30941844c2f801a 0x30ce2d7854a9863 0x16662b78af10b31))))) (q (q (q (q (w 0x30d62bb83bf137d 0x30de0928af71701 0x1a9261cc6331169 0x303c3eb4c3b96c2) (w 0x30fe0528458987b 0x15ca388c7110b05 0x8045f64c41877e 0x31161008be29887)) (q (w 0x6b2401c1991005 0x20ca623c2f303ca 0x1afa624c1250256 0x2812625c0b10156) (w 0xb841824c4d8162 0x15e446c4c4f8c52 0x444194c519196 0x72c35e800d18a7))) (q (q (w 0x1b4262ac28d0526 0xa3435e800d0022 0x443804c578526 0x231462cc007001a) (w 0x204e409857498b7 0x193a57bc12515ed 0x26aa62ec003081e 0x2cc6238c4915ee)) (q (w 0x16dc5a14c5f91d2 0x255c02089a898c3 0x278c27f49578012 0x178c21c87f698c7) (w 0x319627d8abe8873 0x34a633c47b033d 0x1cf422c4c69814a 0xdb438d4c6b84ce)))) (q (q (q (w 0x18cc4254c6d86de 0xa845604c6f907e 0x28a61538a2898e3 0x31ce46080110d71) (w 0x1c62e380710499 0x1c00680110365 0x79c2cc4c758aaa 0x31e615e875098ef)) (q (w 0x3463dc0110359 0xa345984c7d8396 0x16541f88b4898ff 0x320601a84589693) (w 0x280e51b8a031479 0xdc61b882bd06a5 0x2c8a641c19d0729 0xcc1844c8589ca))) (q (q (w 0x78463c8304990f 0x136409a4c898062 0x26a41f48a489917 0x932524c4df09c6) (w 0x25dc5d34c8d80a6 0x30860168c20974f 0xfbe1f883ef0c5d 0x323e16282bd0c21)) (q (w 0xc120a9c15306e1 0xdc6161835301de 0xc12609cc130eb5 0x79c1814c918252) (w 0xc240f18c789927 0x2e445914c95860a 0x270a64cc593192f 0x18c43e949c39202)))))))) (q (q (q (q (q (q (q (w 0x2e3c3174c9b8fae 0x4bc6014c9d8c52 0xc941958c74993f 0x184425a8a969943) (w 0x4b42504a97971e 0x4ac3bf44a1898e 0x2cc6354ca3824a 0x34008877e98d7)) (q (w 0x1e4e3c980070f26 0x4400680070e61 0x1c0d748b99172 0x1c3f64ca58022) (w 0x22364468011001a 0x60c653c1430f5d 0x2c262c38b089953 0x2c1a655c9871265))) (q (q (w 0x2b342c24b078aee 0x2b3660e871a8b0b 0x1e0c656c4f914d1 0x32b43cd4caf8072) (w 0x272c4834cad8072 0x2362658c03911b2 0x32d63cd8cb389f2 0x2b4e001800915a5)) (q (w 0xc016822904c9 0x1f0408a883c996f 0x3400a4cb98f06 0x32f603f87749977) (w 0x1a2a1e2c3c50d15 0x11ec2f44cab9956 0x285c04688fe997f 0x330e186838e9983)))) (q (q (q (w 0xe52662c143165d 0x12ec49f4cc78336 0x332e015818e9993 0x2732666c27b0705) (w 0x155c3134ccf811a 0x14429f4cd18ab6 0x2034430453f80b6 0x16dc530480d946a)) (q (w 0x298614c8394946b 0xe02366c5150d99 0xd941b34cd3863e 0xd9e2348afe86cb) (w 0x1b5257fc2810e5d 0x181a66ac5190a2a 0x2a2a57fc2d515fe 0x14643664a8b89ea))) (q (q (w 0x1c0e381848c8d9b 0x95412b801d03b5 0x23e20edc6530d22 0x1dc167469189ca) (w 0x335e3198898859f 0x9922d0c7190b41 0x10744094cd98156 0x30d661a844699b7)) (q (w 0x6e266ec0b1177d 0x103422b41b98296 0x33860a3864c99bf 0x1d6a671c5870c51) (w 0x192a672c951047e 0x1a2a2d0c5b70b42 0x14b45504b85970a 0x339e31b88989543))))) (q (q (q (q (w 0x197a674c4630cbd 0x1eb428d8ceb88ca 0x33be01c890099db 0x2292678c3810d82) (w 0xdd43f84cd799ae 0x33d603b826699e7 0x33de2be86cd036d 0x241a679c37319e5)) (q (w 0x18aa67cc039126a 0x197a67dc60b065a 0x33f601c84710a36 0x193267fc32d1005) (w 0xf8c3674d01823e 0x10c25780dd0036 0x14e429d86470842 0x5a40b381830302))) (q (q (w 0x19ec34389590e7e 0x146c1a086bb0d6a 0x6e29683630286 0x10e16e82db1359) (w 0x84206ec24302e1 0x24d44814167805a 0x85c22b43e38072 0x9ec57c421791be)) (q (w 0x9601285ea8843 0xbe2257c2ab197d 0x338217cc25b02fe 0x19ee329852d828a) (w 0xbe41b081d3039e 0x261c54a833f0a4e 0x74e34586610d62 0x1ab217cc11b1a01)))) (q (q (q (w 0x9f451e46ad842a 0x1b3e13582588d6b 0x22604480850ca9 0x179a32ac0390d15) (w 0x171458748df853a 0x28ba587c5e70bd2 0x32fe5878a2f88fa 0xa12670c215067d)) (q (w 0xa161a1833f01ce 0xc0c5f08a0917d1 0x284a19fc1e71806 0x2f02680ca1105c2) (w 0x11fc2f44bc197c2 0xb8c18145898b12 0x7745f14d0385ba 0xb3e16785a29a0b))) (q (q (w 0x1094022823700d1 0xd0c324810f0222 0x19843a08a7f02d2 0x1bfc37a891d0cfa) (w 0x14f2022c14306c6 0x8f40bc406991fe 0x13ac232889682d3 0x96a11bc5390a76)) (q (w 0x2baa212c185124e 0x734129867d84ce 0x1a5a129c26b00ee 0x9044a8492784f2) (w 0x13ac3bb4d078492 0x2daa11bc2370a72 0x8dc28d87b91812 0x1d9c2318772846f)))))) (q (q (q (q (q (w 0x11c432f48e191c2 0x14f4232888896d7 0x12e41fa84fe9a13 0x1e02685c62b0c52) (w 0x1e123c0c6b71742 0x310235bc6b71476 0x2340c24a3b839a 0xa540ee82669743)) (q (w 0x343613d87449883 0x32960e5800d1949 0x1d42687c1d51045 0x2caa688c2a30552) (w 0x6b41814d138aee 0x118c5be8a169a2b 0x84c0e6825a96fb 0x34660f18be29a2f))) (q (q (w 0x346e2a9854f0c35 0xe140e6830d0611 0x161c3174d1d84b2 0xe9c1d0856c9a3f) (w 0x348e63c8a9e9a43 0x32ee00380111975 0x58a692c51b0f6d 0x2f8a0b1c003000a)) (q (w 0x6c468a4d27840e 0x283e50788d29a2b 0x18aa091c6710245 0x16dc4494671991e) (w 0x11844834c8f9122 0x443784d2989d2 0x20e2695c00d000e 0x20e645487f310de)))) (q (q (q (w 0x34b62f282490eb5 0x34be1bb824702e5 0x18a2698c10d05ed 0x9242f24d338c16) (w 0x8e611c8ca49a6b 0xd12676cced0ed1 0x23465443458cc2 0x34de41f88890f96)) (q (w 0x34e63af82150ee1 0x1ee43ec814313c9 0x24cc4484d3b909a 0x8544674d3d9076) (w 0x7141584d3f9092 0x333c3e94d418382 0x2343e04d439122 0x146c6604d459076))) (q (q (w 0x224c13e87669a8f 0x222c00d87aa9a93 0x1cfc51b486790ce 0x3400387f49a97) (w 0x11c44834d4d8022 0xe44155819e9a9f 0x22f46954d518726 0x1e2c27c88969a57)) (q (w 0x16040d2865a9aa7 0x2a0413e85db04b2 0x2a064558d4c8cb7 0x316a6a6c4f91099) (w 0x13e43a94d5589f2 0x14ec6a984650eee 0x1db465d4d578a72 0x35366a687829977))))) (q (q (q (q (w 0x1eaa6acc51b0f71 0x146c3da4d5b8a36 0x357e63385e69abb 0x3586152819d13ed) (w 0xa946b1c19d072d 0x82c5828c969acb 0x2c1619381c10402 0x14ec6a9846311d5)) (q (w 0xc9c4ae4d678a72 0x235c29288d292bb 0x35ae27687949ad3 0x35b644480830ed5) (w 0x4226b7cd0317c5 0x13060b881770982 0x320a6b8c6331129 0x1a643a84c8386ea))) (q (q (w 0x67414f838e9ae7 0x35de1b98c729aeb 0x1d2c4eb86eb1255 0x147e0ce851e9257) (w 0x11746bcc1151255 0x241c22e892a9af7 0x2c5e58b8b229257 0x35f61ba83731501)) (q (w 0x1a634988e100d1 0x22bc458827d18c1 0x1aa44b14c618ed6 0x1a8444a4d7f8d42) (w 0x22226c0c92b022a 0x18cc49581150d42 0x13b46c0811509da 0xdd43d64d81822a)))) (q (q (q (w 0x20f4150801b0722 0x1fc43f7886b1136 0x361625d84de9b07 0xc2427180351801) (w 0x9ac67983909b0f 0x16dc2318921182e 0x221c45088a3011a 0x2343544c17907a)) (q (w 0x241a679c1850302 0x228c49a8d8988c6 0x9f44904d8b910e 0x363603f84711243) (w 0xe4c1c882a5033d 0x363e0df81c106f2 0x2afc31484fd0b29 0x247469b4d918652))) (q (q (w 0x90c0bc4d938dfe 0xe42121c3750722 0x365614f80d3048e 0x365e4d88d931acd) (w 0x36663b5827d1161 0x19fc37989130a79 0x1a4c47081831b37 0x5e40bd8141033a)) (q (w 0x1bcc684876a9b3b 0x244c6844d9f8cfe 0x14840bc4d098ed6 0x1bcc54688b49b43) (w 0x34dc546c9b10cfe 0xdd41c680dc9b47 0x35262238d4881bb 0x369634988ff1a11))))))) (q (q (q (q (q (q (w 0x333c1358d7d071d 0x7346d2819d1112 0xe3e1828303021a 0x1a4c4708d4904b1) (w 0x35d61ba8d749a93 0x2afa6d3c91318c1 0x1ef62f785fb0f7a 0x36a631485670bfd)) (q (w 0x67c4e683751719 0x2e361278acf0d26 0x36ae26e86210ad9 0x36ac26c85691645) (w 0xc145658da90bda 0x13642ba4dad8f7a 0x15a42714daf8602 0x18a46d783091b63))) (q (q (w 0x36b42fc85f1157e 0xe3c6d14dad8f7a 0x2345468184871f 0x369444485990a3e) (w 0xe426d7c10d0602 0x36726d9c2a11a6a 0x365c6cec37500de 0x12f425c87511b66)) (q (w 0xf342b485050776 0xc2427184df101e 0x17e42fd84431b5e 0x36b41c782c1058e) (w 0xe3e6c086331132 0x36be17f84db0ae9 0xef427085691285 0x71c56d82a10a0a)))) (q (q (q (w 0xa7c0ce80d89b6b 0x261c36e83bf1a92 0x1bfc379890f004e 0x14842178d670762) (w 0x1bc6da8d9d0a26 0xc2c0e681eb035a 0x2a0408481c71b5e 0x127424885f71b46)) (q (w 0x36043198899074a 0x9e1c783290646 0x2340c28c831519 0x36944448a81053e) (w 0xec625d85fe81b3 0x137c1e6856b0a0a 0x2264013830b09c6 0xca406c810d1b02))) (q (q (w 0x9e319838f0646 0x5043498a9d1a11 0x1bc1ca8179033a 0x1d441508da306ea) (w 0x155c40784bd0972 0x15bc22184df0a0a 0x17ec17d859915e2 0x43401382c70bf2)) (q (w 0xe3c191832901b2 0x9e6c086331132 0xdd40cf8871197d 0xa8427d83970722) (w 0x17c46b98abf1b22 0xca44ec8a9f0582 0x18cc44c824f0c2a 0x361a1c7c0271b02))))) (q (q (q (q (w 0xb042fd80d9021a 0x18cc44c824f153e 0xf361c780271b02 0x276c1ca819d1b4d) (w 0x424282837501ba 0x291c2488da31502 0x28fc0028ad302c6 0x360444c824f0616)) (q (w 0xc8c06c810d004e 0x18cc318838f079a 0x9240bc8da281bb 0x2a7615089d10496) (w 0x35c578c19d1b2d 0x2a746d38481053e 0xedc25e84b90ea2 0xf3c0b185050776))) (q (q (w 0x137c60082f50052 0x43406e85fb09c6 0xe3c1e6832301b2 0x18cc44c8631004e) (w 0x35946d240279b02 0xc240868dad1b1e 0x18a206ec32703c6 0xc246c382070bea)) (q (w 0xa9c5fb42f5860a 0x13742728069071f 0x18c43de8bf907b6 0x358417a810d0262) (w 0xbd606e83271b1e 0xf361528d631b1d 0x1bfc4c38d9904b1 0x361a1e7c6931a12)))) (q (q (q (w 0x369408683050bf6 0xc9c06e82f5079a 0x18cc6c08899004e 0x37603f876a804f) (w 0x1bfc48e82f5830a 0xdd41248d5e8f7b 0x364415086d9072e 0x2a7c16087510be2)) (q (w 0x2a7612789d91b5a 0x23ac4698d8d0eed 0x31845fccd4d09f2 0x353453f890c9907) (w 0x26c45468a691acb 0x2d4c08282ec9b1b 0x178459c83a70bda 0x2ce2082c3730722))) (q (q (w 0x366615085e118ea 0x36646cecd7d0721 0x2a3417a4105820a 0x2ce447986129b33) (w 0x36640828add13c6 0x15741e88a850996 0x22641278a9f0606 0x4160138d810c66)) (q (w 0x320c5b385971b65 0xc042fc8a810a2e 0x2a7431881050582 0x18cc0138d811132) (w 0x10ac2f34105821a 0x11ec15587c512d2 0x1f161b98c2e8c27 0x30be6ba819d0726)))))) (q (q (q (q (q (w 0x243c2a0859f115d 0x1bcc1fe84790e26 0x22c429c845b08b2 0x2a340c28d6500ee) (w 0x132c3098c2f1362 0x2a7c181855d07a2 0x4a4098810d049e 0x2a046ba8d8c88f3)) (q (w 0x2a7408284790582 0x18cc01388990c62 0x1492082c10d1b02 0x17ec541447984fa) (w 0x7bc2fd8a568a4b 0x150618283090a4a 0x15022cfcb7b09c1 0x36041278899020a))) (q (q (w 0x5e2082c0270c66 0xdd40378a7d0282 0x366425e84b908ba 0xf2430985051376) (w 0x31d455b84e514a6 0x145c2b985f70366 0xca4191824f07a2 0x4a4098810505fe)) (q (w 0x9c318810d1132 0x2d4a1e4cd810c66 0xe942488a81038e 0x137425d8ab48a83) (w 0x1c4e4dd85410bfe 0x5bc0a0891314f9 0x2a040dd82a113a2 0x1fdc22e844f0896)))) (q (q (q (w 0x17fc2ad893f076e 0x12bc38983a109b6 0x4341918b670b2e 0x18c439d81290262) (w 0x36822adc32905fa 0x1482389caa9084e 0x1640bc8a8d885e 0x6ec037871308b6)) (q (w 0x4241ba85ff074a 0x36644f18a81127e 0x5e2389c24f1376 0x6ec521837500de) (w 0x130c25f89e31502 0xe8426d85ff127e 0x1c4e08688990e26 0x2a04281c19d0a05))) (q (q (w 0x1cec2ad8d8d0e26 0x226409881290792 0x3604127810d05fa 0x41419483230c66) (w 0xc2a1e4c0270c62 0xf443098541150a 0x14963188a830a4a 0x295c1e985411509)) (q (w 0x60a2a0c30b147e 0x1bfc0a0891d01ba 0x112c4e8853d02de 0x1fdc150845d089e) (w 0x14141dd83b70ea2 0x137c52b84e5101e 0x150416385fb09c6 0x2d9c2928917095e))))) (q (q (q (q (w 0xf240138631049e 0x41419183291132 0x243a0b7cd810c66 0xf4426585bb0bee) (w 0x1496318855d1506 0x14122a0c6331b4d 0x30c04f8ad317e6 0x156e1858a3f0006)) (q (w 0x140c309c9b114d1 0x14141dd87510e27 0x16ec2fd84df09ca 0xfdc27045bb8c62) (w 0x156a106c03f041a 0x5bc29285410b76 0x93c31883c91132 0xc8c01386331b02))) (q (q (w 0x23fa082c1050652 0x2fdc630416f80ee 0x2a8c100899309ca 0xf263188327037e) (w 0x318427285f1157d 0xf2631883c9071e 0x137427287bd0a79 0x156e3a7845d0896)) (q (w 0x25944578ce1107d 0x19403b81850d02 0x2a8c15a85fb0ab6 0x5b40b582070b16) (w 0xe5c1c8875b06aa 0x363c0e182a716ce 0x18c41138327079a 0x1fd46d3824f037e)))) (q (q (q (w 0x226409881290792 0x18c43198d81021a 0x41419383cd004e 0xe3c2f88a10804f) (w 0x1d6c2a040658c62 0x78c103820100ca 0xf3401383050612 0x41419381bf0c62)) (q (w 0x4a409881b2804f 0x9e31a802680cb 0x1b641358ccf1111 0x161c6718c9705d2) (w 0xdcc60841058652 0x2b3c158819f02d7 0x330446a416d838a 0x2a020e1c9b11112))) (q (q (w 0x70c6178b8d02da 0x2764013824f020a 0x2c42082c1cd0652 0x2db45a78b23074e) (w 0x10bc12141c38b0e 0x278c0cf800d0212 0x164567816d0912 0x103c4b48a410132)) (q (w 0x41456481c30fea 0x360431b88991922 0x2a7c56589d9004e 0x2c5a082c329049e) (w 0xca44368c170b0e 0x2e1c26c8b228387 0x23421242b18b0e 0x1f8c3f68731042a)))))))))) (q (q (q (w 0x5b45c6800c871f 0x26843d543c9849e 0x20ec4498d5b0d52 0x15066a18ccf084b) (w 0x22444678d470f65 0x11740a08a7c8ab7 0x14e22ddc43b0a22 0x16ec289897d02de)) (q (w 0x135c588840900da 0x30441748abf09ca 0x3c08681c50b92 0x96c56a8d3e82df) (w 0x61434289df12e6 0x325c2bb8425011a 0x1504135855b02de 0xac41c783c9185e))) (w 0x70c6488ae1007e 0xca41278a9f13b2 0xc431e854b039a 0xb7c10d1596)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,30225580726323327115976733),(18,72846488431829688939323532),(19,601697196515711170857675251737),(20,13356040329),(28,95),(29,873791246241448070),(32,824246153117778006),(33,1085473625216540847),(34,58654092088313072830302889668746878992),(50,1022435325195247754),(51,117659959222411),(52,4868288383930469438878426138402838),(56,39881586462531092713983585345520926858),(58,918845935957803149),(60,128107534688406),(62,1085473625619234989),(68,122406174417886809864421391),(77,7932924197847889485967),(95,1080949679992578107),(97,968391031765778567),(108,2765589165073288170114852484886135837156384790),(110,981863886758338575),(114,103375627999431371417878598),(117,66498742345067554189582476),(125,6752224487990373728342),(127,1630427866859126826),(128,1121529363693240532),(130,22747239831251400976816954461073310988490347061270),(133,235),(139,1040445877024710791),(145,118477903405421912725274630),(164,824246703410618515),(169,6899906541816393212043),(177,981886983952621703),(179,1049465169229701263),(180,66497856833793073716871316),(181,869295345544593565),(182,4868256205348905084384572444229776),(183,1526546665978055836568890107307897673399022006695560077343),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(219,14905419600110310195234),(220,720663362090967179),(221,873793445264703622),(222,873797843311214726),(229,107214464712872),(232,932353985255563403),(233,16617256657240110539194005292897812511),(237,411078048925814595148352666896638757109794),(246,8523422700980246069390),(247,1035923583082487942),(248,1035927981128999046),(249,1072111691360620170398830813226),(262,7932933209995214921862),(264,1049465169229701254),(267,8855432564711244300430),(274,837765199746654346),(275,1053944579064430763),(276,1053944578930204810),(278,16616688737389691836617105506075492358),(283,106394622638975222121480279),(284,1026919682966642856),(289,66498041350774506225090708),(296,968376734960574611),(297,3288653839),(320,123616834470152191827386402),(322,6368924221690545855929420603539496),(344,616566985868164852087591985303),(349,30225137972940911122120722),(356,837769598330101906),(357,1089973376486105234),(359,109415461452963107158966287),(364,7707612787641750145155759992275010),(373,133055337095315),(377,7158165463547197513866),(378,86446239531432149898223638),(380,117570471175457090184601610),(392,1786043),(395,1085496166949920910),(398,175929981149237),(409,981902926938300554),(411,136351858475181),(415,8523269561548874842287),(418,1950091077600231450),(429,599232499111764944048062873743),(434,15089887047995372142626),(435,202317723664461),(437,34154552728566677006131222),(440,6936818046012461760659),(447,1441187618846343216),(455,318538526831779569869012862963063281934358),(462,185823102918674),(463,29922832695026112912244742),(468,247614002861602096447494873094),(472,8966135552649935339698),(474,1121529364297220297),(482,423364756406353958),(486,7121280983148990283921),(487,5030631858818529186874440525668390),(492,963883583378350214),(493,1035941177416278150),(494,69521130771167260737863874),(497,1117010363453177912),(502,1121528813870252208),(503,136903225057464),(508,7969961801734012715143),(509,8892371093803075444872),(511,1486230763086635018),(512,454634856505791655805331191643960242651202),(514,1058460275534569670),(520,981897982156300426),(521,4908922546520758439733136129736842),(522,1053962173263995018),(523,576949579437753854169768378502),(526,127008760782983),(528,508958439301931055),(532,1026942225236975816),(539,477899565403894972799394144400),(540,1085496168627699853),(545,1040449725516931207),(566,1657386792527913033),(570,8412670175645416308881),(571,1121528813870399654),(572,34156102421724597628297233),(578,131955422773392),(579,959381633421082768),(582,23757373539),(591,981902380739747986),(592,968361341193633816),(593,1089990970819895442),(599,1085495067438227601),(608,56826155070416369027793036),(613,125908511481958),(618,8412692696942356586638),(640,16644776150),(641,106114483200145),(645,58337533813962576458211484),(651,1040455773166624934),(654,4665432109916888192449960618483868),(655,1085473625417687185),(657,14832844956),(658,614091710584567811828033904790),(659,1414162722278776874),(660,1540278906819895321),(662,117570471193471488694116358),(664,396364600662482975),(671,584376614251204040031361687691),(673,1288059732078305294),(675,133057013751825),(676,16242229475),(677,16242262243),(685,4868357723080222031453633678401558),(690,74962330022141614280065170),(701,69823804979453883109982342),(705,13282196222757367775272),(706,2434166482744992868098160277864488),(708,1085494517279621265),(714,1080992019110232232),(715,1117020816129196200),(716,9150666051479267508390),(719,614090803558148201128545271958),(720,508965588342390826),(725,130305752514731),(728,1711431637659377724),(734,11806425149669825175577),(735,2271899778577775247328590166507564),(736,72846525446943617089863874),(739,131957302051020),(740,131957302050988),(741,130307833176236),(742,131957301805228),(751,599232499111764944048062873734),(762,134704335896755),(771,1675405039931916340),(775,136355885498548),(776,134706416484532),(777,119857237180504),(790,1121523865060548665),(805,3473502),(806,14351864145614343323654),(807,8486466158039661658246),(808,14499438098204019736582),(809,14315123789751604543522),(810,432),(811,15089733908562725388294),(812,15089887040847405711394),(813,18481638854145026501955133691167565618646897556732225783939078),(814,75264635363109006095352008),(815,6308986960),(816,3547451),(817,1035947225669755014),(818,720663362090942603),(821,3350799),(822,208914457518109),(823,3547409),(824,75263602219316446341030067),(825,3449113),(826,3514649),(827,3547417),(828,1032498819066746058076244385818),(829,16616688732437931716369072554770653190),(830,96768164479022),(831,3383583),(835,3514655),(836,2351198),(837,3539038),(838,3187043),(839,788217906391629963),(840,193528609767455),(841,927828394320977935),(842,100949106390486919353589774),(843,2398346971951317467150),(844,15369437304),(845,13577312602188029493265),(846,2482270),(848,423381798836494358),(850,968374535870169230),(851,977398780709625990),(853,193520355442717),(854,3948026603128125538351),(855,1089968428347293712),(856,3547447),(857,3350841),(858,13577312603837364035601),(859,136352327213111),(860,1089970077414260882),(862,8412584591307564245127),(863,711649014735487006),(866,36574175471422335386845231),(869,3547457),(870,1824012830908153922),(871,1360184397399375886),(872,1035908187906162790),(873,133050705985670),(874,15052993570294320398402),(875,1121502422705299616),(876,1121502422705299632),(878,3383631),(879,3481935),(880,3514703),(882,3187027),(883,12507189738243388162054),(884,2810177),(885,3449175),(886,3514711),(888,1080944184179867760),(893,986376289995956366),(894,702641815480746012),(896,1116972981198831736),(897,27112816739),(898,1121515066820534441),(899,564559297937638673671957897362),(900,3449191),(901,1058442130840731787),(902,579413066993516285054074077322),(904,2434149150677748454006948261855266),(905,8043649705982934368344),(906,3416427),(907,70729134154481968390389898),(908,3481963),(909,8412526042313250930856),(910,720663361621205127),(913,837768498281513018),(914,4169446089803314978833),(915,103915594293390),(917,7158129430352400441490),(918,36272091504896278249619508),(920,1053922586415644778),(922,810742502202261534),(923,130307833077932),(924,118211594076231),(925,15705358563),(926,136355079839911),(928,3416445),(929,1288077325875011610),(930,51681409073200),(931,1040445877024571527),(932,3407966),(933,3440734),(934,64685206127272410331078795),(935,614091105900292577526392905928),(936,1026919683100868776),(940,1085489020191482032),(941,1085496168627437740),(959,80273610948632),(960,136351656190009),(964,106115020226720),(966,1062978720112394410),(969,98967590600728),(976,2629726),(980,508965588073840688),(991,747772005199160331514836926478),(994,4624867291615836426895226102235270),(999,7158151948349799022735),(1005,72844938756707060769087634),(1007,819735405792378934),(1009,837749804301860922),(1011,864771402066083904),(1012,8634058125577939419334),(1016,963869287847886934),(1018,119856566452358),(1019,1085496168627699916),(1021,1012661248707141040212998701062),(1023,9187573055923462799573),(1025,869295895300268189),(1027,75264524642037391272976444),(1029,119861331779735),(1030,8855301942176215605295),(1031,7932924192900087103622),(1032,8486434611399444652175),(1033,8523413693231168536710),(1034,824250002012627091),(1035,1094503917571063974),(1036,1053944579802652841),(1038,995415378779332754),(1041,423364756406321166),(1045,6862977020473640075402),(1049,7158124910807975280774),(1052,65889556564314830814937128),(1057,1121523863517569184),(1075,62265435445617609761112095),(1081,981886983818403975),(1083,1094475876803010707),(1084,75264524655623515829674192),(1090,828762948696940713),(1094,927840490828922958),(1102,14315123807345938333762),(1116,1053941280395296874),(1126,136354877718617),(1133,1504246261309063238),(1134,68916852369334729495330955),(1135,1085497266528444561),(1136,131955220938833),(1137,824254950485901447),(1138,28412155089901337339674638),(1139,1035894442332856409),(1140,113812541137055),(1141,136355548889177),(1142,4908875494824631247585896018624655),(1143,238056146214968),(1144,3449209),(1145,136354006204625),(1146,3383599),(1147,207264250789968),(1148,193519952723999),(1149,4464634545523806421080),(1150,2892063),(1152,3383390),(1153,544999332895195192),(1154,2891870),(1155,6308954192),(1156,1080990364070625361),(1157,1080950781651853342),(1158,136349911556124),(1159,74962256293719262832951494),(1160,972895730972352647),(1161,16644784217),(1162,68916778559838786648817806),(1163,9150634525731381903510),(1164,3022942),(1165,68916594069877852527411339),(1166,3547423),(1167,11142297321521979711530),(1168,34156102367665456966410254),(1169,1441214007528063023),(1170,3506270),(1171,2398346971401225904142),(1172,8855139778499468304443),(1173,7637375433265077542934),(1174,1585329197550338065),(1175,73148646153818941439819930),(1176,36574175471425633317494801),(1177,11142315338119512449038),(1178,16644751449),(1179,14362288217),(1180,7933045822529712865423),(1181,522469239727554589),(1182,69520060742900351029821599),(1184,1711434386102509621),(1185,132506722082992),(1186,118211527385238),(1187,7933005284633293947047),(1188,72846267160992591470190726),(1189,1058442130840871051),(1190,968361891486474387),(1191,292766415130607658),(1192,1121528814205984944),(1193,486440442171711517),(1194,932341340871843994),(1195,7195054434899507363926),(1196,3514721),(1197,2892097),(1198,1085473625350676640),(1199,3449143),(1200,157786227572816),(1201,51679127093270),(1202,3416379),(1203,2580767),(1204,1040449725382910154),(1205,73450730012249808406995078),(1206,1040432131049119914),(1207,73148055835466941607329927),(1208,7932924197847889428614),(1209,3481903),(1210,1035947773276839975),(1211,968374537145409671),(1212,64080595611984007657504902),(1213,544751652661609759083127242892),(1215,8892127876880121692304),(1216,1292563883072208918),(1217,3383639),(1218,1035929630799093894),(1219,3547439),(1220,71334667074540694664347788),(1221,792729753295634571),(1222,869298093920985248),(1223,1040432131183337622),(1224,2892119),(1225,9187573042176412975271),(1226,932333094467485835),(1227,968382784086392978),(1228,932341891634380959),(1229,968383331963191431),(1230,1589797059895279630),(1231,3468402265405987979312),(1232,34156102421708652494954522),(1233,4178656753193337445729113929236614),(1234,788217356300238987),(1235,842269348257251467),(1236,14430003350),(1237,932341340804694166),(1238,1085473625686343855),(1239,986406526632845459),(1240,14631010397),(1241,28413151358214101138980878),(1242,2951834874649078087697),(1243,1085473625686253728),(1244,69823878667341090608521391),(1245,62871780463815627174445190),(1246,1035945575462789254),(1247,1044962120432017583),(1248,1040432130981970062),(1249,63777983397948),(1250,12886433856),(1251,15503745190),(1252,13208413754460270542886),(1253,16241336409),(1254,28411527860064937010446350),(1255,7195099482442733838508),(1256,74962293209726508034556072),(1257,134702658117778),(1258,869295345141883022),(1259,51679127060494),(1260,16711983288),(1261,132505715417264),(1262,8855414550312466382990),(1263,3481969),(1264,752189109372567687),(1265,131955691233424),(1266,11585037195888474431514),(1267,1441187618644942865),(1268,8892384587557446713513),(1269,851282596570955932),(1270,1855549573910167608),(1271,113812742193233),(1272,130307833036972),(1273,136905573728361),(1274,2028404384168011861222355525255174),(1275,1121502421899878560),(1276,1693419988129865753),(1277,11142315338119445266446),(1278,2398342468351690096654),(1279,36574175493943630917476369),(1280,1040455770549117063),(1281,4169446096401391386672),(1282,936862532081139847),(1283,1044962120163614886),(1284,96768768532615),(1285,596745436469367255078037430428),(1286,8892199940523017183388),(1287,9150639005139001606187),(1288,9187577558973266985127),(1289,616567288431679170616388649127),(1290,932325396946477086),(1291,193521630543951),(1292,7933036814230610911367),(1293,932333094467453063),(1294,1058466322848465038),(1295,13577348635934797389872),(1296,1657386792259018769),(1297,753752),(1298,94018982895755),(1299,9150454358654328373421),(1300,1085473625686335657),(1301,1121528812326559913),(1302,1085497268072218825),(1303,8892357580805304238225),(1304,56826525293524845697474973055427592258),(1305,1080959577744744497),(1306,13355951674954057474095),(1307,1711429987989159996),(1308,1572928),(1309,127558851551271),(1310,1657386792460615728),(1311,8486326530506415587462),(1312,1040449725315760270),(1313,114363102093451),(1314,864776894657568827),(1315,118211594215559),(1316,8412710711340798935190),(1317,508965588745044048),(1318,1085485721589465289),(1319,986407080080007366),(1320,8855301946026721869968),(1321,131957033476281),(1322,74962293209726508034818248),(1323,968389382498336903),(1324,932356186828955783),(1325,12618469214426132832278),(1326,616567288431679170618536394952),(1327,8080610766820489085070),(1328,869298093920878737),(1329,136903694680169),(1330,1094495120471548054),(1331,1288077324264357913),(1332,6308986968),(1333,828762948898119827),(1334,127007620407462),(1335,73752592532275843088703636),(1336,3800425643785501401110),(1337,132505111232617),(1338,8892384613399460028624),(1339,72846525415409622799892653),(1340,72846340898429289400500397),(1341,129206845071506),(1343,10551960980964509982742),(1344,119858848432296),(1345,1040449725517127830),(1346,62871780463815627778539664),(1347,936862535235395729),(1348,1657386792527921231),(1349,1585333595596775497),(1350,121510666338513),(1351,6308954141),(1352,226507180834876),(1353,423371354281492506),(1354,423370803921633306),(1355,1103514964042612871),(1356,114363102478471),(1357,69521204589670402503540930),(1359,8486331036855090659496),(1360,35738154893343),(1361,869295345343209638),(1362,950360688727310483),(1363,1121523315976364201),(1365,70126220951341723301773506),(1366,1040455772629557383),(1367,1121530463808970968),(1368,936862535235461255),(1369,1080992019110232231),(1371,1040450275608510671),(1372,1121528814205984976),(1373,1288072926217846801),(1374,120407127310366),(1375,1121530462130938039),(1376,9187347846252058771629),(1377,14020610977884839313457),(1378,69521130771167260804972683),(1379,118761685827607),(1380,9187568539678377894089),(1381,1121502422369714342),(1382,8892141388229699272872),(1383,72542670448848202592682128),(1384,1085473625619144864),(1385,118761685573767),(1386,1657386792460812367),(1387,14020647011086079066172),(1388,9150670557827942441133),(1389,1085494518957662409),(1390,1117024664621293736),(1391,1085473625686147217),(1393,132506990485680),(1394,1085495067505336465),(1395,12322848430735546228806),(1396,67963555842068352477073370509482319890),(1397,1425454),(1398,68915893012521213693763723),(1399,4464535454784581763097),(1400,337599989247519886461638164245570485207087),(1401,1040450275608019079),(1402,226503757856816),(1403,828762947421692051),(1404,51681409065008),(1405,1085495067505197165),(1406,423386195809214478),(1407,2434178864563237361124119297794082),(1408,9150242661980829327447),(1409,1085496168560664777),(1410,9187347846252058779817),(1411,136901546647657),(1412,75264524642109965081100456),(1413,8929061901822569136274),(1414,8929264565456209174663),(1415,616566985757421333402327842989),(1416,9187505488733838868674),(1417,1121523315976560841),(1418,1040450275608289415),(1420,74962293182682366792278184),(1421,3506207),(1422,9187568538578664751284),(1423,175926223003704),(1424,175926223003696),(1425,1121523865061171383),(1426,842273746773524627),(1427,1121529912375042229),(1428,16643727447),(1429,132506721845329),(1430,75264524642037391272976443),(1431,10551960978765486702617),(1432,869297544769175725),(1433,9187573052624927908041),(1434,13097638680886774136866),(1435,932332544577454225),(1436,1044962122311327951),(1437,932333094467485841),(1438,9039931532844889342146),(1439,932325396946477102),(1440,9187564044322335940742),(1441,4169450601101067157521),(1442,936862535503929483),(1443,8523364151436311453843),(1444,8855486620551492485288),(1445,1094493471136735379),(1446,1085496168627699915),(1448,9187582064221289627848),(1449,8892357580805304344770),(1450,1094493471136465043),(1451,1094503366003351690),(1452,14026522716),(1453,6752314571529672384654),(1454,914318695957905547),(1455,70428415436174596618125454),(1456,8080547694432385982598),(1457,1067459226371465376),(1458,869298093987979421),(1459,133606837706953),(1460,202866204278864),(1461,62128715956241),(1463,117661569327182),(1464,1044962121035997319),(1465,1089990971155439762),(1466,75264561477046371756957842),(1467,1040450275608486035),(1468,1040449725315375251),(1469,74962256293719262833090758),(1470,508963938672173104),(1471,4169432586702557675537),(1472,824246703410593939),(1473,1103483076057931942),(1474,423371354281426970),(1475,1121528813870399686),(1476,1121523865061171369),(1477,73148719967821232088760490),(1478,21924821799447555443379254571350144126312987746326),(1479,134706416525492),(1480,9187568547375093317812),(1481,1121523863249158325),(1482,932333094467453073),(1483,111611974123661),(1484,8117553797862142460053),(1485,116009685147786),(1486,972895730904776839),(1487,423386747846918173),(1488,10551960991960700018710),(1489,6752183951195412414550),(1490,1711427238203187229),(1491,532369531816789994538309599262),(1492,8412683685340961161351),(1493,123615100291544634567647238),(1494,117269494144196338226946082),(1495,1441187618846318617),(1496,792729752825897095),(1497,1085463728873414798),(1498,1058457524674879630),(1499,1085463729074946190),(1500,70428415467721786926940354),(1501,1490998),(1502,8486322025257252274310),(1503,8633913992245169733770),(1504,8633913992795529773222),(1505,1085463728604979342),(1506,1085496716772638891),(1507,936862535235526815),(1508,70730204160228680669446282),(1509,932341891634348177),(1510,869295894964723857),(1511,175934544551984),(1512,128649974718551),(1513,16241074263),(1514,968388282986668167),(1515,7969961822627082592394),(1516,1049448126799470726),(1517,16242098265),(1518,564559297457987292910505312390),(1519,941365585442832528),(1520,96768768655499),(1521,8929061902373466046630),(1522,73148055835491134084399250),(1523,73148055835488931839885447),(1524,873796744135131270),(1525,614091105678746976315996758189),(1526,8929075413172348158118),(1527,128104850071694),(1528,64986662710816038026526806),(1530,8633913992245169840270),(1531,1121528814071316649),(1532,5030631863653494532489374335229977),(1533,1711431637256339501),(1534,127557711626329),(1535,16711983318),(1536,8486470663288824971398),(1537,1040432681274695830),(1538,1080977172481056822),(1539,128106460790951),(1540,927827294809628700),(1541,1067481767030907018),(1542,8744810635517526139046),(1543,16308748318),(1544,869298094457921712),(1545,614091106010991057464523587752),(1546,851281496925184150),(1547,2676407963680140316912016759561873425044987935),(1548,599232499111751435999570624679),(1549,4908912633630383511871285630451880),(1550,16175112368),(1551,1094501715057696903),(1552,101167351849095),(1553,16309026880),(1554,75264635363083714307678375),(1555,1094475325906272403),(1556,1094475325906346131),(1557,69521130766643865874161798),(1558,54408008319316225365721222),(1559,4624867290104531573915252033724550),(1560,75264635363083714307678358),(1561,16242204843),(1562,6774896791232620848010111700557838),(1563,828762947488833683),(1564,16644989048),(1565,542282724127961797874964086918),(1566,1294366),(1567,936862535235526801),(1568,824254950418817166),(1569,73146985784707876111392937),(1570,73146875104243433854083241),(1571,58639691477383589835980938),(1572,58639654547857848767987850),(1573,7637740263321761865758),(1574,936862533691826311),(1575,9187523484988258820246),(1576,1117025763930808425),(1577,4624869764775942602002249773301894),(1578,8412584591307564245134),(1579,69521647212432485109850214),(1580,9150611980242568675448),(1581,1116991675178483832),(1582,8671005660219421343883),(1583,7637780809464249835658),(1584,72544183234968136465449007),(1585,8855414554161495736464),(1586,9187577545228230860983),(1587,8892272009660383608988),(1588,62871780364736984255660168),(1589,74961997935707891241967775),(1590,68915893012529460567990440),(1591,1523770),(1592,9187564022332975931565),(1593,133052987965608),(1594,124806650757288),(1595,74962256293718160435437736),(1596,8412557571359201657000),(1597,564559297457987292910505246854),(1598,8412526040113757872262),(1599,869297544769167533),(1600,936862533154881671),(1602,1121523863517585497),(1603,896317493198766215),(1604,68915671629080378624761991),(1605,8006783231187345358982),(1606,71333560125763489681858699),(1607,1080992567254687822),(1608,968375087236792467),(1609,1040432681274720431),(1610,69823878640316744065187990),(1611,75264561540083570320007348),(1612,616567288468406001388272124073),(1613,10604068894),(1614,1121529363692978356),(1615,8523364137141049614495),(1616,1121521114201645228),(1617,824246153117777944),(1618,1026919682631098536),(1619,981870484633411611),(1620,86446239585475346231975950),(1621,3948026602577631502350),(1622,16241336412),(1623,102262702309434),(1624,16644980816),(1625,136355682918425),(1626,16644980825),(1627,70729023428980979902242951),(1628,963872585442344983),(1629,810742502202146832),(1630,1089950277815230479),(1631,616566985757421325704538464401),(1632,34155622806373731162906646),(1633,869298093987987513),(1634,86441664356074460052430873),(1635,869298093987979409),(1636,136355885293753),(1637,720663361889624199),(1638,1441214007528095791),(1639,28412671562706054902177814),(1640,16711983320),(1641,1441218405574606873),(1642,1837523629790265410),(1643,1753174),(1644,932341891634380939),(1645,8523413693231168536719),(1646,70729798237268071574225031),(1647,986402681496125579),(1648,11585037196439035723823),(1649,1121530463808970936),(1650,75264524655624065786445995),(1651,15772336214),(1652,62128715956303),(1653,51683221168145),(1654,7895909104260704026703),(1655,413),(1656,4362567736),(1657,5801279234161443803742943219802134),(1658,96768768655375),(1659,18777475348516194799858184716953157666),(1660,16644751440),(1661,1121529912375124149),(1662,7583539217),(1663,1121502422235340957),(1664,616567288431679170616388640935),(1665,103916131229862),(1666,73146875104243433854066857),(1667,1121528813870096557),(1668,12987624840459705253982),(1669,1121530462466654392),(1670,508958439301939247),(1671,3800452647788931833870),(1672,8892357563211104788625),(1673,132502963167313),(1674,7158165463545855164550),(1675,1360181106917629966),(1676,73148535320217816925634729),(1677,206716307021912),(1678,792372905794208187097280798734),(1679,1121528813870317752),(1680,15571148995),(1681,569521333742904006832356163752),(1682,16241623133),(1683,73148609107194111763841193),(1684,51682885623881),(1685,1080962878159519856),(1686,1085496168627544240),(1687,4462605538907061055616509398958228),(1688,1396198901371297830),(1689,1121529913448792245),(1690,1085495066230128813),(1691,708167596529302829303235067951),(1692,8633913975194752737296),(1693,777501304934935369576520441903),(1694,747786513489713412628992614414),(1695,8855491099955487432747),(1696,1080963428250927248),(1698,7600896314764337471503),(1700,55501394705994024864714359510973931558),(1701,1855545176065015868),(1702,136351924822074),(1703,62128715923473),(1704,8892199941622528721052),(1705,136353266999374),(1706,9150395803062139297817),(1707,12987624833858474328156),(1708,136349911810141),(1709,113260167405646),(1710,131951865233501),(1711,72846488427326089379168412),(1712,1121502421430018193),(1713,869295894964707473),(1715,12987624852554332749916),(1716,614090803668342203135243714608),(1717,126450683027543),(1718,981897978128490511),(1719,8929075414271926919334),(1720,14698528846),(1721,6789212565475876470904),(1722,869295894763380881),(1723,8929093430318898413725),(1724,62871779995393982162264089),(1725,62565379549307518587232281),(1726,981890834323800221),(1727,510087517066062494029352001558),(1728,423386196883005465),(1729,40047334286576849132679338193196564511),(1730,1103500120501665942),(1731,69521167673662056447795350),(1732,62128715923535),(1733,9150666042132075888726),(1734,614084152805609022280937185302),(1736,616567892894588970784754426024),(1737,874051561793543786139717713967),(1738,62871263891930617895567496),(1739,5030631858818529312982930834571311),(1741,1292669447127679056),(1742,8043649712032329302173),(1743,10589412996287411503192),(1746,5030577385828252220789495594999830),(1748,616567893005273936077256016039),(1749,75264672216062556972400838),(1750,75264598429080213343633591),(1752,8597223188074167853206),(1753,1085495066498629805),(1754,337600155664740208675216795154087645864086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b455f84d711b9 0x12244f183ad0c22 0xc419489bb02da 0x146c0a189a08387) (w 0x1f8c37887310dfa 0x103404c8a408793 0xf440e18c2f0792 0x2c4c66b8c910562)) (q (w 0x4142a5863d02de 0x93c5658a9f0062 0x276408680271b02 0x6744c441058652) (w 0x169c0b6806d019e 0x338c0de8b110b5a 0xca44ec89c70aea 0x6120b7c637157e))) (q (q (w 0x17844dd86931b3e 0x18dc0b78d910556 0x93c673813109b2 0x13941948629021a) (w 0x1fc4eb416f957e 0x1eb40ce81c38ed2 0x21ac44d883d0036 0x119469c42b18fde)) (q (w 0x34f4204c2570a7a 0x1a1433f89730de6 0x17844dd8693030a 0x13642ba8d910556) (w 0x5bc2a582b10262 0x2afc314826b09ca 0xb7417086d90dae 0xad407883010596)))) (q (q (q (w 0x36041278329020a 0x14e2082c10d004e 0x61433f86f31966 0x222428f808d1362) (w 0x366c0c2416f9b4a 0x29044b4807708ba 0x10963fa840f0563 0x333c6cb826b1ac5)) (q (w 0x10946d2888902de 0xc0c54f81cd0c6e 0x339c0988129049e 0x3604013810d020a) (w 0x15062818c72884b 0x18dc28b85ad0561 0x16ee34482f48563 0x32cc354c71318e5))) (q (q (w 0x109419186370b76 0x1096082810d004e 0x2bb22ddc6a1110d 0xe5c0cf871386ea) (w 0x27341358c1d0722 0x34ec46947bd8d26 0x237669285388fdb 0x259437987ed09f2)) (q (w 0x147c67986810cfe 0x16ec094838f0f7a 0xe3e013810d1b02 0xe5c6af83750f89) (w 0x26ec2f085dd0722 0x4a41e88b390996 0x152c6c0824f114a 0x17762ae8031004e))))) (q (q (q (q (w 0x9244f8840308a5 0x12bc2f383910ad2 0xe3c2ee847b0556 0x73408280270c7a) (w 0x2e346aa438f8062 0x1776127816d00d2 0x14f46ad846311a9 0x33cc33f86f31ace)) (q (w 0x13e44b28d3a8f7b 0x156c67987bd0d02 0x17744608c2f0ab7 0x4346c08c170252) (w 0xc40e68027020a 0x2b7428489688bbb 0x2ce42658b7b09ba 0x177431e8cd707a2))) (q (q (w 0xc0c54f855d071e 0x152c0828d81049e 0x179a1c7c027084a 0xa8422e8a6f14ee) (w 0x4f4639853d01fa 0x111a2eec60f021a 0xefc2ee8d530a6a 0x2b6c2ab89c70aea)) (q (w 0x13722eec5130ade 0xfac0bc89db0a1a 0x27442f4824b0b2e 0xfae1ba82a1038e) (w 0x3f422e851b1812 0x32cc09e8c730a7a 0x1bcc6ab85130bba 0x1a1433f86730dbe)))) (q (q (q (w 0x36434981850d06 0x4140868d810b76 0xc3401384250a96 0x3661c782ff0646) (w 0x14362a585171149 0x3f4289845d07d5 0x1bcc09e85390a7a 0x3f6341867f0ce6)) (q (w 0x3f41f5ccbd0309 0x27441248395033e 0x32cc63981c70542 0x36431e850d0386) (w 0x1094082810d1b02 0xbfc191830d004e 0x140c6bf40d9871e 0x293a07ec10d18e6))) (q (q (w 0x165c52683c713b6 0x12bc31e8cd70a2e 0x360406c82ab01fa 0x9c212854b020a) (w 0x3661c782ff0646 0x3f6086868907d5 0x35622a0c5410f79 0x231462c8cc10a06)) (q (w 0x150427c8d5311d6 0x115401480d28a83 0x264035890708ba 0xa7c28183c9081a) (w 0x15046598c730d52 0x3f466b81290262 0x10941c7832301b2 0x41408680271b02)))))) (q (q (q (q (q (w 0x29bc2e08a5481b3 0x11744dd83a1078e 0x32cc29c853d0a26 0xbd4158867f0de6) (w 0x93c155863702de 0x118c6ae40fd821a 0x365a0b7cd5b0a7a 0x103c0d842b18c6e)) (q (w 0x67415884570746 0x3f40b680cf018e 0x36041278ce70262 0xb7c17081c9020a) (w 0xc0468183931822 0xbf401380f10596 0x32cc20440fd81b2 0x19fc4b986f31a7a))) (q (q (w 0x43434981850d0a 0x55428842b1804e 0xf1c26d81b10e9e 0x144c22e89bb0742) (w 0xe3e07885390a7a 0xfae37f891d07d5 0x4c41f58cb3071d 0xac4286863d0386)) (q (w 0x36041278d510556 0x9ac0e482fd021a 0xb2c1808d031822 0x36320e1c02701e2) (w 0x4c41e4855b19be 0x335c06780c7033a 0xe4c07e81c302da 0xc041658d031822)))) (q (q (q (w 0x41406c80f105fa 0x9c6c0824f021a 0x306c2c38c96818f 0x361a06cc32905ba) (w 0xd46738a8516ea 0x2afc67185df0bc2 0x1d4417082bf189e 0x36436c82a10556)) (q (w 0xc244ec824f0c6e 0x184206cc329060a 0x90c2718d0b097e 0x15a407a80ed01f2) (w 0x67c64b8d730596 0x340430a8acf02da 0xca4184830513b2 0x13ec53d84e281fb))) (q (q (w 0x313c55f856919ce 0xc1418482e1057e 0x6c3d641058652 0x1fbc435889b107a) (w 0x15a46ba80f909c6 0x41464b8d730596 0x93c06c8d0101fa 0xad418489d90c2a)) (q (w 0x325a06cc329060a 0x1dd2082c329189e 0x14f40e1c89508ca 0x1a4c12c869f12b2) (w 0xaac2f084e5150a 0xb8436c8abf04d6 0x1401a82cb05ba 0x90e0e6824f1682))))) (q (q (q (q (w 0x1b6436b80cf0875 0x1b40e282dd0b92 0x141c58882cb1746 0x138c27080f90a12) (w 0x18f419483051352 0x3f40f5856919ae 0x36408282431a02 0xca44ec83050612)) (q (w 0x9ac6ce406d849e 0x261c48e8d3704b2 0x3663498d090dfe 0x339c54183d117c9) (w 0x2a0a07ec305057e 0x3f41658d8301f2 0x3f631b8305056a 0x339c0e480c316a5))) (q (q (w 0x2401a82cb150a 0x36407e81ef000a 0x3604013806d049e 0x31c18481cd060a) (w 0x1cf427140fd8c6e 0xb2c6c18db301f2 0xe4460e82dd0ea2 0x9c03680fd0556)) (q (w 0xc1415a83091b02 0x9ac41140fd818e 0x73418282dd1822 0x1d42121c6930612) (w 0x15a42828db30776 0x7bc27184df15b6 0xb2c6c180050936 0x1b412780d90486)))) (q (q (q (w 0x73418282b51b02 0x3f42a580c70612 0x8541e240d9804e 0x2ce2121c83d1142) (w 0x2e8c20689690bc2 0xd6c5d442b183d6 0x9ac12182b103de 0x72416e82bf1822)) (q (w 0x90e2a581cd049e 0x1424d8a8303dd 0x18f412182cb1b06 0xc1415a8309049e) (w 0x138c2b485e48563 0x1407c824903de 0xb741658d8306f2 0x364155851f0722))) (q (q (w 0xc2415a80fd0562 0x9c063824f060a 0x140c6c940d99b02 0x2a0c22e84830a7a) (w 0xa842e189d10bce 0x14141dd83b70ea2 0x138c26f83e909ca 0x2264585830b01f2)) (q (w 0x1b406c83230c6e 0x3f66c08027018e 0x179c12684330905 0x170c1ba821315c6) (w 0x34dc639825b0542 0x1a4c37f8987123a 0x12c45a942b19a12 0xf442658a8509c2))))))) (q (q (q (q (q (q (w 0xe3e4d4855d1506 0x1452380c30945 0x93c158838f03de 0x1742d942b1839a) (w 0x17941c4856701a2 0x1ac10f85c3049a 0x1ae1558c1d001a 0x1cf41de849309c5)) (q (w 0x170c2f385e508fa 0x83403581ad0022 0x26a419181eb0b12 0x1a035c2ab183a) (w 0x1ac0f789d10b86 0x3f415882ab183a 0x1b412786371132 0xc8c6c08027018e))) (q (q (w 0x145c20940fd81b2 0x112c288420d8a96 0x300448b85e90c7a 0xedc3a882a1041a) (w 0xfa428284b90776 0x3d407c84e309be 0x2c2c18580050016 0x138c2b485e881eb)) (q (w 0x36d41db848f0906 0x93c1c78c730542 0x8362a58adb1352 0x16d442589530f6d) (w 0x15a457285e508ba 0x36d4281848f09c6 0xaac4d4854b18e6 0xc8c07a863d041a)))) (q (q (q (w 0x13842588a78841b 0x31cc01a8a470542 0x26a410681ef122e 0xc8c07e88a501ea) (w 0x31c036824f01b2 0x365a06ccd81004e 0x6c3dc40fd8a06 0x213444188091186)) (q (w 0x1dac23888b08037 0x140c106c9050a7a 0x137c27286370c26 0xafc07c8c73114a) (w 0x9c0638b0b0616 0xe4a10fc0d91b02 0xac61918c1515e2 0xedc3a884811b29))) (q (q (w 0xa44a385050776 0x3e405d84e309be 0x2ee18282cb0016 0xf3c15880fd18e5) (w 0x31c03680d9039a 0x25a207ecd81004e 0x2dec25885ad11e6 0x2a0c1e884cb09c2)) (q (w 0x157431b889901fa 0x360401380c700da 0x356a07ec21f01b2 0xac629c853d08c6) (w 0x2346a281a710cd 0x14e21c7c25904aa 0x1a7c4ac816f82de 0xe440ce826b071e))))) (q (q (q (q (w 0xc1415a82dd0726 0xe3e127832302da 0x29ea158c2b111a9 0x229452384e10962) (w 0x3f40f78005006a 0x9c063824f043e 0x3e439c40fd9b02 0x5b40e682cb1a92)) (q (w 0x5b612783050612 0x283c1cc865b0ee9 0x96c6a48d3f009a 0x5b41868599039a) (w 0x247436e89df0306 0x1bfc37986f9130e 0x1a429e810f0222 0xbbc5fc869311c2))) (q (q (w 0x93c07e8d8b0a96 0x9c063806d01b2 0x30bc00d40699b02 0x7241c782bf09f2) (w 0xad40e681eb0176 0x93c6c583050612 0x9c063806d01b2 0x146c022401b9b02)) (q (w 0x21fc42588050f6e 0xac427c8d58808b 0x31cc28180451ace 0x1b405e801b0646) (w 0x3640138d81018e 0x132c2cf401b80d2 0x157400d806987a2 0x36407e8cd70a96)))) (q (q (q (w 0x360401380c700da 0x2ee23887748037 0x2fe4088c8d5120e 0x9c6c080c700da) (w 0x23720b6c0d901fa 0x13941c9819d008a 0xd416584e105ba 0xc1418481ef000a)) (q (w 0x234a0e4c0bd049e 0x24340a18d591342 0x23746a684f911d6 0xc8c6398503008a) (w 0x6c0b680bd0392 0x1b406c80fd19ae 0x6e0138d81018e 0x11646a84631129))) (q (q (w 0x177a034c55d00d1 0x1b6585835b1902 0x241a063c1c11a31 0x81c06cc5e908ba) (w 0xa9c01381c117c6 0x96a07ec01b064e 0x1dd403f892d1a7e 0x24943458959130e)) (q (w 0x3f41e6820d0c6e 0x9c0e08be3039a 0x236207ec01b064e 0x13e45f182071646) (w 0x70419380fd09ca 0x31ca00dc0270036 0x18ec45940fd86da 0x6e00d802702db)))))) (q (q (q (q (q (w 0xca44ec8c711a45 0x6140468888804f 0x83636783908393 0x152c31d80691131) (w 0xfd458e421f8c72 0xaf464b85950766 0x2fb2158c329153e 0xa9c1c881c103c6)) (q (w 0x70464c42bf864e 0x2fb436c438f864e 0xf261a383908733 0x28fa1e6c3d109c1) (w 0x31ea1e7c751000e 0xfae00681cb000e 0x15dc204c90113d9 0x138c1f485048827))) (q (q (w 0x15e4204442589be 0x2124498875e8897 0x2452240c84d108a 0xf4452084938746) (w 0x17d463284a28997 0x6c607450581f2 0x36b200dc01b0fae 0x162c3ad45078652)) (q (w 0x9a286c1bf054e 0x6b45654027871e 0x136435345418022 0x17c4314455b8066) (w 0x78c2c78acb0b13 0x167e319878e8b1f 0x116a2ddc2b50d59 0xdd463944938926)))) (q (q (q (w 0x17266928a688b83 0x137a2eec5871645 0x25944f245df8bf6 0x350417486d88cb7) (w 0x35645b587768ce7 0x7cc345468991ae 0x1a4e45c8723042a 0x1a7e4ec8a1317c5)) (q (w 0x7ba353c5791441 0x31141cb46a9806a 0x30645f146cf959e 0x6c2cf474f953e) (w 0x287a00dc01b0f36 0x1dc43b9859f8b6e 0x1d7c35687708f73 0x211435688c68f7b))) (q (q (w 0x213435688d28f8b 0x1fbe2db88d08fdb 0x2dfa404c4711479 0x29fc3d7482384fa) (w 0x2404379816e90cf 0x21ae232844682df 0x220e0f1820b0add 0x1bcc11b8ced110d)) (q (w 0x11c46ae42379202 0x226e53489070eea 0x1da44518cfd0f59 0x1a4a461c89b09d6) (w 0xe5c1aa837504d6 0x6c0cc88030726 0x2d42349c6310a1a 0x177467185071606))))) (q (q (q (q (w 0xeec21245078c62 0xc1416085fb0ea2 0x24d453448c5825e 0x36c247fc9b111bb) (w 0xc141848db30bf6 0x23fa482c12f118a 0x143448286330d26 0x141e283801b0c62)) (q (w 0x1c8c45c85bb153d 0xe5c1aa8375054e 0x93c0cc88030726 0x179c4d88b588b77) (w 0xa8436c82490c66 0x147416086151ae6 0x141c12786310b76 0x58407d46938036))) (q (q (w 0x7bc07dc0031842 0x4bc6c383090932 0x241611b8877098e 0x165c47f8db31189) (w 0x1a4c4828b670c66 0x18c428385bb049e 0x6fc50546938036 0x14741608693118b)) (q (w 0x93c31885070b76 0xdd435c45078036 0x6640a488030726 0x28b42d38b868b77) (w 0x4bc27f83ef07d2 0x161c67181050976 0x18dc47f43e98bba 0x1a4e00d83e907df)))) (q (q (q (w 0xb2c0058af71345 0x9641358391182a 0x355c37f89871ada 0x26c400d8b0d049e) (w 0x1ae618481cd060a 0x138425880f914f5 0x26a435c83d11506 0x1a4c35cc12f060a)) (q (w 0xfa431b82bf0b76 0x13fa1f4c01b0a0e 0x414349c4bb09b2 0x161c6718b871606) (w 0x3452482c54b0bba 0x3452498c3a3081a 0x115c22980a90742 0x30741de493f9262))) (q (q (w 0x1314288826b0806 0x1dc07680f904b2 0x654182860f039a 0x5640928a6b05e6) (w 0x144c49f80130016 0x29a44c383fb08ba 0x14043458237120e 0x16ec586803d126a)) (q (w 0x241400d82bf0c7a 0x83201ec50707d2 0x1bfc165898705ba 0x93c05c8d570016) (w 0x126c16540ed80ee 0x131c15f8a830486 0x83469280ec841b 0x26a40e68b61032a)))))))) (q (q (q (q (q (q (q (w 0xf409783050612 0xafc31e85bb161a 0x141c1f489050036 0x2afc2728612807b) (w 0x2a7c535880313a6 0x6c127838f0e9e 0x83631b803d0a0e 0x200c1cb82a70e9d)) (q (w 0x29ac07d42438332 0xc24263874f03de 0x90c50688ff025e 0x6c1278637041a) (w 0x302207dc03d0a0e 0x4ac49f420d8a36 0x834483406d80da 0x18f4036820d94d2))) (q (q (w 0x2afc31484e50bc2 0xb741c882e114d6 0x90c28e8a0d0e9e 0x2432179c01b049e) (w 0x8346ab83e98a36 0x241a1fdc9010de6 0x1b422e865f07d2 0x29ac17983fb0c7a)) (q (w 0x93c1218a0d0e9e 0xf407d85070036 0x2a8c2fc8882807b 0xf456781e3072e) (w 0x1b600d8199049e 0x24ea07dc5b713fd 0xd8c13e85db160e 0x211c46787710f66)))) (q (q (q (w 0x1ed4041892083c7 0x238428d8d5b0eaa 0x7cc51e80be8487 0x9d415d40bf842a) (w 0xb4407387730b72 0xd0c51b86490aa6 0xe441aa864719c2 0x85412180bf04d6)) (q (w 0x39e33088e105de 0x1e94424851b08f1 0x78c47080e70ebe 0x1be437a89df0e82) (w 0x39e470853d0dfe 0x90e3cc84ed1145 0x233c3b8847103c5 0x1d5423887b483c7))) (q (q (w 0xb4651b88b08577 0x11c442442f386c6 0xfa615d82f30ebe 0xbcc3aa827d0f69) (w 0x1ad442442f3817e 0xbce1f482f30ebe 0xfa622e845911c1 0xbcc23ccbd11141)) (q (w 0x1be437a89df0e82 0x15a41f4853b0dfe 0x17c41828303031a 0x31842728bfd0c56) (w 0x2b3c3198dad1362 0xf4318801b0b1e 0x1492179c06d049e 0x6c31988ff025e))))) (q (q (q (q (w 0x4bc2ef830487d3 0xfa410684e5126a 0x1b401e801b05e6 0x836470890680db) (w 0x7ca179c14b1329 0x1c7c35388491a7e 0x1ef43f689010d16 0xad431885890f8a)) (q (w 0x9ac10582011546 0xe4c1cb8acf06aa 0xf4036801b0332 0x13b441e41f3849e) (w 0x17c431545078f06 0x93c28e80e709ca 0x2a3c15d40e78036 0xd8c4e14525920e))) (q (q (w 0x1eb22c4c5350576 0x146c2c7c77909da 0x18042c4c5890cbe 0x149427285070c56) (w 0x295c28581ee8b73 0x4bc1848a110bea 0xb0401e80e70b72 0x1b412781f30a3a)) (q (w 0x1492036c6310036 0x9f405f40e7926a 0x2fe3aa87b30f6a 0x2124426827d01f5) (w 0x3ee3c1875f108e 0x139426f84991225 0x1b4073812f0a4a 0x1b600d81f3007a)))) (q (q (q (w 0x1b3a0f9ca250449 0x6c12781991006 0x208a112c06d007a 0x23543ba860113e6) (w 0x1d043db83630c8e 0x142e4d885390dea 0xc2408285051b61 0x212a082c12f060a)) (q (w 0x13b43c745058a16 0x41428288990a17 0x89401e806d0036 0x1b435c801a820b) (w 0x237431b8105044a 0x89431b89b1020a 0x350416e8390820b 0x1d4a282c69f0a3a))) (q (q (w 0x23ac4ef84f90d4e 0x226c3258689119a 0x414282c5050b73 0x1b401e801b049e) (w 0x19cc3144105844a 0x208c3da45bb992e 0x28dc46a45df8eaa 0x1bd44ef874103c6)) (q (w 0x146c1b185390df2 0x1d7c411884883c7 0x141a0f1c5df03c6 0x15a425a8dab0b12) (w 0x18043398be30c22 0x15dc0f184e50c56 0x4142a5824f0b76 0x78e036803d044a)))))) (q (q (q (q (q (w 0x192205fc2bb017d 0x1d0405f83630fde 0x1bfc37c86f513be 0x3ec46a8d250a72) (w 0x18f40768c3a817f 0x26a427081cd07a2 0x146c09783050612 0x2fc272890d126a)) (q (w 0x41400d8b0d03c6 0x141401e806d044a 0x93c01e806d044a 0x308468a403d8036) (w 0x1b60c781930296 0x21dc036812b1a29 0x200c15281ca80db 0x35d40dc806d072e))) (q (q (w 0x163427f406d8336 0x2c9c3148da90962 0x18cc47f40bf8582 0xc1409780bf01db) (w 0xb0468182e90a3a 0xe4c1cb829f06f2 0xf4036819b049e 0x5740c8406d8036)) (q (w 0x2545ae40bf812a 0x576095871c820b 0x5740a481b90da5 0x6c01e819b03c7) (w 0x4145c5422580da 0xedc68a85cd017e 0x16342b384ff075e 0x14743158629025e)))) (q (q (q (w 0xb7468182e9182a 0xa7c155837903e6 0x30dc0ae86d7072e 0x2fc47f41058336) (w 0xde460a812f0da6 0x5741c98397053e 0x894082819b186e 0x93c00d803d00da)) (q (w 0x26c0978192807b 0x26e319816080db 0x6640a486330fe9 0x307410640bf8036) (w 0x13041c38375001a 0x4bc0548051126a 0xc8c0a5818f0322 0x6640a483270652))) (q (q (w 0x24043798d08820b 0x63c0a78a1b0652 0x41405f812b0332 0x1e0a05fc01b007a) (w 0x13141de41058902 0x250c2f485f714da 0x18742bb86010ade 0x1bdc47888b50c3e)) (q (w 0x30744d885230a72 0xe3405f830d0c66 0xf41948501126a 0xca405f80ec83e7) (w 0x2fc2924225807a 0xaee01e8329126a 0xe1e00d812f0449 0x120642389530f65))))) (q (q (q (q (w 0x138c212856b0761 0x12745a5830b0763 0x18cc47f880f058e 0xe1c01e80bf0652) (w 0x1bf427c8a8e898b 0xc2c163877f0e02 0xca412784c503de 0xe1c01e80bf064e)) (q (w 0x1d045d287ae898b 0xedc6da45018dea 0x2b8c2f284830ace 0x26c428085b50bce) (w 0x147605481ec8a0b 0x17ec24183b70849 0x16d418585e715c6 0xe3419485010a0a))) (q (q (w 0x20fc282c6331362 0x18cc4d8800f0a72 0xc8c193800d017e 0xf41c68c1d0a3a) (w 0x6c1c384c5044a 0x34242828d4c8ad7 0x3074006851d0ad6 0xca4191801b0c66)) (q (w 0xf41c680bf064e 0x894262800f070e 0x252447984e08a0b 0x16d454085eb038e) (w 0x300468485010922 0xd122b5c9b1122e 0x14ec24086ff042a 0x274422e81410b6a)))) (q (q (q (w 0x2a42f486a5183a 0x18c41c683230ad6 0xad419389170036 0x26c41c3824f147e) (w 0x131411285050c66 0x89605f803d0652 0x26c41128caf1099 0xf405f83290c66)) (q (w 0x1a9402f8c8c844b 0x16d454081c70a7e 0x18cc4d88d090a02 0x18c415d80fb07d2) (w 0xc9c19483230036 0xf41c68389017e 0x300207dc225098a 0xd8c54943458bf6))) (q (q (w 0x1a940a08525121a 0x41407383450152 0x3ec0f7830b056a 0x93c1c384c5044a) (w 0xc9c194830d0036 0x110a07dc03d017e 0x41c00481f30bf6 0xf419180bf000a)) (q (w 0x3ec09581eb0616 0x17f42b841058036 0x2c541eb844314a6 0x7ac18581050576) (w 0x6c07d812b007a 0x2bc04d8194820b 0x140204dc0050006 0x124441f88f315f6))))))) (q (q (q (q (q (q (w 0x34244cd84e109c6 0x18cc48b89b102c2 0x14001809b046e 0xb42fd830a8137) (w 0x5844cd819509c6 0x41404d80e70c66 0x3ec00180050256 0xc9c194801b071a)) (q (w 0xe5204dc0bf007a 0x2e207dc2a11a6a 0x1640b08b79000a 0x23fc097818f0326) (w 0xca400d824f0c66 0x41604d803d017e 0x16405c8b79101d 0x140f78814820f))) (q (q (w 0x64c02c816083e7 0x3b40978633031e 0x4140f980bf0652 0x6c01e83270136) (w 0x104c3ad409b849e 0x2fe155850318b6 0x23c4082c61f1169 0x179c22e85370dee)) (q (w 0x26c407d82490aee 0xc3449a80bf13d6 0x3ea05fc2ab15be 0x205400884e30e7a) (w 0x2fc097806d093a 0xaac3188c1d0c66 0xf419383290646 0x2fe00d809b0336)))) (q (q (q (w 0x6cc2818c2d0b31 0xca419181490372 0x5860cd815d064e 0x34406a83f3007d) (w 0x26c0b080ec81a3 0xf419480bf0036 0x2d2c1d8881481ab 0x4bc03682c7093a)) (q (w 0x66c01e832901aa 0x1bc206ac01b0136 0x58636887010896 0x14c068829f1501) (w 0x2fc0b080950322 0x3540f9806d126a 0x26c0cd815d0c66 0xc8c186801b049e))) (q (q (w 0x26e01e83270652 0x356422e8a730c3d 0x240453489070e66 0xe3406ac935017f) (w 0xc34194801b0332 0x17405c4225807a 0x123c5248a830a22 0x126c5ee4237876e)) (q (w 0x65411b84251b6a 0x18dc2a580f516c2 0x22cc09789a9161a 0xc8c1278c1d044a) (w 0xf41c683270652 0x267211bc01b0136 0x22546ab827d0106 0x73446a8d250eea))))) (q (q (q (q (w 0x18dc2a5859900d2 0x8dc073812f064e 0xf4194809b0332 0x244c29240698036) (w 0x6c0cc823700d2 0x2b4a034c03d0652 0x2614523881109aa 0xc8c12780f507f6)) (q (w 0x89460e812f064e 0x26c00d819900d2 0x8de01e838d0652 0x274411b85c3079d) (w 0x93c112812f183a 0x6c1c683270646 0x16e401e832900d2 0xca400d819900d2))) (q (q (w 0x26da034c09b007a 0xc8c639822586ea 0xa8405f4237864e 0xc9c191893518e6) (w 0xf418683290136 0x63c08381928577 0x8dc15d4107825e 0x26c5868107007a)) (q (w 0xd16127801b00d2 0x64402885c10981 0x5260a486d30296 0x41c49a83450a4a) (w 0xc8c00d824f161a 0x26c01e83270652 0x1a411b410780d2 0xaee15d803d0136)))) (q (q (q (w 0x4bc0f9835b0325 0x4ac50d820c83e7 0x24d415d80e70292 0x93c034810703e6) (w 0xc9c19483230036 0x6ea034c09b007a 0x41e09282ff138e 0x83649a840911b1)) (q (w 0x26bc40a806b0c79 0x254083820d00da 0x3ec123857701a2 0xca4186823713d6) (w 0x57404d803d064e 0xaac00d819b15be 0x2c644f5406b80d2 0x2b7c155806b03c6))) (q (q (w 0x26c01e83270652 0x1ae00d80690336 0x5260cd815d0291 0x66c5c081590c25) (w 0xc8c19380690292 0xf419489350036 0xa7c63941598136 0x2540c8805301a2)) (q (w 0x66c0ae81590da6 0x6c191832700d2 0x26ca029c03d0136 0xefc2728895008a) (w 0x3dc5bc84e309be 0x26bc03b89b103e6 0x4bc036818f0326 0x66c035814900a6)))))) (q (q (q (q (q (w 0xc8c193809b00d2 0x11600d824f007a 0xca401386391209 0x14e09286d2804f) (w 0x107418583510329 0x9c46e406983d6 0x18ec4d8824f0c6a 0x1ae00d8199008a)) (q (w 0xb0c1dd84a30849 0x18ec03e8305192a 0xefc43588948137 0x4bc40789970a3a) (w 0x3462638bf100ee 0xb0c5928d1706a5 0x1dc097877501a2 0x11400d84c717e2))) (q (q (w 0x1bfc37989870dba 0x1b7443540d18a72 0x34246a986f30eea 0x139427083bf07a2) (w 0xe241c68c1d01a2 0x2fc403b818b0136 0x1ac263812f00d2 0x18e42a5863b1362)) (q (w 0x6c31a80270332 0x312a034c24f008a 0x93c406409b8166 0x526007895681a3) (w 0x2fc20acc8b718ad 0x14bc34a41e3898e 0x6e60cb81b883e7 0x10da106c325189d)))) (q (q (q (w 0x14ac5454237838a 0xaee0978ba6853f 0x1c421a2cc1d13a1 0x15442df435b8a9e) (w 0x41e0958106870f 0x32fa1d8c1c7161d 0x14cc35043bb838e 0xf5e1948c96879f)) (q (w 0x34021f4c9d91425 0x66437d43f393b2 0x52600981488827 0xeea11bc199046d) (w 0x66c03442a38546 0xc8c63940698036 0x18d456882bf0777 0x109407e8392884b))) (q (q (w 0x1a45688635057e 0xecc2434069808a 0x308415381ee857f 0xd441a381950722) (w 0x197a212c309060a 0xc9c1c689171656 0x4bc31d84251362 0x9c034819900d6)) (q (w 0x93c00d80450c6a 0xdb41538c72804f 0x1a65688393072e 0x18d403483270775) (w 0x9e022802715a2 0x9440c788ed0325 0x1ae095805280d3 0x10960958125035d))))) (q (q (q (q (w 0x10de32487ef11a9 0x110e3bb84711ad1 0x28f42ed8579118d 0x9ac46a84430176) (w 0x1d0421b83550722 0x14e437c86f513be 0xe6221bc9b1126a 0xac40e08b05040e)) (q (w 0x66c0cc84370b76 0x93c00d80270c6a 0xe66022863b0c72 0x15b41df8447191d) (w 0x10de2ed85d90aee 0x110e0cc819b01cd 0x175c240c5b70ee1 0x1be44ef88d51046))) (q (q (w 0x11c424044878a72 0x126e2ed85d70903 0x1d0429d84810c85 0x126c394872112b2) (w 0x13941218abf0c02 0x18e431a819b090e 0x11431d89b1004e 0x32240c01b0332)) (q (w 0x9ac59886d906da 0x2a9c5ff806b0902 0x16ec2bb86390a96 0x11431a83990886) (w 0x93c00d819b004e 0x1dc4ce853880d7 0xedc4f187e88903 0x2afc5be861116de)))) (q (q (q (w 0x9ac24084e50486 0xaf40e685691662 0x6541828309192a 0x2ffc2dd857700d6) (w 0x18d431c819b0886 0x18ec4d8824f004e 0xe6400d8199008a 0x6241a8830480d7)) (q (w 0x1ae022801b00d6 0x66c035832901cd 0x1ae013801b0332 0xe5c567836d1885) (w 0x9c022824f0726 0x25402940e780d6 0x14e0ae8191031e 0x14c0ad81570da5))) (q (q (w 0xd2c029409582ba 0x11400d80e70726 0x14e022863500d6 0xca4013893518c1) (w 0x254022863b00a6 0x18e403580450036 0x14e0228635008a 0x111c0f784371125)) (q (w 0xe441df826b0402 0x1b744ef8347132e 0x1dc2a586f30df2 0x30840d680a911c2) (w 0x4bc18483050586 0x66c35284c70292 0x1ac31d8d0880d7 0x1a9461081ad0152))))))))) (q (q (q (q (q (q (q (q (w 0xc240cd84c70292 0x1ae09783050586 0x62c0af896f03c5 0x18e40354095825e) (w 0xc2418282c3012a 0x15a44cb406b825e 0xb0c03585bb07d2 0x4bc1828309057a)) (q (w 0x934639406b8336 0x266c5d1805100b6 0x131c2b289970b8e 0x28fa02dc6a5025e) (w 0x2c16180b9043e 0x2e6263824f000a 0x1a9405c863b00b5 0xca41918327025e))) (q (q (w 0xd340388c7280b7 0x55c04a85650616 0x4bc02d815f02b6 0xc8c193819b0332) (w 0x18e41c48329071a 0x11400d824f00d6 0x1140348053004e 0x18d400d8053025e)) (q (w 0x8fc652401b808a 0x11605d85da804f 0x1d9c69483c31461 0x107c3b487630ede) (w 0x24943768a69120e 0x7041938d2680a7 0x1b7c0f9405b922e 0x1ae610874680d3)))) (q (q (q (w 0x58204acc510811 0xc9c63940b99602 0x39e1b780fc8177 0x35cc003800d0a81) (w 0x18541b68b050396 0x3f6120832913b2 0x5260e0820b07ad 0x15ca0abc3c31159)) (q (w 0x13bc204857714b6 0x7ca0afc74b0dd6 0x4405c416188ce 0x2e63f88007001a) (w 0x6c20f1c1dd17d9 0x1c41a983ad0586 0x994053818b015a 0x24d408840718432))) (q (q (w 0x4440ce85c88223 0x24dc4834111926a 0x271c19f421f91c2 0x66405f424d83ce) (w 0x15dc06c40bf926a 0x2bf43ec40d98812 0x2fc06c88a70f3a 0x1c6c11f826500ee)) (q (w 0xc341918345183a 0x28a457589ad0536 0x2fe00d8111126a 0x179c2ba844f1025) (w 0x1c6c11f8c33083a 0xc8c1318267183a 0x2bac4d681e70536 0x44400d8a29017e))))) (q (q (q (q (w 0xd2e6098344817f 0x1c6a1a6c9350b91 0xd341b9837503c6 0x6c575838b183a) (w 0x2fe08880bf0712 0xa3414983bb0725 0x2ea073c29301ce 0x1e241ca839706de)) (q (w 0x6c05f8aeb01ce 0xa3414983ba81cf 0xa6446188d88223 0x26e4191839283c7) (w 0xa4c63b855518ea 0x356451b434d851a 0x235439f809511a6 0x24d41aa83ef1202))) (q (q (w 0xde4186823b12da 0x78c3c48395072e 0x4446bb839283c7 0x446146829303c6) (w 0xe541cb83750175 0x39c0f181110f12 0x2ee05f801b15d6 0x3172073c29318e5)) (q (w 0x25446a41118156 0xa6c3c48acc83c7 0x2baa1a8c95d15d6 0x71c150839517d6) (w 0x6c05f80bb06a2 0x87a05fc0ed0177 0x1cd408a80ed9256 0xa3414987f10f26)))) (q (q (q (w 0x22c20e3c9350532 0x3b43e8421f8af2 0x1ccc30d821f113e 0x40c17689010c02) (w 0x79408681350c66 0x71c1608303060a 0xa641c680bf0332 0x24d400d80bb15d6)) (q (w 0x235c6a7877681db 0x2bac14c893501da 0x17e418140ed8036 0xa4c0768c7703ce) (w 0x6c05d8aeb071a 0x6743d840ed8716 0x40e4838a8f1212 0x24b46ac819d0eed))) (q (q (w 0x35ec0b741c794d2 0x2a3c3bc879f120e 0x5bc54787ac82df 0x5bc0cd852482df) (w 0x1d5c6bc875282df 0x24b4029845d0ed2 0x66448086f3120e 0x23ec301816f033a)) (q (w 0x24d448087331a36 0x5be31988b080a7 0x5bc0818053038d 0x2ec48086f3126a) (w 0x1f640af877a80a7 0x43408389d70f92 0xc9c63b85f90616 0x1dc19f8229061a)))))) (q (q (q (q (q (w 0x99c4e3826317c2 0x18c4076805303ce 0x2ec00d863515d6 0x3b62bc849a80a7) (w 0x9ac14c837302b2 0x6da083c3970726 0x29a436680b90456 0x15fc3fc8875116e)) (q (w 0x187c22586050b02 0xc34191832707c6 0x1ccc38f8d1b020e 0x2fc61c89351202) (w 0x2ec00d8aeb0c62 0x2e605d816f00a6 0x1c5a05fc3751319 0xd340f3839517c2))) (q (q (w 0x18c402980b9020f 0x2ec00d863515d6 0x283458c834a80a7 0x35205cc29b135a) (w 0x35605c830d0536 0x1d6c1a582071781 0x22d449a80d882bf 0x3541ba89ad061a)) (q (w 0x2bac319829b02be 0x14c318801b0c6a 0x309c3ed40d58176 0x307c18540d9884a) (w 0xa6c0f382671412 0x24d447b8104838f 0xcfc2bb845d061a 0x30344e385e50bce)))) (q (q (q (w 0x18d4575829b03ce 0x18c400d80d50c66 0x57a029c0bb00a6 0xa6c4d680b906ea) (w 0x2ee318863515d6 0x18d406ac01b1035 0x81e0ee8c72820b 0x31fc1828309057a)) (q (w 0xe240388c72843f 0x87c1918327071a 0x1c609781990336 0x1b4059814d07f5) (w 0x1c41288193031e 0x1c60828053025e 0xdb41a382070605 0x167c695414d8722))) (q (q (w 0xa4c13581591172 0xd4c0a0896282b3 0x43412e87d706da 0x56415e83050606) (w 0x53463f89010e3e 0x1c408288d918fe 0x536146815880e3 0x137c1a980f70e55)) (q (w 0x98c17f82fb1352 0x139438f8053029a 0x31cc10c836f03c6 0x1c41868323064e) (w 0x2b1a038c1051202 0x1c446c40f7877e 0x1d3a038c6390c6a 0x532082cbe30402))))) (q (q (q (q (w 0x2334081414d9232 0x240438f80ed0207 0x9ac06a829911aa 0x117466f873081db) (w 0x1a6c2ed85b7191e 0x18f446a8579143e 0x25dc648825f0f72 0xe4c16e8d031196)) (q (w 0x534480871f01da 0x1c406a829904d6 0x158a076c8d900a6 0x73418080f90e72) (w 0x56616e8be30596 0x22e453f83750f65 0x180c1d4418f908e 0x191420f844107be))) (q (q (w 0x7c2db8a371496 0x29fc1b987b2840f 0x15341038847031e 0x1f5c2b0856313ae) (w 0x43409781cd03ba 0x15e40ac83050606 0x1cfc345891d098e 0xd543a587091202)) (q (w 0xe4446c88cb11aa 0x3b4029807101aa 0x5664e581e281db 0x3b646c80ed061a) (w 0x28da0c7c633107d 0x1daa0f1c3551362 0x292c0f1819d08e2 0xe5c1c886330af2)))) (q (q (q (w 0x78e2db8a1f04d6 0x1cfc0f18633115d 0x78e07689010e3e 0x78c103c6331159) (w 0x6c57541e381da 0x3b40f1816e843f 0xc8c0a6821e83c7 0x63c076414d83c6)) (q (w 0x11c43a9422b80e2 0x2432128c19d09f2 0x16dc12889b1174a 0x14d451b42519496) (w 0x18cc128839506aa 0x24042258a4b0e7e 0x78c18680ed0456 0x112a0a6c579029a))) (q (q (w 0xc340a6879709f2 0x5bc076820703c6 0x3b60768c3901da 0x18dc4d889cb0a71) (w 0x18c448086f301da 0x704682414d81da 0xdd4146839083c7 0xe441358044840f)) (q (w 0x78c1038c7306e6 0x277c2bc803d15d6 0xf60ce864b0206 0xf418689cb0129) (w 0xdcc0738104807b 0xf41c9839706ea 0x1e4a022c071029a 0x2bac04a84f9017e))))))) (q (q (q (q (q (q (w 0x1c40a6803d0036 0x1141938323061a 0x2364076863111aa 0xcfa01ec0ed0c62) (w 0x31dc4e383271106 0x18e42a580d503ce 0xc9c0634045807a 0x4344eb87d680e3)) (q (w 0x1dc1c68c9f1806 0x152c2d789c104c6 0x14c06a81e718ee 0x11601e804500e2) (w 0x1c61b181430681 0xcfc2fc82930b31 0x2560f389c70606 0x2f842fc80650615))) (q (q (w 0x254193838d18ee 0x14c022821f03ce 0x8ec4f54045807a 0xe5c1ca82630692) (w 0x11410f81e7069a 0xa4c19f4045807a 0x1b7461a40bf864e 0x238444486f316fa)) (q (w 0x5e428988b11a12 0xb7c055805900a2 0x300c1818be300ca 0xd341c6838b0532) (w 0x2704131807704d6 0x152c2d786390c6e 0x271c05f8c77008a 0x87c01e805303ce)))) (q (q (q (w 0xe345f08064808b 0x18d404a830b020e 0x31dc02285450bf2 0x87c0f389c7017e) (w 0x231201ec03d00a6 0x302a022c1c1064e 0x2cc132805f0b52 0x250c4a284831356)) (q (w 0x4bc0cd805b0bd2 0x3242f440958536 0xbfc132819f00b6 0x57c05c8c0d047e) (w 0xa6c0228345012a 0x67c04b86d28173 0x10c19181e51922 0x16a438d826304ca))) (q (q (w 0x25460e80b90b86 0x5b414d8045068a 0x11601e8053043e 0xef4241848f1271) (w 0x26a402d85e9128a 0x1714606826505fe 0x57c56c8207047e 0x16e14d8c1d0c7a)) (q (w 0x1c6a04ac32703c5 0x67402d85c302d6 0x2541a28c1d008a 0x87c14d805302da) (w 0x2d8c1a84045807a 0x5b404a8345008a 0xf410f829b049e 0x12446c285fe808b))))) (q (q (q (q (w 0x245c2f48945077a 0x303417f82fb1352 0x57c1938ad90b8a 0x18c431a80bb0e76) (w 0x30741278053008a 0x11601e821f0536 0x107405b812f01e9 0x2d1a02dcc330a2e)) (q (w 0x6bc05b80b9893a 0x32402d81c701b2 0x87411d85e7072a 0xc8c38d80270432) (w 0x99c5f080bf067e 0x1140f38263138e 0xf410f829b183a 0x1efc3e9403d80a6))) (q (q (w 0x14e4428a9e808b 0x2f8202dc7cf0cc9 0xb1c64840bb83ba 0x1bc0aa84c0818f) (w 0xc7c362406f8376 0x56418f879a81ab 0x18d406cc03d10c6 0x1e641ae8cd281cf)) (q (w 0x112a076c8611092 0x22b442b878f063e 0x240436080ed0c66 0x36607380d9007a) (w 0x1b5457c831d0501 0x24044ef86c106ce 0x1df43c387850c96 0x353447588e70f22)))) (q (q (q (w 0x36427c84f109ea 0x212a06cc03d01ce 0x20ca073c38106ba 0x2da42ed40ed91d2) (w 0x40e08a879481eb 0x345401d81bd0671 0x41e06c88b4820b 0x41c06c863311b1)) (q (w 0x41e09289aa81b3 0x279a08accc90bfd 0x18c5a2414d8f42 0x57e0d0817482b3) (w 0x1e3a05dc2970175 0xd7448086c119a6 0xf4188883f10ae 0x334c31f890282d7))) (q (q (w 0x24043608a69063e 0x272c01e88630f36 0x3e607c8aa4838f 0x71a0f1c5b50689) (w 0x114a0b5c16b0c66 0x23bc37f41c796a6 0x18402c864e843f 0x45608a8c908457)) (q (w 0x22d2128c16b11b1 0x18cc12842cb82d6 0x18dc2a542518596 0xb760f28cdc8597) (w 0x2f9a176c54b0ae9 0x294c18342fb800a 0xbfe28b85fd0ae6 0x1162076c0b301d9)))))) (q (q (q (q (q (w 0x262c006431180ba 0xe8c229431d98aa 0xe8426e43238742 0x15642f14327874a) (w 0x172c2f343458aae 0x2f5c0d98516868f 0x1c721a4c3d116ee 0x49c5aa434b825a)) (q (w 0xd461438a02869b 0x161c2b7820117ed 0x12fc2ff42019612 0x4b41fc43678966) (w 0xe5419b89ea86df 0xda41a84337872e 0x22f443e83bc86a3 0xe4e05781948713))) (q (q (w 0xd9a1ccc6b71041 0x22ba1d4cbe90366 0x30342f342d185a2 0xbc01584e08777) (w 0xf6c09984e0805f 0xf5e1a2863110f2 0x13842fd873d0615 0x4c43fa43e389be)) (q (w 0x17ec569830a87df 0x131c1f784df1746 0x2043b543ef9696 0xfe6444803913ae) (w 0xf8a1fdc35d15dd 0x244c51143e3825e 0x138401783da883f 0x215a1edc12f0d4a)))) (q (q (q (w 0x10d42f3826b15f2 0x164454d84b30a42 0xd1453a841f10f2 0x148c0cc86310a26) (w 0xafc546441f8072 0x107e2918197083e 0x1b0439f8ac306fd 0x13e4204437f86ba)) (q (w 0xe41cc88650f0a 0x1e04480837e884b 0x144c1f1837f884a 0x18c41a28a750aee) (w 0x2e6c5df44378072 0xab43e7805b0326 0x2b4c0d6405b838a 0x4bc1ed830b0296))) (q (q (w 0x10d42f3805b0662 0x17ec2f785210c56 0x16445dc849d0966 0x18d421b88790b26) (w 0xd1453a841f0a46 0x354c534405b8c62 0x33ac3b842ad8072 0x35b465543db8072)) (q (w 0x144c01c82ad07b6 0xcb454042ad8c62 0x21e45dc85ef0c56 0xa9c14d8aeb055a) (w 0x8942e585e704d6 0x29d420f852300b6 0xdfa02dc631068a 0xaac1a342ad8072))))) (q (q (q (q (w 0xf8c1564347844a 0x12743fa42ad8aee 0xd1c15688791772 0xd1453a805b0372) (w 0xdbc29186310a26 0x49c1d4405b883e 0xafc25981b909be 0xdbc02d842f0a42)) (q (w 0x1daa02dc523083e 0x2492156c03919d6 0xab4444436f8072 0x1dea1bfc513055b) (w 0xe43e187d907f6 0xd743c08aa08753 0x343a1d4c3a9084a 0x1f2c41388ad011a))) (q (q (w 0x2ecc2f38aeb04d6 0xc01784350452 0x12cc1eb85210546 0x21e42c88bb9093a) (w 0xdfc31a85130752 0x29d42bb805b1112 0x2d6401c8631068a 0xa8a02dc0390a26)) (q (w 0xfec3c743a98966 0xf5e01c88b510ae 0x2c9c5dc83a90019 0xfbc1eb88790b26) (w 0x18c41a28a750a26 0xf5a02dc37f00b6 0x12cc25f8a9b155e 0x16c217847f0a42)))) (q (q (q (w 0x25e202dc37f0a26 0x2b8c3a8842f06ce 0x440038c75001a 0x172c3ad820f068e) (w 0x147c0ce8c1d0f12 0x16c31882ab0a06 0x22c202dc52306fe 0xd1e444803919d2)) (q (w 0x18d441f805b0a26 0x13942898a6880b7 0x148202dc05b0072 0x16e02d83af075a) (w 0x27da1b3c60b155d 0x1a7412d437f854e 0x2aea12dc03903aa 0xea601c846512c2))) (q (q (w 0x1d621d7c30d15ad 0x334432e43d7885e 0xcbc38289f687b7 0xfbe189828487c7) (w 0xfee44484631161 0x107e01c89810301 0x3fa212c19d14c1 0x24a443040ff842a)) (q (w 0xa9615289f6885f 0x2ec21a8c46706a1 0x75441741e983d2 0x202c18244359192) (w 0x60601c8180886f 0x14f20c2c0390309 0xe429c44438072 0x60e01c81828897)))))))) (q (q (q (q (q (q (w 0x24b20c3c039030d 0xe429d44678072 0x121e01c84d08903 0x133a24dc03909a5) (w 0xe426644a38072 0x111601c84448967 0x1122223c039088d 0xe44eb44498072)) (q (w 0x131601c88e4897f 0x29fa266c039133d 0xe43a544cf8072 0x134e01c874889a3) (w 0x2ba226fc0390c95 0xe454a44f58072 0x39601c80e48a03 0x2b9a282c03912c5))) (q (q (w 0xe459645118072 0x148601c89528a3b 0x1002291c039100d 0xe45a144018072) (w 0x14ae01c8af88a4b 0x2e7a297c039120d 0xe452545338072 0x14e601c865e8a6f)) (q (w 0x32a229dc039165d 0xe4662453d8072 0x150601c85a08a7f 0x1ea22a2c0390d59) (w 0xe421045578072 0x159601c87448843 0xf120e9c03903a5 0xe45c243c58072)))) (q (q (q (w 0x15ae01c8d0c8ad3 0x219a00dc0390035 0xe417a456f8072 0x15c601c86aa85eb) (w 0x10222b9c0391a11 0xe40e444098072 0x15e601c8a8e8393 0x3d201ec0390079)) (q (w 0xe40b540f58072 0x53601c814c82d7 0x362206cc03901b1 0xe45d0457f8072) (w 0xe601c82508b13 0x3032128c02b11c5 0x2e222c6c1cd0b86 0xcbc5c885998b26))) (q (q (w 0x121a2cfc1c10b26 0xb046b945a18dda 0x10de21b85fe8b53 0x11642dcc035190d) (w 0x16fe01681f08b77 0x7c45f080b704cd 0xcbc196871a8b83 0x98c0b382648b8f)) (q (w 0x1726040818482cf 0x111a2e5c16d1095 0x23f424040f781ee 0x13cc27b86d48b9b) (w 0x177e0cb86fa89ef 0x18aa2f7c63b1095 0x22ca2fdc3251706 0x26422c45fd8c6e))))) (q (q (q (q (w 0x120421185d88c07 0x108e23486f30e3e 0x2cf2234c1311739 0x1816317862b0b22) (w 0x183e09881290da5 0x5e203cc0790b29 0x50c0c146118496 0x186e08786568c27)) (q (w 0x338a30ec9590885 0x4d230fc3251706 0x110a31ec0030016 0x192e33f86438de6) (w 0x8b232ec1f704a9 0x384026802103ee 0x6140c1825904ae 0x136169891d130e))) (q (q (w 0x17a2070cb210b95 0x9141f641f78b22 0x7fc1ad422d9572 0x76e32e81da848b) (w 0x1b2c1c2804d0705 0x4f406f8180809b 0x261c68e40df821e 0x83c639410f8d96)) (q (w 0x1976229889486b7 0xf232fc91d0ca9 0x29c5db46899646 0x1a563a084d28d17) (w 0xfa34dc2130ad1 0x854280403f87ee 0x140605581b087ef 0x15d234ecbc908b5)))) (q (q (q (w 0x33c24446a183ce 0x4b409387e68913 0x1b8c48e81828d4f 0x340038c528d57) (w 0xc0558c2a8d5b 0x18ba113c2270452 0x161c69046b59456 0x8d411783428d6f)) (q (w 0xe663c08398845f 0x111235cc32710d9 0x33bc57a44458d56 0x60a362c30d0d57) (w 0x2a466f46cf80fe 0x15be2b7883e8dc7 0x2c2a37ac0030d39 0x14ba37bc0050256))) (q (q (w 0xc7c3c546f989da 0x2aac1f3856c8e03 0x1c164ef84de8adb 0x2da24dc6ed0935) (w 0x1bb64ea81dd17c2 0x1c460d381ab0b49 0x192238bc47b0bcd 0x162c2f4471d8466)) (q (w 0x1c861718b928b17 0x137a395c32d1a65 0x33bc54847338e32 0x16fc13147358b6e) (w 0x11c424045bf84ca 0x1d1623184428e73 0xdba3a4c2871011 0x2e3c68f474b8dc2)))))) (q (q (q (q (w 0x9e42b2474f99c6 0x1a5634a86488eb3 0x1b521ffc41907fd 0x14e220cc4e709d2) (w 0x16841b747638a36 0xb5c4fa45a18786 0x4f40fd80190462 0x61409f838501be)) (q (w 0x37e1ae86948033 0xe0209fc63511a9 0x25c15940198032 0x7ee1108be104d2) (w 0xaba16bc7330b49 0x952157c1bb0076 0xc643bb425584f6 0x3f41cb45a58ea6))) (q (q (w 0x1c207ec3290dae 0x774636469592ce 0x50c4b381868daf 0x17c5af407180e2) (w 0x89a0c3c0b31486 0x1a9408884170442 0xc9462f8003030e 0x61e0e281c10166)) (q (w 0x704352c3f50b29 0x181a399c69f0c52 0xd7406f8645095a 0xf12303ccef0e7e) (w 0x1d9e42588d1042a 0x43409081ed1149 0x82c1e447699182 0x2baa3b7cb2305fa)))) (q (q (w 0x1d4463f87798036 0xbf44ec82bd0ede 0x136417682b08edf 0x31fc03e81350c72) (w 0xaf416182c50ea2 0xbf44ec802b0602 0x5241e4407d8ede 0x1f6162807d05fa)) (w 0xb1464e820b17c1 0x52618082fd057a 0x1f4c3e383510ead 0x105c7c30f3e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,29233222134314316329596799643072931737703702249482),(13,12953509935),(18,72846488431829688939323532),(19,1067478468093370536),(20,13356040329),(23,118761685377159),(28,2031799),(29,873791246241448070),(30,16644579511),(31,119308287025286),(32,824246153117778006),(33,1085473625216540847),(34,747786512751789650465547075598),(38,8782530966338704686193726175043598),(41,8486331036855090684078),(45,1094496220117393614),(50,1022435325195247754),(51,117659959222411),(52,15680196381248863199246),(53,8523332624588108914823),(54,7932924198398517723281),(55,4442328080761113679355922544214150),(56,2176940997723472183310),(58,918845935957803149),(60,8855486620552029077654),(62,616552477134822323473519665295),(68,122406174417886809864421391),(74,8929093428670369226921),(77,932341339932188702),(92,8966158069548157690003),(93,1085468127255666827),(95,8523269566496677159081),(97,968391031765778567),(99,1094492919300546707),(104,1080969473349263407),(106,36574175471422335386771481),(108,136355549855927),(110,981863886758338575),(111,59379802447931),(112,175938101321776),(114,12619095211475735314502),(115,1441284934148300856),(117,66498742345067554189582476),(118,7637740263871517638790),(122,508963938403745840),(123,100953275899579284265820174),(124,116010826260627),(125,1085495066498539680),(126,1121502422638190752),(127,13356465085309967097903),(128,1121529363693240532),(129,1035883995226955799),(130,74960559017599351705911430),(131,7637776301465502171283),(133,235),(135,130872972157190267312922638),(136,8671005660219421614219),(138,5030639288877022623496438497558675),(139,1040445877024710791),(145,118477903405421912725274630),(159,16107659376),(164,616550663598500932343286653067),(166,35737886384145),(169,6899906541816393212043),(171,1035947766901760071),(172,114363102224523),(174,824246703410520199),(175,544751652661596249933915259024),(176,100949475365900790123339790),(177,981886983952621703),(179,8597218666330316988586),(180,66497856833793073716871316),(181,16644497529),(182,1982651),(183,16309420144),(192,157232243359766),(193,157232243359758),(194,157232243326990),(195,616564567979546548695912013983),(199,16308977722),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(219,14905419600110310195234),(220,87421711687819),(221,873793445264703622),(222,873797843311214726),(225,133054732566609),(227,72846193301955953345216706),(228,10552519508133482323990),(229,107214464712872),(232,932353985255563403),(233,2028404386284037918960722901221407),(237,411078048925822023393198867443441444667426),(241,9150670554525783621741),(244,1040428282691068039),(246,8523422700980246069390),(247,1035923583082487942),(248,1035927981128999046),(249,12322888959833724805134),(251,1121528812326690992),(253,594269254196194542223403303051),(256,75264524655623515695136942),(259,869295894897729693),(261,4746593936584945671147122135367710),(262,1121523862846480534),(264,1049465169229701254),(267,8855432564711244300430),(271,194075681103928),(274,1085473624679514269),(275,70730646913613845308473515),(276,1053944578930204810),(277,8486466158036507517062),(278,1121528813870252205),(279,1414190210337841178),(283,7121258451406152687760),(284,1026919682966642856),(289,131955757547609),(290,297137347494716231541116469282),(294,1040432681274704047),(296,824254950485975175),(297,3288653839),(298,11142342363015744405542),(301,463901001343385614),(320,123616834470152191827386402),(322,6368924221690545855929420603539496),(335,193522167308361),(337,9187564032778806075537),(338,1121502421430042769),(342,119860593033308),(343,594269858843580798572375916678),(349,64986515114354246910296094),(351,117112015798416),(356,837769598330101906),(357,16242204891),(359,109415461452963107158966287),(360,14020606488587319083068),(363,58830449360938),(364,7707612787641750145155759992275010),(366,70729798237272470224715911),(373,133055337095315),(377,932333094467510411),(378,10552519474048621862934),(380,117570471175457090184601610),(381,8929206034605582499975),(383,330794342172799683370721218246018749218966),(392,936862535571259531),(395,1085496166949920910),(398,68915892971990466314748043),(401,13960339651),(403,14497276099),(409,981902926938300554),(411,74960522097089058780217500),(415,8523269561548874842287),(418,16175112400),(419,131956026753116),(420,69823436044572409723961478),(421,968361891486376071),(422,1094493471136538771),(429,1089999215344910508),(434,15089887047995372142626),(435,9187573055923462799541),(437,34154552728566677006131222),(439,428),(440,6936818046012461760659),(447,1121528811319795872),(451,277331515939597768003812868140),(452,1080980472493310064),(455,9187568552321285021865),(457,932332544376094855),(460,136352328237113),(462,185823102918674),(463,29922832695026112912244742),(468,414374598507970577),(471,14020647011079904788537),(472,75264524556531677361733805),(474,1121529364297220297),(477,72846414644858892733243558),(482,26391433527334),(486,1040450275608486038),(487,43433863667734),(491,132505983885488),(492,963883583378350214),(493,9187577558973267247304),(494,69521130771167260737863874),(497,1121515067424448672),(500,75264561576132708304060583),(501,1026919682631073959),(502,1121528813870252208),(503,52174227236468654349883007084200787993),(505,75264561576132708304052391),(507,481917599077490714),(508,981897978128359446),(509,131956026753105),(511,1486232412488294410),(512,55497419007051623021921723318199173186),(514,1058460275534569670),(516,66527433523256),(520,981897982156300426),(521,986394431937814670),(522,1053962173263995018),(523,576949579437753854169768378502),(524,15052993573043837698114),(526,127008760782983),(527,2066283055127776673814),(528,62126769528879),(529,226506979254320),(530,869298093920854161),(532,1026942225236975816),(535,8855301932278463569979),(538,8855473083357954695207),(539,604188189753717388217981264050),(540,1085496168627699853),(545,23623041104),(546,2951834876848101343246),(547,1504246261309030414),(548,1504245711217672206),(549,23623073880),(563,193521630511121),(564,972895730905047175),(566,1657386792527913033),(570,8412670175645416308881),(571,1121528813870399654),(572,128657222615129),(576,23623073872),(578,131955422773392),(579,1540279456911376406),(580,8855378519866314465441),(582,23757373539),(585,8412692695292820635790),(589,1932092074401251350),(591,981902380739747986),(592,968361341193633816),(593,1540279456911474710),(599,1085495067438227601),(601,12617969311018801217558),(607,2080555022),(608,56826155070416369027793036),(610,2398328957551734079502),(613,69823878775441777262977166),(614,414379548592275504),(615,1288061931101593622),(616,420),(617,416),(618,8412692696942356586638),(623,424),(634,8296332496021207130562548075782162),(635,15052993573043099418649),(640,62569069307998209462886534),(641,106114483200145),(642,2080587798),(643,117660227149882),(645,14630461527),(646,1085496168560468137),(648,1504253408134668358),(651,1040455773166624934),(654,9187564043217320550459),(655,1085473625417687185),(656,59378997092381),(657,9187564043217320550460),(658,508966137426739217),(659,1414162722278776874),(660,1540278906819895321),(661,4362559536),(662,117570471193471488694116358),(663,720976),(664,396364600662482975),(665,48382874091549),(667,62129588469840),(668,753744),(669,1288059732078313497),(670,10552519480646496935950),(671,10551803352778528759833),(672,62129588420650),(673,1288059732078305294),(674,481918149437308975),(675,133057013751825),(676,16242229475),(677,16242262243),(683,62129588273200),(685,119310837670039),(690,4362567728),(692,32989308600346),(693,62126769537071),(694,70126220951341723503149250),(695,10552519497145680912406),(696,23623041053),(697,1585403422907678864),(700,720925),(701,69823804979453883109982342),(703,7584022607),(705,13282196222757367775272),(706,2434166482744992868098160277864488),(708,1288072927291629590),(709,1085494517749383337),(710,72846525226238645563138087),(711,117658213883932),(714,1080992019110232232),(715,1117020816129196200),(716,1121528812863496361),(719,1121529364297031849),(720,463919145969901590),(722,1116971876250738704),(724,73449032767664997121982584),(725,130305752514731),(728,1711431637659377724),(732,109413756493959),(733,7674777880953391005831),(734,11806425149669825175577),(735,8486322025807343861928),(736,4665464295148688608783003817214086),(739,75264044855604722401665196),(740,1288072926217814033),(741,1982522),(742,19260997712),(750,9187564043225643098295),(751,986375740105826446),(759,16242139194),(762,134704335896755),(765,1121515066753458342),(766,1982699),(769,936862535235281035),(770,616566985757439349450776002744),(771,13724918082173181321268),(775,1089989319605805194),(776,71636972226331059042861204),(777,1288061931101593614),(781,1012654900665982928595003195398),(782,28790423632),(783,9187564043223428407462),(790,1121523865060548665),(798,117658348609675),(801,27649572944),(805,19260964944),(806,14351864145614343323654),(807,8486466158039661658246),(808,14499438098204019736582),(809,14315123789751604543522),(810,432),(811,15089733908562725388294),(812,15089887040847405711394),(813,15385066475072642064410),(814,1089985472590561358),(815,287),(816,3547451),(817,1035947225669755014),(818,720663362090942603),(821,3350799),(822,208914457518109),(823,3547409),(824,75263602219316446341030067),(825,616568195125877223662843969680),(826,3514649),(827,3547417),(828,1032498819066746058076244385818),(829,16616688732437931716369072554770653190),(830,96768164479022),(831,3383583),(835,3514655),(836,127557845917879),(837,8892118868581959327883),(838,3187043),(839,788217906391629963),(840,193528609767455),(841,1103501219140788375),(842,1292565532004048925),(843,2398346971951317467150),(844,15369437304),(845,94012271190042),(846,8634058125027579117706),(847,616567288431679147526644490420),(848,1040455772025577647),(850,1080992019110371496),(851,7932964730244871307328),(852,1035937327380496551),(853,4362534960),(854,68915929865478614002499726),(855,1089968428347293712),(856,3547447),(857,3350841),(858,9187564043775399035049),(859,136905372786883),(860,14497112150),(862,8412584591307564245127),(863,711649014735487006),(866,12415672368),(869,3547457),(870,1824012830908153922),(871,1288055334031802385),(872,1035908187906162790),(873,133050705985670),(874,15052993570294320398402),(875,564558995558641344821335548071),(876,1121502422705299632),(878,3383631),(879,3481935),(880,3514703),(881,986402681496264843),(882,3187027),(883,12507189738243388162054),(884,2810177),(885,3449175),(886,4178654278522258553625329458610310),(888,1080944184179867760),(890,8634058125027579117703),(891,8929061901822569209991),(892,5839126553),(893,986376289995956366),(894,702641815480746012),(896,927808048926826553),(897,27112816739),(898,369),(899,564559297937638673671957897362),(900,3449191),(901,1058442130840731787),(902,579413066993516285054074077322),(904,199018785882147),(905,8412584596254762442891),(906,3416427),(907,1085497266461343889),(908,3481963),(909,8412526042313250930856),(910,1711418439962599469),(912,136904768463029),(913,837768498281513018),(914,4169446089803314978833),(915,103915594293390),(917,1121529913448865973),(918,36272091504896278249619508),(920,1053922586415644778),(921,5050924179197304760924685787922615),(922,63779258589244),(923,130307833077932),(924,193521630543889),(925,15705358563),(926,136355079839911),(928,3416445),(929,1288077325875011610),(930,193521630511183),(931,1040445877024571527),(932,1657386792460492817),(933,335),(934,64685206127272410331078795),(935,9187568552323835166900),(936,1026919683100868776),(940,35738154819601),(941,1085496168627437740),(945,655389),(947,8929278076246030671910),(948,73148535414770310765076503),(956,12953510062),(959,80273610948632),(964,106115020226720),(966,1062978720112394410),(1007,819735405792378934),(1009,837749804301860922),(1011,864771402066083904),(1018,119856566452358),(1019,1085496168627699916),(1021,1012661248707141040212998701062),(1023,9187573055923462799573),(1025,869295895300268189),(1029,119861331779735),(1033,8523413693231168536710),(1035,1094503917571063974),(1036,1053944579802652841),(1038,995415378779332754),(1045,6862977020473640075402),(1049,7158124910807975280774),(1052,65889556564314830814937128),(1057,1121523863517569184),(1081,981886983818403975),(1083,1094475876803010707),(1084,75264524655623515829674192),(1094,927840490828922958),(1102,14315123807345938333762),(1126,136354877718617),(1133,1504246261309063238),(1135,1085497266528444561),(1136,131955220938833),(1140,113812541137055),(1144,3449209),(1146,3383599),(1148,193519952723999),(1157,1080950781651853342),(1158,136349911556124),(1159,74962256293719262832951494),(1160,972895730972352647),(1162,68916778559838786648817806),(1165,68916594069877852527411339),(1166,3547423),(1167,11142297321521979711530),(1169,1441214007528063023),(1171,2398346971401225904142),(1175,73148646153818941439819930),(1176,66196326490279354777616518),(1177,11142315338119512449038),(1178,16644751449),(1182,69520060742900351029821599),(1184,1711434386102509621),(1189,1058442130840871051),(1190,968361891486474387),(1191,292766415130607658),(1192,1121528814205984944),(1194,932341340871843994),(1196,3514721),(1197,2892097),(1199,3449143),(1202,3416379),(1204,1040449725382910154),(1205,73450730012249808406995078),(1208,7932924197847889428614),(1209,3481903),(1210,1035947773276839975),(1211,968374537145409671),(1213,544751652661609759083127242892),(1215,8892127876880121692304),(1217,3383639),(1219,3547439),(1223,1040432131183337622),(1224,2892119),(1225,9187573042176412975271),(1228,932341891634380959),(1234,788217356300238987),(1235,842269348257251467),(1236,14430003350),(1238,1085473625686343855),(1239,986406526632845459),(1240,14631010397),(1242,2951834874649078087697),(1246,1035945575462789254),(1247,1044962120432017583),(1248,1040432130981970062),(1250,12886433856),(1251,15503745190),(1252,13208413754460270542886),(1255,7195099482442733838508),(1257,134702658117778),(1258,869295345141883022),(1260,16711983288),(1262,8855414550312466382990),(1263,3481969),(1264,752189109372567687),(1265,131955691233424),(1267,1441187618644942865),(1268,8892384587557446713513),(1271,113812742193233),(1272,130307833036972),(1276,1693419988129865753),(1277,11142315338119445266446),(1278,2398342468351690096654),(1280,1040455770549117063),(1282,936862532081139847),(1283,1044962120163614886),(1284,96768768532615),(1286,8892199940523017183388),(1288,9187577558973266985127),(1290,932325396946477086),(1291,193521630543951),(1292,7933036814230610911367),(1294,1058466322848465038),(1297,753752),(1299,9150454358654328373421),(1303,8892357580805304238225),(1305,1080959577744744497),(1306,13355951674954057474095),(1307,1711429987989159996),(1308,1572928),(1309,127558851551271),(1310,1657386792460615728),(1312,1040449725315760270),(1313,114363102093451),(1314,864776894657568827),(1318,1085485721589465289),(1320,8855301946026721869968),(1323,968389382498336903),(1324,932356186828955783),(1326,616567288431679170618536394952),(1327,8080610766820489085070),(1328,869298093920878737),(1329,136903694680169),(1330,1094495120471548054),(1331,1288077324264357913),(1336,3800425643785501401110),(1344,119858848432296),(1345,1040449725517127830),(1347,936862535235395729),(1348,1657386792527921231),(1355,1103514964042612871),(1356,114363102478471),(1357,69521204589670402503540930),(1366,1040455772629557383),(1367,1121530463808970968),(1368,936862535235461255),(1369,1080992019110232231),(1371,1040450275608510671),(1372,1121528814205984976),(1373,1288072926217846801),(1374,120407127310366),(1375,1121530462130938039),(1376,9187347846252058771629),(1378,69521130771167260804972683),(1380,9187568539678377894089),(1381,1121502422369714342),(1386,1657386792460812367),(1389,1085494518957662409),(1391,1085473625686147217),(1393,132506990485680),(1394,1085495067505336465),(1397,1425454),(1401,1040450275608019079),(1407,2434178864563237361124119297794082),(1409,1085496168560664777),(1413,8929061901822569136274),(1416,9187505488733838868674),(1421,3506207),(1423,175926223003704),(1424,175926223003696),(1427,1121529912375042229),(1428,16643727447),(1433,9187573052624927908041),(1434,13097638680886774136866),(1435,932332544577454225),(1436,1044962122311327951),(1437,932333094467485841),(1439,932325396946477102),(1444,8855486620551492485288),(1445,1094493471136735379),(1446,1085496168627699915),(1449,8892357580805304344770),(1451,1094503366003351690),(1453,6752314571529672384654),(1458,869298093987979421),(1463,117661569327182),(1464,1044962121035997319),(1465,1089990971155439762),(1470,508963938672173104),(1475,1121528813870399686),(1482,932333094467453073),(1483,111611974123661),(1484,8117553797862142460053),(1485,116009685147786),(1489,6752183951195412414550),(1490,1711427238203187229),(1492,8412683685340961161351),(1493,123615100291544634567647238),(1494,117269494144196338226946082),(1495,1441187618846318617),(1498,1058457524674879630),(1499,1085463729074946190),(1501,1490998),(1502,8486322025257252274310),(1503,8633913992245169733770),(1504,8633913992795529773222),(1505,1085463728604979342),(1506,1085496716772638891),(1507,936862535235526815),(1509,932341891634348177),(1510,869295894964723857),(1511,175934544551984),(1513,16241074263),(1514,968388282986668167),(1515,7969961822627082592394),(1516,1049448126799470726),(1517,16242098265),(1519,941365585442832528),(1520,96768768655499),(1521,8929061902373466046630),(1524,873796744135131270),(1526,8929075413172348158118),(1527,128104850071694),(1530,8633913992245169840270),(1531,1121528814071316649),(1533,1711431637256339501),(1535,16711983318),(1536,8486470663288824971398),(1537,1040432681274695830),(1538,1080977172481056822),(1539,128106460790951),(1544,869298094457921712),(1550,16175112368),(1552,101167351849095),(1553,16309026880),(1554,75264635363083714307678375),(1556,1094475325906346131),(1560,75264635363083714307678358),(1566,1294366),(1567,936862535235526801),(1568,824254950418817166),(1571,58639691477383589835980938),(1572,58639654547857848767987850),(1574,936862533691826311),(1578,8412584591307564245134),(1583,7637780809464249835658),(1585,8855414554161495736464),(1587,8892272009660383608988),(1588,62871780364736984255660168),(1589,74961997935707891241967775),(1590,68915893012529460567990440),(1591,1523770),(1592,9187564022332975931565),(1593,133052987965608),(1594,124806650757288),(1596,8412557571359201657000),(1598,8412526040113757872262),(1599,869297544769167533),(1602,1121523863517585497),(1604,68915671629080378624761991),(1605,8006783231187345358982),(1608,968375087236792467),(1609,1040432681274720431),(1613,10604068894),(1614,1121529363692978356),(1616,1121521114201645228),(1617,824246153117777944),(1618,1026919682631098536),(1619,981870484633411611),(1622,16241336412),(1624,16644980816),(1626,16644980825),(1627,70729023428980979902242951),(1628,963872585442344983),(1629,810742502202146832),(1633,869298093987987513),(1635,869298093987979409),(1637,720663361889624199),(1638,1441214007528095791),(1640,16711983320),(1642,1837523629790265410),(1643,1753174),(1644,932341891634380939),(1645,8523413693231168536719),(1649,1121530463808970936),(1650,75264524655624065786445995),(1655,413),(1656,4362567736),(1658,96768768655375),(1659,18777475348516194799858184716953157666),(1660,16644751440),(1661,1121529912375124149),(1662,7583539217),(1663,1121502422235340957),(1665,103916131229862),(1667,1121528813870096557),(1669,1121530462466654392),(1672,8892357563211104788625),(1673,132502963167313),(1674,7158165463545855164550),(1679,1121528813870317752),(1680,15571148995),(1682,16241623133),(1685,1080962878159519856),(1686,1085496168627544240),(1687,4462605538907061055616509398958228),(1688,1396198901371297830),(1701,1855545176065015868),(1702,136351924822074),(1705,136353266999374),(1709,113260167405646),(1711,72846488427326089379168412),(1712,1121502421430018193),(1717,126450683027543),(1719,8929075414271926919334),(1720,14698528846),(1721,6789212565475876470904),(1726,981890834323800221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a144ef88e10bb5 0x15dc4d8820b030a 0x684503863b0982 0x9ac120813f0c72) (w 0x43419f874f03f6 0x14402c800f00ee 0x4fe04b80a70156 0x16541d983f50ce1)) (q (w 0xbf415e82c5193a 0xa444ec875083f7 0x52409f81fb04c6 0xbf415e82c3058a) (w 0x29c03e82210602 0x4fe148875080fb 0x52616182c50da5 0x1f5a0fdc34f04d1))) (q (q (w 0x2b543ea420b879e 0x15e2158c7d30f8e 0x13b43a942bd89da 0x82c34e88948587) (w 0xcc610810d0c72 0x52409582c50c76 0x7ec575420b85fa 0xbf461083010416)) (q (w 0x10b403a41498292 0x7ee588813480eb 0x82e31d82c51165 0x2d6a162c5a11195) (w 0x52403e81490442 0x52625f87d680fb 0x1152176c4d91379 0x17340c242fd8866)))) (q (q (q (w 0x1c2c055807711c2 0x18241988ce2867f 0xcc60df81c50546 0xd3e192860b19c5) (w 0xb043058437164d 0x188421b4351864a 0x10ce14c83968793 0x10de2768119090d)) (q (w 0x31b410c85c70721 0x3bc0c9421984ca 0x2702077c0b312aa 0x4bc62481110446) (w 0x2452088c0b311d2 0x1a2431486630976 0x276405988e9030e 0xf41948c5f0006))) (q (q (w 0x17c4e0822a8447 0x121e64589dc8457 0x1a2452e8ac9082d 0x79c12f8299090e) (w 0x31e225dc03d0062 0xc241828c7f03ba 0x300c2f883f289b3 0xca418483051862)) (q (w 0x1c43e345cd807a 0xc041308077031a 0x1cd2038c10d056a 0x1c45658c250c02) (w 0xd5411d86311122 0x9341c8869f0f56 0x7141468207072e 0x20ec2e6803d0652))))) (q (q (q (q (w 0x23842ab40719126 0x224c1fc86371122 0x1e2c15e87aa8c43 0x1f1c0978803110e) (w 0x304413582990c42 0x774612888d05d2 0x1734086803d0652 0x18dc44442bd80e2)) (q (w 0xfd42ca85750a96 0x17ec170855b0c52 0x185414987070b52 0x3c4434832913b2) (w 0x22222cac03d1596 0x16541c88d6f0c66 0xf41948071057a 0x7745e040718b9a))) (q (q (w 0x16c43e942bd8e36 0x165667784bf0e7e 0x5ba15dc2bb0f91 0x1dc61286010b2a) (w 0x8ec39382631332 0x18cc39d8351057a 0x93408689d90c62 0xf4194839106aa)) (q (w 0x3094174869e8b2b 0x9341c885951ade 0x88a2cac03d0652 0x198c48a4223825e) (w 0x193c20b83a30d12 0x105e01e832913b2 0x1a2425d89311691 0x88c20b8c91090e)))) (q (q (q (w 0x97412f869f0c1a 0xc418081e7184a 0xa6401e832913b2 0x318c0ac42238526) (w 0x277401983d1035e 0xac280441784d2 0x1ccc1fa89c7082e 0x3c42fd82e10c52)) (q (w 0xca41118acb17c6 0x3152111c299007a 0x2b2c612825f0c16 0xa4c14682230b52) (w 0x18542e680710b2a 0x1c601e832913b2 0x88e1d083a308b5 0xe8e22d842708b1))) (q (q (w 0x2e5220bc695099d 0x1c43bc44278336 0x2b2c1fa8ab280e3 0xfd61608cfb0e56) (w 0x7be0f786a91561 0x25941a083630f5d 0x121e653853d0d02 0xf2267cd711111)) (q (w 0x30fc0cf45018652 0x61c55f82ed18ce 0xdcc0f283050b22 0x340c021872105d2) (w 0x14041268397135a 0x357a0c3c03d0536 0x81c11d82491332 0x26b460e81870e36)))))) (q (q (q (q (q (w 0x61e14d8501072e 0x77415e863117d9 0x30740c381c1037e 0x133c14d8501135a) (w 0x2252038c0710ef2 0xdc41a981890976 0xfd4306825d0c76 0x79c63e836d1822)) (q (w 0xc0c0ee8c2503ca 0x1de463f84d90416 0xf419489d901fa 0x82c565418780e2) (w 0x97631a80708313 0x338c5c38b030d25 0x26b4029854b0bba 0x31f41b68c110c72))) (q (q (w 0x3224182825d071e 0x27640c48c710416 0xf40c380710652 0x1d54276853280a7) (w 0x112a038c7610ea6 0x82c181418789d6 0x9762c985e88417 0x7ba013c559004d)) (q (w 0x86c34542ed83c2 0xe3e1938bd686e3 0x2a6a15dc0410575 0xc8c1ee4327864e) (w 0x34842b643dd958a 0x72e0e586ac8977 0xcc226cc3a50c09 0x16411543318d6e)))) (q (q (q (w 0x1be0e2806e80b3 0x2a0a115ccd114b9 0x18941e442ff85fe 0x17942b385b28793) (w 0x170c5db805d0f1a 0x1406148821d04c6 0x1620b5c61502d5 0xf4417f40598006)) (q (w 0x14ce14986ec85ff 0x25441f683310e6d 0x231c23c8a708663 0x10ac20a44799122) (w 0x15661358cf48a7b 0x13722b3c47517a9 0xd845fd456d8be6 0x111c0ab88988b2b))) (q (q (w 0xa34393839482af 0x91c12480248b63 0x91e02884c0804b 0xc0a2e6cca7107d) (w 0x185434c8d7307d6 0x2efa2eec03d0652 0x94612885750b5e 0x2b0436c836d0bb9)) (q (w 0x18d41f4436d807a 0x308401982508b5f 0x300c0c489c717d2 0xf419481e71926) (w 0x274c39985fa84a3 0x1a643188a0918aa 0x6243bc82510c2a 0x3084565830901e2))))) (q (q (q (q (w 0x18a22f9c03d0652 0x25417085fb0d4a 0x1de412883290d3e 0x25601e81891596) (w 0x1af4302c70d0db1 0x185434c8c210be6 0x2541fa81890652 0x17ce01e877904a2)) (q (w 0x181601e81890c09 0x1bf2310c28d139d 0x63429080b7033a 0x16dc31083970c0a) (w 0x1f8c378873108c6 0xfd42f986311a2a 0x62418480f1012a 0xca4029843d1596))) (q (q (w 0x2563bc8251007a 0x118c37986dd02ad 0x34540b78129142e 0x18cc4d8830510e2) (w 0xaf41f482070be2 0x97c36c836d05d2 0x14c30a869900ee 0x25450881e503ba)) (q (w 0xf43bc82510652 0x3c62db8520816f 0x1c9c36c416f88c6 0xf41fa85dd051a) (w 0x1de4128809503ba 0x139411540b7816e 0x541d585b70a4a 0x8ae0d686f10e62)))) (q (q (q (w 0x235212fc4791141 0x155c12f43f5816e 0x32441fa843d11c2 0x43413582990456) (w 0xba430683050722 0x14c05b83e907e6 0xf412883291422 0x2de3bc809503ca)) (q (w 0xc1408683f90f95 0xe4414c863707e6 0x18c431c869f05d2 0x94404a8a11016e) (w 0x10f43bc803d0652 0x1be4651422b80a6 0x2384115804104bf 0xba418283910532))) (q (q (w 0x18e4318869f07e6 0x94404a8a11016e 0xca4029843d0ef2 0x17d45084041807a) (w 0x4bc18283091802 0xf41948053087a 0x1de204ac0410006 0x1040cc814b0d1e)) (q (w 0x14bc3b1858e816f 0x14c21e88e10457 0x58204ac0b7012a 0x1e410640b78e96) (w 0x1a7c0e084bf021a 0x18cc03cc03d0652 0x836029808102c3 0x40e44f8103097d))))))) (q (q (q (q (q (q (w 0xc24170899307d1 0x139409a8abf060a 0x3c43d6852f040e 0xca41068103016e) (w 0x1040058003007a 0x2bac21e88e1012a 0x83602980810036 0x231c05b81611141)) (q (w 0x18dc0298081041a 0x40c0f98898841b 0x238403c84df0dbe 0x55a081c053087a) (w 0x17d461841578e96 0x14c21e83051802 0x104001803d0652 0x18bc2bb8ad483e7))) (q (q (w 0x1bcc3a284e5115e 0x614342867f13be 0x18c40ab81f3021a 0xf4194820d0206) (w 0x6c575843d11c2 0x22c4081c0530102 0x228c03484de82af 0x40c0ab81611192)) (q (w 0x14c21e88e10102 0x14bc2bb8c8480d3 0x1dc4081c03d0a6e 0x1dcc029843d11c2) (w 0x1a6034876b0c6e 0x1f543e581031579 0x10f4470809500d2 0x63c03c406980a6)))) (q (q (q (w 0x211442480b7107a 0x1f04029875f0102 0x67a034c09500d2 0x31fc0ee85dd02a6) (w 0x3f402087790442 0xf419480690416 0xd4c1c5836c80f3 0x269c110807d03ba)) (q (w 0xf407e83290416 0x16ba03ec04102b6 0x284403c807d0ce6 0xf419480690416) (w 0x77414c836c80d3 0xf4194820b0ef2 0xba418e407980d2 0x185434c8a1103ba))) (q (q (w 0xa6436c8041012e 0x1f6034803d0652 0x340c130821b06f1 0x1b641cb819d00fa) (w 0xf41948299012e 0x1de403c80690082 0x2df419f87d480d3 0x7ec028843b0a26)) (q (w 0x169c2d6894b0e16 0x156c2bb85750a96 0x16a424285fb0c52 0xa3414c870713a6) (w 0x1de412680bf04d6 0x2b2c0c48309021a 0x185434c8053087a 0x3c001803d0652))))) (q (q (q (q (w 0x10603480410016 0x1a402081e70ef1 0xa6c36b89ac8083 0x82c02086150d32) (w 0x1463bc803d0652 0x16cc208847d17bd 0x170c10e85010bce 0x10f464e85dd0b22)) (q (w 0x15242cf863700a6 0x10414d824d0c62 0xf4194801b15d6 0x3e4163892e80d3) (w 0x3240cf4079835a 0x81c39382490bce 0x2bac14d8397135a 0x10401e83290036))) (q (q (w 0x2562b886fc80fb 0x25464885710f59 0xaec0c2867f0de6 0x308403b801b15d6) (w 0xf41948305021a 0x27c431882c4812b 0x25426384ff076e 0x67c04b80c90bce)) (q (w 0x164455f810d09ca 0x10c39082e9060a 0x26b4126805306f2 0x6c575829b072e) (w 0x10401e832900a2 0x14cc2ee409580fa 0x308404a851f06e6 0x2bac4d68053087a)))) (q (q (q (w 0xf419480410036 0x11f4069409580fa 0x3c31e80551622 0x24742b787d6816f) (w 0x18dc4d8844b0dfe 0x67c05b82290c62 0x2afc08684e5007e 0x10c1b982e9060a)) (q (w 0x9944ea81e5194a 0x1a6403e809504ce 0xa6c1cb89ad0c2a 0x104028801b15d6) (w 0x179a01fc03d0652 0xedc15f8bc513e2 0x164455f812f09fe 0x10c39082e9060a))) (q (q (w 0x10f41328727194a 0x26b430a869900a6 0xfc0cc8a0d0336 0x6c575829b072e) (w 0x10401e832900a2 0xeb41eb807880fb 0x179c5718bdf0906 0x10c2ee80690492)) (q (w 0x62c05383050612 0x283403e8c21031a 0xe5c01f819b0332 0x6c575829b135a) (w 0xca4029843d00a2 0x110a00dc03d0082 0x44c413403d8a16 0x34bc0ba403f8f1e)))))) (q (q (q (q (q (w 0x1e0c18f884c8083 0x146089841e8087 0x235a029c56510ad 0x1a1c0c140698afe) (w 0x1f622e822c80f3 0x159204ac64b0305 0x354c06a40b7850e 0x223c449878b112e)) (q (w 0xd741b487a4817f 0x3e614b813e81ab 0x212207ec19702b9 0xa5c12e410388c6) (w 0x106c1cd8400827f 0x118466a415391b6 0xa220abc44b0886 0x11842318cd50e3a))) (q (q (w 0x2d4c1888a4c82b7 0x188c2ff415d878e 0x31e5a582c7018e 0x2bac3ab8215124d) (w 0x58603b809b142a 0x2e439d80c70229 0x31e5a582c7093a 0x1f0c3e080d502c1)) (q (w 0x1f4c00d8635018e 0x58610a8890822b 0x162a0bac2150ad1 0xc4c42b4189854e) (w 0x13bc3bd418b8f1e 0x1741a4418f8fb2 0x67e488896908b2 0x25aa034c069112d)))) (q (q (q (w 0x10c41f641dd800a 0x2d4c0fb41f392a2 0x13ac29741f7877a 0x2ef401a86f483f7) (w 0x247a105c0b304d2 0x332c37d420d842a 0x6c431414f829e 0x50415a83f6843b)) (q (w 0x88609583930616 0x6c22e86f90f09 0x976318821c84a3 0x94454c83b716ae) (w 0x6c3f38855043a 0xef4201885684c3 0x2a6422c83cb04c2 0x2154428885b04a2))) (q (q (w 0x98600d87e7013e 0x12fa144c2dd15d5 0xd7c33d42a7821a 0xc2c15a854507ee) (w 0x24cc13a82a704de 0x216411087c300fe 0x25cc00b87e5109e 0x6c42f883509be)) (q (w 0x78412881ee8443 0x1d84127822103d6 0x6c3f382890036 0x886095839283c3) (w 0x176a0f0c25d03c1 0x27140f042518e0a 0x78600d885504c2 0x1fea12ec07f0099))))) (q (q (q (q (w 0x9e412e4261810a 0xa2613586aa84bb 0x2a642f385c50829 0x13ac45a42a78006) (w 0xb1651986aa8577 0x1b12174c63502d9 0x2ffc003431184d6 0x79400182e91056)) (q (w 0x35426643298162 0x2dc121433f9362 0x335c03880d5067e 0x2e5c17e807280e3) (w 0xddc0b180710982 0x311c2dc81a1143a 0xca410482971882 0x140f080090036))) (q (q (w 0xc1748bbf1056 0x2c40f2826704d6 0x33c065817080e3 0x99c00d82b3189a) (w 0xc2468181c10162 0x794192830305be 0x2f0c685815e80e7 0x340c415801b00e6)) (q (w 0x58c18182df05c2 0x7945df85b9143a 0x1c41928c470162 0xba400180050012) (w 0x141c20b877a80e7 0x1cc19f858f09da 0x99c1358cd703c2 0x4340028009188e)))) (q (q (q (w 0x287418182b50612 0x2efc03883250b72 0x2c400181e505d2 0x1d7c12e865480e3) (w 0x21043e088370fc2 0x179c1358d110a56 0x1f542968a6680e7 0x10bc5d780fd175a)) (q (w 0x21ec45d88011092 0x1a1c365827b0f32 0x19541628cf10d56 0x2bac00b801b06de) (w 0x1d7c04f85ba816f 0x141c297846708ba 0xba41b789591092 0xad41ae83408197))) (q (q (w 0x4ac11083050282 0x1984001800503c2 0x98402640fd8caa 0x1e1c3bd86d50a0a) (w 0x13b421187910efa 0x195427384e90486 0x11742dd404d99de 0x2eac20c415f8a5e)) (q (w 0x1e443be87870ef6 0x90c276804d0846 0x30840af404d99de 0x78400b837d009a) (w 0x2bac66b8003000a 0x299a026c0fd00e2 0x9cc1368baf0cf6 0x21ec45d88010faa)))))))) (q (q (q (q (q (q (q (w 0x1b2c2b585650f32 0x2dc07e804d0caa 0x140f080170196 0xdbc3438cd70006) (w 0x5e174807115d6 0x78400b830d016d 0x1c466b8003000a 0x161c5b8401785d2)) (q (w 0x12fc0428018809b 0x1f842838cb90f82 0x1b2c4208783106e 0xc3458f80198caa) (w 0x19d4001800503c2 0x1c4575836f0d0e 0x2de17486550d96 0x1f0458d86750031))) (q (q (w 0xc00281e1163e 0x660388aeb05d2 0x57a065c45d0e8d 0x32e43e0818500ee) (w 0x6418682e90a0e 0x2ab431982ca8033 0x2bcc17f82fa81fb 0x2ab40f5800300ca)) (q (w 0x57e4ac803c80cb 0x15dc13d85db0e52 0xc00281e116e2 0x1940388aeb19ae) (w 0x32c0b8c04d01fa 0x22bc10a8cb88197 0x1dc12b8045030a 0x1b0433f88f50196)))) (q (q (q (w 0x45c035830d1246 0xba413d817108ba 0x205c001800503c2 0x1c457583d503d6) (w 0x22c402680fd00ca 0x62022c04d01fa 0x195434386cb1642 0x1c4575827b06de)) (q (w 0x7840f580450dee 0x1941748003000a 0x11446a804d01fa 0xac5024019809a) (w 0x164c0f78309008b 0x6454c840b169a 0x882026c0b700e2 0x13654c804d0a1e))) (q (q (w 0x18c40038289054d 0x1bdc18683250656 0x2bc22c80350b72 0xc00281e1068a) (w 0x1ca003c04d05d2 0x2c2c18586310a7a 0x64192832b03de 0xc00281e1068a)) (q (w 0x1340388aeb05d2 0x1e0228a99000e 0x11400382ed0611 0x452003c0710032) (w 0x5cc15a883f090e 0x18940b18109060e 0x1cec2f1863506a2 0x1014215842d16e6))))) (q (q (q (q (w 0x2bc01681a10806 0x2c4427e842900ee 0x30c5d48bd51532 0x11a409883d314ae) (w 0x240028345000e 0x87a003c0190036 0x276460e8443061a 0x11a42728b1110b6)) (q (w 0x11cc22e801b0012 0xd743ac4019800e 0x335c28384ed0ea6 0x2bac297847b005b) (w 0x6417481e100e2 0x14001800708ba 0x1c05789dc800f 0x96200cc46907a6))) (q (q (w 0xc244c381cd01ba 0x6424c890b0caa 0x5c0988a571466 0x1db200cc007049e) (w 0x100c1de838908e2 0x117454c801905f6 0x13f409880c30012 0x14bc003801708d2)) (q (w 0x1c00b846909ca 0x6418682c48033 0xe2200cc007049e 0x14bc13d845d14be) (w 0xbec27284fd0d56 0x11a409883d30186 0x5c00c809f000e 0x1c00b404d800e)))) (q (q (q (w 0x1b2422e861c80cb 0x22f420a89231432 0x18c42b380030772 0x295c06184e50932) (w 0x13403284690262 0x640038009061a 0x27c0988ba8809b 0x1344ec4017802e)) (q (w 0x5e0038019002e 0x277401b80cd08b1 0x1c4234813107a6 0x1c05881e504ce) (w 0x6400b8aea8033 0x1d84238852e802f 0x4c406184e50ace 0x216c0f0886108d2))) (q (q (w 0x240028003002e 0x2182002c0070036 0xb72003c76108ce 0x9ec07a40098006) (w 0x12d420381c6802f 0x3c4ec84dd09b2 0x14e42e880de801f 0x9ec35540198a56)) (q (w 0x1360e08a50806f 0x196092812b0df9 0x1ae491895b0e89 0x24cc48f80890e05) (w 0x96c2464071842a 0x194c0db868d0112 0x28d4038827104ee 0x1c943e14071842a)))))) (q (q (q (q (q (w 0x15b456d40738faa 0x2ccc3fb83bd07ce 0x2c443ff8aaf077a 0x161c35b8c1d03e6) (w 0xfac63a84768113 0x2de2c986b4813f 0xecc27d8491064d 0x6cc0938a828187)) (q (w 0x132c05780a90bee 0x66433240cb8aaa 0x6cc0568bbe819b 0x37e1c58c6c81bb) (w 0x64c0ca819910e5 0x1cbc30340f5825a 0x44c3cd40fd8502 0x45600d8831079e))) (q (q (w 0xc6421b8a3b05ed 0x2bc07a41198232 0x31cc1ba806e82c7 0x1be440814f19fe) (w 0xf8c03787630f6d 0x13e445288d9135e 0x14bc272879b17a6 0x83c572406f9166)) (q (w 0x31ca0a7c2ab179a 0x2b7c3c4814f004a 0x118c0e188d50556 0x9621e806f08ba) (w 0x66c3db81c30ec5 0x9621e80250332 0x206c01281150fad 0x1be03f84be804b)))) (q (q (q (w 0x6c418881b0226 0x1dc12d88ca80ff 0x50419a81910402 0xd546968569041e) (w 0x20c41ca8789072e 0x234410a854b0036 0x45640d816d1096 0x1d8c2bc846b09ed)) (q (w 0x196408a81990f6e 0x2014135827504de 0x259429388bf10fe 0x85400d883109a6) (w 0x1fc3eb85fd11a2 0x1fe40d816d1096 0x145c1df84371149 0x8340e688cb0aea))) (q (q (w 0x1bac4b9807f0ece 0x6c41884d109be 0x17f4468854b1096 0x206c0b68025112a) (w 0x9f4238855680ff 0x17f4468807f11aa 0x196c3db407f9036 0x64420984d30282)) (q (w 0x456468819b0146 0x25940a2852700e1 0x134c28289730e32 0x4543eb811309be) (w 0x22fc43f880511aa 0x234410a801b1062 0x12fc38c82ce828b 0xdcc1ad414f89be))))) (q (q (q (q (w 0x51456f84af0a3e 0x1edc31b819d0a06 0x51600d88310a7e 0x212c40d85fd0229) (w 0x9444a88b302da 0x51208ac07f0eea 0x1dd408a87d70cbe 0x5b4425881b00fe)) (q (w 0x1e6c01288951166 0x1fe1be8284804b 0x45643188bf163e 0x19543658b2110c5) (w 0xfbc58f4145804a 0x514136827306ba 0x234443188bf042a 0x9432a86610d96))) (q (q (w 0x18dc3cd85ef1036 0x18642c240259166 0x25fa0a2c1ff07ca 0x218a0b6c2671786) (w 0x14ac35741718706 0x168c109826504d6 0x1dd4052845707fa 0x2cc0a44173804a)) (q (w 0x20c20a4c02500ee 0x9ac1868315049a 0xd74012852b19e2 0x1a6c13241959096) (w 0x1f5c0a18363004a 0x19e20e0c84b0f6e 0x31541c6838b0a36 0x2304269852b10c6)))) (q (q (q (w 0x7040a1826b004a 0x50e42587b70fae 0x1f5c03b865f0c25 0x50e42581430f6e) (w 0x2f620e0c45d0ec5 0x1b4c2f58141020e 0x5642d580350ad2 0x212c13282670426)) (q (w 0x94059845708b2 0x9ac14d8170820f 0x195436581c1020e 0x1edc1b1802511aa) (w 0x352a083c1431096 0x17f4468817199de 0x1edc1b181070a36 0x146c51b41079096))) (q (q (w 0x70c2da88de8383 0x146c3b1864908ba 0x33bc39f81c111aa 0x1cb20e0c02511a2) (w 0x12ac27c8387036a 0x191c324846108be 0x1bcc39f84810ae2 0x225443f8cef0a36)) (q (w 0x1d8a0dac79b0f6e 0x1edc1b181b508c6 0x41c0e0859b112a 0x41e42587b706c6) (w 0x5460a881550da5 0x27e427c863f0895 0x20c42e388d90f36 0xd74431801b135a))))))) (q (q (q (q (q (q (w 0x23c4379834306aa 0x1a04341867f12ca 0x1f5a0aac0251182 0x9403b80b30306) (w 0x7061ae8568836b 0x6743eb8abb0ee9 0xe5432f81070332 0x17620f5c8950676)) (q (w 0x33bc29c871f0c82 0x9ac14d88d503df 0x1edc21281c303d6 0x218c2b4835506c6) (w 0x15a20f5c0250382 0x1da40c041ef83de 0x11c40f74181836a 0x9ac14d86af11aa))) (q (q (w 0x1dd20f7c37b004a 0x7fe0128471084a 0x24740c08b650fad 0x1edc0ff84810dfe) (w 0x20c42b4835506c6 0x83e0f581ef0036 0x104c3eb87690a09 0x6d210fc01b1062)) (q (w 0x1edc459821f0cbe 0x83e0f5820f0a36 0x44c4a8858d083d 0x81c186879b066a) (w 0x1f5c0aa81c5037e 0x7ac19d80b3036a 0x7bc00d8831004a 0xcd210fc20f11aa)))) (q (q (q (w 0x714103823f12a2 0x6643eb41c58036 0x55463981810f12 0x99c13281df038a) (w 0x20c401281eb043e 0x83c46a81ef0036 0x1c9c34381b48303 0x1e241a183790d76)) (q (w 0x1edc0838363072a 0x940f5833b0302 0x8ec2df418183de 0xe543c48379037e) (w 0x71600d8025020e 0x1e6c3eb81130a09 0x6c418837516ca 0x1f5c028879a83bf))) (q (q (w 0x944d68b65061a 0x1e6a028c01b1062 0xe5c0cc87d70a76 0x1441b98c730406) (w 0x5540da8267039a 0x7ac19d81c503be 0x7bc00d8831004a 0x33dc2ea40518302)) (q (w 0x7fc29c864108da 0xd7c1b1871f0f6e 0x15a4677835506c2 0x604465805111aa) (w 0x14645f887f100a 0x14602881c110c5 0x218c357829b0a8d 0xb6c4c74155804a))))) (q (q (q (q (w 0x116c031869c8303 0x71630d84f68383 0xd9439a82d519e1 0x5a42df41df8502) (w 0x2a5c639835502a2 0xcbc26188a50e6a 0x4045e9860105ce 0x160c2ae86270c5e)) (q (w 0x144c27280250c2a 0x15dc3b187b71166 0x218c00d86cd0e1e 0x14bc1f28cd503be) (w 0x14dc0fe887f0a72 0x2344677871f147a 0x14bc65a8805117e 0x39a080c8b30c6e))) (q (q (w 0x161c67240e78c72 0x2eac1e1809282d3 0xe3c66a88a50cd6 0x158c1df83e1003e) (w 0x8fc10d85e50aee 0x93c45f887f100a 0x11c13381cd09ca 0x1dc132821300a2)) (q (w 0x22cc012863b1096 0x16540fc807e8127 0x218c3968b1f0a56 0x158c177801b07c2) (w 0x32dc2bb82cd03e2 0x232c049875b18e6 0x99c10981cd02d2 0x22fc43f807704ca)))) (q (q (q (w 0x33bc39f86c10e12 0x185446884d312ca 0x17f45fb863b1096 0x134429784a90a32) (w 0x22cc08088d5004a 0x8cc03f40938a72 0x14ac300864503f2 0x218c315835d163e)) (q (w 0x7c4177801b064a 0x31cc114800317c2 0x1cfc3608025117e 0x212c269896519de) (w 0xe3c5ed407f8426 0x1c240e68563077e 0x22520efc4e509a2 0x7ae1e184c90292))) (q (q (w 0x183c0c68b530b81 0x138426e848f005e 0x23041df81eb114a 0x232c01284e51102) (w 0x11345cc40c98192 0x324223889516a6 0x5e42bb81df04ce 0x8f42f385e502ee)) (q (w 0x1fc11f823b0436 0x230410980510282 0x139426f86df1102 0x2fdc31d884b0a26) (w 0x14bc3b187b70bfa 0x22cc08088d5004a 0x14646580930a72 0x1654322859d0229)))))) (q (q (q (q (q (w 0x7e431585610c02 0x2c7c295830d028a 0xbbc00d886306ba 0x14413185bf039a) (w 0x1c2445f887f1196 0x2594677873f0d82 0x212c46884e509a6 0x14642fe8bf70c76)) (q (w 0x94268852f0952 0x14e4459810111aa 0x1d6c261861080a3 0x2abc1de81511a5a) (w 0x7cc500858712a2 0x220446083b500a2 0x2354297851309ca 0x17f42a580250202))) (q (q (w 0x14e445987630f6e 0x298a028c52f196a 0x235463985db065a 0x9414d828d0526) (w 0x14bc2728cef0e3e 0x1fe658805104d6 0x9ac03f80e110c5 0x14667786c100a2)) (q (w 0x1fe67786c101c1 0x11741df843f0cb9 0x30fc3ba409387fa 0x942318471112a) (w 0xb6451140c988ba 0x11bc23581b70d9a 0x294166877504fe 0x7d41318267004e)))) (q (q (q (w 0x22fc43f8805039a 0x4fc30a8cef0e7e 0x9ac01285e70b6a 0x386028845d00fe) (w 0x11ac36a8bab0b95 0x7dc0118775094a 0x1f5c0a481b5014a 0x114c5e384590856)) (q (w 0x3842b183bf07be 0x230445f887f100a 0x1a1c26887091102 0xfb446585e706de) (w 0x117401285e90aee 0x8e03f826b00a2 0x12fc08682eb09c5 0x27405086d30fae))) (q (q (w 0x234204bc025012e 0x9941098bc50b46 0xf0c22088a5012e 0x137c38c83bf0126) (w 0x179c2da83ed1196 0x117403f826b004a 0x14401181c3112a 0x8c4351815a8127)) (q (w 0x841cf864d0cae 0x36c0c184bf009e 0x28416686d30fae 0x99c2248027013a) (w 0x7d4129826317c2 0x24c2b1855f039a 0x8c44a81c308ca 0x179c2f488cb0aee))))) (q (q (q (q (w 0x21fc402813f07da 0x1344384824f117e 0x137c36f8cef0e7e 0x14422e836f0d0e) (w 0x86012807f04d6 0x20c418a8b1f0b95 0x236467786c102d6 0x65407e40218042)) (q (w 0x18e4418830f1096 0x232c46881e701ce 0x73410985630b46 0x115c133826507fa) (w 0x22543ba83bf014a 0x11c42e885d30192 0x9ac01088d508c6 0x9445f880500fe))) (q (q (w 0x33bc36084d10e12 0x14422e84df0e32 0x2f3406f81428043 0x171c3c489ad0a3e) (w 0x179c0b3823f004e 0x23042f4813f07da 0x31a2011c01b004a 0x6fc1028d6100ea)) (q (w 0x23442db8172809f 0x13c10c884b176a 0x2254052845704ce 0x1dd401188d508c6) (w 0x137c38c80251182 0x218c028815508ba 0xdcc08340238042 0x171c3c489ad01be)))) (q (q (q (w 0x179c0b3823f004e 0x23542f4813f07da 0x94460802308e2 0x6c028815508ba) (w 0x32b2011c02110c6 0x84431819d1a4a 0x31ca013c02311b2 0x9c3c48adf0492)) (q (w 0x118c46a85e70386 0x840aa8863112a 0x1e6a013c05108ba 0x2843eb804f8a86) (w 0x17a40138bef00ee 0x22540e1846311aa 0x11741b78687004a 0x218c00d883102aa))) (q (q (w 0x1e6a013c0510042 0x232c1e888a50232 0x1cf42f488d51392 0x99c22c81cd077e) (w 0x1bac4af8025014a 0x55422e84d10e12 0x84431801b1062 0x9c028802311b2)) (q (w 0x99c603845880ff 0x24c03b804e8127 0x23542f48c6b0fae 0x9c03f877508e2) (w 0x55400d88310046 0x14422e802110c6 0x86012836f0d0e 0xf62011c0930bd1))))))))) (q (q (q (q (q (q (q (q (w 0x7a44df81e71796 0x87400d8c22804b 0x93416080f8804f 0x341c1bb404f9926) (w 0x1fe123819080a3 0x1d6a049c6330041 0x6c14d8d2d144e 0x2761d9815c812f)) (q (w 0x82064c3d1033d 0xa1c29540db869a 0xd741d78b1e81bf 0x16e02d802081c3) (w 0x39e04080f70b91 0x8207bc4910041 0x42c20a40f9902e 0x8540e940fd88b6))) (q (q (w 0xadc15c80708203 0x137c08089870e32 0x1cac2a540718caa 0x40600d85870402) (w 0x82083c72b0041 0x182401041158c16 0x50e67d80208233 0x8203cc07906dd)) (q (w 0xd9c04f414583ba 0x23403c4149845a 0x1f020a8c88900f3 0x82039c75700e6) (w 0xb0401041558932 0x5762ff802082b7 0x820b3c5f70041 0x17b4010416b8bf2)))) (q (q (q (w 0x5de24a802082e7 0x820cac4970041 0xb1c010419d893a 0x6d63ff8020833f) (w 0x820e1c8770041 0xcc401041d3869e 0x77e1a8802083bb 0x8205cc0b90041)) (q (w 0x31c01041e98792 0x32e0658020818f 0x820f5ca650041 0x30c01040898112) (w 0x7be61480208187 0x82027c04f0041 0x79c0f740218292 0x6fe0df89e88293))) (q (q (w 0x320f7c31319e1 0x26920fac295051e 0x18c4cc41ff8296 0x8060598a4101da) (w 0xa6c5f082110eb5 0x77a101c0030036 0x19220e9c1d30e76 0x1dc4f742058e82)) (q (w 0x83e37584d0840f 0x39a108c24106ed 0x3362109c67f0dba 0x20c08742198436) (w 0x43e37489e68107 0x876413818b05ed 0x22aa10fc0d51489 0x8544fe42218126))))) (q (q (q (q (w 0x9e41748c9b0f82 0x1dc00d87c30eae 0x26e079809b15d6 0x63e35f8005031d) (w 0x18f40c7820f0945 0x1f24079848b021a 0x180a107c0f7031f 0x246c0e3423388ea)) (q (w 0x8ca04ec221013a 0x242c03941c78442 0x103c3e982e9038e 0x1afc107809d0036) (w 0x136c07984d708d2 0x116a039c3a5031e 0x63c26d80730136 0x26423a84548137))) (q (q (w 0x1afc10780730136 0x63c26b846909b6 0x1ce11080f3074a 0x1cc0868077097d) (w 0xc3413584c48137 0x116a0c7cd1504c6 0x10343b5409b8136 0x3cc039806f002a)) (q (w 0x26c26b8469021a 0x215c1ae883e80df 0x71e00d835506a6 0xc040e3801b00a5) (w 0x184132826b04d2 0xe94419840d00c6 0x2bac07984d708d2 0x2d2029c09b00de)))) (q (q (q (w 0x2e6c0d787e7031e 0x434029807700ba 0x1cc00d80f3074a 0x14e04d84d708d2) (w 0x179c07b842b03ed 0x1314135827b0de2 0xe9403b844d167e 0x3dc23a406f8442)) (q (w 0x88405ac3a508b2 0x1f9c0de833900de 0x3cc1d2810d0076 0x135c23480730036) (w 0x1be18680530136 0x14e02980990169 0x14a037c22100de 0x11a40378d150442))) (q (q (w 0x14e07983a509ae 0x134437589350945 0x43409a800519ae 0x14e02980f30916) (w 0xefc037c49b06dd 0x136c0868cd70916 0x116a029c05300e7 0x4e401580330a12)) (q (w 0x20d204cc05301e6 0x3f204dc21f01aa 0x4e401580330006 0x26424f83b700a6) (w 0x2660aa802b81e6 0xc09940b58f96 0x1a72001c0f300a6 0x112029c4bf00ee)))))) (q (q (q (q (q (w 0x14a06ac22116a6 0x42c04c84db021a 0xe0158003016a 0xae001812f19ad) (w 0x99c10c81e7044d 0x127a029c0b31332 0x12243a640998126 0x14c04c83b3076e)) (q (w 0x44417480590322 0x3cc1d280b31066 0x166001812f0256 0x22c205ac15f0d91) (w 0x3c441a40fd999a 0x3f43d3885f10c2 0xac0bb809b016a 0x11d4174845d15d6))) (q (q (w 0xc00d81b9074a 0x2d6085822100b2 0x262078c9830c85 0x4bc07980b513c6) (w 0x97c00140b58006 0x117405a80fd8056 0x110c4c884b2816b 0x141c21087848267)) (q (w 0x1a09ac24309da 0x2cdc0bc80d1179e 0x1b2c379844b1362 0x4d425986ef1306) (w 0x127c40e8057096e 0x1b8c5218457077e 0x6c245810d08b2 0xba40548aeb0056)))) (q (q (q (w 0xc05a80f3025e 0x65c03a400780b2 0x115c01480d301ae 0x11c400a80a308b2) (w 0xec37882af01fa 0x16405a80070376 0x4ac00d80f3074a 0xc3418140078006)) (q (w 0x35c0cb806480b3 0x4f4135801502ca 0x112c1c2838113ce 0x260c36586770de6) (w 0xa422884b30dde 0xec245810d077e 0xac27680ed15d6 0x7841d28be900b2))) (q (q (w 0x4ac5cd8ca3025e 0x52014c0f30006 0xa4543803b829a 0x2fa402c80ed15d6) (w 0x2e6c09781e1074a 0xa607980030256 0xefc00a810f0965 0xa422b84530146)) (q (w 0x3b4575848b021a 0x2fa402c802b09da 0x328c09781e1074a 0x3cc001812b1736) (w 0x1bfc36589e68053 0x117423d8443002a 0x2bac27680590052 0x2e6c65181e117d2))))) (q (q (q (q (w 0x4ac07983a501da 0x1c0158003025e 0x11740168442802b 0x14d428e4029817a) (w 0xf41ee89350a0e 0x127c1df83b30966 0x256401486e308b2 0x122c36086c91306)) (q (w 0x25ea016c2e90152 0x20740c88057096e 0x1b8c5218457093e 0x2ca425140578152) (w 0x884186848b09b2 0xa425886f31306 0xd5402b8b5308e6 0x9e401683850706))) (q (q (w 0xba400d83a5017a 0x260c25140298442 0x11ec16184430de6 0x1daa016c48b08ba) (w 0x1bcc22589b1166e 0x2abc59484b31306 0xefc1d984b507ba 0x290c22c880b093e)) (q (w 0x122c086802d0dc6 0x1c015812f01e6 0xb600180150152 0x103439d81df0071) (w 0x24d201cc45b137e 0xefc4de8133155e 0x1d3422e85e10072 0x2641d984b1096a)))) (q (q (q (w 0x2ec1b880530396 0x4340148aeb0222 0x1c015812b0916 0x4bc00a82e90152) (w 0x88401680f30006 0x6c2068856800f 0x11741df81328053 0x13b4014845708b6)) (q (w 0x5405480070f0a 0xc00d848b021a 0x3dc04e40078056 0xa622e80f0802b) (w 0x4dc49a80450946 0x3cc245810d19ae 0x17401d402b800e 0x2f1c22c8a8715d6))) (q (q (w 0xb407b8b52805b 0x3cc1d2812d09b6 0x1052016c2210006 0xcc1d180398a12) (w 0xb409b8067015e 0xb6003800301e6 0x3541d184b109b1 0xe9409b80af0066)) (q (w 0x884003800301e6 0x1f7c189877e8077 0x135c26d862b001e 0xc341cc803b025a) (w 0x1c00180f3005a 0x136c00a86a6801f 0x560078003074a 0x13b429480290089))))))) (q (q (q (q (q (q (w 0x208400a8cd7026e 0x3cc245800f0f0a 0xdaa007c10b000e 0x1f7c3688aeb03aa) (w 0x1a9c1a484a101da 0x3cc1d2810d0de2 0x135c001812d000e 0xa6086821c802b)) (q (w 0x10d43ca85bd10b9 0x257c413802903aa 0xa667786c109a2 0x1c0148bbd15d5) (w 0xc00a80a9025a 0x804244868e8053 0x59c59c857b07e2 0x3cc1d280290192))) (q (q (w 0x5426b812d000e 0x18420380630006 0x560078015081a 0xa611084b10925) (w 0x1c00a80670071 0xedc201849e805b 0x12d41ed802a8077 0xa424f80f90766)) (q (w 0xcc01d802d0816 0x5409b8031015e 0x1c00180f3001e 0xec0858038801f) (w 0x1e00380f300ce 0x116400ac45d0a71 0xa626d8003031a 0xa2015c3330005)))) (q (q (q (w 0xac0e881991362 0x3c003815509b6 0x24c3fa40078006 0x116a014c0f3001f) (w 0xc00380730152 0xac52c80288057 0xe03980070006 0x572003c0a90199)) (q (w 0x1c4a014c10b0e76 0x8841de402b8442 0xc6110890e805b 0x42019c22110f1) (w 0x88400640118442 0xe61108ba8801b 0x135201dc22103d9 0x8845a940458442))) (q (q (w 0x15e110871a80a7 0xc7202cc2211949 0x88451740618442 0x19e110823880cb) (w 0x27a039c2210579 0x88402740758442 0x861108020809f 0x5d204cc22103e9)) (q (w 0x15a04ec3550282 0x8943c483971032 0x5a40f8409f8332 0x8a2051c01b17ee) (w 0xe72054c2650b62 0x1bc25380e90dce 0x11c04583c30b42 0x2bfa023c4bf0a0a))))) (q (q (q (q (w 0x5c46788565095a 0xc1e6406f8e6a 0x2c401c4003956e 0x2be049886e8073) (w 0x612058c10b018d 0x1b2c48e83850ab2 0x65c4a6806c816b 0x16611d805880db)) (q (w 0xefc1e8853119ad 0x33614883b08193 0xa12068c4ed0885 0x19841c1838103f2) (w 0x24c45840d38d96 0x6057800081ab 0x227206bc0af0cad 0x2bc36a40e9815e))) (q (q (w 0x3ce057865081e3 0x2eaa07cc0af09e9 0x2bc36640fd815e 0x4460578cd4821f) (w 0x13da096c0af05f1 0x2bc20c4133815e 0x4de0578156826b 0x712038c0af00e1)) (q (w 0x2bc0234139815e 0x2be00d8104808f 0x1fa082c01b066d 0x1c943ae400b8016) (w 0x20bc4168821103e 0x4f60df8a0c80ff 0x187a0a6cbbf15d5 0x2c40a2415583ce)))) (q (q (q (w 0x278407640b1824a 0xeac1d0803081db 0xb4c1f282448063 0x1bcc1c183850e8a) (w 0x60460141258d82 0x576154858a82af 0x3161c2813b0189 0x176c2ec82350249)) (q (w 0x4ee4df8aea824b 0x412091c0f30245 0x10cc57541058556 0x25340dc800e82bf) (w 0x24c4d8400f8696 0x9a4104806682cb 0x1394001406784ce 0xa608c802882cf))) (q (q (w 0x29457540f781ee 0x3e0cb800e82d3 0x116270804509c5 0x3f20b8c093115d) (w 0x344c204408b8116 0x52c00541778a5e 0x3e2005c1990056 0x2baa015c11d0992)) (q (w 0x11c45640f98522 0xd740f740478fe6 0x52e1ac81da823b 0x118407286e501d1) (w 0x1bac36f85110a2a 0x134426f8a230a5e 0x3a609f8aea81cb 0x20fa0bbc26b02ed)))))) (q (q (q (q (q (w 0x1daa06fc76b01be 0x60645882bb08ce 0x1ba0c2c0671805 0x5bc417406f86ba) (w 0x209440f87a3105a 0x20b4037882e82df 0x208441487dd103e 0x63e13680d2831b)) (q (w 0x55e0f381570309 0x145a0b3c16719ad 0x7044e04185835a 0x2435081b30156) (w 0x2baa004c3d10172 0x15442eb40b982ae 0x146424041578a9e 0x4cc09b419788be))) (q (q (w 0x4ce0cb831b0cb2 0x2efa09cc139026d 0x2a22031c9c100c6 0x4da0d6c54f0aa2) (w 0x65c14f80f109e2 0x69412a8800826f 0x12fc0458504834b 0x47c08d80d68117)) (q (w 0x21c0c141af8116 0xc240ad8066810f 0x4c609881e512ee 0x22d4678831f0f1d) (w 0x56e049883f06ba 0x6e62a985510c89 0x56e049815b10ad 0x1e0c04080c50b91)))) (q (q (q (w 0x24743378b210ebe 0x26c26640c58d96 0x2dc01041bb9362 0x26c404d82048043) (w 0xb941c2817b0d86 0x4543908629061a 0x14407581ba816f 0x10e401981a1016e)) (q (w 0x2ae42da83ed04d6 0x161c08587f7076e 0x56c0be802109ca 0x2224073876a8043) (w 0xe14360867f0dba 0x347c186808904d6 0xcc0b984ba8067 0x8422e8587155e))) (q (q (w 0x2c8441f403382b6 0x1bfc0f986cb04d6 0x139458188f9005a 0x8422e82bf0066) (w 0x860ad810b0d6e 0x1d408a86c50c51 0x8b41f6815d04d6 0xb6010815b0b0e)) (q (w 0xce4d8809b0a45 0xcc0bc814102a1 0x34b4012824b15d6 0xc440ee89510eb6) (w 0x13ec25c84bd0c52 0x19423f8119036a 0x1adc0858021005a 0x20ea010c15b0b0e))))) (q (q (q (q (w 0x1bc45740258206 0x1fcc0ad86150216 0xb641f88b11152 0xa8c02b40218042) (w 0x1d940664033827e 0x7a2028c13f1976 0xeec35c89a90602 0x14414e80330bd2)) (q (w 0x1194019c1d319ae 0x194019405188ba 0x84a019c8710ed6 0x31436086ff0d22) (w 0x51202bc0bd1642 0x1042e640658252 0x2ebc41c40418282 0xf04279841b0d82))) (q (q (w 0x25422283a90cfe 0x4240208183136a 0x68402b827f0506 0x14401980bd0102) (w 0x74c41f817d0f1e 0x1e3a019c4c702b6 0x10645487f30266 0x75c09180fd0271)) (q (w 0x60c4fd80e3028e 0x1b0433f88f50392 0x65c0208b1f129e 0x9cc13680d30dfe) (w 0x2bac04682150d2e 0x16c06180650066 0x1fcc45682ef098e 0x20fc1ae88891152)))) (q (q (q (w 0x8408588af0e76 0x14d4015403382b6 0x139c0cb80e101e2 0x1cfc37084e509d2) (w 0xdbc07286c10de6 0x335c02383c319de 0x1fcc45488890066 0x56c010883f115a)) (q (w 0x2c7c2bb862c8043 0xae1ae85370e6a 0x1e3a010c0210059 0x8441f8827023a) (w 0x4942b240218126 0x1ff2016ccef0e3e 0xce0d381ab0a82 0x35f2020c3fb0885))) (q (q (w 0x15bc3b584251ac2 0x72405e8aeb008f 0x1461b7868707f2 0x146028801b007d) (w 0x33bc04586f3026d 0x22d444488a90fe6 0x21a02bc83f00a2 0x22a409b81af01fa)) (q (w 0x33bc37988b50fe6 0x222408f836f0d0e 0x209c41f805700a2 0x612028c0930036) (w 0x81c29740578366 0x209a02dc0c9097e 0x2baa032c0930036 0x1fd401c841d01fe)))))))) (q (q (q (q (q (q (w 0x25a40ce83fd00ba 0x117401d8a8302e2 0x14bc38a810d0216 0x24c03284d300b6) (w 0x16a01cc00309ca 0x14466b81210a16 0x14401c809300ca 0xc201cc093107e)) (q (w 0x330c17b4031874e 0xee10681d504d6 0x22c43f988a900e1 0x24c575817100ca) (w 0xcf41ff85a280a3 0x4441688539142e 0x33bc39f86f30db6 0x16dc45484d30e2a))) (q (q (w 0x11c4e488b480b7 0x76425f807b003e 0x11b402d80fd023e 0x22b445887f30b6e) (w 0x1440b881470126 0xdbc3438cef0e3e 0xe403284d10e12 0x285c39c8090803f)) (q (w 0x406b86690222 0x12c02485a28003 0x16dc23688a90002 0x1c54677871f0de6) (w 0xdbc343818309a6 0x46c12781710066 0x22b44588505023e 0x194028801f0126)))) (q (q (q (w 0xfa000c10b0072 0x8a200fc01b0126 0xc344d687270406 0x99413381cd05ee) (w 0x13444af84bf00ee 0x400f80390536 0x96c456401f80ca 0xbd2019c17f0126)) (q (w 0x1a1c10a80330126 0xfe575803906de 0x1b3c28281130ea5 0x2bac1b78687007e) (w 0x1a1c2c484ce807f 0xe410a803306de 0x1c5c2da814e808f 0x854019804708f6))) (q (q (w 0x112019c2ab0072 0x22b44448563077e 0x1a8c118828b03fa 0x21409683c50126) (w 0xbc40868cd700ee 0x14143a181830352 0xcc1fb807902ea 0x1a1c384803f017a)) (q (w 0x173c1bd836f09a2 0x19457582150072 0x42c0008171003e 0x3cc333400198de) (w 0xa64054401f811e 0x461e4033814a 0xfe0a08b3b0073 0x298440c82e300c1))))) (q (q (q (q (w 0x2bac0af80a50066 0x11600087ca8067 0x1534246822f1669 0x73c02582d70b46) (w 0x24cc1e2801d003e 0xd54663803b04d6 0x5d40d482b70572 0x43441f821507ee)) (q (w 0x24c0198045084e 0x1ac44c3843d0002 0x134c38a86550cc2 0x42c0b8803f017a) (w 0x288c0c38166803b 0x2fd200fc36f12b2 0x255405980ef01da 0x834060825a8067))) (q (q (w 0xf40b3403b842a 0x1dac458847108ce 0x82c02f8032807f 0xc34698404792aa) (w 0x9ac03b83970326 0x75441f820d13f6 0x6c0238aeb115a 0x5c432a86b1130e)) (q (w 0x290c4d88014808f 0x1e4aa8033000e 0x744271812700ad 0x58c2bd80cb0962) (w 0x5600d800307a2 0xce1b789590301 0x45c54082370fe9 0x26c422e82f3044a)))) (q (q (q (w 0x143445a801f03f6 0xe5200fccd70066 0x1dc1358191013a 0x19544c389fb078a) (w 0x5400f4033842a 0xe40858047000e 0xfa00ac01d0126 0x1d200fc36f12b2)) (q (w 0x4041bf858701f6 0x11c00a8007003e 0x7404980390216 0x6b40a9400780ca) (w 0x139c2318a170786 0x13ac2bf401589d2 0x26c44a687f4803b 0x22d42758040803f))) (q (q (w 0x3ec4218074807f 0xe5a020c37f0b0e 0x11e00d829b127a 0x11c3c480590729) (w 0x16540db40478536 0x160430b810f1282 0x15fc14f8a170b6e 0x1f1c3ea87d90562)) (q (w 0x25643e687bb0f82 0x33bc39f871f06de 0x12e00785728093 0xdbc4ac8a171362) (w 0xfc66b88891162 0x41b7804912b2 0xbc07a400182e2 0x13941f1800b003e)))))) (w 0x3c470852f0a72 0xb99fe 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74962256307224562814689466),(1,127008090284239),(2,136903090692231),(3,932351788447121568),(4,579425761895389517356815802543),(5,41377089686917227437190683627430863005),(6,98967590600843),(7,118208171581585),(8,98967590600851),(10,7464798344880947003146503226843215),(11,4169432583403486060591),(12,62128581517371),(13,1581239),(14,66528037494863),(16,927847088837369887),(17,72845455409661261185933454),(18,1080977172749492282),(19,1499200),(20,1121522765348356274),(21,792356888744416792031225454651),(22,297139765346391501691985199138),(24,136355549864131),(25,58336574470640613319893030),(27,62126769504303),(28,12953534622),(29,747748126294438480562763456529),(30,193528676933712),(32,1121528813870129312),(33,1116994966531817529),(34,119859720962206),(35,72846267003346260795326623),(37,106394622693050857404227741),(38,1080969475833340048),(39,1085494516138827951),(41,1085484072456282306),(49,579425761341856577561457639566),(51,833264898855452814),(52,1117024662808625240),(53,4169360520860639100975),(54,968374535870193809),(55,36271944034539673672441890),(57,70729023460508926341406892),(58,9187564043223227007144),(62,1121528813869965393),(63,594281948101817481658681131062),(65,1072111387911765729568161652753),(73,219),(75,9150670556728565178543),(76,810745251450986635),(77,105565599793213),(79,596757828217281727059444621469),(81,616566985978696676300192800902),(87,9150458859502760444038),(88,1035946124077424787),(90,130872677081342682534764566),(92,1040432129304018990),(93,1085468127255666827),(95,74962256289203558644457519),(99,1053960524197716115),(104,193519885615129),(106,1966192),(108,136355549855927),(109,118761685508243),(110,579424551788798115483334361226),(111,981886983012753473),(116,1121528812326428718),(123,1121522765482598578),(124,132503030833198),(130,74962293016047530238247057),(131,136904768495797),(133,235),(152,968374536943812743),(154,1837523629521952844),(157,1044962120432017454),(158,72846414577304898322636956),(161,136903694753973),(164,1040432130981879955),(165,27586980878749665626088987342541916282733447168034),(166,8633913987295756763182),(170,9187564043223428407471),(171,202317723639856),(172,114363102224523),(173,16644571322),(176,8634004010904221769771),(178,1278045),(180,113809185431598),(181,1859763),(182,8892118864733064626318),(183,72544183180948036587323446),(184,1917034),(187,1085434036555808817),(196,1085494517749522601),(197,119859652796471),(198,72544183117897641803841590),(199,8782530966036288813392776984387626),(202,14295916691),(207,12282388627),(210,11142914320168420458531),(216,873796743799586950),(220,25502195772),(225,101167351980179),(233,9187564044875044675765),(237,411078048925822023393198867443441444667426),(239,1121520566660423861),(241,9150670554525783621741),(245,120411020517526),(253,8120885328),(255,788217356501565579),(262,91277847448039477437923375),(264,864795044787683505),(267,8855432564711244300430),(268,932341891634405515),(273,13893132430),(277,14362574928),(278,1121528813870252205),(296,62129386946608),(338,1121502421430042769),(342,119860593033308),(349,136354072305751),(356,837769598330101906),(372,187),(395,1085496166949920910),(401,13960339651),(419,131956026753116),(439,428),(440,1085463729074856075),(447,1121528811319795872),(472,75264524556531677361733805),(528,62126769528879),(529,226506979254320),(571,1121528813870399654),(617,416),(641,106114483200145),(643,117660227149882),(646,1085496168560468137),(655,1085473625417687185),(661,4362559536),(663,720976),(668,753744),(693,62126769537071),(697,1585403422907678864),(700,720925),(703,7584022607),(715,1117020816129196200),(716,1121528812863496361),(722,1116971876250738704),(751,986375740105826446),(798,117658348609675),(807,8486466158039661658246),(810,432),(822,208914457518109),(830,96768164479022),(853,4362534960),(857,3350841),(869,3547457),(880,3514703),(896,927808048926826553),(904,199018785882147),(906,3416427),(913,837768498281513018),(925,15705358563),(928,3416445),(930,193521630511183),(932,1657386792460492817),(1018,119856566452358),(1033,8523413693231168536710),(1049,7158124910807975280774),(1126,136354877718617),(1136,131955220938833),(1140,113812541137055),(1158,136349911556124),(1167,11142297321521979711530),(1178,16644751449),(1194,932341340871843994),(1196,3514721),(1208,7932924197847889428614),(1210,1035947773276839975),(1219,3547439),(1223,1040432131183337622),(1228,932341891634380959),(1240,14631010397),(1248,1040432130981970062),(1251,15503745190),(1263,3481969),(1265,131955691233424),(1284,96768768532615),(1291,193521630543951),(1297,753752),(1308,1572928),(1391,1085473625686147217),(1397,1425454),(1423,175926223003704),(1424,175926223003696),(1428,16643727447),(1463,117661569327182),(1489,6752183951195412414550),(1490,1711427238203187229),(1501,1490998),(1520,96768768655499),(1530,8633913992245169840270),(1538,1080977172481056822),(1566,1294366),(1571,58639691477383589835980938),(1591,1523770),(1609,1040432681274720431),(1616,1121521114201645228),(1638,1441214007528095791),(1643,1753174),(1645,8523413693231168536719),(1655,413),(1660,16644751440),(1662,7583539217),(1663,1121502422235340957),(1685,1080962878159519856),(1702,136351924822074),(1709,113260167405646),(1717,126450683027543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x34aa00fc9b1068d 0x238423182a50a06 0x33fc0058cd7007a 0xdbc4ac8889003e) (w 0x1c0498001008a 0x4142b940018216 0xe41b789590096 0x7e4ba80328017)) (q (w 0x27c19a8aeb0312 0xaac28f845d05c6 0x20fc2b9803d15be 0x5c400d836f12b2) (w 0xaec511402f99ae 0x2c01789b119ae 0x7c41f400b8072 0xdfc020804715d6))) (q (q (w 0x401c80930016 0x1c00d810b02e2 0x1e04988708003 0xc46640018002) (w 0x16dc336400389ca 0x1d7c67e87a48017 0x24c3d7401f9092 0x33bc39f800a805f)) (q (w 0x66400f80d5005e 0x5c400080390336 0x2cc0b6400b8216 0xbe14d8998803f) (w 0x6c14d80b30045 0x16940bb87768047 0x14bc10a803b123e 0x165a019c655130e)))) (q (q (q (w 0x2cc04b813d062e 0x13ec270403d8536 0x14c50480350456 0xbc01180a308ba) (w 0x66414d88e9003e 0x1e946a68578803f 0x146c0f18ba48047 0xcc135890d027a)) (q (w 0x1cfc32a8987041a 0x15e2011c02319de 0x2bac01187b1119a 0x66c0058171007a) (w 0x42c00080390332 0xec416480f68047 0x141c39180db0542 0x13942cc81430036))) (q (q (w 0x1dac01d88ac805f 0x14e422e8323005e 0x7c4d88aeb1446 0x19544c380230126) (w 0x6640cd800b02e2 0x7e08580010072 0x8e04989b10559 0x7c01c819b0332)) (q (w 0xc49a401f8002 0xc0b28a228007 0xe40cc801f0aba 0x1f429c40038002) (w 0x24c08389b100ea 0x2c28680030b0e 0xe40cc810b003e 0x6640cd80230002))))) (q (q (q (q (w 0x2baa000c0010072 0x9a45754003815a 0x7e0f38aea8017 0x2baa011c0a715d5) (w 0x2ac575402f8142 0xd60598aea8067 0x2baa01cc21b15d5 0x2f84575403b9066)) (q (w 0xfe6238aea807b 0x2baa020c9c115d5 0xdc457540458176 0x1264aa8aea808f) (w 0x2baa025c98f15d5 0x324c575405180e6 0x16606e8aea80af 0x2baa027c04f15d5))) (q (q (w 0x864575405b8132 0x17e0ff8aea80bb 0x2baa030cbf515d5 0x5245754065816a) (w 0x1ce0aa8aea80e3 0x2baa033c06715d5 0x24575406380c6 0x1d60988aea8013)) (q (w 0x600d80011775 0x74429401b90ae 0x224a00ec86510c2 0x69c0d240778842) (w 0x1ee0008a3880f3 0x56a03ec0f90761 0x24c0c540818002 0x33bc3608b1f0002)))) (q (q (q (w 0x209c042c07b18de 0x37c45840878126 0x174028408982d2 0x22bc3a4876a80bb) (w 0x215c59086c713be 0x16c41f88b10002 0x31c01d805d04d6 0x1404981df0446)) (q (w 0x21c040810b0e76 0x1bc1ae81b88077 0x1c543888cef0e7e 0x6c45788b109a6) (w 0xec32783fd107e 0x1430a810b0126 0x1fd201dc081010e 0x22400d40338066))) (q (q (w 0x1fa01dc03b0126 0x20bc000875d08e2 0x18540c6405b810a 0x214040810b0002) (w 0x2e431e814c80ff 0x7c08580930012 0x1952004c03b00fe 0x12c186810d00ca)) (q (w 0x1f2c019819f00ae 0x24c01380050012 0xec03f8081003e 0x42410881788013) (w 0x278c02682170346 0x1240ac8055019e 0x2c33e814d00c6 0x2401a807100c2)))))) (q (q (q (q (q (w 0xec03f801f0216 0x5ac02b40098002 0x3407c805c8017 0xa2006c009008a) (w 0x3a40084027832a 0x67c013805300fa 0x42c04981d30026 0x24c0e9800d0fea)) (q (w 0x2404080050216 0x113c1164005810e 0x11dc650813b00ce 0x13c040858700e6) (w 0x240438005003e 0x261c1ab814a800b 0x9ec32a856b006e 0x14ac0dc818e8013))) (q (q (w 0x22bc3a0821506ba 0x6c006c4d30caa 0x140858093010a 0x8403d400598de) (w 0x4661e8001000a 0x21402d800f02dd 0x35aa007c011000a 0x1bcc2978b6f002a)) (q (w 0xdbc3708cef0e3e 0x22242ef8d5a8027 0x944708019005e 0x56008800508c6) (w 0x6600281611075 0x1b244ac8a171111 0x44d8809b199a 0x1acc190401b800a)))) (q (q (q (w 0x34401681350afa 0x108c231857f04a2 0x55c01b856b05a6 0x8613d8cef0e3e) (w 0x1d2007c10b001d 0x139429740258006 0x4bc03d81eb002a 0x25c2013c011001e)) (q (w 0x14e44d8805f004a 0x4bc03d8027002a 0x96008800f0162 0x2e400180231745) (w 0x3c097802500e2 0x1ba007c011098e 0x20b40fd88290fba 0x21440f8c050216))) (q (q (w 0x3c66b807b000a 0x1c02013c0d9004b 0xa635580690afe 0x2e4025816b19b5) (w 0x9ac014402d803e 0x4ac0578b29007a 0x7c0388031005a 0x1ec0088005004e)) (q (w 0x9e012800f19ae 0x344272802b0f05 0x1b04379852f0026 0x335c03d8cef002a) (w 0x4e0078027000a 0x12c00180230361 0x328400540038172 0x16401180410072))))) (q (q (q (q (w 0x42c001812b1026 0x4c00f8071138e 0x140078025004e 0x20c03b40038022) (w 0x1b43b58c6f0caa 0x24c002812f0036 0x1ec13d8011010e 0x400e400b8006)) (q (w 0x118c67c4001800a 0x140018001017e 0x20ea000c00b19ae 0x82007c00500ee) (w 0x19544ac898700f2 0x3c009c08506de 0x335c000861500f6 0x20ea000c0030016))) (q (q (w 0x22007c0050842 0x1fac41d80850032 0x157408580051116 0x42c0fd88d2800b) (w 0xb4c1ac81db042a 0x1b2c4c38ccd00f2 0x5c02186ff0a9e 0x118c594806b0e8a)) (q (w 0x42ae8085000a 0x1ec13d800b19ae 0x3c03d40018006 0x185400940058006) (w 0x335c03d8001000a 0x606a80030016 0x1440e18047007d 0x14ac58f826b061a)))) (q (w 0x42c04981d300f6 0x1b0400080870022 0x6637808119de 0x42c042800d18dd) (w 0x1c000809300f6 0x5d2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h31 h45 h48 h55 h57 h59 h62 h76 h112 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4009,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R Z1877 u45 45),Z2965⟩,⟨⟨Z309,(R Z4098 u57 57),Z309,Z309⟩,Z1197,(R Z2058 u112 112),Z3462⟩,⟨Z472,Z1381,(R (R Z2272 u76 76) u112 112),Z3765⟩,⟨(R (R Z747 u16 16) u31 31),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2665,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,(R u34 Z1918 34),Z3111⟩,⟨⟨Z334,Z4119,Z334,Z334⟩,Z1223,Z2114,Z3543⟩,⟨Z531,Z1418,(R (R Z2376 u112 112) u126 126),Z3827⟩,⟨(R (R Z828 u76 76) u112 112),(R u98 (R u65 Z1689 65) 98),(R (R Z2722 u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨Z194,Z4057,Z194,Z194⟩,(R u82 Z1113 82),Z1965,(R u62 Z3197 62)⟩,⟨⟨Z363,(R Z4148 u57 57),Z363,Z363⟩,Z1265,(R u98 Z2161 98),Z3614⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),Z2488,Z3874⟩,⟨(R u82 Z907 82),Z1752,Z2782,Z3965⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4075,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1176 u95 95),(R u48 Z2016 48),Z3339⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3686⟩,⟨Z669,(R u62 Z1509 62),(R (R Z2616 u55 55) u59 59),Z3903⟩,⟨Z951,(R u34 Z1801 34),Z2904,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1007 82),Z1887,Z2994⟩,⟨⟨Z317,(R Z4104 u45 45),Z317,Z317⟩,Z1205,(R Z2063 u112 112),Z3467⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1392 u95 95) u123 123),(R u125 Z2319 125),Z3787⟩,⟨Z751,Z1644,Z2679,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1074,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z341,(R Z4125 u45 45),Z341,Z341⟩,Z1227,(R u34 Z2128 34),Z3574⟩,⟨Z554,Z1427,(R u63 (R u48 Z2388 48) 63),Z3831⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),(R u125 Z2735 125),Z3948⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4061,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R Z1984 u55 55),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z388,Z4154,Z388,Z388⟩,Z1282,Z2179,Z3618⟩,⟨Z645,(R u125 Z1482 125),Z2538,Z3882⟩,⟨(R u82 Z914 82),Z1778,(R Z2801 u126 126),Z3970⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4080,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1181 u95 95) u119 119),(R u48 Z2025 48),Z3385⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),(R u48 Z2228 48),Z3716⟩,⟨(R Z695 u16 16),(R u62 Z1516 62),Z2630,Z3907⟩,⟨Z962,(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4024 u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),Z1900,(R Z3016 u126 126)⟩,⟨⟨Z323,Z4109,Z323,Z323⟩,Z1212,Z2093,Z3498⟩,⟨Z517,Z1397,(R Z2324 u111 111),Z3800⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1654 u95 95) u128 128),Z2690,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4047 u57 57),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),(R u98 Z1943 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z345,(R Z4129 u45 45),Z345,Z345⟩,Z1231,(R u98 Z2145 98),Z3579⟩,⟨Z558,(R Z1441 u76 76),(R u63 Z2401 63),Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),(R u125 Z2746 125),Z3955⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4066,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1132,Z1997,Z3319⟩,⟨⟨Z400,(R Z4159 u57 57),Z400,Z400⟩,(R u18 Z1297 18),(R Z2195 u59 59),Z3633⟩,⟨Z651,(R u125 Z1492 125),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨Z926,Z1789,Z2875,Z3975⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4084 u45 45),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1186,(R u48 Z2031 48),Z3424⟩,⟨(R u65 Z446 65),Z1355,(R u48 Z2235 48),Z3756⟩,⟨Z718,Z1532,(R Z2644 u123 123),Z3913⟩,⟨Z967,(R u98 Z1837 98),(R u125 Z2945 125),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4030,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1051,(R u34 Z1906 34),Z3091⟩,⟨⟨Z330,(R Z4114 u45 45),Z330,Z330⟩,Z1216,Z2102,Z3538⟩,⟨Z522,Z1404,(R u62 (R u48 Z2343 48) 62),Z3806⟩,⟨Z806,(R u34 (R u1 Z1663 1) 34),Z2699,(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z146,Z4052,Z146,Z146⟩,(R u82 Z1103 82),(R u98 Z1950 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z349,Z4144,Z349,Z349⟩,Z1247,(R u98 Z2154 98),Z3594⟩,⟨Z564,(R Z1446 u76 76),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3864⟩,⟨(R u82 Z901 82),(R u98 Z1740 98),(R u62 Z2762 62),Z3959⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4071,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),Z3328⟩,⟨⟨Z405,(R Z4165 u57 57),Z405,Z405⟩,(R u18 Z1306 18),Z2205,Z3661⟩,⟨Z657,Z1502,(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨Z937,Z1794,(R (R Z2883 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨Z303,Z4094,Z303,Z303⟩,Z1190,Z2044,Z3452⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),(R u48 Z2242 48),Z3761⟩,⟨Z722,(R Z1551 u126 126),Z2652,(R Z3918 u76 76)⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),(R u125 Z2956 125),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4010,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),Z1880,(R u62 Z2977 62)⟩,⟨⟨Z310,Z4099,Z310,Z310⟩,Z1199,(R Z2059 u112 112),Z3463⟩,⟨Z491,(R (R Z1389 u95 95) u123 123),(R (R Z2274 u76 76) u112 112),Z3773⟩,⟨(R (R Z748 u16 16) u31 31),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2671,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4037,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1065,(R u34 Z1922 34),Z3113⟩,⟨⟨Z335,Z4120,Z335,Z335⟩,Z1224,Z2115,Z3545⟩,⟨Z536,Z1421,(R (R Z2378 u112 112) u126 126),Z3828⟩,⟨(R (R Z829 u76 76) u112 112),(R u98 (R u65 Z1692 65) 98),(R (R Z2724 u55 55) u61 61),Z3944⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4058,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1114 82),(R Z1979 u55 55),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4149,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1273,(R u98 Z2163 98),Z3615⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),(R Z2512 u57 57),Z3875⟩,⟨(R u82 Z909 82),Z1763,Z2783,Z3966⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4076 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2019 48),Z3341⟩,⟨(R u1 Z420 1),(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3688⟩,⟨Z670,(R u62 Z1510 62),(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨Z952,(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),Z1892,Z2995⟩,⟨⟨Z318,Z4106,Z318,Z318⟩,Z1208,Z2064,Z3488⟩,⟨(R (R Z511 u66 66) u76 76),(R (R Z1393 u95 95) u123 123),Z2320,Z3789⟩,⟨Z752,Z1646,Z2680,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z342,(R Z4126 u45 45),Z342,Z342⟩,Z1228,(R u34 Z2131 34),Z3575⟩,⟨Z555,Z1429,(R u63 (R u48 Z2390 48) 63),Z3832⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1730 98),Z2736,Z3949⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4062 u57 57),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),Z1985,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z395,(R Z4155 u57 57),Z395,Z395⟩,Z1286,(R Z2191 u59 59),Z3619⟩,⟨Z646,(R u125 Z1483 125),Z2539,Z3883⟩,⟨(R u82 (R Z916 u66 66) 82),Z1779,(R Z2804 u126 126),(R Z3971 u45 45)⟩⟩,⟨⟨⟨Z276,Z4081,Z276,Z276⟩,Z1182,(R u48 Z2026 48),Z3390⟩,⟨(R u65 Z437 65),(R u82 Z1334 82),(R u48 Z2229 48),Z3719⟩,⟨Z700,(R u62 Z1519 62),Z2636,(R Z3908 u45 45)⟩,⟨Z963,(R u98 Z1828 98),(R Z2911 u128 128),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,Z1901,(R Z3017 u126 126)⟩,⟨⟨Z326,Z4110,Z326,Z326⟩,Z1213,Z2094,Z3500⟩,⟨Z518,Z1400,Z2329,Z3801⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1655 u95 95) u128 128),Z2691,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1089 18),(R u98 Z1944 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z346,(R (R Z4130 u45 45) u57 57),Z346,Z346⟩,Z1234,(R u98 Z2148 98),Z3587⟩,⟨(R Z559 u76 76),(R Z1443 u76 76),(R u63 Z2402 63),Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),(R Z2749 u119 119),Z3956⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4067,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1135,(R (R Z2005 u111 111) u119 119),Z3321⟩,⟨⟨Z402,Z4160,Z402,Z402⟩,(R u18 Z1299 18),(R Z2196 u59 59),Z3639⟩,⟨Z652,(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),(R Z3895 u76 76)⟩,⟨Z934,Z1790,Z2878,Z3976⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4090,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1187,Z2040,Z3434⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u59 59),(R u48 Z2236 48),Z3758⟩,⟨Z719,Z1538,(R (R Z2645 u119 119) u123 123),Z3914⟩,⟨Z969,(R u98 Z1838 98),Z2946,(R Z3997 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4031 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1052,(R u34 Z1910 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z331,Z4116,Z331,Z331⟩,Z1217,Z2103,Z3539⟩,⟨Z524,Z1406,(R u62 (R u48 Z2345 48) 62),Z3809⟩,⟨Z811,(R u34 (R u1 Z1666 1) 34),Z2700,(R (R Z3937 u57 57) u76 76)⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,(R u82 Z1107 82),Z1955,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z352,Z4145,Z352,Z352⟩,(R Z1259 u57 57),(R u98 Z2157 98),Z3595⟩,⟨Z573,Z1447,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3866⟩,⟨(R u82 Z902 82),(R u98 Z1742 98),(R u62 Z2767 62),Z3961⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4072,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),Z3333⟩,⟨Z406,(R u82 Z1316 82),Z2211,Z3670⟩,⟨Z658,Z1503,(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨Z941,Z1795,(R (R Z2884 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨Z305,Z4095,Z305,Z305⟩,Z1191,Z2047,Z3456⟩,⟨Z455,Z1369,Z2252,Z3762⟩,⟨Z723,Z1606,Z2653,(R Z3919 u76 76)⟩,⟨(R u18 Z982 18),Z1850,(R u125 Z2957 125),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4011 u57 57),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),Z1881,(R u62 Z2978 62)⟩,⟨⟨Z314,Z4100,Z314,Z314⟩,Z1200,(R Z2061 u112 112),Z3464⟩,⟨Z504,(R (R Z1390 u95 95) u123 123),(R (R Z2275 u76 76) u112 112),Z3784⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2673,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4038,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1070,(R u34 Z1924 34),Z3117⟩,⟨⟨Z336,(R Z4121 u57 57),Z336,Z336⟩,Z1225,Z2117,Z3553⟩,⟨Z550,Z1424,(R (R Z2379 u112 112) u126 126),Z3829⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1694 65) 98),(R (R Z2726 u55 55) u61 61),Z3945⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4059,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1115 82),(R Z1982 u55 55),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4150,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1274,Z2166,Z3616⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),Z2525,Z3880⟩,⟨(R u82 Z910 82),Z1768,Z2795,Z3968⟩⟩,⟨⟨⟨Z244,Z4077,Z244,Z244⟩,(R (R Z1179 u95 95) u119 119),(R u48 Z2020 48),Z3375⟩,⟨(R u1 Z421 1),(R u82 Z1328 82),Z2223,Z3697⟩,⟨Z690,(R u62 Z1513 62),(R (R Z2620 u55 55) u59 59),Z3905⟩,⟨Z960,(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4019,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1010 82),Z1893,Z3007⟩,⟨⟨Z320,Z4107,Z320,Z320⟩,Z1210,(R (R Z2089 u45 45) u57 57),Z3495⟩,⟨Z512,Z1394,(R u125 Z2321 125),Z3792⟩,⟨Z755,Z1649,Z2681,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),(R u98 Z1938 98),(R Z3121 u123 123)⟩,⟨⟨Z343,(R Z4127 u45 45),Z343,Z343⟩,Z1229,(R u34 Z2134 34),Z3577⟩,⟨Z556,Z1433,(R u63 (R u48 Z2392 48) 63),Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1731 98),(R u125 Z2743 125),Z3950⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4063,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,Z1988,Z3317⟩,⟨⟨Z398,Z4156,Z398,Z398⟩,Z1288,Z2192,Z3620⟩,⟨Z647,Z1490,(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z917,Z1780,(R Z2805 u126 126),Z3973⟩⟩,⟨⟨⟨Z277,Z4082,Z277,Z277⟩,Z1184,(R u48 Z2028 48),Z3397⟩,⟨(R u65 Z440 65),Z1337,(R u48 Z2230 48),Z3722⟩,⟨Z711,Z1527,(R (R Z2641 u119 119) u123 123),Z3911⟩,⟨Z964,(R u98 Z1829 98),(R u125 Z2943 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4028,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1038,Z1903,Z3071⟩,⟨⟨Z328,(R Z4111 u57 57),Z328,Z328⟩,Z1214,Z2096,Z3517⟩,⟨Z519,Z1401,(R u62 (R u48 Z2341 48) 62),Z3803⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),Z2696,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),(R u98 Z1948 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z347,(R Z4131 u45 45),Z347,Z347⟩,Z1235,(R u98 Z2151 98),Z3589⟩,⟨(R Z560 u76 76),(R Z1444 u76 76),(R u48 Z2446 48),Z3860⟩,⟨(R u18 Z894 18),(R u98 Z1737 98),Z2753,Z3957⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4068,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2006 u111 111),Z3325⟩,⟨⟨Z403,(R Z4162 u57 57),Z403,Z403⟩,(R u18 Z1303 18),Z2198,Z3641⟩,⟨Z653,Z1500,(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨Z935,Z1791,(R (R Z2880 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4091,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1188,Z2041,Z3437⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),(R u48 Z2240 48),Z3759⟩,⟨Z720,Z1540,(R (R Z2646 u119 119) u123 123),(R Z3915 u57 57)⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),Z2948,(R Z3998 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4032,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1053,(R u34 Z1911 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z332,Z4117,Z332,Z332⟩,Z1218,Z2106,Z3540⟩,⟨Z525,Z1407,Z2362,Z3816⟩,⟨Z817,(R u34 (R u1 Z1668 1) 34),Z2707,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4054,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u82 Z1108 82),Z1958,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,Z1262,(R u98 Z2158 98),Z3596⟩,⟨(R Z588 u16 16),Z1455,(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3868⟩,⟨(R u82 Z903 82),(R u98 (R Z1745 u66 66) 98),(R u62 Z2768 62),Z3962⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4073,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1156,Z2011,Z3335⟩,⟨(R u1 Z408 1),(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3680⟩,⟨Z659,(R u62 Z1504 62),Z2594,Z3901⟩,⟨Z948,Z1796,Z2897,Z3983⟩⟩,⟨⟨⟨Z306,Z4096,Z306,Z306⟩,Z1192,Z2053,Z3458⟩,⟨Z459,Z1370,Z2257,Z3763⟩,⟨Z724,Z1617,Z2654,(R Z3920 u76 76)⟩,⟨(R u18 Z983 18),Z1852,Z2958,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4012 u57 57),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),Z1882,(R Z2989 u57 57)⟩,⟨⟨Z315,Z4103,Z315,Z315⟩,Z1202,(R Z2062 u112 112),Z3465⟩,⟨(R (R Z506 u66 66) u76 76),(R Z1391 u123 123),(R u125 Z2308 125),Z3786⟩,⟨(R Z750 u31 31),Z1643,Z2678,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4040 u45 45),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1071,(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z340,Z4122,Z340,Z340⟩,Z1226,(R u34 Z2119 34),Z3572⟩,⟨Z551,Z1425,(R (R Z2381 u112 112) u126 126),Z3830⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1695 65) 98),(R u125 Z2731 125),Z3946⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4060,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),(R Z1983 u55 55),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z387,Z4153,Z387,Z387⟩,Z1277,Z2170,Z3617⟩,⟨Z632,(R u125 Z1480 125),Z2537,Z3881⟩,⟨(R u82 Z912 82),Z1777,(R Z2800 u126 126),Z3969⟩⟩,⟨⟨⟨Z249,Z4079,Z249,Z249⟩,(R (R Z1180 u95 95) u119 119),Z2021,Z3384⟩,⟨(R u1 Z423 1),(R u82 Z1329 82),(R u48 Z2224 48),Z3706⟩,⟨(R Z694 u16 16),(R u62 Z1515 62),Z2624,Z3906⟩,⟨Z961,(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4021,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1011 82),Z1894,(R Z3013 u126 126)⟩,⟨⟨Z322,Z4108,Z322,Z322⟩,Z1211,Z2091,Z3496⟩,⟨Z513,Z1395,(R u125 Z2322 125),Z3799⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1653 u95 95),Z2682,(R (R Z3930 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z344,(R Z4128 u45 45),Z344,Z344⟩,Z1230,(R u34 Z2137 34),Z3578⟩,⟨Z557,Z1438,(R u63 Z2399 63),Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1732 98),(R u125 Z2744 125),(R Z3951 u45 45)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4065,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,Z1991,Z3318⟩,⟨⟨Z399,Z4158,Z399,Z399⟩,(R u18 Z1290 18),(R Z2193 u59 59),Z3632⟩,⟨Z648,(R u125 Z1491 125),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨Z922,Z1781,Z2859,Z3974⟩⟩,⟨⟨⟨Z281,(R Z4083 u45 45),Z281,Z281⟩,Z1185,(R u48 Z2029 48),Z3399⟩,⟨(R u65 Z443 65),Z1341,Z2233,Z3724⟩,⟨Z712,Z1528,(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨Z966,(R u98 Z1836 98),(R u125 Z2944 125),Z3995⟩⟩⟩,⟨⟨⟨⟨Z88,Z4029,Z88,Z88⟩,Z1048,Z1905,Z3085⟩,⟨⟨Z329,Z4112,Z329,Z329⟩,Z1215,Z2100,Z3536⟩,⟨Z520,Z1402,(R u48 Z2342 48),Z3805⟩,⟨Z805,(R (R Z1657 u95 95) u128 128),Z2697,(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z139,Z4051,Z139,Z139⟩,(R u18 Z1095 18),(R u98 Z1949 98),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z348,Z4142,Z348,Z348⟩,Z1236,(R u98 Z2152 98),Z3591⟩,⟨(R Z562 u76 76),(R Z1445 u76 76),(R (R u48 Z2456 48) u64 64),Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R u62 Z2755 62),(R Z3958 u57 57)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4069 u45 45),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),Z3327⟩,⟨⟨Z404,Z4163,Z404,Z404⟩,(R u18 Z1305 18),Z2200,Z3644⟩,⟨Z656,Z1501,(R u98 (R u82 Z2583 82) 98),Z3897⟩,⟨Z936,Z1792,(R (R Z2881 u55 55) u64 64),(R Z3978 u57 57)⟩⟩,⟨⟨⟨Z300,Z4092,Z300,Z300⟩,Z1189,Z2043,Z3439⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),(R u48 Z2241 48),Z3760⟩,⟨Z721,(R Z1548 u126 126),Z2647,Z3916⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),(R u125 Z2955 125),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4034,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1059,(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z333,Z4118,Z333,Z333⟩,Z1222,Z2112,Z3542⟩,⟨Z529,Z1413,Z2364,Z3826⟩,⟨(R (R Z825 u76 76) u112 112),(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3940⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4055 u45 45),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1109 82),Z1959,(R u62 Z3196 62)⟩,⟨⟨Z359,(R Z4147 u57 57),Z359,Z359⟩,Z1264,(R u98 Z2160 98),Z3613⟩,⟨(R Z590 u16 16),(R (R Z1469 u31 31) u61 61),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3873⟩,⟨(R u82 Z906 82),Z1746,Z2776,Z3963⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4074,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,(R u48 Z2013 48),Z3337⟩,⟨(R u1 Z411 1),(R u82 Z1322 82),(R (R Z2219 u111 111) u123 123),Z3684⟩,⟨Z660,(R u62 Z1507 62),(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨Z950,(R u34 Z1800 34),Z2901,Z3984⟩⟩,⟨⟨⟨Z308,(R Z4097 u57 57),Z308,Z308⟩,Z1196,Z2056,Z3460⟩,⟨Z460,Z1375,(R (R Z2271 u76 76) u112 112),Z3764⟩,⟨Z735,(R (R Z1628 u31 31) u64 64),Z2664,(R Z3921 u76 76)⟩,⟨(R u18 Z985 18),(R Z1874 u45 45),(R Z2962 u123 123),Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
