import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 100066161770526) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 98531217785703672605851654) (lf 132507057856721)) (node (node (lf 43433863536651) (lf 138550679928886) (lf 43433863536651) (lf 43433863536651)) (lf 26941189349415) (lf 50033618231379) (lf 16980484285)) (node (node (lf 47830433718279) (lf 16242229350) (lf 47830433718279) (lf 47830433718279)) (lf 3825639475) (lf 136903761928345) (lf 3162419)) (node (lf 120409073901723) (lf 1531963) (lf 128108608413863) (lf 3408241))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 15638143177) (lf 1099011914909499570)) (node (node (lf 783713206245908614) (lf 12885729344) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416622125) (lf 6241853525) (lf 3285391)) (node (lf 118207768879239) (lf 31339772796967) (lf 1810525) (lf 3375425)) (node (lf 1302559) (lf 35738222026797) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 900812294652502150) (lf 16107462768) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827026571307) (lf 7315529805) (lf 13872528070710125199416)) (node (node (lf 936845489248256140) (lf 14362001486) (lf 936845489248256140) (lf 936845489248256140)) (lf 97318524526737) (lf 12617996333166656897094) (lf 3211543)) (node (lf 84628054252196339615170568) (lf 100617260679318) (lf 6376087583) (lf 3457359)) (node (lf 35736342749209) (lf 16980091061) (lf 1630362445917274154) (lf 100065222246416))) (node (node (node (lf 7453250302387237781643) (lf 131953073193006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417261) (lf 1712209) (lf 1990875)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 32439284441139) (lf 66526426882121) (lf 3227941)) (node (lf 50029859659787) (lf 101717107974297) (lf 133056343859362) (lf 3514795)) (node (lf 1384611) (lf 12953518256) (lf 139104396091627) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 10603839518) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 127008023044231) (lf 132506990739664)) (node (node (lf 43433863667727) (lf 117660227125306) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899417102) (lf 120410953392339) (lf 25636634718)) (node (node (lf 47832446984211) (lf 16242262122) (lf 47832446984211) (lf 47832446984211)) (lf 7852204085) (lf 51133398278219) (lf 3359031)) (node (lf 12684845197) (lf 1414163272303001642) (lf 1044962122311188646) (lf 3539313))) (node (node (node (lf 11208351879) (lf 12885426211) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 50033081294923) (lf 13724918087123332661300)) (node (node (lf 44532435656719) (lf 16241918016) (lf 44532435656719) (lf 44532435656719)) (lf 26941189333009) (lf 14564368595) (lf 3449251)) (node (lf 118209782145171) (lf 1396146674501828646) (lf 1567320846287667276) (lf 3522881)) (node (lf 17044242358287) (lf 68723839311925) (lf 136905372803241) (lf 3359103))) (node (node (node (lf 5033287691) (lf 16644333688) (lf 5033287691) (lf 5033287691)) (lf 58827831861259) (lf 14832771277) (lf 136905641238713)) (node (node (lf 1812111379) (lf 15704342606) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 119311441748167) (lf 3326235)) (node (lf 119309428007063) (lf 35737953558569) (lf 14832836817) (lf 3195219)) (node (lf 1297071879269629968) (lf 35738222010401) (lf 15906726059) (lf 9664315408))) (node (node (node (lf 13758734477) (lf 102266795671606) (lf 13758734477) (lf 13758734477)) (lf 7315267629) (lf 44535523123217) (lf 1794235)) (node (node (lf 7748434236364146507923) (lf 131956025983066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816619602099) (lf 14564384981) (lf 3162407)) (node (lf 10404369013426299748362) (lf 136902151184567) (lf 893029) (lf 3342691)) (node (lf 1482921) (lf 811075) (lf 132507057627309) (lf 10201186328)))) (node (node (node (node (lf 89070240874630) (lf 126454441230366) (lf 89070240874630) (lf 89070240874630)) (lf 8486322024707362447522) (lf 7047028807) (lf 1085497268139327664)) (node (node (lf 87420906365063) (lf 128655343566906) (lf 87420906365063) (lf 87420906365063)) (lf 97318524477583) (lf 1089990970954121427) (lf 8658034801)) (node (node (lf 47832446984199) (lf 136355548954736) (lf 47832446984199) (lf 47832446984199)) (lf 12685090997) (lf 12765570287955625001034) (lf 3522871)) (node (lf 14832607381) (lf 12685107379) (lf 1908841) (lf 3342709))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 58829174300683) (lf 136905641320629)) (node (node (lf 114908697059469) (lf 14362001475) (lf 114908697059469) (lf 114908697059469)) (lf 62125695688721) (lf 14564368533) (lf 3383707)) (node (lf 118209782145159) (lf 101717107957927) (lf 1810651) (lf 3260741)) (node (lf 10551960965571011592206) (lf 106115557187757) (lf 1117020816129196200) (lf 3473791))) (node (node (node (lf 9597722763) (lf 102266258800686) (lf 9597722763) (lf 9597722763)) (lf 96218878664843) (lf 14832738445) (lf 136905574121656)) (node (node (lf 5570224147) (lf 16912449614) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 118761685926086) (lf 3473695)) (node (lf 972861642219094152) (lf 35737953542169) (lf 1802448) (lf 3490135)) (node (lf 811043) (lf 11806492703664571351072) (lf 68727060930667) (lf 126453501706256))) (node (node (node (lf 43431850270731) (lf 117659958689846) (lf 43431850270731) (lf 43431850270731)) (lf 11611234445) (lf 16174948557) (lf 68726792364093)) (node (node (lf 12147925139) (lf 15435874405) (lf 12147925139) (lf 12147925139)) (lf 102816619585683) (lf 14564384921) (lf 3162411)) (node (lf 14698143899) (lf 106115288703129) (lf 57731273482279) (lf 3342697)) (node (lf 30239724216359) (lf 1745101) (lf 1135039063399170220) (lf 128653061865496)))) (node (node (node (node (lf 1543626759) (lf 136350046027806) (lf 1543626759) (lf 1543626759)) (lf 3288670247) (lf 15638012103) (lf 16309313747)) (node (node (lf 96217938911367) (lf 138550948364346) (lf 96217938911367) (lf 96217938911367)) (lf 96768768688270) (lf 1744981) (lf 3187075)) (node (node (lf 87421443301511) (lf 138555109113976) (lf 87421443301511) (lf 87421443301511)) (lf 16443220149) (lf 14832853203) (lf 3506491)) (node (lf 120958896783508) (lf 12550758555) (lf 108807456308923179341512744) (lf 3424633))) (node (node (node (lf 9740205152083120300038) (lf 15436374118) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637749897) (lf 5436448843) (lf 1135041812513849524)) (node (node (lf 114908697043081) (lf 16107044931) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446953) (lf 1761367) (lf 3490065)) (node (lf 7896026205551489900678) (lf 828762948696850582) (lf 1810637) (lf 3293511)) (node (lf 10671571086) (lf 139101174472885) (lf 59930564976683) (lf 86871082516496))) (node (node (node (lf 11476787339) (lf 119858445107246) (lf 11476787339) (lf 11476787339)) (lf 129204361715851) (lf 12322848423588720623686) (lf 2072811)) (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 118211594469526) (lf 3244321)) (node (lf 1269787) (lf 66524816023593) (lf 13060754226330580041762) (lf 3490139)) (node (lf 1859747) (lf 106115490054320) (lf 68727060930637) (lf 136349106503696))) (node (node (node (lf 43432789811215) (lf 128655075131446) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 132505178546321) (lf 14020102025498287898684)) (node (node (lf 1237015) (lf 16643981413) (lf 1237015) (lf 1237015)) (lf 8929061901273753084066) (lf 136903762026649) (lf 3440943)) (node (lf 102815008776339) (lf 136902151184553) (lf 1612345848116297766) (lf 3244397)) (node (lf 88858040197222780681601030) (lf 56630151028807) (lf 13577380161132188991568) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102265185058846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 98531217821732469624815622) (lf 132507057856689)) (node (node (lf 25840603750407) (lf 105565599039546) (lf 25840603750407) (lf 25840603750407)) (lf 26941189349391) (lf 50033618214931) (lf 139104664527069)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 4094074931) (lf 9150562459341049888920) (lf 3277107)) (node (lf 8043618172539877081226) (lf 33539064487963) (lf 127008828350631) (lf 3441009))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (lf 3288670217) (lf 14564270217) (lf 2007157)) (node (node (lf 783713206178758790) (lf 126456722931776) (lf 783713206178758790) (lf 783713206178758790)) (lf 26941189365777) (lf 7852466261) (lf 3293443)) (node (lf 118209782161559) (lf 31339772796951) (lf 68725718605909) (lf 3408193)) (node (lf 18144022454295) (lf 68723839311931) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 1138699) (lf 1982499) (lf 1138699) (lf 1138699)) (lf 58827831877675) (lf 7315628109) (lf 13872528070710125068344)) (node (node (lf 936845489248256136) (lf 14630469710) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030849709) (lf 12617996333166656897046) (lf 3375385)) (node (lf 84628054252200188107210760) (lf 1515577) (lf 6376054863) (lf 3490127)) (node (lf 35736342749201) (lf 9298023808194401697964) (lf 1630361895557480490) (lf 102264245534736))) (node (node (node (lf 9731940491) (lf 16241770542) (lf 9731940491) (lf 9731940491)) (lf 4094009387) (lf 62127843434573) (lf 1990843)) (node (node (lf 14161207443) (lf 14630559834) (lf 14161207443) (lf 14161207443)) (lf 32439284424723) (lf 66526426882073) (lf 3260709)) (node (lf 50031738740763) (lf 136901614297269) (lf 133056612294818) (lf 3162467)) (node (lf 1417379) (lf 581699) (lf 132507057873069) (lf 100065759117336)))) (node (node (node (node (lf 1204363) (lf 117658348077086) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 117661167575174) (lf 132506990739632)) (node (node (lf 81605370723237347941498886) (lf 119859250413626) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899384334) (lf 133605092925651) (lf 8658067577)) (node (node (lf 30238650327047) (lf 136355146301546) (lf 30238650327047) (lf 30238650327047)) (lf 4094074901) (lf 51133398278171) (lf 3408183)) (node (lf 14832328845) (lf 1414163272303001626) (lf 1044962122311188646) (lf 3178869))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 58829174317131) (lf 13724936101521842143284)) (node (node (lf 44533509529617) (lf 136352327729216) (lf 44533509529617) (lf 44533509529617)) (lf 62125695688745) (lf 14832804051) (lf 3482023)) (node (lf 100615985488007) (lf 1396146674501828630) (lf 14832853205) (lf 3547567)) (node (lf 10551960966121102983190) (lf 68723839311917) (lf 132506789159081) (lf 3383707))) (node (node (node (lf 2885902347) (lf 16912449571) (lf 2885902347) (lf 2885902347)) (lf 90067113590792198824411146) (lf 15906513101) (lf 136905641107641)) (node (node (lf 3422724115) (lf 16107044942) (lf 3422724115) (lf 3422724115)) (lf 106114751783057) (lf 119311441748119) (lf 3359007)) (node (lf 119307280490633) (lf 35737953558553) (lf 14765719760) (lf 3277139)) (node (lf 319523) (lf 35738221944865) (lf 15772442795) (lf 117657408552976))) (node (node (node (lf 918828891648401546) (lf 105565330604086) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 62127843434513) (lf 1135040162709586106)) (node (node (lf 1243039680132456466) (lf 16242131034) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 100617462112403) (lf 119311441764505) (lf 3211559)) (node (lf 10671579283) (lf 101717107875993) (lf 958565) (lf 3424615)) (node (lf 1482925) (lf 11953940565911115726914) (lf 1135039063399415980) (lf 117657945423896)))) (node (node (node (node (lf 1105927) (lf 128653464518686) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 7047094345) (lf 16443662563)) (node (node (lf 96216999387271) (lf 131953878499386) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 981902380739747986) (lf 8658034753)) (node (node (lf 84023517546404981246148614) (lf 138554572243056) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12416622741) (lf 12765570287955625000986) (lf 3359035)) (node (lf 14832607373) (lf 12685107371) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 14630469667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 120410282221707) (lf 139104933028053)) (node (node (lf 97316511015049) (lf 14630469699) (lf 97316511015049) (lf 97316511015049)) (lf 62126769446957) (lf 16443482325) (lf 3211529)) (node (lf 7895918115861830975622) (lf 101717107957911) (lf 16980353237) (lf 3293509)) (node (lf 87421577519247) (lf 12953559227) (lf 1117024664621220008) (lf 3506559))) (node (node (node (lf 10403029131) (lf 105564793733166) (lf 10403029131) (lf 10403029131)) (lf 129204361732267) (lf 44535523139599) (lf 136905573990584)) (node (node (lf 3422773267) (lf 119861129461846) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 972895731106496662) (lf 3490079)) (node (lf 972878684850667668) (lf 66524816023605) (lf 1769680) (lf 3359067)) (node (lf 1368227) (lf 11806492703664571285536) (lf 62129722712109) (lf 128652524994576))) (node (node (node (lf 25839664226311) (lf 119858981978166) (lf 25839664226311) (lf 25839664226311)) (lf 15906218155) (lf 14027432081) (lf 14020102025498824900700)) (node (node (lf 12147957909) (lf 15704342629) (lf 12147957909) (lf 12147957909)) (lf 133603213631667) (lf 119311441666201) (lf 3326251)) (node (lf 12550627475) (lf 136902151184565) (lf 57731273252903) (lf 3359083)) (node (lf 30239724199943) (lf 14228750536) (lf 1974385) (lf 131951596797976)))) (node (node (node (node (lf 2617368583) (lf 138549069316126) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 14564335817) (lf 16309313715)) (node (node (lf 711647915559436422) (lf 12885540928) (lf 711647915559436422) (lf 711647915559436422)) (lf 96768768655502) (lf 5973385299) (lf 3195139)) (node (lf 100615985504407) (lf 16443154581) (lf 121510733439131) (lf 3522875)) (node (lf 120958896783500) (lf 846779546229620890) (lf 108807751456828358694338600) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 15704342563) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 6241755211) (lf 2039929)) (node (node (lf 114910844559501) (lf 1982531) (lf 114910844559501) (lf 114910844559501)) (lf 62125695639569) (lf 48934106587207) (lf 3178773)) (node (lf 1253401) (lf 101167352135846) (lf 2072797) (lf 3359055)) (node (lf 10671538318) (lf 12953559213) (lf 58830516477995) (lf 9663963152))) (node (node (node (lf 13624270987) (lf 11677769774) (lf 13624270987) (lf 13624270987)) (lf 6862972516324592599178) (lf 12322848423588720623630) (lf 2072795)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 1777753) (lf 3293473)) (node (lf 32437673615379) (lf 66524816023577) (lf 13060772240729089523746) (lf 3539291)) (node (lf 368681) (lf 106115490054320) (lf 68727060930605) (lf 138548129792016))) (node (node (node (lf 43433863553039) (lf 131953610063926) (lf 43433863553039) (lf 43433863553039)) (lf 12684992653) (lf 16174948497) (lf 16980549853)) (node (node (lf 17044108140563) (lf 16912449637) (lf 17044108140563) (lf 17044108140563)) (lf 8929043885775664726162) (lf 16711885001) (lf 3457327)) (node (lf 120407194820755) (lf 136902151184537) (lf 1612345848116068390) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 56630687899719) (lf 13577380161132188991536) (lf 10603487262))))) (node (node (node (node (node (lf 1138823) (lf 105563719991326) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 127008023060679) (lf 132507057660081)) (node (node (lf 43432789794823) (lf 12482797626) (lf 43432789794823) (lf 43432789794823)) (lf 26941189316623) (lf 12470386349580669698066) (lf 1139544861982818492)) (node (node (lf 30238650327059) (lf 138553901154406) (lf 30238650327059) (lf 30238650327059)) (lf 7852171315) (lf 1794139) (lf 3309875)) (node (lf 12684845205) (lf 33539064422427) (lf 127558852821190) (lf 3457393))) (node (node (node (lf 10134560903) (lf 12482723875) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 15638012041) (lf 68727597867093)) (node (node (lf 1187857) (lf 128655746220096) (lf 1187857) (lf 1187857)) (lf 62125695688749) (lf 7852499029) (lf 3326211)) (node (lf 100615985488019) (lf 31339772698647) (lf 68725718605901) (lf 3473729)) (node (lf 18144022454287) (lf 68723570860085) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 1812062219) (lf 1982627) (lf 1812062219) (lf 1812062219)) (lf 32438747488267) (lf 14027432139) (lf 13872528070709319761976)) (node (node (lf 936845489248239752) (lf 827470) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751783081) (lf 12617996333166656798742) (lf 3490073)) (node (lf 101715094462613) (lf 35737953558581) (lf 6376054815) (lf 3539279)) (node (lf 35736342700049) (lf 1581121) (lf 15906726115) (lf 105562780467216))) (node (node (node (lf 13758472331) (lf 136351119769646) (lf 13758472331) (lf 13758472331)) (lf 7315234859) (lf 44535523155985) (lf 1925339)) (node (node (lf 12013756563) (lf 126458467762266) (lf 12013756563) (lf 12013756563)) (lf 11289650596080848748562) (lf 66526426865689) (lf 3309861)) (node (lf 50031738707987) (lf 106115288719529) (lf 827491) (lf 3260771)) (node (lf 1482915) (lf 614467) (lf 139104396091597) (lf 102264782405656)))) (node (node (node (node (lf 1335435) (lf 119857371365406) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 126457260597382) (lf 132506990543024)) (node (node (lf 87420906365067) (lf 12483076154) (lf 87420906365067) (lf 87420906365067)) (lf 1360112928808026126) (lf 133605361377491) (lf 8658067569)) (node (node (lf 47830836371463) (lf 138554169589866) (lf 47830836371463) (lf 47830836371463)) (lf 12416622771) (lf 51133398212635) (lf 3424567)) (node (lf 14832607387) (lf 1414163272302936090) (lf 127558852591782) (lf 3277173))) (node (node (node (lf 11208417415) (lf 1335374) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 58829979639883) (lf 139104933028083)) (node (node (lf 82209907429036952849072136) (lf 138551351017536) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416622097) (lf 14832836821) (lf 3514795)) (node (lf 118208171532423) (lf 1396146674501730326) (lf 14832853197) (lf 3178821)) (node (lf 10551960966121102983182) (lf 11658900734477227950124) (lf 136904835670185) (lf 3408255))) (node (node (node (lf 5033385995) (lf 16912769148) (lf 5033385995) (lf 5033385995)) (lf 90068884478223274941366282) (lf 14027432077) (lf 136904835801273)) (node (node (lf 1812127763) (lf 1982542) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 119311441649815) (lf 3408159)) (node (lf 119309428007061) (lf 66524816023607) (lf 14765719760) (lf 3342675)) (node (lf 352291) (lf 35737953509409) (lf 1062978719843958954) (lf 119856431841296))) (node (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 62127843418129) (lf 2072701)) (node (node (lf 10268876947) (lf 136354072559706) (lf 10268876947) (lf 10268876947)) (lf 133602945179827) (lf 14564384969) (lf 3309863)) (node (lf 10671579275) (lf 136901614297257) (lf 1892455) (lf 3457383)) (node (lf 98967590600866) (lf 1679561) (lf 1080994218401956012) (lf 119856968712216)))) (node (node (node (node (lf 1006706695) (lf 131951999451166) (lf 1006706695) (lf 1006706695)) (lf 8486322021408760414342) (lf 14027399367) (lf 16443662547)) (node (node (lf 96217938927759) (lf 16241868858) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688294) (lf 1089988771796639890) (lf 8657969217)) (node (node (lf 87421443301523) (lf 16644980856) (lf 87421443301523) (lf 87421443301523)) (lf 16443187381) (lf 12765570287955624935450) (lf 3391803)) (node (lf 103364428988556) (lf 12550824107) (lf 66528037642313) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 14631067738) (lf 13745036271623) (lf 13745036271623)) (lf 12416524425) (lf 119860459298954) (lf 139104933028021)) (node (node (lf 114908697059465) (lf 15435874371) (lf 114908697059465) (lf 114908697059465)) (lf 62125695672337) (lf 14832803989) (lf 3227913)) (node (lf 7896026205551489900690) (lf 101717107859607) (lf 1810645) (lf 3342661)) (node (lf 87421510402190) (lf 139101174472891) (lf 1925227) (lf 3539327))) (node (node (node (lf 11476770955) (lf 11677581358) (lf 11476770955) (lf 11476770955)) (lf 102816082649227) (lf 44535523106831) (lf 136904768684216)) (node (node (lf 5570256915) (lf 14362124374) (lf 5570256915) (lf 5570256915)) (lf 106114751733905) (lf 118761685926038) (lf 3522847)) (node (lf 972878684850667656) (lf 66524279119897) (lf 14765719760) (lf 3391835)) (node (lf 1400995) (lf 11806492703664302850080) (lf 68726792478797) (lf 131951059927056))) (node (node (node (lf 43431850270727) (lf 12214640694) (lf 43431850270727) (lf 43431850270727)) (lf 12685025453) (lf 16174948553) (lf 14020102025498824900668)) (node (node (lf 14295441557) (lf 16107044965) (lf 14295441557) (lf 14295441557)) (lf 133602945163411) (lf 16711885013) (lf 3359023)) (node (lf 12550627467) (lf 136901614280857) (lf 56631493189671) (lf 3391851)) (node (lf 56628540203047) (lf 1630279) (lf 62129722695761) (lf 16241590296)))) (node (node (node (node (lf 4764852231) (lf 11677319203) (lf 4764852231) (lf 4764852231)) (lf 2751782921) (lf 15638077641) (lf 16309182643)) (node (node (lf 783705509597364358) (lf 117660629778496) (lf 783705509597364358) (lf 783705509597364358)) (lf 96218677297294) (lf 6241820755) (lf 3227907)) (node (lf 118208171548823) (lf 9002857885867424759956) (lf 14698569883) (lf 3277117)) (node (lf 990895282450497676) (lf 1548349) (lf 136905372803303) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 15704809578) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 7315497035) (lf 66528306077753)) (node (node (lf 792713258540826760) (lf 16643981379) (lf 792713258540826760) (lf 792713258540826760)) (lf 62126769446929) (lf 48934106587159) (lf 3227925)) (node (lf 48932092846089) (lf 101167352135830) (lf 6376087639) (lf 3408207)) (node (lf 87421510402190) (lf 139101174472877) (lf 1630362445917470794) (lf 10939924496))) (node (node (node (lf 11476885643) (lf 126455514972206) (lf 11476885643) (lf 11476885643)) (lf 8633913991695816810658) (lf 12322848423588720590862) (lf 2072763)) (node (node (lf 12013707411) (lf 16242098262) (lf 12013707411) (lf 12013707411)) (lf 8855301943827363070096) (lf 66526426882133) (lf 3178789)) (node (lf 50029859659795) (lf 66524279021593) (lf 133606435250403) (lf 3244381)) (node (lf 434217) (lf 12953551032) (lf 110016382146554406048989228) (lf 86871619387416))) (node (node (node (lf 25840603750411) (lf 16241836086) (lf 25840603750411) (lf 25840603750411)) (lf 15906349229) (lf 1080978823225868432) (lf 16980549821)) (node (node (lf 30238650343447) (lf 128658296356966) (lf 30238650343447) (lf 30238650343447)) (lf 8929061900174174208146) (lf 14564270233) (lf 3506479)) (node (lf 102815008776331) (lf 9150418326558640242840) (lf 1612345298024710182) (lf 3285391)) (node (lf 88859811120682653817520134) (lf 56630687948871) (lf 13577380161132188794928) (lf 10940039198))))) (node (node (node (node (node (lf 1204359) (lf 10603749406) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 118210990497927) (lf 132506789224625)) (node (node (lf 43433863536647) (lf 12482887738) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899417126) (lf 12470404363979179180050) (lf 1056863)) (node (node (lf 47830836371475) (lf 131957099724906) (lf 47830836371475) (lf 47830836371475)) (lf 4094107701) (lf 52233044189211) (lf 3326259)) (node (lf 14832328853) (lf 32439015923739) (lf 127558852821158) (lf 3482023))) (node (node (node (lf 10134610055) (lf 12483584058) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 1663051) (lf 68727597867061)) (node (node (lf 26940249612303) (lf 131954281152576) (lf 26940249612303) (lf 26940249612303)) (lf 35737416622121) (lf 7852433429) (lf 3350935)) (node (lf 118208171532435) (lf 30239992635415) (lf 1567303803656110156) (lf 3506497)) (node (lf 18144022421519) (lf 68723570860077) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 2885804043) (lf 16643981347) (lf 2885804043) (lf 2885804043)) (lf 58827831894059) (lf 14832738507) (lf 136905641238745)) (node (node (lf 1204243) (lf 15435874382) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 12617996332616565440534) (lf 3522841)) (node (lf 119307280507029) (lf 31339772813337) (lf 6375989279) (lf 3162451)) (node (lf 1297054836638023696) (lf 35738222010417) (lf 130307900334251) (lf 9664225296))) (node (node (node (lf 11611021453) (lf 138550143057966) (lf 11611021453) (lf 11611021453)) (lf 4094042157) (lf 62127843434569) (lf 1925307)) (node (node (lf 14161240211) (lf 128657491050586) (lf 14161240211) (lf 14161240211)) (lf 11289668610479358230546) (lf 66526426767385) (lf 3326245)) (node (lf 50031738707979) (lf 106115288719513) (lf 860261) (lf 3309923)) (node (lf 1417385) (lf 680003) (lf 139104396091565) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 10604027934) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 1646665) (lf 132506722107568)) (node (node (lf 96216999387275) (lf 126456320278586) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 133605092909203) (lf 8658067521)) (node (node (lf 47832447049751) (lf 16242311280) (lf 47832447049751) (lf 47832447049751)) (lf 12685058227) (lf 50033349713947) (lf 3473719)) (node (lf 14832279693) (lf 1414162721943142426) (lf 127008761233574) (lf 3309941))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 50033081278475) (lf 136905641320661)) (node (node (lf 97316511015053) (lf 639043) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446959) (lf 16443449557) (lf 3547567)) (node (lf 118209782210711) (lf 1396146124410372118) (lf 16980353243) (lf 3227973)) (node (lf 10551960966121102950414) (lf 106115557187765) (lf 1080992019110232232) (lf 3441023))) (node (node (node (lf 5033517067) (lf 100067235512366) (lf 5033517067) (lf 5033517067)) (lf 102816082665643) (lf 15906611405) (lf 136905574121688)) (node (node (lf 3422740499) (lf 16643981390) (lf 3422740499) (lf 3422740499)) (lf 132503030849681) (lf 118211661586583) (lf 3440927)) (node (lf 828746454143238280) (lf 66524279136281) (lf 1802456) (lf 3424599)) (node (lf 417827) (lf 11806492703664571351088) (lf 1941613) (lf 9664503824))) (node (node (node (lf 25839664226315) (lf 12214452278) (lf 25839664226315) (lf 25839664226315)) (lf 12684992683) (lf 62127843385361) (lf 68727329366109)) (node (node (lf 99516071190675) (lf 138553095848026) (lf 99516071190675) (lf 99516071190675)) (lf 102816485367955) (lf 16711885015) (lf 3326247)) (node (lf 12550660251) (lf 136901614297241) (lf 57731273482311) (lf 3211625)) (node (lf 1368103) (lf 1745097) (lf 1135037413930401964) (lf 126454038577176)))) (node (node (node (node (lf 2617319431) (lf 16241639454) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 14564270279) (lf 134706483716275)) (node (node (lf 96217938911371) (lf 136351925076026) (lf 96217938911371) (lf 96217938911371)) (lf 792729753094504590) (lf 1089990970819895442) (lf 3162371)) (node (node (lf 100615582834835) (lf 16913416316) (lf 100615582834835) (lf 100615582834835)) (lf 12685058197) (lf 12765570287405265141786) (lf 3473723)) (node (lf 120956615032972) (lf 12550824091) (lf 66528037642281) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 15435874339) (lf 22541666230281) (lf 22541666230281)) (lf 15637881001) (lf 1679437) (lf 1117027414004367540)) (node (node (lf 114910844559503) (lf 15704342595) (lf 114910844559503) (lf 114910844559503)) (lf 35737416572945) (lf 9003002018649834406036) (lf 3244303)) (node (lf 7896026202252887867526) (lf 100617327796375) (lf 16980353229) (lf 3211591)) (node (lf 10671571094) (lf 12953559221) (lf 59930565173291) (lf 83572547584016))) (node (node (node (lf 10403045515) (lf 117659421818926) (lf 10403045515) (lf 10403045515)) (lf 129205167055019) (lf 43435743043599) (lf 2072819)) (node (node (lf 5570453523) (lf 126458199326806) (lf 5570453523) (lf 5570453523)) (lf 132504104607913) (lf 118761685827734) (lf 3178785)) (node (lf 972878684850651272) (lf 35737953443865) (lf 1859683) (lf 3473755)) (node (lf 1466531) (lf 106115557171377) (lf 68726792478765) (lf 16241524752))) (node (node (node (lf 25840603766799) (lf 126456051843126) (lf 25840603766799) (lf 25840603766799)) (lf 11879686285) (lf 14027399313) (lf 14020102025498824769596)) (node (node (lf 954862087250813074) (lf 1982565) (lf 954862087250813074) (lf 954862087250813074)) (lf 6863008549520194945170) (lf 14564368537) (lf 3408175)) (node (lf 14698373275) (lf 106115288604825) (lf 1612345848116297798) (lf 3457387)) (node (lf 56628540137479) (lf 47834058006599) (lf 62129722695729) (lf 136349643374616)))) (node (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (lf 7046766631) (lf 14027399305) (lf 133605898215603)) (node (node (lf 783713206245908618) (lf 119859653066816) (lf 783713206245908618) (lf 783713206245908618)) (lf 1450033) (lf 7852433491) (lf 3260675)) (node (lf 100615582834823) (lf 1499191) (lf 990912328639266970) (lf 3350935)) (node (lf 120958896734348) (lf 35738222026805) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 900812294115631238) (lf 16107044899) (lf 900812294115631238) (lf 900812294115631238)) (lf 25841543503883) (lf 6241787981) (lf 13872528070710125199448)) (node (node (lf 936828446616682632) (lf 16912449603) (lf 936828446616682632) (lf 936828446616682632)) (lf 106114751783085) (lf 47834326425623) (lf 3293461)) (node (lf 84628054252200188107210772) (lf 101167352037526) (lf 6376087631) (lf 3440975)) (node (lf 18144022437905) (lf 16980123837) (lf 1630362445917470762) (lf 95667175669776))) (node (node (node (lf 13624500363) (lf 128654538260526) (lf 13624500363) (lf 13624500363)) (lf 8633913990596238000266) (lf 12322848423038629232654) (lf 1990891)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 48934106603545) (lf 3195173)) (node (lf 32437673615371) (lf 106115288719541) (lf 128658297348258) (lf 3318163)) (node (lf 10773348927599370633250) (lf 12953551024) (lf 110016824868412175078228012) (lf 10200834072))) (node (node (node (lf 43432789794827) (lf 136351656640566) (lf 43432789794827) (lf 43432789794827)) (lf 1433647) (lf 1728595) (lf 16980484317)) (node (node (lf 47830836387863) (lf 131956831289446) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 16711884953) (lf 3522863)) (node (lf 120407194820747) (lf 9150449853405299277976) (lf 128108608643239) (lf 3375473)) (node (lf 100617059377319) (lf 47834057990151) (lf 13577380161131920359472) (lf 95668115193886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214a48dc48d09a1 0x1f1248ec2b1057a 0x247648e87bf055e 0x247e1f183e90aed) (w 0x24860e581d10af1 0x1b2a491c41b07e5 0x249639086cb8f56 0x1e6c37c49278356)) (q (w 0x24ae3d587209253 0x1e62394c6af0e51 0x1e6c3c1492d8f36 0xaf41ea47838f32) (w 0x24be2ae85848f33 0x1bd2498c4f307e5 0x164c31f49338f56 0x23940b1888e926b))) (q (q (w 0x1ac43d48688926f 0x24ee3d587949273 0x1c4a49ec7ab0f51 0x1aac3b647138f56) (w 0x24f649e8794927f 0xcf237ac92b0de9 0x8b42d949418686 0x251622289229287)) (q (w 0x1ea44a3c7ab0efd 0x252e35786d49293 0x177c37087930ef1 0x1ae63b086b88bbf) (w 0x1dfa3bcc1f5050d 0x1ecc344494d9266 0x1a2435787b4929f 0x1e1c36846d58daa)))) (q (q (q (w 0x3e419e49518df6 0x25560b181ac92a7 0x200c4abc2470511 0x1e7c38049598ffe) (w 0x77c17286dd0e03 0x257609781bc92b7 0xf3a4afc34d0651 0xa1c37a89618746)) (q (w 0xe9433a4963855e 0x17ea4b2c68b0c4e 0x135a4b3c2ab0b2e 0x17ea4b4c4150836) (w 0x17442c986450f06 0xc3417b496b8d16 0x25b6389872085ef 0x1af24b7c59d0c15))) (q (q (w 0x1e4c39746bd8f26 0x149c397c3eb0eba 0x1d7610485868a4f 0x154a4b8c4ff02ad) (w 0x4740dd497389fa 0x25de08e81b692eb 0x6dc08d811d10e1 0x25ee418801092f3)) (q (w 0x213443380970021 0x474279815092fb 0x20141df881a89e7 0x1d063c3874092ff) (w 0x154a4c0c2d707c1 0x1d843a1498388ea 0x1c324c2c6fd0e87 0x1e9c39149878d52))))) (q (q (q (q (w 0x14f440649898f4a 0x1d4e3d587529317 0x263629d83bf033d 0x1c524c7c6ad0e31) (w 0x264e36689918f4e 0x424c7c98f0eb1 0x21340084835906a 0x20ae4158010932b)) (q (w 0x5b4413c8270021 0x1a9c39a499782d6 0x266e37383eb1333 0xfca3d7c7af0d11) (w 0xf7a4cec5370a66 0x13ac498499f84f2 0x14fc2a188d289d7 0x268635586fa9263))) (q (q (w 0x23024d1c3430659 0x202a4d2c8090a8a 0x26964d285470a86 0x1d3a4d3c7ab0e11) (w 0x261c367474f8f36 0x208e41180109353 0x1a2437d87870f61 0x53a4d5c28b0df7)) (q (w 0x1bfa4d6c3670236 0x1d3c39f46ff8d5e 0x26be15f83de8e7f 0xd3446f49b1877a) (w 0xd024d9c89d10e2 0x1e9c3d249b58412 0x1ab635686d2936f 0x7b2369c22d03d9)))) (q (q (q (w 0x213443389b9857e 0xb9c35087029377 0xb1443346a18dc6 0x20c40f649bb9376) (w 0x26f639683ea9063 0x1b9a426c84d03d9 0x6e2353c1df0d4e 0x4540db46e7812e)) (q (w 0x194a4e0c179137f 0xb144dc49c38c5a 0x195431886d29373 0xd02369c1d30ca6) (w 0xf6a4e2c1d303ae 0x177c0ef49c7859a 0x27260bd81b68bbf 0x26724e5c7ab0e75))) (q (q (w 0x1e9c3aa49cd88ea 0x1a3c34588aa939f 0x25c61bd897093a3 0x235a4e9c7410da1) (w 0x16324eac8db0b3a 0x1c324ebc2010b42 0x8cc0f649299252 0x9d432986550632)) (q (w 0x276e16983de93b3 0x75c19d49dd877a 0x13fc4ec89df83a6 0x27661b383dd07c2) (w 0x8244dc830f0675 0x6140db49b993be 0xd9c1ee811b135a 0x21542a387fe935b)))))) (q (q (q (q (q (w 0x262e4c5880a93bf 0x262c2a2854111a5 0x2786104858c9317 0x1ea24f1c2090539) (w 0x1ea634483d31256 0x15ea495c65f1151 0x207c00849e58b26 0x27164e28010903f)) (q (w 0xa62416c82d0021 0x74c10949e784aa 0x182c20e85b08427 0x1d843d949e98c1a) (w 0x27ae36a81ae8f67 0x27b620d84210c1d 0x17c24f7c6ab0f09 0x1eac3b945f18896))) (q (q (w 0x17e43c186448ee7 0x79c0f5837c8f07 0x27c615683d48f57 0x183c305844b0bdd) (w 0x19124fac23713e7 0x164c3c149f78f2a 0xe2a3c1c6870ba2 0xa324fcc3d112da)) (q (w 0x1e7c34b49fb9252 0x77c00186dd13fb 0x2806123828c93ff 0x280e14486f507a5) (w 0xa19cc2df0671 0x1e0234bc6990d2e 0x9b412f4699936e 0x281e3d386f6940b)))) (q (q (q (w 0xd343fb47158e2a 0x25b41c64a098696 0x8460e9821092db 0x282e44b824710c9) (w 0x1c6a506c1f50659 0x3e40de46af8d5e 0x283e0fa857c8e37 0xf522b0c1d90ac1)) (q (w 0x164c3224a11869a 0x251e4a3873a9427 0x1e163c286ab0e49 0x6e250ac34d1009) (w 0x18da50bc05d00b2 0x1e1c3bb4637895e 0xa623c3c7170eef 0x170250cc26f04ea))) (q (q (w 0x1e1c1c64a1b848e 0x1e9c3ba47878b82 0x2f616a80bc943b 0xe22302c6050bd9) (w 0x167c3044a1f8d5e 0x25364a682889443 0x18223baca070ee9 0x1e7c3a34a078b9e)) (q (w 0x288e21180c48e8f 0x1f523ccc6870f31 0xabc512c861055a 0x24745124a2784fe) (w 0x28a60f7832c944b 0x22a2515c5d10cf1 0x22aa516c89f0cc2 0x17442fe4a2f869e))))) (q (q (q (q (w 0x28ce29f8a2c9463 0xcf23b5c79b0ed5 0xfca3cdc2130456 0x28cc44d4a358a5a) (w 0x28de274854e9467 0x28e6016803109b1 0x135451dc4ad07e5 0x1cea51ec44912d2)) (q (w 0x16dc2fd473b9276 0x16c22dbc2870af2 0x24ee304860d0466 0x22a251fc4af07e5) (w 0x13b41f94a418cae 0x24a41434a4389d2 0x13ec1f94929865a 0x291e0f3837e948b))) (q (q (w 0x135a524c2471105 0xc5431c4a4b9486 0x28d2526c64f0caa 0x29044564a4f8a56) (w 0x294607281b69483 0x138c3214a538682 0x295e311864e94ab 0x16da52cc5910ca9)) (q (w 0x1aac3bf86f90eda 0x1c3438786b10d52 0xd3c2c9832d0e12 0x16ba2dbc1f50d0e) (w 0x1aa63278653046e 0x16da355c2330ca9 0x96414e45b78562 0x1be63bb85c08d63)))) (q (q (q (w 0x267a384c5710bf5 0x84a2f8c5f104fa 0x1e6c1a0470d8456 0x1db63f080108e1f) (w 0xf7a3cdc29f07c1 0x2fa3f0c3e10622 0x23406082d50082 0xc4fe872c933f)) (q (w 0xb8c4ff472d87d6 0x14fc47649fd85c2 0x12ac2a74a5b919e 0x7860f0801094bb) (w 0x297e41a853f1059 0xf7c1ee822f06f9 0x298e23a83f294c3 0x21ba532c08d0371))) (q (q (w 0x1fb2533c8730a7e 0x153a534c7e90a7e 0x140c535c5530892 0x2302536c3ed07e2) (w 0x24c649888c30a7a 0x29be0dc80df0375 0x29c6416854312f5 0xf724cdc99b03bd)) (q (w 0x153a539c3e104ea 0x236253ac5510836 0x1f2253bc8c90a86 0x215a53cc7cb0a86) (w 0x232a53dc8550a86 0x216253ec8db0a86 0x102a29ec8570a7a 0x1dc3e04a7f882e))))))) (q (q (q (q (q (q (w 0x1a840ef4a81909e 0x151407f81aa8d43 0x160e2c185609507 0x1b32175c2eb0679) (w 0x11cc2a84a858f4e 0x1a2449e8642950f 0x2a264e787ac927b 0x50a545c6890a22)) (q (w 0x1cb201bc03706ba 0x1632546c429085e 0xe32547c41d082a 0x26a40d74a919326) (w 0x113c2f749a98656 0x2a5616b860a9527 0x183a54bc5d10b79 0x58c0d54a998b3a))) (q (q (w 0x1d5654287549537 0x2a1624184810e59 0x2a7627e84f707e5 0x2a7e14f85910c1d) (w 0x2a861ad83d50c8a 0x298a522c4f51489 0x9e45494a6388e2 0x102551c60f0c12)) (q (w 0x2a9606280c10046 0xf82553c1710371 0xefc1ee4aa985aa 0x1a243d987509557) (w 0x1eb434447b3898a 0x80c1b5833e955b 0xdae1d983dc8407 0x1e963d287a70f59)))) (q (q (q (w 0xfaa3d3c6730d12 0x1e8c33a47358e6a 0x26264c486788f5b 0x1d42557c6010c9d) (w 0x1e9433c47518ec2 0x43c3d947a58d12 0x2ac635787b48f67 0x1c42559c689071e)) (q (w 0xcac3da87118e56 0x40c1a78ab58d12 0x134401784d4956f 0x2aee1a183e09573) (w 0x2af655c840d09a1 0x152a354c4ef0d51 0xb41094abf89de 0x6aa560c33b067a))) (q (q (w 0x2abc2a54ac3821e 0x25264a48688955f 0xcfa562c5930aed 0xd9419d4ac7845e) (w 0x169410285869593 0x161c018840a9597 0x163a567c585159b 0x193a4a1c5851286)) (q (w 0x58c1c74ad18b3a 0x2b5632b886695a7 0x8b42d74ad78d1a 0x2b6e230855095b3) (w 0xfaa56ec1630a29 0x266437747338e66 0x13e432946ef87d6 0x1d663b087589333))))) (q (q (q (q (w 0xcaa558cab10d11 0x13a455e4adf821e 0x2ac6558838a95c3 0x144a571c39d07b5) (w 0x154a544c6891512 0x182a572c551095a 0xff422c4ae78b22 0x2bae03c81ac95d3)) (q (w 0x194a576c34b07a9 0x7642af4aef86d2 0xbf60eb82fc8abf 0x158a107c1d3041d) (w 0x75c17d456383b2 0x96e0ea825a85f7 0x97a12ec1d504b9 0x74c10a425f83aa))) (q (q (w 0xbe60eb82f8842b 0x289217bc1d705ed 0x7545024a25878a 0x9360e6824c940b) (w 0x166249ac6911269 0x15ac31545998ace 0x100e1f184028c57 0x18a22cdc5670b35)) (q (w 0x73c17346298ad6 0xb960e782e485cf 0x17720fcc1cb03f1 0xf9c24345dd8ad2) (w 0x12161f38484890f 0x7f2125c1cd0495 0x72c0fd41fd8396 0x10061f1840083f7)))) (q (q (q (w 0x156a2acc1d10ab1 0x150454d455b83a2 0x1ac604b86b09537 0x259a101c11f0405) (w 0x73c4ad49678d22 0x26e61eb89b892b7 0x258a578c5350a9d 0xf9454649638d2a)) (q (w 0x2a161f38a84951b 0xa579c1bf1535 0x1a9400146a38d46 0x1a6e34d80028d4b) (w 0xa34ec69d0005 0x1b740ef40038d3e 0x1b7636f81de8d3f 0x77a36fc6e103bd))) (q (q (w 0x1b940ef46e18dc6 0xfae39883ea83bf 0x1a22371c7b50d11 0x1d8436246898f62) (w 0x1b1e39586c68d8b 0x1ba2372c79f0ec5 0x1e7c37846e98f3e 0x1cae3d087488de3)) (q (w 0x1b7234dc7a10d35 0x1e4c35a46dd8f42 0x1a763c9869c8d6b 0x1d9236fc7930dbd) (w 0x1df400147318efa 0x1b863be86e08007 0x1afa1f5c77d07d5 0x1d7c36d46bf8ebe)))))) (q (q (q (q (q (w 0x1ce63af87388db7 0x1cca351c75f0d45 0x1c7c36447338ebe 0x1bce38f86f28d93) (w 0x1a92383c71f0e0d 0x74c00846a58e3e 0x7960f2801083a7 0x420ecc1d90021)) (q (w 0x75c00841d583aa 0x78e0f1801083af 0x4238fc7fd0021 0x211400847499072) (w 0x1d8642080108ebf 0x423b1c8490021 0x1ef40084765907a 0x2600481ec8023))) (q (q (w 0x7b2006c00d03d9 0xfa42ac400f801e 0x15661f4855a83db 0x15620f6c56503d9) (w 0x112c30245598aca 0x181634789608ab7 0x1eca3bec5451585 0x137439947938a8a)) (q (w 0x6a422f479f89c2 0x1d3c3a08517098e 0x2ab43d78689139e 0x1ec63b385588f43) (w 0x2b523d9c42d15d1 0x217c2c985f90ba2 0x273c39e47b58cbe 0x1ef63d988548e7b)))) (q (q (q (w 0x1ef23fecadb0f69 0x16c430747bd88c2 0x24ec2f7827903ce 0x1ff443087bd1073) (w 0x14d4344874113de 0x217c42c83f310ca 0x217442b853d0cbe 0x1ef429a854a8ffb)) (q (w 0x1ff427a86890e82 0xfcc42e88570a7a 0x2b8432f885f10b2 0x12da3fec65707e6) (w 0xda417b80dd0a6a 0x219442984f50ca6 0x219c3fe868b0d1e 0x157c31086570cc6))) (q (q (w 0x153a17bc65f07e6 0xfcc17b84af0966 0x1ff61e3864085ef 0xfcc17b84a914b9) (w 0x240eb42f78cc2 0x1ed4430483d801a 0x14e42a8846108e2 0x21523dac68913de)) (q (w 0xbdc3da88418a7e 0x15423dac85d10b2 0x14e42a848458a42 0x1ed63da88649093) (w 0x1d0429c87bd0aa1 0x13bc42b853d0d12 0x216417b885d14d6 0x14f63da865f10be))))) (q (q (q (q (w 0x21223dac44f0c19 0x1a3443087bd88e2 0xbdc29e865710ce 0x14f649c872085ef) (w 0x170242ec9490bf9 0x1a8c3824961870a 0x11c456b886094bb 0xbde33082f69587)) (q (w 0x2b861d9816f0331 0x6e2574c5e51275 0x2bde0368af582b2 0x182430782790bdd) (w 0x2a5c3bb868895f3 0x1a9a57dc85f10c2 0x11842a94afd8756 0x2c0601781ba95ff))) (q (q (w 0x155c22c83f51285 0x2bee4a78afb0e86 0x10b456d8af1148a 0x198442c88550a6a) (w 0xbdc1f9865710ce 0x2b42578c65f10be 0xfdc3964ad18c5e 0x1440cb4b0387fe)) (q (w 0xf7a582c16d0372 0x14945424b078776 0x6e40ac85150a2e 0x1b403c80710ffe) (w 0x116c3df83ff07ee 0x1544230847b08b2 0x273c3a1881d10b6 0x13a442b8aad129e)))) (q (q (q (w 0x10b429a8af10a9e 0xfcc32f885f10aa 0x198442c865710ce 0x2bc633088591082) (w 0x2c261fa85571285 0x3da585c0e30925 0x65c0cd80d9062e 0x14e45434b0d836e)) (q (w 0x2c4629e83d4961f 0x1d32589c1590335 0x2c5e2428b158d4a 0x340078009103d) (w 0x16440f7858c903f 0x1c6a58dc3f51633 0x2a1428b84c302b2 0x7403883f70ffe))) (q (q (w 0x116c22c806d00f2 0x10b44e787430ea2 0x1efc42a8aad129e 0x207442d846108e6) (w 0x1c6e26d885f086e 0x266a3dfc12f09ad 0x17443d247ff8486 0x2bc23d2c85f10c2)) (q (w 0x10b457d481d8a72 0xbdc230847110aa 0x219c32f885f15e2 0x207640e85510cae) (w 0x216e17a81250679 0x29ac277871b10ad 0x1c6e32f8af1103a 0x250240ec59d1545)))))))) (q (q (q (q (q (q (q (w 0x1c6c424494185be 0x174442e471b95e2 0x217623f84c29093 0x2162578c2290675) (w 0x216238dc71b0cc2 0x102426c48419082 0x1c6c330884095f7 0x2b4627a8ad08e37)) (q (w 0x1a34345886110ca 0x1c6c17b83f315aa 0x1a2c40e886495ab 0x267456b886710c2) (w 0x2b5456182f70cbe 0x2b5456185510e36 0x1ab40d5471b8e36 0xe741ef4ac3929e))) (q (q (w 0xf4256bc29f15ab 0xd0c1ee4b1d8e52 0xdcc1bc881e963f 0x2c8e29e83d09643) (w 0xf7a592c71b10c5 0x2c9e1d9819b0176 0x254a594c0f909ad 0xfdc546495385be)) (q (w 0x1a943b84b2b87fe 0x1b743b78598965b 0x2cbe04881ba8edf 0x6ea598c1bf1505) (w 0x17644cd4b338256 0xa7c2ff45db8bb6 0x2cd61a1863d07c2 0xf841ee827505b5)))) (q (q (q (w 0x1e5459a8644966f 0x2cd63ca863f0efe 0xf7a59cc39d07b9 0x17e259dc2d30762) (w 0x188c3294b3d9292 0xf543c285fe967f 0x2d0e1b383dc9683 0x2d160db8147032d)) (q (w 0x3da5a3c29f07bd 0x67c06dc19b01b6 0x9d411882da9693 0x26b41b383dd07c2) (w 0x2d3601584d89697 0x100a545c42d1515 0x1b40da401d803a 0x195c4314b4f82b2))) (q (q (w 0x2d4e2e8867296a3 0x125a5aac3bf07bd 0x38e26b84d101c6 0xf7a503c591140d) (w 0x158c2c24b5785b2 0x106420a860896b3 0x183420e860a96b7 0x2d7e08e84d696bb)) (q (w 0x7622d801d08b1 0x117a5b0c65f10c5 0x2d8e1ff84c50032 0x18fc32283090c55) (w 0x10fc21d845896cb 0x2da6330886296cf 0x2bea5b5c3b70019 0x10ec2de4afb8262))))) (q (q (q (q (w 0x1a9c3b84b6d8886 0x2dbe20284d08ee3 0x2dc62c784190b0d 0xbea5b9c40909ad) (w 0x101c1f94b75861e 0x2de639083d496ef 0x2be25bdca630aa1 0xd643024b7d8842)) (q (w 0xe8c3d44b7f8572 0xfb45be85529703 0x218c38d83ef14c6 0x258428a4b7d96c2) (w 0x217c3d2842d0ba2 0x2164428886716c2 0x2ab450e89cf16d2 0x29d23d2cb7d10c2))) (q (q (w 0x218c38d87a50a42 0x1e962e786108e37 0x1c6a428c10d1519 0xf3a38dc8630cc6) (w 0x18942ed83590572 0x216633c86770c4e 0x217e1ee819102ad 0x258623185d90bf1)) (q (w 0x2c925b0ca3716f5 0x10540714b2588ea 0x10140714b6987de 0x167c57c4b7d87de) (w 0xbcc19d4b8387da 0x1c6e5a8871a970b 0xf6a5c3c4191499 0xc41074b8986d2)))) (q (q (q (w 0xbf25c5c5870b0a 0x2e361a0833f061a 0x19425c7c12b041a 0x169c1f94b918686) (w 0x161420b8ace9727 0x140427c83f2972b 0x14061bd83e089f3 0x248a5cbc4b31499)) (q (w 0x1952491c4ad0892 0xe8c1e84b9986f6 0x2e761d183d29737 0x2e7e31a83630ca1) (w 0x2e861f7841d1499 0x92e34f86f10495 0x18e2378c3630ca5 0xdb432a4ba38632))) (q (q (w 0x18c43784ba58b4a 0x2e9e20d8b828de3 0x1a7a5d4c277033d 0x2eb62ac8bab8dca) (w 0x1a9a5d7c2330b5d 0x6ba5d8c2b30572 0xc044ad4bb3821e 0x2ede1b483dc976b)) (q (w 0x1e3e399878f0c51 0x1632223c4471475 0x3e442e4a3b8b22 0x2ee624784d490bb) (w 0xf7a5ddc10f1535 0x168454a4bbd84fa 0x2f061fa84c4977f 0x125a5e1c0b3007d)))))) (q (q (q (q (q (w 0x10844a14bc58952 0x8a41074bc78b0a 0x13ae2758b5e9793 0x6da5afc16b0369) (w 0x1c6c42a4bcb824a 0x21564c7838c8e37 0x194a4c7c2df0675 0x12cc1f94bcd8c6a)) (q (w 0x169c17b8862979f 0x219434688610b3a 0x218a17bc71b0d16 0x2c8440f86510c62) (w 0xbdc30782d305ae 0x1a2c432868d10c2 0x219c38d868f10a6 0x219c3468861164a))) (q (q (w 0x13ec4ce42f78e36 0x26a238dc5530aa2 0x2d4417b481f81fa 0x2186357838c85ef) (w 0x1952433c6611499 0x12cc5d149a986f2 0x18e2526c65307ba 0x2c963288b21895e)) (q (w 0x6ea5a8c3190ca1 0x5340cf4ba38236 0x108411985b297a3 0x189c31285da97a7) (w 0x2cfe59f867697ab 0x21fa5ebc16b1045 0xb2c14d4bd986b6 0x2f7611d829897b7)))) (q (q (q (w 0x2f7e2ca85970bb5 0x2e725ebc16d17ad 0x1e145184be19312 0x2f96069895a97c7) (w 0x2f9e1a983a907a1 0x2fa615082a70d3d 0x2fae1d1896d1739 0x2fb60ae81610d45)) (q (w 0x2fbe29c853507e5 0x2fc6007800d1045 0x21dc5f9c92f10f9 0x2fce5f9887897eb) (w 0x2f2601482911791 0x5025f8c00917e1 0x197c43e414181d6 0x2fe6049829a97ef))) (q (q (w 0x21f25fdc2c30531 0x124a5fec8730cc2 0x2fdc43c4bff8952 0x35e06b895a97ef) (w 0xa7251ac4ad1469 0x2dea502c29b140a 0x97c14a4c0187e2 0x21f432b88809807)) (q (w 0x301e1008586980b 0x2c2a604c16f0371 0xddc1f04b0b8952 0x30361688b069817) (w 0x2fc2607c3b707b9 0x2a92608c3bb076e 0x304e0628239084a 0xa5260ac22d0429))))) (q (q (q (q (w 0x113c49d4c178402 0x3066331887c9277 0x65c0cc827b00d5 0xdc41bb8bf09837) (w 0x2e5e5cb864e983b 0x307e0f382c313d1 0x253651882471299 0x75a5e2cbc509ad)) (q (w 0x1745024c2181c2 0x49c4e44c23853a 0x105e20b840c9393 0x27fa612c4d909aa) (w 0xad40ef4c2784c6 0xaf45f18b9c9853 0x30ae104833e97c7 0xa72616c66111b9))) (q (q (w 0x83a617c1d503a6 0x30c62c2858f045a 0x1e62619c7150719 0x1dd42e04799838a) (w 0x30d609381b68eeb 0x30de3f581270ed9 0x2a3a61cc40507e5 0xbf419e4c3b83de)) (q (w 0x2e3410981e90456 0x30fe15887c2987b 0x158632f85610b99 0x2bb2620c6ff050d) (w 0x1bd41434aed855e 0xfa42b289fe9887 0x2d6c21084d6988b 0x106426b4b5b8c12)))) (q (q (q (w 0xac20b4c478842 0x2e3220bc4d909aa 0x163a61ecc3d0052 0x2e72624c0290056) (w 0x4944bd4c4b855a 0x2c09b4c4d8256 0x7bc4c74c4f800a 0x1bfc35782870712)) (q (w 0xcec0958c20931f 0x158c2c74c51867e 0x31562ce858698a7 0x315e17083a50711) (w 0xcf262cc06d0375 0x6e2528c12514a2 0xe6414e4c5b82da 0x1ec04487b88733))) (q (q (w 0x202403b87c898bb 0x11ac2ff4c5d98ba 0x318604489ea98bf 0x6da631c10f0985) (w 0x1a544894c6582de 0x31a634685f898cf 0xe8c50fca1f0dc5 0x226c044880498d7)) (q (w 0x1f5c16588a898db 0x34004875e98df 0xb1415f800898e3 0xa54137825e98e7) (w 0x240ea829498eb 0x3400481d3001a 0x34004882698ef 0x31ee04c81ba98f3))))))) (q (q (q (q (q (q (w 0x3c63c4c7d8232 0xe6c33182fa98f3 0x31de0078c7698ff 0x146e28d84ab092d) (w 0x3206004800d0e3d 0x10b4518894708b5 0x3c6404c8388d6 0x34007882a9903)) (q (w 0x47c1a04c858012 0x2644154c87840e 0xe4e1c982949913 0x792645c42d113d) (w 0x3222646c0970132 0x2dc42054c89812e 0x32462ae858e991f 0x2272495c92b1149))) (q (q (w 0x161a649c8a307fa 0x8ac14a4c958aba 0x12ac2494c97845e 0xa741298a049933) (w 0x306660c88689937 0x3276117822b0525 0xa6a64fc2070539 0x4bc0dd4ca18132)) (q (w 0x105c104809c9947 0x311e62385b0882f 0x6ea652ca630c1d 0x9bc1ef4ca78052) (w 0x32ae2f0860a9953 0xa5404c822b0429 0x195c44a4cad8532 0x1ccc6144caf9132)))) (q (q (q (w 0x1a9c3b481ec9853 0x32ce21684589963 0x30d265ac42d08b5 0x11340cf4cb782d6) (w 0x97a65cc5390aa2 0x32760dc8c9d00ba 0x271261ac1791869 0x81c1a04cbb825e)) (q (w 0xdcc1bc8008997b 0x23404889c4997f 0xe541a04cc1825e 0x330e1fe8876872b) (w 0x2a12662c07b0f81 0x1aa663c42f0852 0x33260ca819908a2 0xf82665c4db0aa5))) (q (q (w 0x17444094ccd86f2 0x3124105829a999f 0x198c2b1858699a3 0x11dc1f94cd38cce) (w 0xb414d4cd588e6 0x108456c4cd7804e 0x336e328865319b3 0x12bc1f78ad90ca9)) (q (w 0xcea56cccdb0c72 0x16412f4cdd851e 0x8ac0f38c970536 0x164c2fd4cdf845e) (w 0x338e1da83da99c3 0x2e0e1f78a631705 0x1a12672ca630a95 0x2032557c99d155e))))) (q (q (q (q (w 0x10b428a4ce7885a 0x33ae1b483e099d3 0x125c07180070819 0x1a342e88b3c99db) (w 0x33be21085b2967b 0xb92678c64d046e 0x1bb438281fd03ba 0xe3400d80d30d46)) (q (w 0x1c4c14382890712 0x91c1e787211266 0xa24022838c83bb 0x1c84382c9330e26) (w 0x77612383cf03ba 0x16fa382c2470e09 0x16942c34cf3848e 0x33de4c2828a99eb))) (q (q (w 0x1f9267cc3690675 0x1f8a67dc89709c6 0x16ca67ec87f09c6 0x138c3b14cff883a) (w 0x9f44f44d018eda 0x34161b486549a07 0x26409582070065 0x34260e98c509a0f)) (q (w 0xb14685c36507c1 0x294e0928a529a1b 0x29ac2a7841d179d 0x2f3e32986550aa6) (w 0x343e1f783f108f9 0x10b44864d118a96 0x14b4219851e9a27 0x134420c8abc8867)))) (q (q (q (w 0xafc1de83da8833 0x16602c82949a2b 0xcfc19d80e105f9 0x14cc2f686849a2f) (w 0x197c40b45ed87e2 0xa5410489e89a33 0x346e0f3826f04fa 0x34761dd83b71901)) (q (w 0x260a02cc0590535 0x317268fc3ed153a 0xe4419d4d2188f6 0x25c4f34d239a2e) (w 0x349e1bd836a9a4b 0x34a616b82d317e1 0x34ae16882d517e1 0xb6a696ca430aa5))) (q (q (w 0x55a697ca6319aa 0x4644114d3181e6 0x10940ab4d33822a 0x156a69ac5b10842) (w 0x132c585427984f2 0x146e073851a8997 0x30722adc12f1899 0x46c6994b0b86ce)) (q (w 0x2e763478b9c983b 0x28c256ec54115b9 0x3c41e4a318d1a 0x28ae3468a2a907b) (w 0x2cba626c54518c5 0x4c465e4c638232 0x1ece29f87b2997b 0x2da2575c54715d5)))))) (q (q (q (q (q (w 0x15044aa4b698836 0x2f9e3458be692ab 0x31125d9c5451765 0x1c5c74c4583a2) (w 0x1e3e2b5878e971f 0x267a5f1c69517c5 0x150c5b1499f800a 0x176e2b485da96c7)) (q (w 0x2f525efc56717bd 0xa420b4bd58ad2 0x1e862a387a0882f 0x2a8259ac6911669) (w 0x140504aa18d26 0x1c09c409f813e 0x1a344b040a1826a 0x4e632d8866826b))) (q (q (w 0x312a433c68f17d5 0x1a5457649618d1e 0x2a2e29f8a8a95db 0x31aa5c0c68f1701) (w 0x1a344a64beb8d1e 0x1a7435b808a929b 0x1a760138b4c8117 0x153235bc2071719)) (q (w 0x5ac6644b4d99aa 0x3c600583b701e2 0x312e1b98b5107b9 0x2b36497855d1599) (w 0x3052635c7ab07b5 0xf6a664c0310b02 0x97a699c35f0772 0x34de14a805904e6)))) (q (q (q (w 0x17ba69cca4515dd 0x29142a94d3b87da 0x34fe1fe857a9a7b 0x10d26a0c7690ab1) (w 0x1c1094435888a 0xff448242fd85fa 0x1a043054d4391a2 0x351620684d68d03)) (q (w 0xcfa6a3c61b1891 0x34ec2d84d49804e 0x34ee330889e8b63 0x336a6a5c16b1795) (w 0xbd41a04d4d8412 0x78a6a7cc89024a 0xbb417a8c8504a2 0x354e00681d29aa3))) (q (q (w 0x16ca6aac5cb0ac5 0x27822d9c58716e2 0x2b6a5b8c59107ea 0x164c48c4d578a42) (w 0xff44664d59920a 0x11f42a54d5b9202 0x12ae1f783f10956 0x2b26aec11b036d)) (q (w 0x1dc42cd4d5f80ea 0x1dc632b8d168b37 0x345a6b0c2291a45 0x14c4cf4d638452) (w 0x34260958d08933f 0x3596628820703a5 0x359e092812b185d 0x6ea6b4c4230aa5))))) (q (q (q (q (w 0x26e41ee4d6b812a 0xee41ee4d6d86be 0x24042c989149adf 0x23f42c9890a9ae3) (w 0x35d60078c2e9ae7 0xafc1628c73001a 0x3400787489aef 0x35e616282bf18e6)) (q (w 0x1d8a6bdc8a306be 0x35f6004800d001e 0x8bc15f835f06d2 0x360651888ac9aff) (w 0x3602647cc8f0b1d 0x6e26c0c77f0cae 0x21145154d8382fe 0x361e04b81ba9b0b))) (q (q (w 0x19e26c4c42d0a2d 0x363633b8d8b97aa 0x170a6adcd5b0989 0xe4c4e34d8f885a) (w 0x10621280408727 0xcf2212c6670ac5 0x14e45214d918246 0x11be23785da9b27)) (q (w 0x7626cac00f18e1 0x365e004800d001e 0x20f26ccc2090b65 0x3c0e94d9b85d2) (w 0x23326cfc00d1b3b 0x1c726d0c7d708d6 0x33f443846e18dc2 0x33f62c986408e3b)))) (q (q (q (w 0x2cfa6d1c9ef0bfd 0x1a645184da5936e 0x27bc51846999456 0xecc0b9839a9b4f) (w 0x36ae017833e9b53 0x1c7a6d6c24f0529 0x189c4cd471f80ae 0x35260148d489b5f)) (q (w 0x36c620e841b0ca9 0x36ce27784ff0265 0x18e617982e90c71 0x1ee238fc0270e3d) (w 0x16c44f94db58562 0x36de104833a8b63 0x305a592cb251a09 0x197c4094c17858a))) (q (q (w 0x2c8432a4d05902e 0xde42d28b218ca2 0x153c118885e9b73 0xde43284dbb87c2) (w 0x36f41b98d969b7b 0xdb46cb4dbd8ca2 0x4b461b4dbf86c6 0x3c3b64c378972)) (q (w 0x1d926e0c009001a 0x370e007800d0012 0x1bd614486f5079d 0x3716007800903a9) (w 0x3c00680091059 0x91c3ba89569b8f 0x3c32b8c708eeb 0x31c61ee83b9077a))))))))) (q (q (q (q (q (q (q (q (w 0xf742d4867d0ca1 0x18b43284c7198e2 0x1e1e12387869b93 0x19346e5c99d0a9d) (w 0x31c41eb860b0b4e 0x169c3268aae9b9b 0x152430446498c92 0x153a326c64f0d0a)) (q (w 0x1924326864b0cf6 0x3392324cc711b9a 0x291432786330d06 0x1552326c6490bca) (w 0x19342d38601133a 0x155632485e5148a 0x1faa300c07b1199 0x21e2324c10f01fa))) (q (q (w 0x3652326c869048e 0x1a14169867b862a 0x2abe32b8a950c16 0x67c0cc805300d5) (w 0x373613c855098e3 0x14014825f0531 0x14fc2a088089b9f 0x200c07f88889ba3)) (q (w 0x3fc4384dd38fca 0x21ba6eac6490fc6 0xf7a65ac879196a 0x2abe32c8aaf1b9a) (w 0x2552340c3d70d01 0x426e6c28912a2 0x243a44dd7801a 0x18226ecc00d001e)))) (q (q (q (w 0x1a04557867f139a 0xa244c2845a8d03 0x1a063408aaa930b 0x1b8a4e6c0771b99) (w 0x106c48d4aaf9882 0x1a34344491b882a 0x376e087832c9883 0x6da6eec3f50065)) (q (w 0xabc1e94ddf804e 0xd2c0e083d09bc3 0x3796171832e9bc7 0x1e424d4c5a51351) (w 0xc1417286290e0e 0x2f3e27f8bce8e0f 0x2d620f80b5007d 0x379e513891d114d))) (q (q (w 0x255c43c81f511f9 0x18144524de98516 0x1a3c4c44deb921a 0x174467949898c0a) (w 0x37be29c8a9c9bdb 0x37c63f781c11021 0xf7a588c34d1621 0x1646284df38596)) (q (w 0x37de25785029beb 0x11726fcc2d107bd 0x7ac5234dfb87fa 0x1a342358848948f) (w 0x215642a85149bfb 0x6b26ffc1ef0b65 0x2732700c16300ee 0x1dc40549cd848e))))) (q (q (q (q (w 0x38162ad81b69c07 0x2bf25d6c6271759 0x5b44bd4afd8752 0x136c2a64e0798fa) (w 0x1e42705c5211c13 0x383618486291762 0x32c2707c76703d9 0x384e33a8e118c4e)) (q (w 0xa1c144801b03f9 0x385e04a8c089c2b 0x25ea70cc01f03f5 0x18f433a417382e6) (w 0x5ac4df463d8bf6 0x1a7c3748e14937f 0x387604a81b89c37 0x387e34f86e903f5))) (q (q (w 0x279a710c66111a5 0x1ddc2df49e7811e 0x31266248c8e9c47 0x3592712c16d14c9) (w 0x57c34b4e27812e 0x38a62ce865082bf 0x33d2715c4ff0ca5 0x9cc4f94cf58402)) (q (w 0x388c6204e2d92de 0x11ec3064e238ba2 0x21843714e2f8f96 0xb24161883090c3) (w 0x153c29a8cd49c63 0x2a7471ac5531c67 0x70c3e58e37961e 0xf4471dc7eb1c73)))) (q (q (q (w 0x1a3c49c87211bc6 0x70471d4e3d8746 0x38f671e88709c77 0x38e455883231585) (w 0x58c71e834b0fd6 0x21c433088d31316 0x202c44e83a30d1e 0x317a71cc88911ba)) (q (w 0x26fc3f54e3d857a 0x25c3e5897b038a 0x25ea71fc0950132 0x4545af4e4180ba) (w 0x390e498893896bf 0x39161a58bcf0fd5 0x3902723c3431366 0x390606f829919ae))) (q (q (w 0x392633c85b90a29 0x1a3c1e88e430e41 0x22744388e470746 0x381c3f54e438cc2) (w 0x6e406f81c51c0f 0x28c2723ce3f0376 0x1c9429089ef15b6 0x17441d186051312)) (q (w 0x26241a58e069313 0x391c3e582cf11b6 0x6e406f8e41053e 0x23647218e3f0376) (w 0x222444e88710cbe 0x298a703c8dd1c72 0xeec4184e3995a2 0xf7c1b88d769c87)))))) (q (q (q (q (q (w 0x25546ea806d07ba 0x1b45ee4e4b9536 0x20c25eec1ad071a 0xf7c1f083bb06ee) (w 0xedc1b883dc9c9b 0x2f72726ce4d1c9f 0x3612728c94b0d5e 0x2ab442489b708c2)) (q (w 0xa7c16688db0d1a 0x1f846668e429b0b 0x1a2c46f8e5387be 0x23646c28e510dc6) (w 0x197c33088d302c6 0x236c34686e29b0b 0x392c4a583df059a 0x234c4c58d85073a))) (q (q (w 0x202c70388890cc2 0xb1415f88309b0b 0x39567268e4b9c9e 0x337c721c3b71c85) (w 0x39661ef83e11caf 0x6c26c2cd8511b9 0x1faa4c9c38d1326 0x1f2c41881bf1c9e)) (q (w 0x396e16282cb057e 0x202c72d865f1cb1 0x361646e8d851c0e 0x381a72cc65f11b1) (w 0x27bc6204e4b9c96 0x18c41b986529cb7 0x397e0168a049cbb 0x6e40dd816d026e)))) (q (q (q (w 0x392c32f80f1191a 0xafc41882cb1b0a 0x303a6c2ce07058a 0x361446e4e4b86e6) (w 0x237432f8e569b0b 0x381c6c283df07c2 0x381e66a85529b0b 0x1a5a72bc4ff02a5)) (q (w 0x8ec14b4e618216 0x1f2c1678e40852f 0x38fc72381b90376 0x262e330898a9cc7) (w 0x2f72710c1631c41 0x2382732c6cb0e26 0x6526c2cd850cae 0x2a742a74e6784ee))) (q (q (w 0x39ae0148c149cd3 0xa6270fc2191c3d 0x361446e4e6d80da 0x39be32b88dc9b0b) (w 0x153a738c5a71949 0x39d65bd8e7389ea 0x39060dd8e410371 0x2ec73bc4b1033d)) (q (w 0x39e62a7855119aa 0x153c2a884f719a9 0x1a1432c82789cf7 0x32ac66f4e7d8aa2) (w 0x1a4467e4cab846e 0x1b5636a8aea9cff 0x2364740c65f11b9 0x3a161238e589d07))))) (q (q (q (q (w 0x3292743c42d0f0d 0x235c46d89d515a2 0x310e621860495a3 0x27b4744c44f07e5) (w 0x3a362a98e8b8c1a 0x11ec747cae516f6 0xa7c15687cb1d23 0x7d44b188db1886)) (q (w 0x258e46c824711c2 0x175c749c1ed19e5 0x1a8c34f87671d2b 0xe2462b82e30d2e) (w 0x7c438987730e0a 0x1814621872103e6 0x2dea382c2470746 0x11ec3068ae51d12))) (q (q (w 0xab446d87cb1706 0x235c382829f055e 0x26cc74088d912c6 0x21c441788d51162) (w 0x3614470889d10ae 0x369437b47739112 0xd0c7224963850e 0x153c29089629367)) (q (w 0xd0c1a587eb09fe 0x258e1d1868f1886 0x1144609cc130c21 0x154452284ff089e) (w 0x236c3e5847b0aa6 0x310e14f82af055a 0x258c0fa89b30e09 0x3a0446c82471886)))) (q (q (q (w 0x2354458889d0ee6 0x361442b8871105e 0xa1a382c88911c2 0x7c41ce8247168e) (w 0xa340d4832e8ee7 0xa3419381b092c7 0x56e0ad815e864f 0x7cc0f8815f8d3e)) (q (w 0xe2462b8963074e 0x1abc38886ff1566 0x262c55649638dc6 0x202c710838d1322) (w 0x238446f868b1112 0x20c3b989fc9317 0x197c46c832700fa 0x1b8c55986ad0dfe))) (q (q (w 0x20bc46a88b1129e 0x38846c2885710e2 0xe9c46f868b1016 0x1c1444488e11316) (w 0x4147304773934a 0x215c74287729317 0x2b423b9c8891b0a 0xa24146829f03ea)) (q (w 0x2b9474585509367 0x369604488c0968f 0x2684556868d1366 0x391640587171322) (w 0x1b8c35686ff064d 0xb4c4184327929e 0x2e641ec86310466 0x375427f837b1c56))))))) (q (q (q (q (q (q (w 0x26cc37e86ad0362 0x21c4193868d11b6 0xe3c1c6839d1b4a 0x202c71088711c8a) (w 0x7c44fe4327934a 0x2e6611e824503e6 0x215c3b98e85064d 0x22246c2870511c2)) (q (w 0xdcc1ee432791ba 0xb5c1698e431062 0x369646d87739ca6 0x1bc3e54e219456) (w 0x7cc0f882d113fa 0xde414382891062 0x394c1ee829f06e6 0x2acc1c6839d074e))) (q (q (w 0x264441788d51162 0x391637186ff155a 0x3a5250fc247143d 0x7c435289fd0ed2) (w 0x287c14681f503e6 0x1bfc32f88d9048e 0x22c455686e3143a 0x5940b3882f11aa)) (q (w 0x237c34588d31262 0x19840ac81b900da 0x2644742838c9ca7 0x237c3458e53155a) (w 0x361442b832711c2 0x2f52729c88910e2 0x3e44d14e618556 0x1b414f81bb07c2)))) (q (q (q (w 0x24c24d1c28d050e 0x394e7298e858cc2 0x6dc744c1711261 0x27f402485c29d2b) (w 0x3e4372832b03da 0x7cc0f881bb0d3e 0x255c143806d03ea 0x1b8c50e86ff0e22)) (q (w 0x3a1474bc247155a 0xf7c14f865f11b2 0xe741d383a5163e 0x22c446f868b1ca6) (w 0x2384438882f11aa 0x215c19387051112 0x29144c14e539b0a 0x26846208da49d33))) (q (q (w 0x26440ac838c9b4b 0x268c036870b0372 0x3882385c247051a 0xe3433088d30a0e) (w 0x1bdc6d28991136e 0x197c46c82470e16 0x1344fe450783ea 0xa9450f87770b82)) (q (w 0x26cc3468c410ba2 0x5640dc806d0512 0x7cc41788d51162 0x91c6d2870b03e2) (w 0x36f24d1c65f11b2 0x275416985870c26 0x391434688db15a2 0x369438581ef1346))))) (q (q (q (q (w 0x235c32f88d9048e 0x141e4708e850a0e 0x23544588e971cb1 0x236c742868d105e) (w 0xf7414f83430ee6 0xe741d383a507be 0x2912283c8e10a0e 0x15442a986138a72)) (q (w 0x21c42838e528e17 0x1c144448d8510ae 0xc9e73788dd064e 0x2882283c4a50c55) (w 0x1f43514705951e 0x11ec2a8407d8106 0x1dce6ea880a8107 0x236a438c4ad1d15))) (q (q (w 0x287c46c49a385a6 0x27561bd8e2a9367 0xe324a8c9510511 0x1c4c3a989b71c92) (w 0x2b72510c7210e46 0x394446c875b085a 0x2b4644481630cbe 0x361619b84cb0c41)) (q (w 0xe341c480d31769 0x16466b8c208713 0x2ed61048c2b0676 0x1c4c54d89530715) (w 0x58c1e987210d96 0x32ae1648caa9b4b 0x2eba601c0591805 0x270e4e18dc90842)))) (q (q (q (w 0x18d42d784210ca5 0x2e8c4054baf973e 0x18aa710c06d00ee 0x18ae32086450946) (w 0x1c841ac87130711 0x77612383d303ba 0x11e62cf84790c1d 0x17fa722c2af0f51)) (q (w 0x235c724c5931292 0x31644ab4e5391be 0x58c5ee4c598dfe 0xc3c188833a97bb) (w 0x216c7138e409cb3 0x19844698bdd1016 0xd0c46e8889064e 0x1c84356899107a2))) (q (q (w 0x24e44a78aad053e 0x23841d1868f1702 0x2ed25eec89d1112 0x2e741e8829f0686) (w 0x2372713c3a30d1e 0x2f7642b8bdd1d0a 0x91c1408bad0af1 0x173c2c886750712)) (q (w 0x1f2c23d860d0c1e 0xa843b583d111b6 0xa7c15782ad054e 0x1ebc39087a30d5e) (w 0x235c49c86e31702 0xc9c18f882f11aa 0x227444483a30d1e 0x29943e5428191be)))))) (q (q (q (q (q (w 0x6dc501855b055a 0x58c4058af500da 0x1a3c193866111a6 0x56444e88890746) (w 0xa7c1568e2e8af3 0x22c42e785d703ba 0xc9c18f882f11aa 0x227444483a30d1e)) (q (w 0x1e8c7098cf283bb 0x1c4c15382a10eee 0x1a3c1c688670e2e 0x7742bc82470746) (w 0x23641238e4511b6 0x1a3c41788d50cbe 0x237c44e88890746 0x23845ee82810ada))) (q (q (w 0xa061578b8083bb 0x77674281dd11b9 0x237238bc5310aa1 0x2b9474641dd83ba) (w 0x2eb604489549407 0x19d471885d111b5 0x33c6d2870706c6 0x148c54d838b053e)) (q (w 0x1b2c3898e65136e 0xc7c39087231442 0xc9c31d83a30d1e 0x35a383c88902c6) (w 0xe2c12180d78602 0x34458b4713871a 0x255454d807f010a 0x148c38987190d5a)))) (q (q (q (w 0x23042168ad10a2e 0xa7c1108e510eb6 0x58c3838b9d07a2 0xc7c41788d51162) (w 0x222447083a30d1e 0x3a0446c81dd113a 0x25c7024707864e 0x1c4e193815915ea)) (q (w 0x236c3e582bd1461 0x1184522847108e6 0x27bc290870b0a9e 0xe8c34787251442) (w 0x6f43188d848e47 0x94402e88310da6 0x35940ff80970532 0xd0c2af885b1bea))) (q (q (w 0x2e741e88e27053e 0x1c1c40587130e46 0x23841d1868f0cd6 0xc9c0ee889d1112) (w 0x1b4e4698e8111b2 0x310c43385790cd5 0x22243698857048e 0x23640ee88e1113a)) (q (w 0x30b44988c2d1d02 0x16ac1f941dd9cde 0x164c3fe8ce08af3 0x10b450d46d38d26) (w 0x1c4e0ff8d168e0f 0x11cc391ca450a9d 0x1ff62398a448eb7 0x1faa3adc75b0aa1))))) (q (q (q (q (w 0x1f2c27b882f838a 0x219e041854f16f6 0x22c671d8e631015 0x1b43f5835b0de9) (w 0x21540ac8af512f2 0x197c46c8247085a 0xe8c347831f11ba 0x38ec40588d31112)) (q (w 0x1bd619381dd113a 0x215629a8a630e15 0x22c442b86f511be 0x23840ee88670a42) (w 0x255a46ac8c1113a 0x219a50dc2471866 0x11ec5014a218a62 0x22c442b82ad0f96))) (q (q (w 0x288446a829f10ce 0x219a458c89d03ba 0x77444e88b10a76 0x6e40b6855a90cf) (w 0x38ec4058e3f0376 0x236432f8b8e9163 0x352c0b6894d12f6 0x7143f589791c42)) (q (w 0x202c470831f1112 0x215c2a884611c76 0xc9c44e81dd1162 0xd6c4c48e8291ab) (w 0x1f2c73d89898fd6 0x222446f8e5311aa 0x154423088e10d2a 0x235643388db113a)))) (q (q (q (w 0x1d6c27f882f0f95 0x77446a882f8a9e 0x22c442b82af113a 0x236c0ee889d064e) (w 0x1bd446048b190ce 0x202c72386f590ae 0x14840ee889d1c76 0x46c6b586f491ab)) (q (w 0x77444e8e3b1016 0x23543e58989064e 0x2274444886711b6 0xdbc5e746f58a42) (w 0x14d466a870a91ab 0x1fac0e287cb1313 0x38fc7204a0391aa 0x1bd414f82af10ae))) (q (q (w 0x22c450188df0a62 0x22741938e3b1016 0x238443388db03ba 0x1c966d387248deb) (w 0x25e237ace6f0de9 0x219e71d880b1d12 0x12c4582855b1d29 0x153c41788670a06)) (q (w 0x38ec405831f14ea 0x20bc2988930905f 0x77444e83270dea 0x390c6fc883083bb) (w 0xc9c0ee835f06ca 0xf8416a8e428deb 0x1bd60ee86f507ba 0xda42ce82cd1581)))))))) (q (q (q (q (q (q (q (w 0x219e52e82e6905f 0x1d32458c2ad1421 0x35424381690d92 0xa1414d82f682d3) (w 0xa1614f806d03de 0x1b260e780d310cd 0xeb2433c2b707a9 0x1540ce43ad8dc2)) (q (w 0x25e61fe8a0e8dc3 0x25ba501c3450d3d 0x371a4b7c27d04ea 0x16942c64a0f87fa) (w 0x288625986389423 0x2b465048bd90fc5 0x28be5048a2f0fcd 0x12e46ea81030fb9))) (q (q (w 0x2f6604481ae962f 0x346e24bdd81fe 0x26ae0fa89aa985b 0x30ce3ec834d0f81) (w 0x310e1e983d1055a 0x1f126c2c1d30675 0x2b0a6d3c89b00f6 0x33dc6fd4dc582c6)) (q (w 0x81468b4cf783ea 0x1ab414189549beb 0xe8c4a78b8110c2 0x159c31f428382c6) (w 0xd0c19f4e058ad6 0x384e14583d503de 0x2064400834d1645 0x38862ce86549647)))) (q (q (q (w 0x375a0b9c17502e5 0x60a6ebc009001e 0x21a2713c005000e 0xfc0ab4e2f82c6) (w 0x36160eb8d849c63 0x44a505ca0b1215 0xbb46c841138d82 0x104c3c746c186c2)) (q (w 0x1a4c1578b108f1f 0xeb613583ac9b23 0xcba71dcbdf0bfd 0x1a3c14149fb93f6) (w 0x38fe34a8e448507 0x53a720c6390ca5 0x7d469f403b8076 0x15f61fe857c9a7f))) (q (q (w 0x391646485d11195 0x233a728c923032d 0x1d82729c86f069a 0x398e0068009001e) (w 0x27ca3b7c1f10edd 0x1a8a732c60b04fa 0xfd46184e6f82ce 0x39be0b28e6e9d03)) (q (w 0x2b4a741c6310ca1 0x9f43054ad3848e 0x3a261368c2c9d0b 0x3a2e44b82471215) (w 0x23226dacdb51029 0x241a746c88712ae 0x206a74ac893048e 0xb6a74bc89912aa))))) (q (q (q (q (w 0x200a74dc1e903d6 0x205274ec8870112 0x3a7e401881b129a 0x1f2261fcc3f1125) (w 0x116a750c8cb0562 0xec46fc473b8e76 0x3400488349d47 0xff447f4ea5801e)) (q (w 0x23b40b188969d4f 0x3aae1de8df89d53 0x3ab607f8077035d 0x2c92757c2d51999) (w 0x7a41148233170a 0xd944c04b8586ca 0x230c03d87cc9303 0x3ace72c8d169d63))) (q (q (w 0x6540cd84b501ed 0xcf41068132896b 0xf6275acac10676 0xedc6ca4eb785a2) (w 0x370a75dc3bb1d73 0xedc7524ebd960e 0x199c4844ebf8776 0x3b0e25784d49d83)) (q (w 0x399a74bce9711dd 0xeec75b4e678776 0x22640b188ee9d8b 0xf741db8d529d8f) (w 0x30346ca4d539d8a 0x2dae1dd8b6a9d93 0x3b2e44c82471219 0x36526fac1e91be9)))) (q (q (q (w 0xe441ed4ecd875e 0x26ce4d988888723 0x367600680091b39 0x230a4fbc93913ed) (w 0x6ac0448e9d02c6 0x164c4fb4ecf835e 0x3b4e1de8d949da3 0x79c16b85a113e5)) (q (w 0x3c0e98cf89dab 0xbc2668a7e9daf 0xf665b583d8899b 0x388c55785571bfd) (w 0xeec6ca4b6b848e 0xbae08b82ea9bff 0x317a71dce3b0bf9 0x345a76cc2b11292))) (q (q (w 0xc3c5604ad995b2 0x2b0417e8d169db7 0x15402e819485fb 0x1f542e88ce080ab) (w 0x1f4a76ec7db0fa6 0x20f276fc7c3143e 0x287c47e4ee185da 0x287c4854ee3911e)) (q (w 0x164c59e4ee5912e 0x3ba62e889089dcf 0x161a775c0891199 0x3ada776c2050466) (w 0x263c3714eb78762 0x3bc630d8eec9ddf 0x2cdc10283e11592 0x3bd651588e89de7)))))) (q (q (q (q (q (w 0x361212dca1704b5 0x6dc0dd816d1a92 0x216e42d8a179a12 0x3142684c08d1b05) (w 0x2cba628cd85041a 0x33046514ef78256 0x162e30f858a9df3 0xf7a30fc61d0681)) (q (w 0x272742c2d31d0a 0x5ec5e54efb80ae 0x1d8c76887609dfb 0xeec4ed4eff8e92) (w 0x6dc77d81ba93b7 0x12d2780c12f1df7 0x5b40dc80511bfe 0x3652781cd4b0ebe))) (q (q (w 0x1ec4674f0585a2 0x18043eb4f078fb2 0x10611c80408c03 0x379a05ac0230169) (w 0x6cc38f423984fe 0x30de08e8c368e3f 0x37ea58bc31f162d 0x14fc6594de78a86)) (q (w 0x37ee34a8e3c9967 0x36e2078c1eb01e1 0xddc6dd4db983d2 0x20be2d4882e9b77) (w 0x166a670c69119c1 0x12a4255459b8ace 0x92e0e6824a8957 0x39c2708c1d11c21)))) (q (q (q (w 0x73c5cc4e3d87de 0x2f762a18bdc9733 0x31824fec1cf13f9 0xda45924c618a8e) (w 0x32760f38c9c964b 0x38ea36ac5470da9 0x1a5442c4e3b8d16 0x1c7e06f871e90b3)) (q (w 0x2e82674c53f19d1 0x15ac7084ba18836 0x15062a08e009c23 0x2c42458c6931161) (w 0x1a344244b118d26 0x38061af8d949093 0x3652738cecd07b9 0xac43eb4f0985ae))) (q (q (w 0x2cdc1d78d609e17 0x1d7a786c3dd07c2 0x9dc16d4f0f82fa 0xecc6a584b507be) (w 0xd9c1af836502de 0x1a740158bc49e23 0x3c4e1398c2c978b 0xf741dc8d6107c1)) (q (w 0x3c5615889569ac3 0x342a78bc8d911b6 0xd7c6b74d0b85aa 0x3c6614f8b549adf) (w 0x15c5288d491389 0x3c6e09781b70376 0x189c312835d08dd 0x18fc32285fb0bfe))))) (q (q (q (q (w 0x11be4a38de686bb 0x1fcc3ea8ead1029 0x11be2378c5e8c7f 0x200c6da82471ddd) (w 0xac43e94ead9026 0x3142777c2471d2a 0x2b942814f1d94a2 0x3c8623e8f1f8aa6)) (q (w 0x3c4613f8f111e19 0x358a790ca6d1e41 0x3c441f08b371d36 0x28c44484d6384fe) (w 0x3c9667d88889e47 0x138c793cd7113ed 0x1fd446e8915121e 0x2d2c6b18f298686))) (q (q (w 0x37d459b4d6384fe 0x3cb60bf875e9e57 0x3cac1b2835f1e05 0x2d2c7888d63171e) (w 0x3adc7384d6384fe 0x358c7518d0b1c02 0x6ec05983e09ce3 0x2ce08d8367135a)) (q (w 0x9fc1098e5905f9 0xf747388d0b1dee 0x389478e42139ac6 0x3bfa109cd630426) (w 0xd7c7644d019a02 0x84e6b18d0b0426 0x6ec01180b3007d 0x260408d8d1f135a)))) (q (q (q (w 0xd7c1698d948167 0x358e4c083dd07be 0x303c6ca4e718426 0x26041f082751dff) (w 0x27da781ce710426 0x3654271827d15ce 0xf5c3fa88dd122a 0x2cc4c0834306be)) (q (w 0x84e7818e710426 0x5fc0dc805b0a3d 0x39c62958a6295cf 0x154c30884211e3d) (w 0x36a61788da89e07 0x1f5c3fa8b31102d 0x12d40ac88dd1663 0x1ab41ee835f1b52))) (q (q (w 0x6fc3e94f11929e 0x39dc2a74f2f8fe2 0x9b47884e778a6a 0xd9413f82db04ee) (w 0x3c1410983dd07be 0xf741af836507be 0x1f340df87ec9e23 0xecc7884f31901a)) (q (w 0x9fc1b38f0c9e23 0x342c6ca4f0d9e22 0x2d0c1d783b11e1a 0x3fc5794f0d9e22) (w 0x234c0df85409e23 0x1fac40587cb1112 0x225478888ea8a83 0x15043fa88170fae))))))) (q (q (q (q (q (q (w 0xd7c6ca82d10a83 0x3c341ee83df06ca 0x3c46109894f0d5a 0x1502799c3651b29) (w 0x84c4a786ad1e1a 0x84c6858eba8427 0x58c50d42139e22 0x3aee62f88cc8a83)) (q (w 0x3cac788c7d71ae2 0x243c1b383e1053e 0x3c3413f8e371e6b 0x84e49c877f0426) (w 0xf741ef835f1e09 0xec47664f059a16 0x3cde1db8d7c9d9b 0xf7c7828ba918e1))) (q (q (w 0x3ccc6fa8d949753 0x35c45d483b70776 0x11842818b350962 0x14c42a8854f14ea) (w 0x24544878a6d09c6 0x24e410987f511ba 0x2a742a94ba99e1a 0x14ac2968cd51e0b)) (q (w 0x9fc79a4f399cf6 0x2ea478689390efe 0x84e1098ba91e72 0x84c13a89811d71) (w 0x3cca5d4c2131ac6 0x2ea43f083e113b6 0x13dc5bd42138426 0x3476b4ba98a9e)))) (q (q (q (w 0x2e146b1c83d0012 0x2c925c2c275075e 0x354a76bc1e90466 0x354e68b8009001e) (w 0x2a1c22880a3017d 0x3ad40058d3919aa 0x13d44ec86510082 0x2992020c3690ca6)) (q (w 0x29443af8cd5133e 0x8342d184f50082 0x396456086510ca6 0x2cdc6a9830f0632) (w 0x2e1413a827f13b2 0xda41f08ed7176e 0x20bc32840418426 0x28e1b4830f0632))) (q (q (w 0x28c592859d05f9 0xf845c28ed70082 0x9fc1098369176e 0x18fc0df88148083) (w 0x102109c7d50fe6 0xf741de8d951ac2 0x39f231fc0411ade 0x255a417c54f0c6e)) (q (w 0x268444a89090c02 0x365432c82d10d12 0xd941ef829f0cba 0x3b4c0208d6f0c7e) (w 0x1046b7863f06ca 0x18fe1b283dc8083 0x385421c83e90ddd 0x91c5188ded0b82))))) (q (q (q (q (w 0x197c6e144398ba2 0x164c2ca86250872 0x26843bb85670b2e 0x31044fb893d13de) (w 0x398c6e08c7909c6 0xc7c4268d7d1062 0xd9c1af83430082 0x1654236899a8ddf)) (q (w 0x212431386250b2e 0x1f0c4488a5506ba 0x2214412889319f6 0x1f9444b8899111a) (w 0x24e43ca877f1112 0x165431284389337 0x38146ac85970b26 0x1e543bf89f7127a))) (q (q (w 0x26845568a1d1272 0x11844244b258d12 0x136c27185530ff2 0x1c246f64d39964a) (w 0x34e448c89030ba2 0x24e43bf8247155e 0x3b42384caad143a 0x242c3f888fd09c6)) (q (w 0x174467047098e12 0x237c46b88d91a73 0x24e43bf870911c2 0x25942b28cb08e13) (w 0x354e2e88ded12ce 0x27dc2c88bc10b19 0x23843d7874f09c6 0x1dc40d8c5901f2)))) (q (q (q (w 0x1b8c6a987f90fb6 0x287449c87a30efe 0x26844ab856d155a 0x2abc0e581ef0d12) (w 0x2dac48c4bc1848e 0x11b43994b6b9782 0x165c2ca81df1c76 0x29544fb86270c4a)) (q (w 0x22dc3f888f309c6 0x243446c87d31076 0xc7c3848b6b1216 0x11b649c87950efe) (w 0x1ce42b984110801 0x1cc10f81df098a 0x27dc31380f900f6 0x295462c8957155e))) (q (q (w 0x1f544838e9509c6 0x20fc47a87f30426 0x11b4488891311b6 0x1d3c4d086ad1336) (w 0x1a244a786e30f2a 0x379a109c9390f5e 0x3c1c467821f88d6 0x84a200c7d91206)) (q (w 0x1bbc13082d10cbe 0xd0c1b38663053e 0x10431f83df07ba 0x11b6235894c8427) (w 0x20f4310885d0681 0x2abc311874f03de 0x138c123893d0f5e 0x365c4188c791b86)))))) (q (q (q (q (q (w 0xa7c1698dc11afa 0xf7c1a1835f06ce 0x84c32f866307ba 0x3382109c0410c7e) (w 0x226444885d11292 0x1e54271835c8c7f 0x20ec45b87f10efe 0x18fc50f8939121a)) (q (w 0xa7c4d98ee30b26 0xb7c6858edf1dca 0x10433182291592 0x2b247788213073a) (w 0x241a31fc0410452 0x5a2384c893143e 0x130c515849d0a16 0x10ca0b4c8891122))) (q (q (w 0x130c4738a9d08fe 0x287c78b81630eca 0x3b2c025815902d2 0x268435682890362) (w 0x253c03b87a30e9e 0x3ab449c87af0d12 0x36ec5a5820309b6 0x3e476f87090c7e)) (q (w 0x2b2419f82df05ea 0xa7c1ce8d0b0452 0x10410983d70cc6 0xedc63c416984fe) (w 0x84c331820384ea 0xedc6e1450b8082 0x18fe371898f048e 0x5a414f839d0a16)))) (q (q (q (w 0x5a6109827507ae 0x164c03d846b08dd 0x224c3e1888f110e 0x5a2237c889112e) (w 0x31e20b4c0410cbe 0x198c1b287e10776 0x104109816907c2 0xd941dd86ee8a17)) (q (w 0x84c0b483e10cc6 0x15944ad46ef8082 0xe346f6896501a6 0x3af42e88a1f048e) (w 0x28744c889390f46 0xeec6be485d955a 0xc145f2494986ca 0x1fe452a8a1f071a))) (q (q (w 0x23ec470890d1d96 0xaac152894910ba 0xd0c3f0839d063e 0x24e43ca836706ca) (w 0xf843318aad1322 0x256a42ec0410426 0x189c06989f7044a 0x29541c6826109c6)) (q (w 0x3a543848e630fe6 0x244448988db11ea 0x1e544c886ef10ba 0xc7c2858939155a) (w 0xd941a187e1073a 0x5a41f0866306ce 0x2a920b4c0410426 0x5a2285c5531446))))) (q (q (q (q (w 0xf820b4c0410cbe 0x260433182130406 0x1912101c04102d2 0x222c2c8842d0e76) (w 0x221c03d86611d0a 0x3c0c230847b0f86 0xf5c63c8cfb04fa 0x80c1a1835f06ce)) (q (w 0x84c44488971122 0x5a44c086630cbe 0xe7431f42038082 0x84c1f08275053e) (w 0x1040b489810cbe 0x17bc4f442038406 0x10432f8a6d1a06 0xf5c1b381691302))) (q (q (w 0x323a109c2130406 0x18fe006800f03a6 0x1c266cb86ef8012 0x1cee46c84e30fe1) (w 0x260410989db0e11 0x5a6101835f02d2 0x24006800f1a01 0x195c0b442039062)) (q (w 0x34e46bc40418082 0x235c27187ee82d3 0x16c62d889e88427 0xf7c1f083b11e65) (w 0xd7c1ee43b18fc2 0x36646b68d968e13 0x365242ec2bf058a 0x164c75d48d7858a)))) (q (q (q (w 0x243c4cdc77f1293 0x1dfc4808edd1202 0x266c3eb49b39272 0xa7c165890f1272) (w 0x2174480804105ee 0x266e48a804105ee 0x3ca2511cf27121d 0x2a964cd83e106ce)) (q (w 0x36641048d550529 0x266c1f08365154a 0x31da4cdc04105ee 0x260417b82cd0fc2) (w 0xf7c68d82f6954b 0x1044cd8aa505a6 0x2b2657988149337 0x2d2e104861b0675))) (q (q (w 0xe745158d570bf1 0x1e741ef89b713de 0x25ac322829f0f2e 0x80a3cbc5930ba2) (w 0x25ae6bd879d960e 0xafc1db81691b85 0xf841ee829f058a 0xd0c1e2896a82d3)) (q (w 0x2cf24b5c36506be 0x136c39d855308c2 0xd0c4b585931da2 0x1dfc02082f702d2) (w 0xafc79b496b9272 0x2dae1f083dd058a 0xd7c1b28d7f0f39 0x26ea3cecb6b0686)))))))))) (q (q (q (q (q (q (w 0xd0c1f083dd076e 0x1fe46ac84e313ee 0x1e763ce896b11c2 0xb1415f83b71cc5) (w 0x26ba4b5c3e107ba 0xd9410189af8776 0x80e4b5834306be 0x266c17b865f0f39)) (q (w 0x10417b82030082 0xf7c02c8c748407 0x25ae42e879d8412 0x124c5ff83ef1c61) (w 0xbac64386210cc2 0xf7418c82ed062e 0xd9c1f082cb058a 0x31044f7816885d7))) (q (q (w 0xbac4dd8e631afa 0xd9c1f082c5057e 0x197c4b5855f0406 0x266c020866305ee) (w 0x80e1168c0282d3 0x276c175c9f30b62 0x10433182f7059a 0x124e4cd81690cbe)) (q (w 0xa6c66b8d470681 0xb343ce4bc18412 0x104249866305ee 0x1064cd81690cbe) (w 0xb344e383bb05d5 0x5a632f866305ee 0xfca249cee919c1 0x153c29a853116d2)))) (q (q (q (w 0x32e23ceca6b0aa6 0x9b41f98da901ee 0x1e7427484ed1b2a 0xecc1ee835f06ca) (w 0x1f621d8c3b10082 0xac43e8499b837e 0x198c1d84be591fe 0x370c69c8e628763)) (q (w 0xafc162829f1af2 0x2ca61fa8b2897ff 0xec61d8836706d5 0x31d668b822905f9) (w 0xf7463a81e91db5 0x396c5ff4c8787c2 0xb1413f89bb1cc6 0xa7c4d949bb857e))) (q (q (w 0x24541d88c870596 0x2bfc2fc49b387c2 0x288c26d877f1dd2 0xd0c2c989171272) (w 0x2454480890f1366 0x154c6c985509367 0xa7c2ff846117ff 0x24e43bf859307c2)) (q (w 0xe9c4c74c878082 0x2042680c2471aa6 0x1fbc07c812f15e6 0x1b043e8833d11ca) (w 0x35e416582ed0cc2 0x20dc14f8d0105ee 0x1ddc3d183e11296 0x3104371893913de))))) (q (q (q (q (w 0x321c482888f11fa 0x2bce4d983b10082 0xbdc643c247131d 0x3e40978ac89a03) (w 0x1f5419e88e90fe6 0xb2c17686610d82 0x321a360c8931376 0xa7c36082f71672)) (q (w 0x224c371894b120e 0xec40208af307c2 0x136c57f46c19366 0x164c76885ff1367) (w 0x10e2564c9390efe 0x354c27384e503b6 0x223c47e87ef164a 0x2b2441b88f1120a))) (q (q (w 0x1bfc3bf87a3143a 0xbdc3718939155a 0xd0c1d8831f1376 0x1b0414f836706be) (w 0x3b444d98b3c83b7 0x3af42c986c10686 0x76c360836506be 0x10e4583884c8873)) (q (w 0x76c360836506be 0xf7c1dd8dd88873 0x1b041b2835f0872 0x328c40a41db83b6) (w 0xbdc4ab806d00ee 0x1f541ef829f057e 0x1b8c37f83bb181a 0x76c48388931cc6)))) (q (q (q (w 0x104360835f06ca 0xa7c68041db8762 0xf741f08b6b073a 0x2aba21cc8970dc6) (w 0xbdc5058ded0ae2 0xf7c14f82bf0bf6 0xd7c1b28d7d0776 0x31044f787770872)) (q (w 0x244448585d1112e 0xec40ed89031232 0x17fc73085f883b7 0x164c48f89210c82) (w 0x15c60f487128873 0xeec1db88d718e9 0x1b061d883dd07c2 0x10479384db0f39))) (q (q (w 0x1b0648786c10686 0x290c29c80db1971 0x76c32f86c081b7 0x76e0ed865f122a) (w 0x11b2360c66911d5 0xd946fa446d8562 0x20242358e9e8e27 0x31744098db50f72)) (q (w 0x154c4b4847c8f3b 0x3be40bd866a91af 0x2e3c09781b71e02 0x247e56a88608cd7) (w 0x39dc24b8afb0ebd 0x36a425a817702ea 0x2d0c16d827704da 0xf741ef836506be)))))) (q (w 0xd7c1b28ec90766 0x10433183b307ba 0x5b44e2417783b6 0x2e3c0978d4b036e) (w 0x91c6e688ea9367 0x9bb9212 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(14,6775131975356348764950071230414920),(27,693282995252667918627511648273),(29,6789163011584847675537),(32,76171477184658633355427934),(42,103365569839243),(44,96768768655499),(62,122406174417886809864421391),(65,16175038609),(69,1582191371073917348503010435743750),(79,95668115996815),(80,963870386419859607),(81,75264524470952838343073969),(89,1085473625350594713),(90,114910240563337),(94,7121204400513036157064),(107,30226207906616834150203432),(109,65592158768911815011401868),(113,8929206035155875692742),(120,869294244556333200),(137,118477903405421912725274630),(154,13577366650333038239821),(156,1121523865262686420),(160,46528578015425499835378629327546630152),(173,117570471193471488694116358),(175,16616688732437931716369072554770653190),(180,5111781311830842403617337173065774),(185,963873134997454934),(187,5111781310922376957815006969200734),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,623996742056120854968024432734),(238,117660630597718),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(246,23757373539),(252,10846928735012546469894),(253,10847144907794660253702),(254,10847144912192706764806),(257,70730757467960454830981289),(263,819750800968704134),(264,1035927981531660455),(265,8486466127797655748697),(266,1035927981128999046),(271,100949475365900790123339790),(284,1080969473349263407),(293,247605539200129040543652315146),(294,10994736874783114616842),(301,837765199746654367),(302,1053944579064430763),(303,1053944578930204810),(316,130307833077937),(320,37783101250491923128770592),(321,309513422935706200340051525663),(322,51680335159311),(331,792729752825872427),(370,1378131176279400466),(371,1378133375302656018),(373,5111781311226121239389141825085612),(379,11677712430),(380,1089973376620331187),(381,1089971177462849682),(382,599232499111769452597506064552),(403,117660227911766),(412,828762947891413043),(430,34349391988638091717850636670805590691855718359057),(437,12953542840),(452,6368924221690545855929420603539496),(456,869297544769200304),(457,72844901917268156863602854),(458,842273747109200022),(460,842269348727054478),(470,307042076660982373028500668450),(472,76171477090079742645764190),(492,869295894964797579),(501,14794739153262386675778),(512,827018908129600988872463540271),(513,12027736550504451858438),(523,532377692250503800826799186058),(524,1049465171511795922),(530,16242204859),(537,986403780873633931),(538,119860794843274),(540,4193041052453414041352769845756149384232763439),(547,121510599155912),(566,309519165923708230582120095758),(567,41210936217154370926381459462374686767),(572,1085494517279621265),(578,1522263958689046546),(579,1522266157712302098),(585,911197017559765810368354246704),(597,131955691249808),(602,6936786504320315179148),(613,119861331779735),(614,14564253847),(629,968386083359547545),(633,7933005262641651941512),(636,136903761952921),(640,136902151110809),(643,1675407238955245620),(645,7674638260566769148044),(653,133055739748507),(659,30226576990133590396829762),(670,21542994014),(672,264946673683342639256731639822),(682,139104932995265),(684,23757406307),(685,824246153117778006),(687,15705358563),(688,1062978720112394410),(689,16242262243),(696,8929061902373466005673),(700,1085495617529675945),(702,13208332681419566997542),(705,133056142303399),(709,73450803871286449283686566),(716,13282160193960348811304),(717,297137347494716228791800496162),(728,623996742093032377854448730280),(729,9150666051479267508390),(731,20106865613482366968483541180318138385),(749,2535581007851665260734022372622370),(750,13429734148749316948012),(751,2515288693821595256373964144181282),(758,76473561182725833286451372),(760,1135039063399211201),(768,133050571022351),(770,11806479192865622130736),(777,16711917785),(783,1094490720210043030),(788,1675405039931916340),(789,931043344366755122988261507124),(795,1117027414004408500),(796,9298262511619103187123),(798,63145794043468081231188187460934246448),(799,69823804974935439404499078),(804,963853886832238615),(806,8633913996085943459883),(821,5111766453829918882481805781745823),(829,1103514962029281448),(832,139104396050625),(836,28455207006),(843,14351864145614343323654),(844,37783101309053563100954672),(845,14499438098204019736582),(846,118211594018951),(847,14315123789751604543522),(848,247605539200151558541587791890),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,9187577558973267239112),(853,1121515066820534441),(854,3514655),(855,3547451),(856,1058442130840871051),(858,3252489),(859,73146875099735434166681735),(860,3514641),(862,3252501),(863,3318037),(864,16241877082),(866,3514649),(867,3547417),(868,19949416080169151672434694),(869,3383583),(873,7627097171416228316220263823319101),(874,4722722284834474115089),(877,3318049),(878,14499591230488700059682),(879,14647165183078376472610),(880,8117414163180728516747),(881,28992077918),(882,3187043),(883,96217939001483),(884,3186983),(887,8523413693229423755432),(888,1121529912375042229),(889,3350827),(890,117660227608662),(892,1914089222441615402),(893,20335034462),(895,3547439),(896,3186995),(898,1085497268072161446),(899,109411771653779054783848495),(900,106115490046133),(901,2040016),(902,1035929630799093894),(903,8486326530506415587462),(904,3547447),(905,8929264569304701395113),(906,2580783),(907,1794256),(909,16980582608),(910,9150548930945954291766),(911,85222285762590),(913,16711909580),(914,11843372707404541722672),(916,3547457),(917,3219795),(918,2028448957264014187361744988487686),(919,12876277769596593307714),(920,3285347),(921,14942313105852063088706),(922,15052993570294320398402),(924,3318087),(925,8634040080387332194393),(926,2842959),(927,2810191),(928,3481935),(929,3514703),(931,3187027),(932,1035908187906162790),(935,3449175),(936,3514711),(937,3383643),(938,2842911),(940,3514715),(941,16711909521),(942,1044962122311065775),(943,133050705985670),(944,1080944184179867760),(945,1116972981198831736),(946,1053922586415644778),(949,3449191),(950,684627416971264024),(951,152463948567078497995445275019153089290274),(952,9334890271995076182182),(953,7896026205551489368087),(954,32644945066125572801159182),(955,3481963),(956,11142297321521979711530),(958,10551929453568162258970),(961,2535600816102068336287974356025400),(962,3023169),(963,32644945066126123295170586),(967,297140974382909596262176669748),(969,4722762847470307696671),(971,3914822003938225933160781772947512),(972,96718234961208694821560337),(973,12953518129),(974,5111761502068101277265799122640926),(975,122408203798455938494070850),(976,316940156329556390618482655263),(978,1085495067505197165),(979,4722929496601989464156),(980,4722789856972772868128),(981,1116994424628682904),(982,15200693646216236204092),(983,28186771550),(984,27112849507),(985,100949254004974105169363023),(986,1085489020191482032),(990,1974477),(991,972895730301067423),(1008,12953493680),(1022,136903761993873),(1023,145657470096019569166547312004427082432546),(1038,76171514199766513923891408),(1039,232749654376493142173167067150),(1041,819735405792378934),(1043,837749804301860922),(1045,864771402066083904),(1046,80273610948686),(1047,76473708765677923958423729),(1048,963869287847886934),(1050,981864992377716826),(1052,623996742093032377856596476104),(1054,98968060395688),(1056,119858445148206),(1058,1704029),(1060,4612194984015461744688),(1062,1135006073687965820),(1064,136128068501605072126751667825461470355474),(1066,16712081629),(1068,4237577169922119083631047376055497164277121058),(1069,1094475876803010698),(1070,74962256293700018493595823),(1071,8154433764214355206280),(1072,4722789854223926640666),(1075,96718788228417968478093329),(1080,1085489020795486384),(1112,96718529974000387191210001),(1130,16711606425),(1131,8855410051111288225936),(1165,1094495120404390089),(1166,864786795631353905),(1167,58337164626832236751437850),(1168,196819561537571),(1169,14832836817),(1170,2629919),(1171,11843233051280771596310),(1172,16926990832651539952484374),(1173,12885770304),(1174,3449209),(1175,1094503917638443206),(1176,14631485535),(1177,3383599),(1178,13872496542763753201752),(1179,8486484160886587252763),(1180,27717009502),(1181,74962293182699961126068424),(1182,4722911482202540408888),(1183,3481959),(1184,100615380738099),(1185,9150666051479267770566),(1186,119311240405195),(1187,3023183),(1188,911197013649038047944701771793),(1189,3547423),(1190,309519165923712734181814820878),(1191,28723642462),(1192,1292559484488859662),(1193,101167351095319),(1194,10551947470165694996494),(1195,11142315338119512449038),(1196,747772005199160331514836926478),(1197,30225137972940911122120722),(1198,968374535870169230),(1199,11437526296992653131814),(1200,96718677547955175890878481),(1201,1427417850506677007530128195947216313386287135),(1202,14020088512500382261301),(1203,13577348635934796931113),(1204,118211527385238),(1205,614090803668842158225796554927),(1206,1445688469694529562),(1207,1121528813870096557),(1208,1121502420356202632),(1209,13960290457),(1210,118208171548814),(1211,118208171557017),(1212,108202661326189092844003375),(1213,963850593868234838),(1214,76168193357941247314985006),(1215,851267199313641502),(1216,132504104657065),(1217,16175005897),(1218,232756908816962640674497576974),(1219,3449143),(1220,16711917713),(1221,117570471175457090184601610),(1222,139101174136972),(1223,1072111691360620170398830813226),(1224,3416379),(1225,232750863449850680044907839502),(1226,1134987379708313724),(1227,837756952268292154),(1228,1121530461929537689),(1229,9150233644879191466009),(1230,16980353224),(1231,515043509754858295831762706571),(1232,3481903),(1233,7896075755594160406614),(1234,14362591327),(1235,3383607),(1236,1121523315305357481),(1237,38689426680315922522431502),(1238,869295344068010120),(1239,12953444525),(1240,139101174358189),(1241,8929264581399329300639),(1242,1040432131183337622),(1243,3416445),(1244,8523265060698026549423),(1245,4908922545910723901560498134704142),(1246,14315123807345938333762),(1247,10671562899),(1248,102815008759955),(1249,76473745663680668939780273),(1250,824241204979908742),(1251,1085473625686343855),(1252,120410952949907),(1253,3383631),(1254,264946673646399610962649014289),(1255,3416411),(1256,136352327803005),(1257,2744607),(1258,136905573802137),(1259,1085494517078286505),(1260,136902151168153),(1261,16174817453),(1262,139104395731117),(1263,95668115595310),(1264,1044962120432017583),(1265,1040432130981970062),(1266,13208413754460270542886),(1267,842269899086766219),(1268,9150670557827942449320),(1269,4722789838828884639758),(1270,132505715417264),(1271,3481969),(1272,96718788228417968880746513),(1273,9298244509318241452204),(1274,76171219020309195453202601),(1275,4722911475605470642232),(1276,316932297315501120111107112986),(1277,16624574905800796888285198),(1278,2028404386284037923462673126735878),(1279,2028404384168011861222355525255174),(1280,11142315338119445266446),(1281,960671696029278924051612762146),(1282,8633913992245169733770),(1283,132505110683753),(1284,1116976274834137143),(1285,9150639005139001606187),(1286,11437445227251558113302),(1287,6641602578037235966023),(1288,1121523314097201318),(1289,113643749955255696299327544),(1290,7084261359569871495198),(1291,828762947421618314),(1292,103915594293390),(1293,32340979549718945017839630),(1294,3416427),(1295,38689574254271261716135983),(1296,9298262516566905512115),(1297,5030636817228663644870905437028408),(1298,1080959577744744497),(1299,1080943079768596527),(1300,1396207697464320022),(1301,14020088508102268911676),(1302,12885639232),(1303,1116998270905163831),(1304,13577366650333239574576),(1305,12885680192),(1306,121510733488328),(1307,14765711573),(1308,118211594215559),(1309,127006881923177),(1310,995413729243439254),(1311,134704738697416),(1312,12885917760),(1313,14564384972),(1314,16711885004),(1315,1116998273120706712),(1316,7084387452663326171179),(1317,118211191816342),(1318,76171514204262965718819000),(1319,14832853192),(1320,101167351980179),(1321,100616455315603),(1322,113643749955257344492765209),(1323,136904768684149),(1324,136903694680169),(1325,136354072559711),(1326,11326598117525976858630),(1327,981864992377716831),(1328,9150454358654328406168),(1329,16174973137),(1330,87421510361227),(1331,119858982019126),(1332,119856968753176),(1333,1769677),(1334,136353804820632),(1335,10671513742),(1336,963850593868234847),(1337,12953518253),(1338,1802441),(1339,128657222615135),(1340,117657408626704),(1341,117659421892654),(1342,131955757547615),(1343,119311374540934),(1344,6715398548333900587023),(1345,10551929440923711389721),(1346,2028466291749516060052333485178886),(1347,14765629585),(1348,4722789871818260496410),(1349,4722848418613416312911),(1350,2028466290842674116885172300431366),(1351,127007620407462),(1352,1292566082363932698),(1353,1135037413930541228),(1354,1085497268139204777),(1355,13356005721448725102666),(1356,1121528813870252208),(1357,10551947470165694996502),(1358,14564294809),(1359,132505110650929),(1360,7626978365443625745080110658355225),(1361,9298244509318241820880),(1362,8892199938872943820846),(1363,14698143886),(1364,106115221495953),(1365,16980123832),(1366,27918336094),(1367,4722789847626051567654),(1368,4722789854223926706202),(1369,4722789853673566847002),(1370,4722789852024635015190),(1371,38690090763120168722120729),(1372,118761685926023),(1373,12953452601),(1374,1035946675981140168),(1375,136903963369680),(1376,8486331036855090659496),(1377,4722789838828884672534),(1378,13208413754460270772294),(1379,824256049930616982),(1381,1121523315976364201),(1382,8966176093294126874824),(1383,1044962122311319752),(1384,1116992773347090489),(1385,94904624852840169098043423),(1387,12952510513),(1388,5111783787408652625982233968566452),(1389,1802321),(1390,12765561280205473407007),(1391,11437373169657520209951),(1392,990898033444249748),(1393,106115221553213),(1394,1745104),(1395,990912328638914699),(1396,76473708761179823231574216),(1397,10551893412126692425745),(1398,96718234826095207838384153),(1399,1121530462130938039),(1400,828762948696940713),(1402,10671472667),(1403,10670530575),(1404,9298244509318241714380),(1405,1040449725516931207),(1406,123617277192009961460531234),(1407,1769553),(1408,109412078436487),(1409,16617114724944771795730637837180223498),(1410,120956950577291),(1411,12953452717),(1412,9150666051477522112583),(1413,869296444452053046),(1414,8117522242974715674764),(1415,1679505),(1416,4464535439940503601184),(1417,120958896668699),(1418,12507189738243388162054),(1419,711652309847171095),(1420,127006881423399),(1421,127000640020519),(1422,15975456864322930016288),(1423,12953550905),(1424,9298280542513306992820),(1425,5030488239637206808193806773780510),(1427,8117508750869745844369),(1428,118761684787223),(1429,2028466291749552967052931537059858),(1430,13318846477486608433158),(1431,87421241925767),(1432,86447125038229975087112218),(1433,100615985414279),(1434,124526480408516941180502096),(1435,8855306451275415355536),(1437,132504104689837),(1438,4612194984016132948048),(1439,940909693458982192140555878460),(1440,316946806048744554688024018976),(1441,106115490046105),(1442,8117544760972852535436),(1443,132505715474608),(1444,8117522258919379107980),(1445,8966158076143683952815),(1446,120960776306833),(1447,87421240958991),(1448,1121523863249158325),(1449,114852675792886373922201692),(1450,16980123824),(1451,132504104698001),(1452,1089999768255258822),(1453,8892393611251523592342),(1454,132506990485680),(1455,87421443268750),(1456,16175038679),(1457,103375480398456633684475911),(1458,931043344366755122988261769300),(1459,12322848430735546228806),(1460,1089990971021205705),(1462,1630361895557636173),(1463,1040450275608510665),(1464,1040432130981437511),(1465,1040450275608019079),(1466,1089975025887764626),(1467,968390481809039495),(1468,15200693613226860347424),(1469,16175038676),(1470,8929264583050610270409),(1471,96718677800186443045756969),(1472,4612109392530448449568),(1473,1135039612953878729),(1474,76171513983568989845381297),(1475,76171514204260216671379655),(1476,1121502422705299632),(1477,8560329705972183711912),(1478,8929061901822569136274),(1479,8929264565456209174663),(1480,136905574121529),(1481,1121528814004502732),(1482,1044962122311344342),(1483,9298280542513307295960),(1484,247607957310063223079140941863),(1485,96718788498638895130804256),(1486,11806479192865622065184),(1487,1139547610493149365),(1488,1135044011537080521),(1489,100615985504398),(1490,1121523315305275561),(1491,9298244509318174679241),(1492,16175038617),(1493,13097638680886774136866),(1494,86441553765684210439553055),(1495,626472924366146514227314466984),(1496,123616834470152191827386402),(1497,10551929453568162258958),(1498,1040432681274704047),(1499,136902151209143),(1500,1094493471136465043),(1501,86441553801713007995387935),(1502,130305081344173),(1503,1085497268072095913),(1504,8966158051953891205255),(1505,7379494858986439647366),(1506,73148055835457595490033799),(1507,9150666051479267909830),(1508,100067437764751),(1509,100615985512595),(1510,1139547609419415733),(1511,16711614617),(1512,8117544776917851512972),(1513,1117024664621359281),(1514,2535600817311215543840439949131810),(1515,819742553758810166),(1516,86441664446142054620454934),(1517,869290946491195534),(1518,86441406191725022686732313),(1519,2535600816102142132265419658395682),(1520,2596457946921626782605488307961888),(1521,309519165923712737481087778833),(1522,8855473062466562695215),(1523,11806479223652350337056),(1524,117269494144196338226946082),(1525,4612109392530448465962),(1526,122407096840658888262115334),(1527,1810632),(1528,819754099772031030),(1529,8560329690579020365878),(1530,8671014658620905013302),(1531,12214681654),(1532,792729752825897095),(1533,1085463729074946190),(1534,12214550582),(1535,1761488),(1536,16175038669),(1537,8633913992795529773222),(1538,12214829110),(1539,1044962122311000233),(1540,12550660238),(1541,106114684625049),(1542,12953428113),(1543,12953518261),(1544,869298644146520118),(1545,72846488431829688402452620),(1546,1049465169229701254),(1547,1040437628540108969),(1548,12214288438),(1549,8117486211428514922634),(1550,716156463526002742),(1551,9150670557827942441133),(1552,98416425255046),(1553,8633913992245169840270),(1554,1035946125889290374),(1555,16616688737389691836617105506075492358),(1556,153824246902122092289668271055942659096593),(1557,1040432681274695830),(1558,98967590625448),(1559,788210208669253766),(1560,8523413684433464967302),(1561,9150404794861318774800),(1562,118210050646163),(1563,968361341193633816),(1564,1040449725651321031),(1565,127007620407335),(1566,599232499111764944048062873743),(1567,8855274904080005603375),(1568,233104854622302),(1569,6490985146439458115534816635379744),(1570,29922832695026112912244742),(1571,9150634525731381903510),(1572,1040455773099180175),(1573,136904768495797),(1574,12617969311018801094687),(1575,963870386017198219),(1576,8523224525001234464906),(1577,1089999768187879590),(1578,1121528813870399654),(1579,11585118260682304167978),(1580,130872086713497819736834095),(1581,10671472779),(1582,86871082655759),(1583,111225898279992691517685777),(1584,4722722293080878473238),(1585,87421443252359),(1586,12550660246),(1587,1135039056150757441),(1588,13577366650333306880080),(1589,74960522106096258035064984),(1590,864777994169081871),(1591,1089968428347293712),(1592,8117486230121823240336),(1593,869293696008708231),(1595,810744701695393960),(1596,837768498281513018),(1597,96217938968711),(1598,96217938993287),(1599,56826413423925238221193362),(1600,810742502202261534),(1601,21270183513565901537832296685938810894),(1602,864790096045736000),(1603,1072111691360831840131811246127),(1604,7084337941660231131200),(1605,8043645166094993940544),(1606,815247750492995727),(1607,1040455773099180166),(1608,1094503917571063974),(1609,8486466149785069477952),(1610,1094503917638443174),(1611,101716571013289),(1612,995415378779332754),(1613,6862977020473640075402),(1614,70729023469513376347185294),(1615,824254950485901447),(1616,792729752826011783),(1618,132506722140336),(1619,91819892457607),(1620,106114684657835),(1621,9335137971074227364009),(1622,69520060742900351029821599),(1623,12483264570),(1624,30831298194872739230449698),(1625,12322906976431257542726),(1626,827014675118119710667733123086),(1627,14429708435),(1628,13758857364),(1629,7932924197847889428614),(1630,968374537145409671),(1631,1121502422503882887),(1632,7932924197847889485967),(1633,8486321976872633163830),(1634,6715263404610951700495),(1635,2028466291749516073564784185065478),(1636,128106460790951),(1637,1704025),(1638,136902151110825),(1639,8633787863964255625246),(1640,1040455770549117063),(1641,127558852501670),(1642,14228791441),(1643,96768768532615),(1644,1080992019110371495),(1645,9187577558973266985127),(1646,6789226075725338370219),(1647,1053944579802652841),(1648,13577348635934797389872),(1649,1139516821147680944),(1650,132505916866772),(1651,8043492043707663343646),(1652,12765628834750780792858),(1653,136902151168176),(1654,599232500292505206097327055048),(1655,1117024664621359272),(1656,131957033476281),(1657,13355929156955920621615),(1658,1121523315976298665),(1659,2089320948200596116642836349575182),(1660,1121502422369714342),(1661,9150422813659485626426),(1662,113643749955257346237980728),(1663,1117024664621293736),(1665,74962293182682366792278184),(1666,10604068894),(1667,7305734908138730094727),(1668,120407194738827),(1669,106115154387089),(1670,106115154436265),(1671,131955691233424),(1672,1080984871345234064),(1673,9298212923638247186507),(1674,1139516820946280621),(1675,8929061902373466046630),(1676,15771877406),(1678,869298643206914078),(1679,16174882969),(1680,1085482419764977679),(1681,8929075413172348158118),(1682,842269899086880907),(1683,136902151200921),(1684,8892199938323725557814),(1685,7121262966551994310710),(1686,14430109900),(1687,7822360836893427728552),(1688,972878686729740424),(1689,1139516820879220912),(1690,74961998034774438123348116),(1691,8744810635517526139046),(1693,133603548414016),(1694,16711811276),(1695,108202698242195238399959087),(1696,27381284963),(1697,1135033558256771143),(1698,8486475169636828758150),(1700,101167351849095),(1701,12282224787),(1702,75264635363083714307678375),(1703,601696894284332867983982583872),(1704,4929100957977402469016370397888576),(1705,4237642543515028428393549876454362307396730914),(1706,16242204843),(1708,9298276032309361516649),(1709,103372086837062067108372502),(1710,100615985512601),(1711,673463562802440916150167601159),(1713,9187347844052834156712),(1714,6789226074074862731402),(1715,6752296548333794738314),(1716,13960290441),(1717,96217938968721),(1719,139101174423733),(1720,1117025763930808425),(1721,9150639029324163661929),(1722,54408119017795615619891334),(1723,869293696008708238),(1726,1116991675178483832),(1728,1020136041698753625130843766832),(1729,120407194714251),(1730,828762946549137542),(1731,96217938968715),(1732,104576031423285595711594522),(1733,4237315833064323812798556827553779309965803554),(1734,517250467903359839219810658547481989939234),(1735,13355924648408021327914),(1736,36574175430877293685628960),(1737,14832836823),(1738,133052987965608),(1739,124806650757288),(1740,74962256293718160435437736),(1741,842273747646120104),(1742,98967590600871),(1743,810742502202335366),(1744,133050571563089),(1745,15680308985534809243696),(1746,30575955900950688850275705920032079903),(1747,864770297587687439),(1749,896317493198766215),(1750,842269899086995622),(1751,170161290407195015609613930756355599433762),(1752,136903225057464),(1753,9187455916698049331334),(1754,8855148803289835233310),(1755,1040432681274720431),(1756,9298280542513239957673),(1757,118760209195161),(1758,9187577554575019221164),(1759,1121521114201645228),(1760,810742502202212376),(1761,1053941280395296874),(1762,38689094625413994817773590),(1763,98967590600782),(1764,1139547611231748280),(1765,16980312264),(1766,225322920576877649162462814222),(1767,70729023428980979902242951),(1768,10603978843),(1769,7896044219949998620695),(1770,963870386016215063),(1771,810742502202146832),(1772,1035926881885814886),(1773,11437373169657520111647),(1774,6124994650490130194503),(1775,87421510344839),(1776,96718788444595699669393440),(1777,96718788228420168440864793),(1778,11437247068317056942099),(1779,12322888959833724805134),(1780,747786514375139103323181146126),(1781,792357796103220073476047437872),(1782,109412398870107956040917039),(1783,14832836761),(1784,8486213926217247629345),(1785,106115489980561),(1787,9150688561780017922200),(1788,106115489964177),(1789,13577312602188029632529),(1790,37783101309054662545375249),(1791,1089977225380790440),(1792,8929093428120613388456),(1793,7895918079570966880271),(1794,1693423836756484184),(1795,14497251473),(1796,14765654105),(1797,13959405657),(1798,2434178864563237361124119297794082),(1799,27112816739),(1800,37783396502000237560561704),(1801,53175245572228331539964286925090848782),(1802,747804643539490373091471999016),(1803,102816082550929),(1804,10847144907794660253719),(1805,411078048925814595148352666896638757109794),(1806,96217939001489),(1807,2069053383298171102396776995635206),(1808,1121528813870317752),(1809,4612194984015730294826),(1810,10671497355),(1811,981886983952621703),(1812,1121530463808970936),(1813,136905573728409),(1814,623997044324487282614945054891),(1815,6863008500583537827867),(1817,14497226897),(1818,1769617),(1819,1253521),(1820,1121529914053157073),(1821,61147023406922231373257586619848196130),(1822,136905372541104),(1823,4169387534761486311456),(1824,623997043402050974995499638963),(1825,963876435814318166),(1826,1080992561818869838),(1827,64683988425928083304095761),(1828,38690090848697360352673840),(1829,16711688373),(1830,963876434941780054),(1831,12953493657),(1832,977396028440477836),(1833,1116992768381034553),(1834,963876434874671190),(1835,1121497472553894036),(1836,103916131229862),(1838,1121529912375124149),(1839,70729023424464184121835655),(1841,1080962878159519856),(1842,9298244509318241558704),(1843,869292046472659092),(1844,14765621401),(1845,1049465169229701263),(1846,96768768688143),(1847,122407096840672632358789126),(1848,132505984000209),(1849,16711909589),(1850,16712081628),(1851,14295728268),(1852,120958896971921),(1853,14765203601),(1854,1139544860908814513),(1855,13872496542763753201720),(1856,8523413675636834746439),(1857,1121529913448792245),(1859,267427390608980069483643527194),(1860,98967926169768),(1861,9150639005135377129515),(1862,91282533294843413626478606),(1863,16174940336),(1864,16174678161),(1865,109420847456375717147140143),(1866,8855491099955487432747),(1867,708177872841491411418101317646),(1868,136905372565705),(1869,1080963428250927248),(1870,837756396002205711),(1872,1080943080641011759),(1873,106115422855313),(1874,981883686357368922),(1875,8855473044873370263623),(1876,9150566947541339070491),(1877,139101174341777),(1879,136902151053457),(1880,981863889644150799),(1881,8929075414271926919334),(1883,869297544769151121),(1884,1089977225380724904),(1887,981890834323800154),(1888,16241877098),(1889,1103500120501665942),(1890,106115221528721),(1891,9298140900131283918875),(1893,9298212957725321977899),(1894,1089977225380847784),(1895,5801308944722386373620524371927062),(1896,38690090848697360352739384),(1898,9298244509318174482601),(1899,76171514204247570341306537),(1900,38689795660254835544285201),(1904,1094475326778867880),(1907,37783396483988588098994256),(1909,133044061331471),(1910,1040455771018895529),(1911,594281947880267333963476230187),(1912,8966158051954092548265),(1913,601711403165136749300704198800),(1914,940906973449409311594649436220),(1915,100615985438855),(1917,783713756404383878),(1918,120408805466259),(1919,1089977225045180584),(1920,7932924206095099101318),(1922,13960315033),(1923,1116971880478531599),(1924,8929309605300572397740),(1925,1089950282244562991),(1927,8929066392227318743174),(1928,911198831244116028097733468208),(1929,130304208887976),(1930,91278068826982759924899854),(1932,16980123697),(1933,118209849516191),(1934,1040432681274564746),(1935,1117010369292337304),(1936,9150666042131673710736),(1937,911194597937239145633626406960),(1938,9150548933144977547322),(1941,4908937405125148588855171160064144),(1942,8929210507415394599046),(1943,8633760852811381481503),(1944,8043492068451037167649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17443ba842d1199 0x22544dd8f311e5e 0x25324ddcf0b18ba 0x22543eb89090562) (w 0x26ec298855108c2 0x243c48b82f718ba 0xd9c02089b3102e 0x26ee0ed81771e56)) (q (w 0x2b265358b7d07e5 0x225447581bf1759 0x1ab43eb88cd0fea 0x36c5644ad58dfa) (w 0xeec1ef82771cee 0xa2a564c5b31b2e 0xd9c56481ef1e16 0xbdc3898f2b06be))) (q (q (w 0xd9c40b8ad5121e 0x3cac4dd8c5d0cca 0x76c0bb89b305ee 0x1c2464049b38082) (w 0x380477f47099a3a 0x5dc0ed87131377 0xd024d9c9b3181a 0x8342048cf10b16)) (q (w 0x6ec4e2869d16e6 0x3c6c6a581b702da 0x1e7440a458b825e 0x23bc0df8dcc8f3b) (w 0x226476587f90fb6 0x221c641888a9593 0x370a56ac8910f86 0xe741dd8ebf0a82)))) (q (q (q (w 0x290c5b783f28a83 0x16cc07b86191972 0x30e2579c3350252 0x2bcc06d84d714d6) (w 0xf7c16d82771cee 0xd9c1af8ad50a82 0xd943ce866118ba 0x197c020858b1de6)) (q (w 0x3a1a06dc2f703b6 0x1f341ce85d102c6 0x3a8415883df0fa6 0x198406d829f187e) (w 0x197c020858b0f3a 0x2b2206dc2f703b6 0xd9c06d87db0562 0x3bcc3ce866118ba))) (q (q (w 0x76c32f80410b16 0xa7c4e640db85ee 0x23a41dd81bf07be 0x241c73187f30faa) (w 0x19843ce80db1126 0x3bcc1af836706ca 0x76c2c5865f05ee 0x19842a040db8082)) (q (w 0xa7c63c8dc70112 0x30341ee83e1076e 0x1e1c56b87748a83 0x17440448163085a) (w 0x21346e18dc71d4a 0xd7c3308c791cc6 0x342c60687090a82 0x26cc32f858b01b6))))) (q (q (q (q (w 0x76c020817705ee 0xd941628bb481b7 0x172c42e829482ef 0x8240bb8d990ac6) (w 0x25aa2a0c0db03b6 0x36642a0855d0cc6 0x36e0ed80db02ee 0x26ea0edc35f181d)) (q (w 0x150606d89db1302 0x14ac2968b8307e5 0xa7c48f455d8cca 0x4bc0db8c5902b2) (w 0x255a2e5c6e3048e 0x2d5c1ef829f18ba 0x36c0b18861073a 0x172c37186ff048e))) (q (q (w 0x198475247758082 0x370c2e587090eea 0x26044ed81db18f2 0x150432f866305ee) (w 0x7f22a0c0db0082 0x1b744ad86eb0002 0x15a46794001839e 0xc0c10c80010aca)) (q (w 0x2b4c1c6828d04ce 0x28744d0824712ae 0x58c36686d11322 0x8661b285708003) (w 0x8644f48bbd1549 0x1504166827f0762 0x3b0c310421981b6 0x183c4b483f30916)))) (q (q (q (w 0x34dc19a8331188e 0xbac1b28c1f0bd2 0x197c33181690abe 0xb3413f80410432) (w 0x31da020c0db0a82 0x5dc5da835f1952 0xb340208209052a 0x204a020c0db0a82)) (q (w 0x2bc456040db92b2 0x5de16283e082d3 0x255a10cc657121d 0x45d6433180f6) (w 0x20bc1ef40018112 0x1046b7853b077e 0xec62168984866b 0x10602086570669))) (q (q (w 0x16219acc8d18b5 0xd6c3fa454183fe 0x29443868a528acb 0x17a60b78d5c8b97) (w 0x1b464438dc51185 0x1b760bd855b1389 0x229444f8d891135 0x14f629e89f08e13)) (q (w 0x125c1f784a91a89 0x1c3632e8916892f 0x219a24bc4971849 0xb242a0477586b2) (w 0xb240ff82948a83 0x1e1e2f18c1e83ff 0x1b72417cc931135 0xe2a36ec4b902fe)))))) (q (q (q (q (q (w 0x1c9c38c83d11282 0x1c9e0138a048e33 0x237242ec5431199 0x151c46145458a8a) (w 0x2e32433cdd1101a 0x4ac0038661194e 0x12ae2558494923f 0x151440b8669123d)) (q (w 0x12245bb45458cc2 0x247e5218ab909ae 0x1e742a3c5471199 0x1fa23cec9df150e) (w 0x1adc3ce49418382 0x1c32d891f0a5a 0x19a433085450262 0x2e340c0895c8d6f))) (q (q (w 0x4c400382070132 0x28e428e895c840f 0x4c40038b8d187a 0x1adc3348545040e) (w 0x14b460042078cc2 0x81c2a28131123e 0x10242468c52840f 0x1514103820d15f6)) (q (w 0x198c46e42078cca 0x151610389308a3b 0x2ae426b848b16ed 0x81c433448b9486) (w 0xa430f869c8d6f 0x187e2a281310376 0x1a76472853f118d 0x6ea30fc61f0d6d)))) (q (q (q (w 0x1ade35b85450262 0x1adc3cec0071789 0x151409882070c3e 0x23a429f88ca8263) (w 0x151629f87cc840f 0x187e466853f11d5 0x219a354c62f0d51 0x1ade3308931025e)) (q (w 0x271430e8d870e1d 0x1adc4338c25091e 0x123e09886611262 0x123c2a3c547102d) (w 0x237c2a188ce8d6f 0xd0408d837e8a87 0x7840e981d71b0a 0x3bf435b437f83ca))) (q (q (w 0x4bc36e81b6923f 0x29c46c186b68dbb 0x24024acc131123e 0x150c53e86871292) (w 0x29dc4ab89330efe 0x29ec33282b108de 0x256403680970cd2 0x29c40bf8a6514f2)) (q (w 0x4c43438a7d123e 0x4c436e86b7091e 0x2e8423e446f8d6e 0x10cc52285530a87) (w 0x29c40bf8a650956 0x1adc24781311dfa 0x1032219c46f0cb6 0x309426b8489170e))))) (q (q (q (q (w 0x11bc219812f09de 0x1adc24781310cb6 0x125c0738bca8867 0x10cc498812f184a) (w 0x10ce098848f0d6e 0x20e2237c65b1261 0x15442968aa30842 0x28d42a844899262)) (q (w 0x11bc332848909f6 0x11be2a989310866 0x12a477e8ae714e1 0x24c429589a50262) (w 0x298c295854f0913 0x11be219893108de 0x219c247c6610a8d 0x221c29f888a892f))) (q (q (w 0x23bc29f88d08957 0x267433f8b5a8a8f 0x13b449d8a428d6f 0x10cc2a8855309de) (w 0x4bc525483988de 0x11d4238840d092e 0x4c4219846f1072 0x154c53f8bc6881b)) (q (w 0x103433086650ac6 0x4e2219c1311262 0xfcc21984fb0b46 0x10342a8852d0a56) (w 0x15742a841399262 0x103449881390cb6 0x13242b189428273 0x1b742474433891a)))) (q (q (q (w 0x123609c846f8262 0x96a247c5450f91 0x19ac28585cd04da 0x8141048583082e) (w 0x13644e28a53186a 0x111c4ce844f08a2 0x13b4521851b00ae 0x154c0db81bb09e2)) (q (w 0x1234433812f0262 0x162c2a8840d0272 0x103409c848d10ce 0x39c02b8a5e882f) (w 0x4e2073c1b70376 0x187a223c41716c2 0x111c09786b70aba 0x113e2068139082e))) (q (q (w 0x135c30e85810681 0x197c5518d9309aa 0x4bc22386b7089e 0x4e620b840d0272) (w 0x4e609c848d10cd 0x187a20bc52f0ab9 0x294c52f444788de 0x6ec78080570412)) (q (w 0x4c42748cd5036e 0x103424b812f0272 0x125c09880e6889f 0x29c40bf851e81cf) (w 0x122477e8945092a 0x24c424b81390262 0x2d62098c54f088e 0xfcc20e84150cca))))))) (q (q (q (q (q (q (w 0x24c4098852d0a56 0x19842238139081a 0x24c4227854e8263 0x39c51e417f8262) (w 0x4c424b8931025e 0x1dca073c13902fe 0x1ec2364131962e 0x219444b89110273)) (q (w 0x233c48c890b0fb2 0x10360968b2e82ff 0x2c32223c16b1619 0x113e24b816d00ca) (w 0x10240dd80290b19 0x187a228c497025a 0x14fc473446d8cbe 0x122609681b688df))) (q (q (w 0x1542237c46f1191 0x12365ff8931149e 0x2ee2264c4e30fd1 0x136624b84d5824e) (w 0x142e3ea81c50fe5 0x16ca28dc1270ebd 0x154a295c1d303c2 0x1234498853f89da)) (q (w 0x125c096848a8a8b 0x14fc246448b87da 0x101e20384d2891b 0x2372269c6610a89) (w 0x1234269853f90ba 0x134e0e28010891b 0x91c34e8c3b1251 0x11d410385b70562)))) (q (q (q (w 0x25a407c8477091e 0x299c1a7848d1262 0x25c62d454581ce 0x29a42a288410abb) (w 0x136427584ab14be 0x2da420a848b0cc6 0x11bc498849717de 0x296c24684490a92)) (q (w 0x193c30a84d08917 0x2da4255c41d082a 0x12342a4848b17de 0x195c30f448b9262) (w 0x13ae5b0893089b3 0x118415e87250f31 0x28dc66a4545891a 0x24c42468545091e))) (q (q (w 0x123e0738a67069e 0x11445e98cf107c1 0x113c586816b14be 0x290c3c1844d0d3a) (w 0x28cc2a784db09d2 0x125c09d834f091e 0x299c498848d08c2 0x13ac1038a5b01ce)) (q (w 0x153a103c46f0916 0x81c534844f89e2 0x136424585471262 0x81c277854e840f) (w 0xc9a103c9310916 0x198410344518a3a 0x11d45278b6088df 0x5c40cd448b891a))))) (q (q (q (q (w 0x11bc245890e891f 0x1054268448b840e 0x1524527851909b3 0x15143fa44eb891a) (w 0x13a466a87d71212 0x13ac227854f15a2 0x122c103848d01ce 0x3cb428f451988de)) (q (w 0x24045e384330812 0x24243fa834f0f2e 0x39c343887d122a 0x29d422785630be6) (w 0x13a4246894509b6 0x125c4e484eb0a9e 0x122c28c8a33040e 0x196c237891708de))) (q (q (w 0x246c5d040e7840e 0x153c246852f149e 0x39e07384ef040e 0x81c07386610a7d) (w 0x81e08c81ba81cf 0x39a204c785079d 0x39e073866508da 0xe8c51286991cc5)) (q (w 0x1d944ca847508ee 0x78461781e503c6 0x4b40d983f3104e 0x25a41f9443388c2) (w 0x14d40b58433089f 0x195c0b684490a42 0x10ce2a986630cbe 0x794415837d07b9)))) (q (q (q (w 0x25d4097812d03c2 0x1c7c227446d8376 0x14d40b5818d08da 0x24e2227c4490342) (w 0x1ec1d8446d81ce 0x1f6c46888ef1d96 0x21aa1d8c0e7121a 0x1a2c489446f945e)) (q (w 0x33a4477448b8d22 0x113a246c90d11a2 0x10ce2a9843302da 0x154c21984ab17dd) (w 0x1d2477387628867 0x298c5478e630956 0x78c3b2899507e6 0x4b40f081d303ca))) (q (q (w 0x154c0db8461024e 0x197c32b85350a72 0x239a0e9c0e70866 0xd3c3f8444f9dea) (w 0x113c5458906892f 0x283444044398872 0xf7c1a1839d0872 0x8e47508be507c2)) (q (w 0x3a5221cc48b053e 0xec41448de91e46 0x26dc4f789a10872 0x1a2449689870ed6) (w 0x5fc24587af155a 0x161425580e705ee 0x1054268847f0c32 0x298c23e840f083a)))))) (q (q (q (q (q (w 0x1b423080f9025e 0x14e42a981b70dce 0x74c532853518b6 0x197c32b85210866) (w 0x34dc306417f8cc6 0x1a2c346891083a7 0x14d453185528763 0x27ac03c87cc8867)) (q (w 0x204a21cc0e71b8a 0x113e40688091516 0x10e607384390da1 0x13ae07381630a25) (w 0x23a44768ee711c9 0x1d6422784eb11ce 0x11fc30c8585129e 0x105425584d10762))) (q (q (w 0x39c230865f083a 0x5fc290855317de 0x1e43ed444f8866 0x118466a845b0957) (w 0x14543ab87410aa6 0x2344477842d02c6 0x1484227881b121a 0x5fc29a865f0cae)) (q (w 0x11fc545417f81ce 0x1a342a9841509a2 0x22645f784331126 0x5fc44588871122) (w 0x198c32f86570a42 0x113e56b8a2a82ff 0x1d4c22d8af719d1 0x1346073842d1396)))) (q (q (q (w 0x5fa275c0e71701 0xe14515417f9b26 0x1d643d185c119d2 0x31044a789390eee) (w 0x144e07385d10d1a 0x249a227c44f1461 0x14660738de301fa 0xa3229fc2d71999)) (q (w 0x151607381f50df6 0x1ed22a3c343167d 0x10b428945818892 0x1a3434788a68a27) (w 0x162e66788148b07 0x168e1bc86ab1999 0x33322dbc48b1231 0x1ec0084615858a))) (q (q (w 0x18762e887068c33 0x365c0bbc37702ed 0x2a5a30fce4f135e 0x164c6fd466b885a) (w 0x1a6623b85528d0f 0x226c40481c30f91 0x11bc55a886a8d3b 0x23405f46ab81ce)) (q (w 0x11e616784788d6f 0x241a368c2af079d 0x23a236ec90b0d22 0x1f6237dc8ed0d22) (w 0x22b2392c69108d6 0x1dce4e889190d26 0x16da3c1c5570cd5 0x82c5fc45b78762))))) (q (q (q (q (w 0x232472285be8f0b 0x804508479791a2 0x160c63388ac8f33 0x1ed603c87c28b07) (w 0x204a41cc0e71511 0x8bc4e1484199ce 0x132e265833c90bb 0x21965f78d9316f9)) (q (w 0xd0465e812903a9 0xd0c16f89f890cf 0x247e1048c2b0682 0x6ba0d5c0e70355) (w 0x39c26041af81ce 0x6b607381ac8983 0x14520d8c0e70361 0x39c288451581ce))) (q (q (w 0x131607384c48a23 0x130a263c0e7098d 0x39c28b44c381ce 0x116e073845a8a2f) (w 0x116222ec0e708b9 0x39c22f445981ce 0x249e07389ea88bf 0x2ada494c0e71569)) (q (w 0x39c49e493181ce 0x1b8e07386e29267 0x2ab23d7c0e70f5d 0x39c4a7493981ce) (w 0x1a260738688927b 0x2aca00ec0e70039 0x39c561494981ce 0x25660738b66929f)))) (q (q (q (w 0x2faa17bc0e705ed 0x39c59e495d81ce 0x26960738cb492d7 0x1e9a4c2c0e71309) (w 0x39c55847a781ce 0x26ee0738b109367 0x31024e2c0e71bf9 0x39c71149c981ce)) (q (w 0x277e0738a1e93a3 0xa02424c0e71091 0x39c3d4428181ce 0x258e07389628f53) (w 0x2aba4c9c0e71325 0x39c59149eb81ce 0x26ae07389aa93f3 0xa12506c0e719ed))) (q (q (w 0x39c430428581ce 0xa0e073828290c3 0x207a508c0e71b21 0x39c71f481f81ce) (w 0x288e0738a22943f 0x3b62517c0e71da1 0x39c5524a3381ce 0x27de07389f6946b)) (q (w 0x10251bc0e71d9d 0x39c29e404181ce 0x1c2607387088a7b 0x392251cc0e71ab5) (w 0x39c6e24a3d81ce 0x39e0738bd89497 0x2a12528c027193d 0x117c232807100ea)))))))) (q (q (q (q (q (q (q (w 0x296e1fe842d0f66 0x163252fc33d10f9 0x392c6ca4a678816 0x298a534c53f13b6) (w 0x11d4538cbef1ce6 0x29e614c82f694ef 0x2baa53bca770e15 0x1d442624a7b8d5a)) (q (w 0x3754098880094fb 0x132e26586208263 0x1b22018c0311b55 0xa6c17b4a7f810a) (w 0x8bc54986109513 0xa410a461183ce 0xde41b98c76954b 0xa547358298955b))) (q (q (w 0x2ac670187ca955f 0x2ace731868d1099 0x1c3255ac37906e6 0x1e40d74ab78d1a) (w 0x2b06013879c9573 0x1172561c3431c55 0x14bc5b44ac99652 0x2b4e2a78553133a)) (q (w 0x23aa432c53110c9 0x4b428d4ad58cb6 0x261228dcc5b0376 0xbda56bc42d048e) (w 0x2b9e1a1829f176a 0xf42578c6691129 0x2b9e1e98de115ce 0x13ec615802f0815)))) (q (q (q (w 0x1e665d2836d0f32 0x9b45288425191d 0x8246158bb51a2e 0x294602b8f1c884b) (w 0x300a579c66511d5 0x19944844af7948e 0x2c4655c88cc95f7 0x17ea221c4430bf9)) (q (w 0x35542c74a5994b2 0x1dc4a881ae962f 0x14005813292a3 0x2c9610d82869647) (w 0x12c00f821b184d 0x6b41458289019a 0xc1c4a586ff035e 0x17ec113859a803f))) (q (q (w 0xc1e1d4870c844f 0x245a2cdcb251c35 0x7c1e9470d8cb2 0x6aa00fc72907aa) (w 0x32607d813f0192 0x3ee39486ff1c25 0x2c960db816b0ebd 0x236048808d0ebd)) (q (w 0x1d7a048cdb91201 0x3652594c119022a 0xeec1db8189017a 0xddc1b88d94817b) (w 0x65c49181568313 0x2ce65548d94965f 0x23201dc03b1b29 0x2cf60dd81b702d6))))) (q (q (q (q (w 0x2cfe6068c0f1671 0x2be05783d70329 0x1b7c5cc82a50511 0x268438882e1065a) (w 0x1a344e486e31252 0x2d6e0c980c496b3 0x22525b3c47b0106 0x2d9c1d9890f16b2)) (q (w 0x365448b8217046a 0x2bc1ef87e1077e 0x218c06c812510fa 0x1b40d98095011a) (w 0x303442188bb11ee 0x6ce59f834301f2 0x130c01c84810281 0x1d4417185970b2a))) (q (q (w 0x24f449489f70d8a 0x138c48782ff0d22 0x2f448a8b5714c2 0x4ac0128cbf10fa) (w 0x23ac3af88950026 0x2a9c5378c0911ba 0xd0c0d981b90a36 0x1af459e80f9167e)) (q (w 0x389436c8c0d0d6a 0x1fd41e288170392 0x62c05f4141814a 0x2ec0cf418b8a92) (w 0x62a0d9c5510177 0xf7a0c5cbef0846 0x154466a84b10366 0x8d46ca41b39c6a)))) (q (q (q (w 0x62c0d983b7017a 0x37743af40bd9c6a 0xbe411580e90f26 0x18c05c83b71b2a) (w 0x12c425481970332 0x136c2a88cd5164e 0x10443e8a4311ba 0x38d452289150d22)) (q (w 0x58436440b9961e 0x1d7c0d8801302c6 0x24f449480e90d5a 0x365477582ff061a) (w 0x63c16582d510c6 0x124405f80c300c6 0x14d4298842311d6 0x2f405c854917de))) (q (q (w 0x10443e80a10f56 0x3fc0d088bb0d22 0x1fd40a08a4311ba 0x2c3c71a8a45122a) (w 0x108c78f40a18686 0x243c16c847b0186 0x38d45228a430142 0x11ec5a340a1961e)) (q (w 0x64c1ef40b985b2 0x5640d840bd818a 0xc4c49e80af0d5a 0x108c05e82d51b2a) (w 0x237407f8f1f0aa2 0x28403681410fea 0x243c34880410f56 0x291448a8a430172)))))) (q (q (q (q (q (w 0x1b8a057cb0f1c6a 0x3a60d880bf9296 0x12c40cb818b82b2 0x2bc66a80b11246) (w 0x237407f80a100da 0x2e448786910fea 0x38d452289151486 0x17f2050c141161e)) (q (w 0x1dfc1828bdf0f36 0x11b4494893313ee 0x243c34888431176 0x10443e8917122a) (w 0x2aac48a890f0d22 0x136c2308cd50932 0x2be5878e35148a 0x108c05e82d51dfd))) (q (q (w 0x3b140578f1f0aa2 0x10443e80a1069e 0x245405c890f0d22 0x290c46e8a4501fe) (w 0x1fd458781411c6a 0x24cc3d18d8a8143 0x3654057c21708da 0x303c1ee839d0776)) (q (w 0xdf205cc8431176 0x22ec1ce83b7015e 0x1fd443e834f1086 0x331c28a40af922a) (w 0x4c49e88390eb2 0x23340dc875f02b2 0x3a6c0788c8d066a 0x23dc05783df14c2)))) (q (q (q (w 0xd3c05c88eb1086 0x103c298804110fa 0x245c2f9848b17de 0x148438589150a76) (w 0x1f5c0df88170aa2 0x364c46e87f50142 0x3652057c4db0aa2 0x2e64d78e4b0c2a)) (q (w 0x1d7a05ec41b1e41 0x25c04c844d088e 0x2f428d8a4309d2 0x1f5c0df88170172) (w 0x248c2f987f50142 0x1e743af40bd815e 0x5ac0b681710e3e 0x290c274844d161a))) (q (q (w 0x1fd40df88170a36 0x2843eb80af1246 0x106c2f98f208283 0x5060a080a1015e) (w 0x36544848db90ac1 0xe741dd8a1b04b6 0x3dc44a8cb9131a 0x2c340ac816b02de)) (q (w 0x1114225844d0c02 0x205c7258a4509ea 0x2bc49187f5037e 0x1f5c05e88630562) (w 0xcb2057c1410142 0x1b8c43087111732 0xbda05ec1031262 0xd0c11580bd1942))))) (q (q (q (q (w 0x260434583e110fa 0x365448b875f05ae 0xedc1df815902d6 0x31c460d8895073a) (w 0x29b42588b0515c2 0x23dc5b08b7b11ba 0x29a448a89db1176 0x6fc40b80af121e)) (q (w 0x2f63fa80a10fae 0x1dba0a0c2d710e1 0xa24145867904c6 0x11b44fb86ff0f46) (w 0x23dc30089ab0dc6 0x18242e7868b1086 0x1f8414f82cd10c6 0xd3c0a08d9505fe))) (q (q (w 0x1084345804110fa 0x14ec5f78917081e 0x245405e85210a92 0x2bc4878a6913b6) (w 0x2be3fa80a109b6 0x7bc2b9858d1201 0x18041458c5f08ba 0x2f646687d70562)) (q (w 0x2f544328a5511b9 0x17f462f85971ae2 0x2fbc20788431176 0x245429d89170d1a) (w 0xf7c1ce8d8c8283 0xd3c0a0829f0576 0x2e448a804110fa 0x1e543d180bd05ee)))) (q (q (q (w 0x11b43a186ff0efe 0x210c45d893d0dc6 0x2fbc20785210fae 0x233429d89170d1a) (w 0x118420a841d121e 0x153c2a98bef0866 0x2863fa80a1015e 0xa2a057c6671129)) (q (w 0x26cc43086ff1732 0x22ec47b86010dc6 0x5065f785508173 0x153a0d9c0a11a3e) (w 0x298c27b825b97de 0x6ce0508d1f0366 0xaee2a7818702a1 0x2454348858d1445))) (q (q (w 0x136c77d802b121e 0x79c67f80b50576 0x37e40db837b0686 0x6ec05083671792) (w 0x36ba17cc1b3057e 0x24cc24f85970b2a 0x23ac41c891713ee 0x293c290899d086e)) (q (w 0x25cc2a884db153a 0xeec1ef82f90aa6 0x22ec47b81b702b2 0x1a441a182611086) (w 0x243c050837b122a 0x255c44a42f98366 0x242432e807b053e 0x23343eb83df10c6))))))) (q (q (q (q (q (q (w 0x3aac1de89b10cb2 0x7c44fe80ae866b 0x2424358886303e6 0x7bc19a8917089e) (w 0x1c443bf87a3065a 0x24a4371846d0dfe 0x153c2a9852108c2 0x3e459481490086)) (q (w 0x21f448a869105f2 0x23dc1a1836706f6 0x6cc48780a11176 0x2c120a4ca7304c2) (w 0xbe654e81470a72 0x299437382db1b76 0x19e423687a2866b 0xf840b68334888f))) (q (q (w 0x2ca40d981490312 0x2d442f43358142 0x127e2a785531b76 0xc5c0a780231785) (w 0x6140a743179b2a 0x127c27e83170462 0xf7419a81bb036e 0x2840a4818907c2)) (q (w 0x2e40b188ea8293 0x125443e89450a3e 0x3b402088950aa2 0x1a441b58191030a) (w 0x13dc431814f122a 0xb1411884f109fe 0x243c05082d51b76 0xa7c0a488170366)))) (q (q (q (w 0x3ae41ee839d07c2 0xc5e1f083dd04ea 0x53454e83d71971 0xc5c0c48b070142) (w 0x1dfc05e43358142 0x1b8c23687430dfe 0x218c5f78415127a 0xeec1ef82bf05a2)) (q (w 0x153c2a9846119fe 0x62448a8691066a 0x28418b837706f6 0x65218bc1b3121e) (w 0x218c3eb80770316 0xf5c15f82d104ee 0x62407c8149102e 0x24543488317028a))) (q (q (w 0x6cc48780a106f6 0x5260508189160e 0x113459781590171 0x10429c887d0aa2) (w 0x13fc54e814710c6 0x36ec16282310d1a 0xefc44a8d95122e 0x9d471b836b1c9e)) (q (w 0xf841ee829f073a 0x243c05083170292 0x13f434c40a18366 0x1ca43d188588173) (w 0x1a3c1d186e308da 0x22544248ec08293 0x210c45d88f70292 0x14ec20789170a42))))) (q (q (q (q (w 0x2fbc68f890f057a 0x24520c5c0a11152 0x25cc230818b0a86 0x2fbc68f853b0a72) (w 0x39ec0c5ce370fae 0x205c2268b448367 0x2a740d987d70386 0x284454818b0a9e)) (q (w 0x2f218bc18b0aa2 0x37ec22e859107ea 0x1a243bf89a10e82 0x243c466860108da) (w 0x2a7448a84710d26 0x15442a7846109fe 0x1d7c63e88630316 0x205c18b816b02da))) (q (q (w 0x22a40d987d70386 0x335c3af40bd8142 0x205c6b58e1d01be 0x1fd40e287d70382) (w 0x284454829f017a 0xabc748890e8317 0x1f5c14f818b10c6 0x22a405e87f5038a)) (q (w 0x8ec1cd418b8142 0x1b404680e10512 0x22540b78c0918ca 0x26841e78605073a) (w 0x1f5c23686890e42 0x1fd40e08817038a 0x284454868f017a 0x1c2c0d9c91506b6)))) (q (q (q (w 0x7143eb853519aa 0x28445480bd0fea 0x153c52281b2862f 0x7143eb8b0f062e) (w 0x28445480bd0fea 0xe742e786848367 0x1c843bf83cf0bfa 0x1a5448a846d06b6)) (q (w 0x118466a84af148a 0x20c2a8854f121e 0x2c3c0d989170a76 0x2f43fa81c50fae) (w 0x39e20d9c0a11152 0x181218bc53b0782 0xc5c48b83a312da 0x326c163823b1b2a))) (q (q (w 0xb466b834b053a 0x22540ac875f10fa 0x385c70e80df1ace 0x6cc17b80951ad6) (w 0x205c0e287d70316 0x22a405e87f50382 0x18c35b418b8142 0x2fbc2a484230316)) (q (w 0x205c0e287d71c6a 0x22a405e87f50382 0x5b40cb41b38142 0x3354258818b00c6) (w 0x1f5c71a81b30aa2 0x1fd40e081c5102e 0x28605088a9017a 0x252205ec1f313f9)))))) (q (q (q (q (q (w 0x6fc3f3418b848e 0xc5e4e785168367 0x116a19ac73d08b5 0x163a1e0ca31128e) (w 0xe640de43d78412 0x12561248a848733 0xbda24fc7550a2d 0x252c0d644af8516)) (q (w 0x246ba451b8e8a 0x29dc3b9451f801a 0x1a4c48a45438b06 0x1a5445445619152) (w 0x160e2a18657121e 0x1582294c72f0a51 0x150e2a1865714ee 0x15863f3810310d5))) (q (q (w 0x1ad613582650719 0x2e52237cad108dd 0x1ade1f98a430842 0x15422a1c5430b05) (w 0x14ec2a7458399aa 0x1a6634c8dca8d7b 0x12463198ced0921 0x18ce22d89d315d5)) (q (w 0x6f228dc51b08b5 0x1c04e870f01ca 0x2de2072c1250016 0x1dc0d641bd88da) (w 0x1c7e0e2853c8e1f 0x1462397c6571199 0x10542c245198382 0x27bc344473d959e)))) (q (q (q (w 0x1d56729889a8e8b 0x1dbe27180ff0985 0x23423b9c2bd0bf9 0x70454147938d1a) (w 0x25163a884c68f3b 0x1d0c0d884bf08bd 0x25b604481b0897f 0x145c0d88457098d)) (q (w 0x274e1d98df2931b 0x23841e0c42d0781 0x29a6333865d11b2 0x1bd2537cb1d0dc5) (w 0x1be4344451d8a3a 0x7744d683268deb 0x6ec0db802302de 0x2f441b546f98232))) (q (q (w 0x1a4402083270766 0x15445bd844d11b6 0x13dc54e8def11be 0x29a47134aab89fe) (w 0x31fc1934acf91a6 0x2d0c46d88c1159e 0x118429882d304da 0x154c2a788311c86)) (q (w 0xa7c5588aab1b76 0x39547278e4d10ae 0x1be440581c3113a 0x1be6003851d0f96) (w 0x2ac60b78ddf1811 0x10441886911345 0xf745db836511be 0xc9c46fc1db07be))))) (q (q (q (q (w 0x22740df880b1562 0x1f2c37c87eb038a 0xd946a449a38a3a 0x156c0dd89a31c86) (w 0x22744058ab1064e 0x1be43f581c5037e 0x156e28e87cb000a 0x152437ccd0f1619)) (q (w 0x144020870b0caa 0x25ec3468c5b00ae 0x26b41df8d4b11c2 0x260446d855b0a3a) (w 0xd941f082330462 0x1fac5558dba8a93 0x1f2c2a4880b037e 0x152646f8e430a3a))) (q (q (w 0xe6c73380dd18fd 0x156c4188e8902e6 0xf741178549064e 0x3c409b483187be) (w 0x6fc0b9880b036e 0xf7441883710fd6 0xc9c2ad851d0f96 0x152419383b30a92)) (q (w 0x347c5f78ba8864f 0x14c453488d286e3 0x236c23582f90a9e 0x215c46082ad06e2) (w 0x391c0db897b00da 0x202c0b989c11812 0x22740e281c30fd6 0x1f2c2ad832703ba)))) (q (q (q (w 0x2c472841738a3a 0xbe62d0860e8163 0x3a0a193c31116a1 0xac205451d86e6) (w 0x156e3bb86888a93 0x1744346846d0f59 0x1fae142832c8f5b 0x20c614c8aa50529)) (q (w 0x237e73d80b91339 0x334c2b1822b1715 0x1c44371497b8cce 0x26b606786a09347) (w 0xf44194832d0752 0xae415987290e22 0x26b24e0c1bd0dc6 0xf44194832d0606))) (q (q (w 0xae415987290e22 0x1a824d6c1bd0dc6 0x167c6524a698606 0x1522299c99d0a66) (w 0xbe414d8589082a 0x24f217cc5a10402 0x10b437a45498e86 0x168621685168b3f)) (q (w 0x30fa37aca4f0a9d 0x2a96145828d1dde 0x27fa555cac51145 0xe3402380190486) (w 0x24f4356894f035a 0x18ca558c9391322 0x284c43b463380f2 0x1eca509c87f0d22))))))))) (q (q (q (q (q (q (q (q (w 0x1e545504acf8a92 0x118c39a4aa18e42 0x8bc7444ad188ce 0x2c761ef83dd160f) (w 0xff453eca7d1279 0x2cbe15e84ea964f 0x54133830b13fd 0xf54064813f0446)) (q (w 0x111a064c1af0286 0x2a1426041af8746 0x86610c85b68447 0x154429d870b0b6d) (w 0x29cc2a1444788c2 0x25ee331897a94e7 0x16da59fc663121d 0xf425a1c0410cba))) (q (q (w 0xc646a640c98192 0x2d1e2a18938968b 0x220a2adc55b0b85 0x1b8a2e1c897069a) (w 0x2845d94b518dfe 0x224a5acc87d102e 0xa1a5b3c8e902c6 0x2e141f04b69855e)) (q (w 0x24f25b5c369176e 0x8740a14b6f8d1a 0x18a20fec1fd0436 0xe8c0d78675094a) (w 0x6b210dc46d0f46 0xd141a483a102be 0x6f43d4894b0216 0xf142a186e3124e)))) (q (q (q (w 0xe2c1cf869e82bf 0x280a10ec1a91316 0x8744a7892902b6 0x150c37186af13fa) (w 0x1fc042821d878a 0xf540af83a10692 0x150c236872107a6 0x29dc48a415f878a)) (q (w 0x18a6346868b121e 0x292a4c5c2d31e11 0x8bc33d4a0381fa 0x154233dc3df07ba) (w 0x16c21a4b738a76 0x10d6044845e80b7 0x132a438c92310e1 0x38ac0994b778cc2))) (q (q (w 0x3b5c1c84b7989de 0xfbc2108e408723 0xba41798b210b5e 0x2e16161883c9703) (w 0x7fe17481ff052a 0x194c5108d110c71 0x20f45c0842509de 0xccc0ff82e905e6)) (q (w 0x1d7a0ffc33704aa 0x28c2212c2f105e6 0x2fbc3ad4639855e 0x2e1c226806a970f) (w 0x79c2d684b50e16 0x163c1cb8d231702 0xcdc17482f11642 0x1094199802f023e))))) (q (q (q (q (w 0x199c32e82f30ac6 0x169c538870a872f 0xccc17482f31642 0xe5e32e8397084b) (w 0x24022d6cb790ca5 0x19742124a71964e 0x2de62a1893c884b 0xccc32e8c8f1701)) (q (w 0x4bc2128005066e 0xccc1c84b81872e 0x197417985631702 0x2c8632e8b208723) (w 0xa4c119865d03fd 0x5f4532833704aa 0x251c3d941ff872e 0x22a43eb8da11bf6))) (q (q (w 0x242446688eb121e 0x16440be8a651202 0xe5c21283911642 0x323c17982e90666) (w 0xe5c0978563000a 0x215a149c2f3066e 0x116c036807b03fe 0x37ec235877f1396)) (q (w 0x230446987cb085a 0xa4c46c88db113a 0x29941c88b210b22 0x109419982e905e6) (w 0x199c1cb817d025e 0x28842a741ff8cd2 0xccc17885ad1b66 0x19740ff8397000a)))) (q (q (q (w 0xa4e32e8b6a83ff 0x345a05fc0bf12a9 0x1c8a174c22910ba 0x1172178cb0f1312) (w 0xbc43e142f388d6 0xd8c3188e288667 0x18c426586f08723 0xf821cbc36305da)) (q (w 0x40c26244258596 0x16b618c8bb68997 0x2b62378cceb0081 0xda41048d4d0b5a) (w 0x3acc5db45ad8082 0x1041b485ad0e47 0x1041b487228b5b 0xa4431a8d768e47))) (q (q (w 0xda42d687231a9a 0x18c46bb45ad8082 0x3b8467c8d4d0522 0x1bc416282bf0b5a) (w 0x367a2d6c04106d2 0x1bc668583e104ea 0xf8475982751dc1 0x33e41b48d0b176e)) (q (w 0x215e13a883c8e47 0x342c7558d6f1079 0xf841148b36907b 0x342c187885690bb) (w 0x215e1b48bb707c2 0x11344d98159032d 0x291407b8bef0e16 0x168c17a84f509f6)))))) (q (q (q (q (q (w 0x2cdc42e839d1d66 0x27644438369176e 0x3a6c16f80410b5a 0x65e2d6804119d6) (w 0xda40cb885d19f1 0x23320cbc5ad0082 0xc9c577857f16ee 0x9d40b48dc70632)) (q (w 0xf843918d0b10ae 0xda42d68197176e 0x1bc45db41698082 0x1a3446881979ade) (w 0x65a2d6c3691196 0x19f466d419786d2 0xcf401685ac8cfb 0x16b60b4836919f2))) (q (q (w 0x1bc673186911af9 0x16dc6858d6f1d56 0x262442b85ac9313 0x19f41ed45ad82d2) (w 0x1dc41b28229040a 0x232a102c36503d2 0x5a410283db8f26 0xd9432b8570840b)) (q (w 0x15c442e87708ae3 0x7a41b282050b6e 0x2452102c5ad02d2 0x243c2db86570d22) (w 0x15c60b485b70cae 0x39623c9c36914e5 0x398c5db8b37168a 0x16b40b483690f26)))) (q (q (q (w 0x2cda3c9c571040a 0x15c41b482050b5a 0x8246b78d1690af 0x345a42ec65706d2) (w 0x21745d780091b3e 0x81442b8d150cae 0x2132004c57106d2 0x33e242bc36914e6)) (q (w 0xbb472e851d19b2 0x2eda28ec857122e 0xda428e8bb51372 0x1e4c3468009166e) (w 0x16b4102857106d2 0x39641ee400982d2 0x1a2c426416986be 0x18a448b42059afa))) (q (q (w 0x1f2c4e688d88a3b 0x1a2c46745719016 0x371a314c0410b5b 0x2edc1f080a305a6) (w 0x234431483691302 0x26ca004c0090e5e 0xf82314c94f12a6 0xa4c5a14793859a)) (q (w 0x217632e851c90af 0x7fc19f49538012 0x26e61b48cf903ff 0x1024e6c2930011) (w 0x2433189cd12a6 0x25064a088088013 0xcea2bcc5791949 0x16a430741ff83fe))))) (q (q (q (q (w 0x16a64c485428677 0x150a4a9c68f1735 0x1a4c3ba4989956a 0x1c8e14987228d27) (w 0x1aa23bac1a1146d 0x1c2e546a987de 0x184611b86108b97 0x28f24e6c6951681)) (q (w 0x1a545734a218d22 0xbe616482f8946f 0x15c251ec2ed16ed 0x150c355457182e6) (w 0x124632384908d57 0xd72245c48b1445 0x15fc2e6435d8d22 0xf142a183d29447))) (q (q (w 0x2ad612b829894cb 0x28ba4c4c9890b6d 0x1a3c0d74a2f8d22 0x65e0cb8722835f) (w 0x28f256cc363175d 0x18b42484a3d8c62 0x122e31d848a8923 0x2c72316ca151001)) (q (w 0xb4c1024a159c9e 0x16dc1ee83df06be 0x2b9e330851c86bf 0x10258ec27313d1) (w 0x1c9410c4ae795ce 0x1f6434887d48433 0x2b9e32d8ae68e4b 0x2c86476868b11dd)))) (q (q (q (w 0x2d063ed868b0fb1 0x8125a2c6590db9 0x3043f0827b077e 0x342c23d82d916ae) (w 0x35bc6eb40c18b52 0x2451a807b1682 0x2dae4c0806d0182 0x1ec1378bfb05ed)) (q (w 0x2dac4ee8b4106be 0x1b406080091302 0x34344d886f086bf 0x16dc03d8d6f05ee) (w 0x24060835f0e4a 0x1e464040c180da 0x28641ef435f9bae 0x3040204725857e))) (q (q (w 0x154429d82048183 0x1f8423d89810082 0x9f460949dd85b2 0xf841b389dd04f6) (w 0x9ee23d82d916ae 0x9f644b868b1131 0x33a219ac3350a29 0x118437b89cf108a)) (q (w 0x8121b3cad712ae 0x2402083671e32 0x76c7528a350182 0x1bde4ed898115ce) (w 0x1964422c2050081 0x27764c089db03b6 0x2741df80510969 0x6dc0208027040a))))))) (q (q (q (q (q (q (w 0x32040598d4b0372 0x370c37b815902c6 0x9fc13d8c7913ba 0x2b9c0ed8ea5146a) (w 0x2112059c9db1302 0x276c0ed80b30cba 0x9ee5a180b39302 0x2224158865f0ae1)) (q (w 0x12d646987cb11b6 0x15c64498691112d 0x15c437bcad71689 0xf8414f85a90432) (w 0xbdc00480c106ca 0x2b9c37d827b1a1a 0xd9602080b30b6e 0xf7c17b829f0ded))) (q (q (w 0xd9437883bd1362 0x16dc10c8d6f0ae2 0x9ec02085a90df6 0x2457380c10166) (w 0x2ce0f781fe8083 0x7a4020836905d1 0x8661b487708183 0xda42d28dc90e25)) (q (w 0x358c020427b8082 0x30613d80c085d3 0xd961f08d6f05d2 0x8660208d330431) (w 0xd92255c4ab1035 0x1f521b2c04106d2 0x76c174457180f6 0xda41f08a730452)))) (q (q (q (w 0x7ac3b845a58082 0x16a602089b906d2 0x2b6417684cd18a5 0xcfc67c81e9179a) (w 0xd92378c04106d2 0x1042d289b90b52 0x1bde39f84c486cb 0x1ec6a186fb843e)) (q (w 0x1a343ed88e1120a 0x379c1fe86f68e27 0x111c46d88ff00f6 0x185c56587130faa) (w 0x194417b84db09de 0x241198d0d0b46 0xf8419f80f919f2 0xd940ed8d170e46))) (q (q (w 0x1041b485a51372 0xd9453982e886cb 0x76e020836903b6 0x29f434484551b45) (w 0x3c74697899e86cb 0x2241b2880b0372 0xa7c4ec81db00da 0x3e421080090b22)) (q (w 0x13bc26d830f067a 0x353459b82f709ea 0x2bbc193816919b6 0xf8413a82e90632) (w 0xc3e0208bb706d2 0xbdc1878b510515 0x5a40f783191a9a 0xa7c5db827505d2))))) (q (q (q (q (w 0x76c020836907c2 0x336c2bf8a3d121e 0x5a418c832715de 0xda41f0827505d2) (w 0x23fa0b4c041176e 0x130a187c8db164e 0x1d043a8845b0a1e 0xc664e4893d1366)) (q (w 0x1041b48b0510b5 0x199418c88e4864f 0x1ec09c846b11fa 0xe7459389050fa2) (w 0x2402084db176e 0xc9c33284b48633 0x1f2c09c8bef11b2 0xbdc685831911c2))) (q (q (w 0x3dc16f84fb1a1a 0x276427a81e901c2 0x194430b8acb061e 0x3e476b8cf90466) (w 0xda41f08229067e 0x5a42d184db09de 0x240ed80410526 0x1ec1fe86fa8633)) (q (w 0xc643e1888f1112 0x3e430b8acb061e 0x13bc67c833f0ca2 0x3b5c11982f709b6) (w 0x342c68685a30452 0x2414983e102d2 0x260ed804106d2 0x2e24671867d0431)))) (q (q (q (w 0x5a6020800906d2 0x2b641748d1505f9 0x1041b489c30182 0x5a600481690cba) (w 0xda41068197166d 0x215c06081690082 0x20f416d41978012 0x1040cb8cf90b52)) (q (w 0x65e00488570182 0x82417486590de1 0x215c06081971a2a 0x5a4004804106d2) (w 0xef413d82e88183 0x3045c48d3319c6 0x1041b4800902d2 0x3062a4821e8013))) (q (q (w 0xf8413a80a305d1 0x1041b48bb70a7e 0x3f443940098012 0x3b1c24640418fda) (w 0x14c0cf40a39036 0xd6c44b40538306 0xd3c49941698fca 0x230c0b18886832f)) (q (w 0x58c2d041db9012 0x9ee1148ac68433 0x60a029c0530331 0x2c04d418380ae) (w 0x344c4774293800e 0xbf60d2845a85d3 0x21a2187c62d1031 0xd3448843198b86)))))) (q (q (q (q (q (w 0x2062193c87b114e 0x6b219ec81119fa 0xd344a943658d5a 0x1fa21dec8ed06d3) (w 0x230c43788871406 0xaf43dc44479012 0x2fa246c805102a 0x226c3e2888300f2)) (q (w 0x12d64028543113e 0x14fe40a80891195 0x24a4493816114fd 0x15fe07e8a03129e) (w 0x6722d0c20b1409 0x2e120c1c0510306 0xff4260419d8592 0x16961d18be08983))) (q (q (w 0x11422d4cea71195 0x1fba0eec1dd0012 0x130426188770206 0x185e52286548b87) (w 0x1ea219dc2c90675 0xd6c40c462d944a 0xb1c640467d8fba 0x138c59346f18582)) (q (w 0x1bde3ee880b0262 0x14ec35e8a75147d 0x34b45218e328df7 0x19fc5514713961e) (w 0x246c696467f8c12 0x1c8e0bf8a4f0a5a 0x164c6f389470bfd 0x2c2c38e8a128e7f)))) (q (q (q (w 0x28323b8c3430012 0x23723e5c07b0562 0x195c56940e381c6 0x1a243a0845e907b) (w 0x215e216845a908b 0x371a42dc5d118d1 0x15fc3fa488986be 0x15fe43e88eb1176)) (q (w 0x12fa469c4ff1c41 0x2bac3e044bf8d5a 0x24f408786ad10de 0x91c43048d9929e) (w 0x260669587c0928f 0x267e00483bf14c1 0x26e643581c30f81 0x270e44f81c30f99))) (q (q (w 0x1f5a4ecce2f10e5 0x2776454890f1bf6 0x10b434487770b79 0x28362a1889f114a) (w 0xc5a204c4090bf9 0x10b45a38b79097e 0x11ac3b943178112 0x286615785fc8ee7)) (q (w 0x154a51aca4316f9 0x1f7251eccef19fe 0x226a51fc81909c6 0x40c59349419282) (w 0x914040854494ff 0x4260848de49547 0x2b1e17a80df1369 0x27ac39083210c09))))) (q (q (q (q (w 0xe8c123846d13be 0x2b2e12387788643 0x1ebc2dd876b12f1 0xff42a4845f0a8a) (w 0x150c64988448b77 0x25e61b08c84908b 0x227c452842d1089 0x6dc0b5882a908b)) (q (w 0x26cc5cc886095a7 0x2b9e3a1885695b3 0x229c3ea81c31029 0x26e64dc880095df) (w 0x6ce3e283710365 0x7040e183710f6d 0x377c55341b38366 0x244544aa782e2))) (q (q (w 0x2d160b185169687 0x7a5a8c7450bfd 0x205c3eb8b6b80ee 0xab45b54b779176) (w 0x2e061ad8a2e96d7 0x245a4e1c9c31019 0x124e48089150926 0xcfc1a082371b35)) (q (w 0x289651281bc970b 0x2e1e3fb81c11031 0x1b8a018c3430061 0x249454d4b6b96d6) (w 0x1274242492592a6 0x1bd605c86f49713 0x6f217ec2fd0a29 0x48c6154b95855e)))) (q (q (q (w 0x161c11b85b29737 0x24cc2508672974b 0xf3c57e87350c4a 0x165423687a30e42) (w 0x19ce236877f0bf6 0x17de1e785f70ce9 0x255c3bc807d1c1d 0x15140f64afd848e)) (q (w 0x1a7c0ef86e500fa 0x37b457e82a50556 0x25ac40a407d848e 0x21b455842ab9036) (w 0x734067832310ea 0x26cc4a782b70602 0xe8c2758a6f10c2 0xc0603c886e856f))) (q (q (w 0x2d8215bc68f056d 0x5640db468f82fe 0x2bf62308abe9563 0x2ebe3e982bd1149) (w 0x153a26cc4d91579 0x363c3cb4abd82fe 0x232403d87d28f2f 0xbc1ca8b8c976f)) (q (w 0x355458b8c8f000e 0xbc1cc8b8e872b 0x8241eb8c8f0056 0x76404c8a04805f) (w 0xf5e2308a068733 0x6ea503c9af18f1 0xd46af4b17825a 0x7446c7883a971b)))))))) (q (q (q (q (q (q (w 0x2c745574b8f839a 0x2ec43c8821a955f 0x1abc2e88c570437 0x68c1954b1d8dc6) (w 0xd1417089531366 0xe8c37187110e52 0x2c743c785fa9773 0x1abc4e489ef18ae)) (q (w 0xe8c3d684a50dc6 0x1e3e2e881af087e 0x10fc3c784130ffd 0x181442485fb0692) (w 0x1b8c39489c913de 0x6bc1d187ad094a 0x211c10d81af8ba2 0x17cc1d888f9117a))) (q (q (w 0x1e3e44b890b0ba2 0x26cc40c80f91561 0xd141708bb90656 0xec437187110f1e) (w 0xd1644b83a30be6 0x6ec0dc812d1e1d 0x1e3e560875e8763 0xec40db818102fa)) (q (w 0x13b449d47ff986a 0x15444878c3109de 0x36841fa85531a5a 0x1d0c42b845f08c2) (w 0x23ac28e842d127a 0x242446686690cba 0x1d7c33380970ac6 0x1b404687ff004e)))) (q (q (q (w 0xec60048c350762 0x1d0c4808e8108bd 0x233449e85bb085a 0x25c2b1890910c6) (w 0x1b4004887d0cce 0x14e435b45bb91d6 0x154c2a88ae51202 0x215c22f846107fa)) (q (w 0x2334216893d0e86 0x1ade484856311d6 0x1b4333865d0a3a 0x38ea3ffc3b111ba) (w 0x104429447458e8a 0x33a428b85ff093a 0x1d0c3ac89ef1966 0x110c216893d0d12))) (q (q (w 0x1d64674868913de 0x19c2f64443927a 0x2c3c66a86fb1cee 0x110a033c53b0aa2) (w 0x11f415e844d1626 0x23dc45d80670fae 0x19b448785b511d6 0x118453a88a90a86)) (q (w 0x2452221c53b0aa2 0x1f5c17888df0aca 0xe741e983d1057a 0x22a4050890f0886) (w 0x110e2a186e30e52 0xf7418a864b0c6d 0x153c1df8b551cfa 0x35c2221c53b0886))))) (q (q (q (q (w 0x22541ee897b06e6 0x218c6ca8707076e 0x31bc2c882d505a2 0x17f44e285fb1b42) (w 0x1ddc4f783c5053e 0x14a600485d10d12 0x1c1c115829505ed 0xecc1dd88951b2a)) (q (w 0x14a43f083e107be 0x1ddc2e8859f0476 0x147448b890f0d12 0x15962ca8c288a53) (w 0x3842294c5291199 0x2db42e085ed8486 0x164c2ca85270876 0x36542528379122a))) (q (q (w 0xecc1dd87ad112a 0x1f841f083df073a 0x25ac227829f044a 0x14c42a884611092) (w 0x1ddc4db852911d6 0x22ec344893913de 0x243c2e8851d11ee 0x1cf46b8443b922e)) (q (w 0x1f5c389896b0b22 0x11842da8563057a 0x118442485310aa2 0x22a448789170aa2) (w 0x2702294c5310876 0x21f40f7834d12a6 0x35c4431875d0b0e 0x21244b582af0b22)))) (q (q (q (w 0x16d42b188f71086 0x18de3718729122a 0x1f5c2308be315e1 0x28429482f10e16) (w 0x10ec454890f122e 0x118415e88488a53 0x192e178870b0fae 0x1ccc5f6852319d1)) (q (w 0xffc1fe81ed0ece 0x1bee47b88bb1086 0x23723d0ca850f41 0x11543d088478e26) (w 0x23dc421807f010a 0x36842338463085a 0x211a22ac90f0a3a 0x1d0c22a845f0df6))) (q (q (w 0x19ac216893d0eb2 0x245c28e86890eee 0x243c6d0846708c6 0x389465b875e88ab) (w 0x120454546fb881a 0x382c67447a18a46 0x6e407c815914e2 0xff422f806d0376)) (q (w 0x1ccc3b381ed0ada 0x205c37d88dd0f42 0x118c23384551b42 0x23dc45d842d0cd6) (w 0x1d643a185f308c2 0x14743448777127a 0x840fd4455922e 0x26404b875e908f)))))) (q (q (q (q (q (w 0x5e60bc81b6917b 0x24ee00482fb01c2 0x24ec1d7830d07b9 0x24ee2c88cd2875f) (w 0x2424a8c0fd12a1 0xcbc1da8ecd03ea 0x2454367898707ba 0x207c1a780e70686)) (q (w 0x246004887d01fa 0x108c01f823107c1 0x23aa40fc14f02a6 0x1a446d0893d15ce) (w 0x245448789090cd2 0x6241bd8b3b0cce 0x28404887f5103e 0x218c3eb8077119a))) (q (q (w 0x1c1d7881705be 0x622048c0dd01c2 0x3adc01d43af9d46 0x3adc59c403b875e) (w 0xde41d98a60875f 0xebc75180091b2a 0xbbc06e80910076 0x2dd41ee403b81c2)) (q (w 0x2401d82fb061a 0x245c345893c8077 0x24648a86ad0cba 0x6241ee8aa91d99) (w 0x28438740dd9d46 0x218c04880dd0fae 0xecc50a839a8123 0xee01d809102b2)))) (q (q (q (w 0x1a2c46e86690b75 0x245c08c8b29023a 0x24632e81b70372 0x5f459487ff0375) (w 0xec40b80910302 0x249a01dcd27122a 0x1fd4004887d01fa 0xa2411f80028123)) (q (w 0x1a8417382a50e06 0x50c19680cb002e 0x1c441828597027e 0x65c4fb86ff0d8e) (w 0x237427186e31262 0x23dc45d88430762 0x218c04888170702 0x2443e8915069e))) (q (q (w 0x3b0200bc03b0fea 0x154c48b8461089e 0x32e3ad85210d32 0x199c484845510ad) (w 0x14b429b88eb119a 0x27bc4db80cb148a 0x24f434489390e86 0x25ec30b40cb8eb6)) (q (w 0x26ac5a889010b22 0x21f4535855308c2 0x376431890f0012 0x16346dc8cf1166d) (w 0xfd414581ef0cba 0x26ac53e86ff1202 0xac4004887d0dc6 0x136c48788630fae))))) (q (q (q (q (w 0x32c3eb82b101ba 0x205c00b83b111ba 0x218c01d890f0122 0x40c1d888dc802f) (w 0x21f40488817002e 0x2adc01d87f50012 0x302200bc0a1121e 0x205a048c01700da)) (q (w 0x218c00b80911dd6 0x24607e8c60802f 0x7bc271893b13ed 0x26ac14589151202) (w 0xa7c4c5834306e6 0x2443e83df07ba 0x2d5c30086e30dfe 0x205c1d888dd0766))) (q (q (w 0x218c46680a10122 0xec3fa800910fa 0xb5c2bc4017802e 0x5e42e80168077) (w 0x276c29d867b1cf9 0x32e28e83bf16aa 0x147206ec4ff1b75 0xa7c56b40e1877e)) (q (w 0x3aac46686011b42 0xde41b98d9507be 0x196448480e107ba 0x32c4878691122a) (w 0x5c44a88630a3a 0x1d9c74940cb91d6 0xb8c4fe86a30d6a 0x205c0dc81591292)))) (q (q (q (w 0x7c4036807700de 0x27ac565828903e6 0x21f447b88bb1086 0x1abc37f82470012) (w 0x38634487770dc6 0x27f40f980730519 0xe744ef894702ce 0xa7c15482a307be)) (q (w 0x21f447b88bb01c2 0x1b8c37f82470012 0x11ec30880828233 0xefc606843b1b2a) (w 0x16d41ef87e107c2 0x205a0bec1190fae 0x5640b181818372 0x20435a8c44847f))) (q (w 0xb8c466859f1b1e 0x1b417f823f1292 0xa246ca81f303e2 0xa7c16a82d113d6) (w 0x21f408c87d702fa 0x225412388eb0012 0x1ddc37186af0dfe 0x1198d12))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2170470394864720200476963125854239),(1,14794586003383372562438),(4,1581239),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,133053860503726),(14,827042477460455760500823244872),(15,589390329183402365469699661432475378507790),(23,73148535500378294694830239),(24,109413688991801),(27,693282995252667918627511648273),(29,1085484072120623273),(32,8043600154838469697559),(41,66498963705999737104793746),(42,103365569839243),(44,96768768655499),(45,119860794843279),(51,1139542662825083025),(62,2219279538096384769483252632565241283831209154189065445394),(65,16175038609),(69,1582191371073917348503010435743750),(70,1089958530797150351),(72,38688541060955599876120601),(79,95668115996815),(80,1982497),(81,856730678146176985348222976092),(87,16242270266),(88,8006828264984394473615),(89,1121499123901980711),(90,114910240563337),(92,13490135185),(93,8117508748120295637137),(94,16616688732438838669019731254139215882),(95,4722776342873476685838),(96,38689795655747387625971726),(100,1961808328493801414585879240304365356576652273703064879114),(101,1089990969544523905),(107,30226207906616834150203432),(109,747786512751789650465547075598),(110,136902151053465),(112,599221314407768859377444184081),(113,8929206035155674251350),(114,8486326528306385674384),(115,10551893420373096783894),(116,576477796478664718),(120,869294244556333200),(125,8782736489774992637541603795533838),(132,11437373171306787553299),(137,118477903405421912725274630),(140,73148055736398193688928303),(152,963870386419859479),(154,13577366650333038239821),(156,37783101309046414865981457),(160,1704136),(164,20771641885506027784754795814830170146),(173,117570471193471488694116358),(175,16616952421097869300463539164922773535),(180,9150422813657874776121),(185,14362001441),(187,106114617516185),(188,102815008735379),(191,133605495619799),(192,133051242889246),(193,4462669911486872341401357249536139),(196,1089977225112289433),(197,4722848400468722704410),(203,4722911482202137485337),(206,1085466478256726191),(213,1288047087694594070),(214,1288047087694594062),(215,11693407058576445147532184591507060052734196973602),(216,1288046537603203086),(217,1085473072976502815),(222,576496490189815840),(233,72846414644858892733243558),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,981886983951990811),(238,14362820694),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(246,23757373539),(252,10846928735012546469894),(253,10847144907794660253702),(254,48854808172351047171606730556890595334),(255,1121499123901980838),(257,70730757467960454830981289),(258,9298276004824792498305),(259,87421443227783),(263,819750800968704134),(264,1035927981531660455),(265,8486466127797655748697),(266,1035927981128999046),(268,104576031409769848825667615),(269,174245343485123592135527638982324050599970),(270,9135121246392914320891094153031535434934031302662),(271,100949475365900790123339790),(273,465522895143708307142464802077541291606022),(275,4103511361042210295020694892911508331650449442),(284,1080969473349263407),(287,1089949181256622107),(293,247605539200129040543652315146),(294,10994736874783114616842),(301,1769672),(302,1053944579064430763),(303,1053944578930204810),(316,130307833077937),(317,100617193595030),(318,1135043458022514746),(320,4612194960923368480800),(321,37782289463144991374442527),(322,3288653839),(329,86871284777103),(331,792729752825872427),(341,76171181784504590567866398),(347,3691708065215589379378009461702673),(349,972862741932064904),(370,1378131176279400466),(371,1378133375302656018),(372,9298212975317508284491),(373,5111781311226121239389141825085612),(376,2039953),(377,12322933991431280402446),(379,1425454),(380,8892371099301103132841),(382,7018540694618372119598673581842463),(384,819684821075894287),(387,1089973918523433013),(391,9150449851754554531870),(395,475401317208959994908270387226),(396,9150449853955188408377),(400,316950432936816305724792897583),(403,9150666030035837517881),(408,91277847339953085911261201),(409,136901680381968),(410,27808651518889292021841934),(412,828762947891413043),(413,1121528812326477993),(414,7626800098751578003513517774667806),(418,614088988508747883508341940279),(430,4193041013739506657534169685653457884810518545),(431,54408008319311277428695055),(434,1932061834408574990),(435,264946674384318914057694560270),(436,96718677800160054364004384),(437,12953542840),(440,1974425),(447,74960485190077466081837190),(452,6368924221690545855929420603539496),(456,9187573055923462529205),(457,72844901917268156863602854),(458,8929264580849372061862),(459,9187573047676252905653),(460,579424551788798115483334361226),(470,307042076660982373028500668450),(478,6490985157319089344654892337651744),(480,309519165923762285324668370958),(491,132498466873425),(492,869295894964797579),(493,138554572283982),(501,14794739153262386675778),(512,827018908129600988872463540271),(513,12027736550504451858438),(515,7969961829224621981831),(516,316946806196318507277968932912),(518,118208171483271),(523,132506655105243),(524,1049465171511795922),(530,106115221545105),(537,16175046872),(538,12322780866295170981919),(540,539798077492276666531037044758),(545,9335142504362882719823),(547,539798078894364375255517610016),(551,940945658153299779342303985744),(552,14362787926),(554,76171255368818901301993551),(556,1504246261309063238),(557,1504246261309063182),(558,1504246261309030414),(559,1504245711217672206),(566,3383424),(567,1116998272919207993),(572,1085494517279613073),(578,1522263958689046546),(579,1522266157712302098),(580,118208171556999),(581,76171255940843675956478008),(582,8855301933380122583070),(583,990912327162519692),(584,626472924550627491054408589512),(585,911200040391350664291819593776),(586,145657470238023674397888280710453490106374),(587,8633760840166997958711),(591,1292583126337929242),(597,9297870661063897899023),(599,1360182748199043086),(602,65893541556477996263014432),(607,1062178850905948235338357096462),(608,12618036865563303231567),(609,1540279456911474710),(610,1540279456911376406),(611,1540278906820018198),(612,684613669787197518),(613,12617969311017995788313),(614,14564253847),(616,124827457421761645696909391),(617,44131105699797613446176793),(618,1094493471136538771),(620,1035946675981140177),(629,562985691509030944),(633,7933005262641651941512),(636,136903761952921),(640,136902151110809),(643,1675407238955245620),(645,8855121781696299016225),(648,1558296054712647754),(649,37783101309053563839307835),(650,1558296054712582170),(651,1558295504352788506),(652,38688024574643932124889113),(653,24181431311140196295327758),(654,16913416321),(655,810744151738220686),(659,30226576990133590396829762),(660,1135040163112247403),(661,74962256293718157952106630),(665,1139543212379840688),(670,4722659247634904252433),(671,1080950779504091151),(672,1085468127255666827),(673,1572993),(674,4722830383870988599310),(675,940909693458729988909940834361),(676,2744448),(682,139104932995265),(684,23757406307),(685,576519582752784426),(686,11745353867),(687,15705358563),(688,7084369463005371957271),(689,16242262243),(690,1349348909589096857882681025443643410027397137),(696,8855085735304879267855),(700,1085484072120484009),(702,13208332681419566997542),(703,40213568888443419423238658076203810847),(704,132505983885488),(705,14765686929),(709,8855491084563197567006),(716,13282160193960348811304),(717,411078048925822023393198867443441444667426),(719,4722852930459380867114),(720,70730683680983608022089863),(721,136903694753961),(722,316950432973831394360954322976),(724,1080990361923018823),(726,136348099911758),(728,623996742093032377854448730280),(729,9150666051479267508390),(731,138555110064257),(737,846820506821127387566534443087),(741,1035928531287400595),(749,2535581007851665260734022372622370),(750,13429734148749316948012),(751,2515288693821595256373964144181282),(756,102816619421849),(758,2535600817310994151401200980156456),(760,1135039063399211201),(763,63144820487807105766540395606845128760),(768,133050571022351),(770,11806479192865622130736),(777,16711917785),(778,136902151102633),(780,44131105699797614385815567),(782,896306371543924372040243961903),(783,124807523197081),(788,455617247535904041732648722458),(789,931043344366755122988261507124),(790,72541969292404120854429728),(793,24181431311140196295327761),(795,5030636783374866811844117607751712),(796,111225787599529898595065903),(798,63145794043468081231188187460934246448),(799,69823804974935439404499078),(804,963853886832238615),(805,9187568488544241279041),(806,8633913996085943459883),(821,109412398870107956041179215),(825,11693407059937574635498351071363698453276128509986),(829,1103514962566283436),(830,9150296712868308394014),(831,1085496168627806416),(832,139104396050625),(835,111225640025575109828288529),(836,3473536),(839,133606837797079),(841,11806461178465904492561),(843,14351864145614343323654),(845,14499438098204019736582),(846,864777999538044961),(847,14315123789751604543522),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,9187573055373639868629),(853,74960485185570012660121622),(854,3514655),(855,3547451),(856,1058442130840871051),(859,8929278093843585753102),(860,3514641),(862,2072792),(863,3318037),(864,16241877082),(866,3514649),(867,3547417),(868,19949416080169151672434694),(869,3383583),(872,96718788444595699669467183),(873,7627097171416228316220263823319101),(874,4722722284834474115089),(877,3318049),(878,1117024664687747178),(879,14647165183078376472610),(880,8117414163180728516747),(881,3539072),(882,3187043),(883,96217939001483),(884,3186983),(887,8523413693229423755432),(888,6641625099887354978334),(889,3350827),(890,120411020009617),(891,4340886313113935610648314830774302),(892,594277717488516516380130017420),(893,133055336669329),(895,3547439),(896,3186995),(898,1085497268072161446),(899,109411771653779054783848495),(900,104580717454782197068726298),(901,2040016),(902,16242270332),(904,3547447),(905,1761425),(906,2580783),(907,1794256),(908,8681324441756734285428465414176794),(909,16980582608),(910,9150548930945954291766),(911,4722659247634904195089),(913,16309264599),(914,106114617548942),(915,70729023424472431063023751),(916,3547457),(917,3219795),(918,2028448957264014187361744988487686),(919,2072654),(920,3285347),(921,14942313105852063088706),(922,15052993570294320398402),(924,3318087),(925,8634040080387332194393),(926,1044962122311319761),(927,2596448044912875701541385454092302),(928,3481935),(929,3514703),(930,21270183533374755186143374811437858850),(931,3187027),(932,1035908187906162790),(935,3449175),(936,3514711),(937,3383643),(938,1116998272918601785),(940,3514715),(941,16711909521),(942,1044962122311065775),(943,133050705985670),(944,1080944184179867760),(945,1116972981198831736),(946,1053922586415644778),(949,3449191),(950,684627416971264024),(951,12618117929806504124441),(952,7626800098753644331621686134579254),(953,111225898279994890541080593),(954,86446239720557494717898774),(955,3481963),(956,11142297321521979711530),(958,10551929453568162258970),(961,109416162059945487457017935),(962,1040428282691068039),(963,9150670557278186627245),(967,8929206034601488801930),(969,132504104665263),(971,896344759624742097188811399210),(972,9187518997881305817257),(973,12953518129),(974,10551929459065653248025),(975,122408203798455938494070850),(976,38690238395621754725376079),(978,1085495067505197165),(979,576529479565672540),(980,576496490458251296),(981,1116994424628682904),(982,563013732679901244),(983,3440768),(984,27112849507),(985,100949254004974105169363023),(986,6862837357200896417807),(990,1974477),(991,972895730301067423),(997,279805581928444819058503049233),(1008,12953493680),(1013,11437233557518913028111),(1022,136903761993873),(1023,8929206022509612490895),(1038,76171514199766513923891408),(1041,819735405792378934),(1043,837749804301860922),(1045,864771402066083904),(1046,80273610948686),(1047,1035945574924869696),(1048,8486322025807343861928),(1050,981864992377716826),(1052,576511335945879578),(1054,16980312279),(1056,8634058098081557733406),(1058,579425459663930101846375923726),(1059,10847144921538958262311),(1060,563012083009585200),(1062,1135006073687965820),(1064,136128068501605072126751667825461470355474),(1066,16712081629),(1067,12322906976431257542670),(1068,4237577169922119083631047376055497164277121058),(1069,13577366650333239771216),(1070,16241877121),(1071,8154433764214355206280),(1072,576493741612023834),(1074,133056410919127),(1075,64986515114354248252702858),(1080,132505983983792),(1092,6641602578040927420431),(1112,96718529974000387191210001),(1118,1089967327762595983),(1129,1121528813870055577),(1130,16711606425),(1131,8855410051111288225936),(1132,55011438031267439006965786),(1135,16979796113),(1165,1094495120404390089),(1166,864786795631353905),(1167,38385170492571267276562905856058064922),(1168,196819561537571),(1169,14832836817),(1170,309512515282083774287235506198),(1171,576478346570022926),(1172,576491542320398358),(1173,12885770304),(1174,3449209),(1175,1094503917638443206),(1176,4722911466257004249113),(1177,576527280542253112),(1178,13872496542763753201752),(1179,8486484160886587252763),(1180,3408000),(1182,3506304),(1183,3481959),(1184,864778000074915873),(1185,9150666051479267770566),(1186,1932092074401251350),(1187,4722848401019082498074),(1188,576493191252230170),(1189,3547423),(1190,309519165923712734181814820878),(1191,576478346570055702),(1192,136187913165410317496314175505),(1193,11806479192865622130720),(1194,10551947470165694996494),(1195,11142315338119512449038),(1196,1504253408134668358),(1197,30225137972940911122120722),(1198,562985691509047338),(1199,11437526296992653131814),(1200,96718677547955175890878481),(1201,174245343079359018887799839951105105870879),(1202,14020088512500382261301),(1203,13577348635934796931113),(1204,118211527385238),(1205,563012083009781840),(1206,10551893420373029634070),(1207,1121528813870096557),(1208,1121502420356202632),(1209,13960290457),(1210,118208171548814),(1211,118208171557017),(1212,58035265461062774004326464),(1214,76168193357941247314985006),(1215,851267199313641502),(1216,7121262966551993565200),(1217,16175005897),(1218,24181431311148993462222862),(1219,3449143),(1220,1135039059909247105),(1222,57496048109911269118111202800784588822),(1223,1072111691360620170398830813226),(1224,3416379),(1225,18136064199188363872485390),(1226,1134987379708313724),(1227,837756952268292154),(1228,1121530461929537689),(1229,9150233644879191466009),(1230,16980353224),(1231,1139547058120065176),(1232,3481903),(1233,2547840),(1234,100953939833753197487767566),(1235,3383607),(1236,1121523315305357481),(1238,21269940092451521646938156076355567648),(1239,12953444525),(1240,139101174358189),(1241,576493741612089370),(1242,1040432131183337622),(1243,3416445),(1244,7084369466307731963937),(1245,544971292731113504),(1246,14315123807345938333762),(1247,10671562899),(1249,8043645194136902647841),(1250,4612194984014454849553),(1251,1085473625686343855),(1252,28455182449),(1253,3383631),(1254,34155991687204313848217632),(1255,3416411),(1256,563012083009732650),(1257,106115422871697),(1258,136905573802137),(1259,1085494517078286505),(1260,8043618185727237677083),(1261,16174817453),(1262,111230104709647032845664335),(1263,4722848401019082522671),(1264,1044962120432017583),(1265,1040432130981970062),(1266,13208413754460270542886),(1267,842269899086766219),(1268,9150670557827942449320),(1269,576487143736950822),(1270,132505715417264),(1271,3481969),(1272,96718788228417968880746513),(1273,9298244509318241452204),(1274,76171219020309195453202601),(1275,576527279736946744),(1276,614073271440088705760091176990),(1277,16624574905800796888285198),(1278,2028404386284037923462673126735878),(1279,2028404384168011861222355525255174),(1280,11142315338119445266446),(1281,38688983800832165461352473),(1282,8633913992245169733770),(1283,7121280980950369763386),(1284,1116976274834137143),(1285,9150639005139001606187),(1286,70730204092622452745166912),(1287,6641602578037235966023),(1288,4464621008333423632416),(1289,931005871429744064899861381174),(1290,106115489947801),(1291,828762947421618314),(1292,111225898279994890608189487),(1293,32340979549718945017839630),(1294,3416427),(1295,508942496047685664),(1296,544997684231667760),(1297,71335294376443485124640935),(1298,72541969292404120854396960),(1299,1080943079768596527),(1300,1396207697464320022),(1301,14020088508102268911676),(1302,12885639232),(1303,544997684231733304),(1304,13577366650333239574576),(1305,4722875446807444709393),(1306,8929264583050543071433),(1307,96722588789153246367678496),(1308,12618662943976900452374),(1309,127006881923177),(1310,136355549880488),(1311,9150296712869919252510),(1312,12885917760),(1313,14564384972),(1314,16711885004),(1315,1116998273120706712),(1316,7084387452663326171179),(1317,4722776342873476685846),(1318,76171514204262965718819000),(1319,14832853192),(1320,8523224525001234538639),(1321,100616455315603),(1322,113643749955257344492765209),(1323,136904768684149),(1324,911199132516133065542171721776),(1325,454635022720153215127120197213664087130129),(1326,11326598117525976858630),(1327,1089972276840022070),(1328,9150454358654328406168),(1329,16174973137),(1330,1441187618913386528),(1331,8560329699376321839238),(1332,247606446115877198397983440914),(1333,1769677),(1334,136353804820632),(1335,576496490458316832),(1337,12349448321),(1338,1802441),(1339,2040049),(1340,96768432914478),(1341,15827662217207624187921),(1342,576509136654090262),(1343,38689426653311919024693273),(1344,6715398548333900587023),(1345,10551929440923711389721),(1346,2028466291749516060052333485178886),(1347,14765629585),(1348,96768164479022),(1349,4722848418613416312911),(1350,2028466290842674116885172300431366),(1351,127007620407462),(1352,1292566082363932698),(1353,1135037413930541228),(1354,1085497268139204777),(1355,13356005721448725102666),(1356,1121528813870252208),(1357,10551947470165694996502),(1358,14564294809),(1359,132505110650929),(1360,1020135437826175646525613670425),(1361,38689426612764127604891659),(1362,747788327911460538984306098190),(1363,14698143879),(1364,106115221495953),(1365,886434588447054839993682411584),(1366,9187347845152077373612),(1367,5030634339232965133009376467329192),(1369,9298239976027773534337),(1370,1058448728581857422),(1372,10551893412126692392977),(1373,12953452601),(1374,133605294276823),(1375,136903963369680),(1377,136905573474361),(1378,13208413754460270772294),(1379,8966158051953823932563),(1380,100953275899579284265820174),(1381,91277847448039477437923375),(1382,8966176093294126874824),(1383,38689574294820702671994959),(1384,123314603015258981840576578),(1385,7084265879117853933632),(1386,16980525146),(1387,264946674421302480245042307086),(1388,2596396037224760788993072257359898),(1389,1802321),(1390,12765561280205473407007),(1391,11437373169657520209951),(1392,990898033444249748),(1393,106115221553213),(1396,76473708761179823231574216),(1397,10551893412126692425745),(1398,96718234826095207838384153),(1399,8855301933380123099169),(1401,16242270298),(1402,10671472667),(1403,5030616995679302186667891280363672),(1404,9298244509318241714380),(1405,16242139242),(1406,136903963369553),(1407,1769553),(1408,109412078436487),(1409,16617114724944771795730637837180223498),(1410,120956950577291),(1411,101716906614955),(1412,9150666051477522112583),(1413,869296444452053046),(1414,8117522242974715674764),(1416,10552627498865953783825),(1418,12507189738243388162054),(1419,118208171458695),(1420,127006881423399),(1421,127000640020519),(1423,12953550905),(1424,1135043460169998426),(1425,963857191877664907),(1426,1089958531065528454),(1427,4722830402015615115286),(1428,1089958531266961546),(1429,2028466291749552967052931537059858),(1430,13318846477486608433158),(1431,4612194960923368357905),(1432,86447125038229975087112218),(1433,100615985414279),(1434,124526480408516941180502096),(1435,8855306451275415355536),(1438,133051578499217),(1439,16107659376),(1440,1135043455203942416),(1441,16241844288),(1442,12765556771658043711519),(1443,3408064),(1444,8117522258919379107980),(1445,8966158076143683952815),(1446,120960776306833),(1447,87421240958991),(1448,576522881690370096),(1449,114852675792886373922201692),(1452,10552627581337849225230),(1453,8154397733217776050312),(1454,132506990485680),(1455,87421443268750),(1456,16175038679),(1457,103375480398456633684475911),(1458,931043344366755122988261769300),(1459,8855419042361449373723),(1460,11142342363015744405542),(1461,2596396037224945202379067945639953),(1462,1630361895557636173),(1463,28723617905),(1464,1040432130981437511),(1465,2072784),(1467,589409271858915195221314145981475387097120),(1468,3506368),(1469,16175038676),(1470,8929264583050610270409),(1471,96718677800186443045756969),(1472,4464621029226359300121),(1473,1135039612953878729),(1474,8597025012095827361942),(1475,9150296712871999447073),(1476,1522267807113961490),(1477,8560329705972183711912),(1478,673463562802440916150704545799),(1479,1630431714076123171),(1480,136905574121529),(1481,1121528814004502732),(1482,4722875425365424463904),(1483,9298280542513307295960),(1484,247607957310063223079140941863),(1485,8523364137141049614489),(1486,11806479192865622065184),(1487,1139547610493149365),(1488,1135044011537080521),(1489,100615985504398),(1490,9150666051479267647654),(1491,9298244509318174679241),(1492,16175038617),(1493,13097638680886774136866),(1494,86441553765684210439553055),(1495,8633940996796946661425),(1496,123616834470152191827386402),(1497,10551929453568162258958),(1498,1040432681274704047),(1499,1053921484755820559),(1501,86441553801713007995387935),(1503,1085497268072095913),(1504,8966158051953891205255),(1511,16711614617),(1513,1117024664621359281),(1514,2535600817311215543840439949131810),(1515,819742553758810166),(1517,869290946491195534),(1518,86441406191725022686732313),(1519,2535600816102142132265419658395682),(1521,309519165923712737481087778833),(1523,11806479223652350337056),(1524,117269494144196338226946082),(1527,1810632),(1528,819754099772031030),(1529,8560329690579020365878),(1530,8671014658620905013302),(1531,12214681654),(1534,12214550582),(1537,8633913992795529773222),(1538,12214829110),(1539,1044962122311000233),(1540,12550660238),(1541,106114684625049),(1542,12953428113),(1543,12953518261),(1544,869298644146520118),(1546,1049465169229701254),(1547,1040437628540108969),(1548,12214288438),(1549,8117486211428514922634),(1550,716156463526002742),(1552,98416425255046),(1553,8633913992245169840270),(1557,1040432681274695830),(1558,98967590625448),(1561,9150404794861318774800),(1563,968361341193633816),(1567,8855274904080005603375),(1569,6490985146439458115534816635379744),(1570,29922832695026112912244742),(1572,1040455773099180175),(1573,136904768495797),(1574,12617969311018801094687),(1575,963870386017198219),(1576,8523224525001234464906),(1578,1121528813870399654),(1579,11585118260682304167978),(1580,130872086713497819736834095),(1581,10671472779),(1582,86871082655759),(1583,111225898279992691517685777),(1584,4722722293080878473238),(1585,87421443252359),(1586,12550660246),(1589,74960522106096258035064984),(1590,864777994169081871),(1591,1089968428347293712),(1592,8117486230121823240336),(1593,869293696008708231),(1595,810744701695393960),(1597,96217938968711),(1598,96217938993287),(1599,56826413423925238221193362),(1600,810742502202261534),(1602,864790096045736000),(1603,1072111691360831840131811246127),(1604,7084337941660231131200),(1605,8043645166094993940544),(1606,815247750492995727),(1607,1040455773099180166),(1608,1094503917571063974),(1610,1094503917638443174),(1611,101716571013289),(1612,995415378779332754),(1614,70729023469513376347185294),(1620,106114684657835),(1621,9335137971074227364009),(1622,69520060742900351029821599),(1623,12483264570),(1624,30831298194872739230449698),(1625,12322906976431257542726),(1627,14429708435),(1628,13758857364),(1629,7932924197847889428614),(1631,1121502422503882887),(1632,7932924197847889485967),(1633,8486321976872633163830),(1634,6715263404610951700495),(1635,2028466291749516073564784185065478),(1636,128106460790951),(1637,1704025),(1638,136902151110825),(1640,1040455770549117063),(1642,14228791441),(1643,96768768532615),(1646,6789226075725338370219),(1647,1053944579802652841),(1648,13577348635934797389872),(1650,132505916866772),(1652,12765628834750780792858),(1655,1117024664621359272),(1656,131957033476281),(1658,1121523315976298665),(1661,9150422813659485626426),(1665,74962293182682366792278184),(1666,10604068894),(1667,7305734908138730094727),(1668,120407194738827),(1671,131955691233424),(1676,15771877406),(1678,869298643206914078),(1679,16174882969),(1680,1085482419764977679),(1682,842269899086880907),(1684,8892199938323725557814),(1685,7121262966551994310710),(1686,14430109900),(1687,7822360836893427728552),(1688,972878686729740424),(1690,74961998034774438123348116),(1691,8744810635517526139046),(1693,133603548414016),(1694,16711811276),(1695,108202698242195238399959087),(1696,27381284963),(1697,1135033558256771143),(1701,12282224787),(1703,601696894284332867983982583872),(1704,4929100957977402469016370397888576),(1705,4237642543515028428393549876454362307396730914),(1706,16242204843),(1708,9298276032309361516649),(1710,100615985512601),(1714,6789226074074862731402),(1716,13960290441),(1717,96217938968721),(1720,1117025763930808425),(1721,9150639029324163661929),(1723,869293696008708238),(1726,1116991675178483832),(1728,1020136041698753625130843766832),(1731,96217938968715),(1735,13355924648408021327914),(1737,14832836823),(1738,133052987965608),(1739,124806650757288),(1742,98967590600871),(1744,133050571563089),(1746,30575955900950688850275705920032079903),(1747,864770297587687439),(1750,842269899086995622),(1752,136903225057464),(1754,8855148803289835233310),(1755,1040432681274720431),(1757,118760209195161),(1758,9187577554575019221164),(1759,1121521114201645228),(1760,810742502202212376),(1761,1053941280395296874),(1763,98967590600782),(1765,16980312264),(1767,70729023428980979902242951),(1769,7896044219949998620695),(1771,810742502202146832),(1772,1035926881885814886),(1773,11437373169657520111647),(1777,96718788228420168440864793),(1779,12322888959833724805134),(1781,792357796103220073476047437872),(1784,8486213926217247629345),(1785,106115489980561),(1787,9150688561780017922200),(1789,13577312602188029632529),(1791,1089977225380790440),(1794,1693423836756484184),(1795,14497251473),(1796,14765654105),(1797,13959405657),(1798,2434178864563237361124119297794082),(1800,37783396502000237560561704),(1802,747804643539490373091471999016),(1803,102816082550929),(1804,10847144907794660253719),(1806,96217939001489),(1807,2069053383298171102396776995635206),(1808,1121528813870317752),(1810,10671497355),(1812,1121530463808970936),(1813,136905573728409),(1814,623997044324487282614945054891),(1818,1769617),(1819,1253521),(1820,1121529914053157073),(1821,61147023406922231373257586619848196130),(1822,136905372541104),(1826,1080992561818869838),(1829,16711688373),(1831,12953493657),(1835,1121497472553894036),(1836,103916131229862),(1838,1121529912375124149),(1839,70729023424464184121835655),(1841,1080962878159519856),(1842,9298244509318241558704),(1844,14765621401),(1846,96768768688143),(1847,122407096840672632358789126),(1848,132505984000209),(1850,16712081628),(1851,14295728268),(1853,14765203601),(1855,13872496542763753201720),(1861,9150639005135377129515),(1862,91282533294843413626478606),(1863,16174940336),(1864,16174678161),(1866,8855491099955487432747),(1867,708177872841491411418101317646),(1868,136905372565705),(1869,1080963428250927248),(1870,837756396002205711),(1874,981883686357368922),(1876,9150566947541339070491),(1879,136902151053457),(1880,981863889644150799),(1881,8929075414271926919334),(1884,1089977225380724904),(1891,9298140900131283918875),(1893,9298212957725321977899),(1894,1089977225380847784),(1898,9298244509318174482601),(1909,133044061331471),(1910,1040455771018895529),(1912,8966158051954092548265),(1915,100615985438855),(1918,120408805466259),(1922,13960315033),(1923,1116971880478531599),(1928,911198831244116028097733468208),(1929,130304208887976),(1930,91278068826982759924899854),(1934,1040432681274564746),(1935,1117010369292337304),(1936,9150666042131673710736),(1938,9150548933144977547322),(1944,8043492068451037167649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c03b80a1017d 0x190a03bc7d711d6 0xfdc48b891517aa 0x196427f81f1064a) (w 0xa2c17985fd09b6 0xac44668da10576 0xdc43af890f0046 0x6ec3fa816b02da)) (q (w 0x210c07c8103036e 0x1f5c004887d1176 0x24a41ce8b1e82fb 0xa241458b9915b2) (w 0xcb2146c6e30dfe 0xf841ce834315b2 0xa3414f82ef87be 0x1e3a146c6e30e22))) (q (q (w 0x6ec46e816b02da 0xa3407c817d036e 0x2443e88f71176 0x1bfc49e874300ee) (w 0x27bc3d7892d0dc6 0x46448486010d12 0xd1c0ef4119912a 0x7cc0f889291cde)) (q (w 0xa24145823d070e 0x24020bec6e30dfe 0x17fc14583f51632 0xac46d082f3043e) (w 0x12e46278371121e 0xcb217dc8cd0fae 0xf841a18929017a 0x5f414f82a90546)))) (q (q (q (w 0xbec46e811d0fea 0x1b407c8027013a 0x5640b3823f036e 0x1bfc38889ef0232) (w 0x24f437186890e86 0x21f447b88bb1086 0x1dc3eb88eb0012 0x218c00b88950196)) (q (w 0x7c417f89fe80ef 0x3654122823d03e6 0xb5416882890516 0x23dc45d8843053e) (w 0xbba05ec00910fa 0x245208cc6e30e22 0x2eb20bec7f5179e 0x2cf440b42a38142))) (q (q (w 0x1aca151c0f90546 0x165c24180390d36 0x27dc26181430b2a 0x24543fa834311ba) (w 0x303c05086fb09b6 0x365471a8e4b1c9e 0xb6416a8817121e 0x46404380890102)) (q (w 0x23dc45d8843051a 0x1b14052800910fa 0x1ab41518c0d0ea2 0x2d6c2a84039927a) (w 0xf841be80b1046a 0xbc406c83df0fc2 0x38d40db80bd137e 0x8fc40b806d011a))))) (q (q (q (q (w 0xe40ac816502c6 0x225400486e30dfe 0x218c03b88cd11d6 0x2ea201cc0cb002e) (w 0x38203bcd1f149e 0x199432d89090a3a 0x243c73d87d70562 0x4e457d408d80ee)) (q (w 0x2e448b80bd8fae 0x243c0468a4f0a5e 0x299a046c89500ee 0xdf41158aa70e26) (w 0xac43cd87e10fae 0x189c3128745053e 0x2cd40cb848b0b22 0x153c53a846109b6))) (q (q (w 0x245c45d88430aa2 0x1474048881708da 0x24541a780a10cb6 0x2343fa800910fa) (w 0x243c43180170072 0x2cb2048c0390a62 0x10441ff8599009a 0xdc22d828d05c6)) (q (w 0x40c593893114fa 0x23743eb860113ee 0x2d84041846109b6 0x17cc29885510a9e) (w 0x210c48a834f0122 0x1d0c36288f71176 0x225432d851d127a 0xe404687f50142)))) (q (q (q (w 0x218c004887d002e 0x14b474c8a4e811b 0x2e842a940919cea 0x32e2968a4f148a) (w 0x243c065875b0179 0x196c48b808d0122 0x218c00b8039112a 0x3f40734017919a)) (q (w 0x2361e383888073 0x98c44a80b3050d 0x5c45488630742 0x22a443182a10f52) (w 0x5c2a186891342 0x2ce2a181bc8123 0x218c00b88a9055a 0x23746f381fc817b))) (q (q (w 0x3e409786e9027a 0x1a7c5c680ad0516 0x1d0c4d08b7701f6 0x1b8c04886b90d8a) (w 0x21f448a893d0d12 0xd2c1ab835b06a2 0x233430080bd0686 0xab42a188f71086)) (q (w 0x1fd43eb81c510c6 0x1c2a048c0171152 0x245404880ad88c2 0x5c45487f506b6) (w 0x2f65ca890e8123 0xab40e280910379 0x22a42a188630fae 0x22a2048c7f5002e)))))) (q (q (q (q (q (w 0x2ce05080170166 0x2cc065c29f1d1d 0x218c05e809108f6 0x5c45480a10a86) (w 0x2f623d80ca8167 0x2cc1ad82f11229 0x5c45487f50122 0x27c471b87d68123)) (q (w 0x1c8404888a910c6 0x28400b854308da 0xabc1b8890e8167 0x24400b88a910c6) (w 0x3861b880908197 0x15c4ee8f1d1ae1 0x2ddc6ae8ba3119a 0x218c47b884311be))) (q (q (w 0x24400b88a90a86 0x7a073c90f0196 0x22542f488171dd6 0x3840738917173a) (w 0x24541a6887d0196 0x218c47b88bb1086 0x27bc37180911152 0x150c23687210d12)) (q (w 0x2840598343002e 0x2cc1a18bce802f 0x145a00bc091002e 0x1d640ae894f01a2) (w 0x2ca45924091927a 0x541c186c88167 0x50c19580450616 0x1c445ac877d027e)))) (q (q (q (w 0x28445d894b0d8e 0x138c40b887d021e 0x32e22085de802b 0x3f44a783830655) (w 0x2ca070c6e30e22 0x2ce00b8c7d0aba 0xe7476683d31151 0x8a40168c210736)) (q (w 0x1b414c829d053e 0x253c493872102b2 0x39e07c801708da 0x205a08cc28f13e5) (w 0x34943eb88cd1572 0x5a09ec01713ce 0xcbc43e41658dce 0x7bc07c82df066e))) (q (q (w 0x3b343d488a883fb 0x8a40fe839b073a 0x205c493806d053a 0x1c4409e829f02ca) (w 0x3e449e86e30d5a 0x5d442e801704aa 0x1ffc0dc41658142 0xd2c53741758cd2)) (q (w 0x21f40ba88a903fb 0x205c59481250fea 0x197428e80df01ce 0x3084050839b073a) (w 0x39e0b2875f01be 0x26f43b383f903d9 0x1c403a86970d46 0x215c65987d70932))))) (q (q (q (q (w 0x210c230847b14c6 0x6020bac8f71176 0x183416787d71572 0x17442ea890f02ea) (w 0x23346c7859f0b9e 0x242407c80a1002e 0x5943af80df018e 0x23ac48b80e70476)) (q (w 0x24f43a186ad0cd2 0x197428e86890eee 0x1adc46e40e78cce 0x1b44938817024e) (w 0x1974334851d01ce 0x1d7c33380f90142 0x9c60440e782ca 0x5c4e987d682cb))) (q (q (w 0x24f43568b1082eb 0x2840b2881701f2 0x59642e80e702ea 0xd2c3fa84ff1a61) (w 0x5d61a181ff10fa 0xd6c43e811f0fe9 0x192c487411f869a 0x24540ba8d950592)) (q (w 0xa7c12781bd023e 0x28400b8cd7053a 0x9401686671212 0x22a42a180e7004e) (w 0x9632e891702ca 0x5c002802d0e4d 0x5ec02e875e805b 0x114c49388171c3a)))) (q (q (q (w 0x28400b823b0b82 0xa7c2758c6e81cf 0x11ac04780e70532 0x3e405080171b42) (w 0x9444a89c90eee 0x39e46689170ba2 0xd0c1a683d91151 0x8040f7887d065a)) (q (w 0x16446b880590eba 0x5c518885b053e 0x158c4e489ef122a 0x1154475411f9212) (w 0x1c4407c811f01ce 0xb446689090dc6 0x215a073c025122e 0x205c22a81b900da))) (q (q (w 0x27243a088eb1496 0x1d7c06f8529122e 0x284466802d01ce 0x9444a85f301f2) (w 0xf84454402d9212 0x37e1968343069a 0x65a073c34f0659 0x2cc3fa411f89ca)) (q (w 0x2f7c5ea811f02cb 0x205c2fe85970b2a 0x2ae42358c5f05fe 0x22ec4218c6f1aee) (w 0x1ab448b80a1002e 0x22a4004887d127a 0x7bc55d832c823f 0x2443e811f0536))))))) (q (q (q (q (q (q (w 0x3e405084eb1152 0x1c4448b89c913de 0x5c01288950dc6 0x37e07c80de823f) (w 0x22a43fa835b12a5 0x37c43e8009022e 0xa6c12c81ef0ebe 0x47c14f8cd70532)) (q (w 0x11b439089170142 0x9444a86e30e22 0x1cac37540df802e 0x18940fd8cc7090e) (w 0xffc19680370986 0x138c10f8a5507ee 0xbcc22d887d069e 0x31c09287f511ba))) (q (q (w 0x2ca409387d71b42 0x205c04a8097117a 0x233406f806d124e 0x1e543a88711005a) (w 0x24f437187410d86 0x210c48b89c908da 0x28400b827f11ee 0x1964016c91501f2)) (q (w 0x4fc253872c81bf 0xfdc1ff84310856 0xbcc22d84e314aa 0x49c3eb8da111ba) (w 0x1e543a18817012a 0x11b449e89270d86 0x210c03680df1212 0x28400b88f71176)))) (q (q (q (w 0x24543fa834f01f2 0x5a06fc0c7119a 0x37c32c800b140a 0x9407c832d03de) (w 0x24543fa834f005a 0x1a444d140df9346 0x5c0028a04823f 0x1a4432d802c824f)) (q (w 0x161c6b84175922a 0x2564545417b8b22 0x1a5c1f584850042 0x1e3425184e70e8e) (w 0x18ac32286410f16 0x4dc02184b902f6 0x158c48481270ebe 0x1a4447b88bb1086))) (q (q (w 0x22f40f787f5122a 0x1e543a18659002e 0x15fc236893d102e 0xb8c170817511d6) (w 0x19b408f832d0656 0x284466802d01be 0x1a44012889501f2 0x24543fa834f063e)) (q (w 0xd345da887c8043 0x13ac537829f0686 0x245c1d1851d002e 0x1fc52e402d912a) (w 0xca4466830305ce 0x6b40858105050a 0x252c45d8843129e 0x23aa021c6e30e22))))) (q (q (q (q (w 0x19a408586c902c2 0xa6c0f7832d0652 0xd0c1c080171176 0x1b240b086c081bf) (w 0xca208fc3811176 0x249c085811f1c3e 0x23dc42180df00da 0xd0c00b856d04fe)) (q (w 0xc1c14f86e30e22 0x29bc0de82670086 0x22a42a1838110fa 0x1bcc3bd40438686) (w 0x132a06fc24d0bba 0xdd418e411f89c6 0x19b428e8860824f 0x8445e81ba826f))) (q (q (w 0x233436a881701e2 0x5d6004887d002e 0x6244878d9506e6 0xafc16682c518de) (w 0xe741ef83dd1be6 0x147400b83c5026e 0xe8c43041378cda 0x19b428e81371152)) (q (w 0xc743418c70826f 0x24541ad87f501e6 0xd0c16f887d173e 0x18d4079812682f7) (w 0xd341a589150fea 0x180c2f2817a824f 0xb0c6ca8127059e 0x5c16688a90592)))) (q (q (q (w 0x18d469a417b85be 0x5c6db80f3063a 0x169c4ce86848303 0x1fd41ad89150c6a) (w 0x49c43e83430302 0x7ee05988168303 0x23341ad8aeb0fea 0x5ec0c08b9f122a)) (q (w 0x36540de812710fa 0xb0c16488a90fae 0x5c14f82cd059e 0xb7c1ce893d0d5a) (w 0x3e41918a5e824f 0x1af20bdc34305be 0x1fd41ad89150c8e 0x5ec0d588170166))) (q (q (w 0x2372059c93d0d5a 0x1cbc48084190f66 0x24542ce86470922 0x188c47580b30c82) (w 0x118448486850cb6 0x18342c88659133a 0x24f43a1860b16ba 0x2332059c7af125a)) (q (w 0x173c32d88eb0b3e 0x49c05985e11212 0x245c4a48861073a 0x15b40f640b3826e) (w 0x34dc2df8dcf042a 0x242400b85cf0bce 0x27a4299868482f7 0x188c3c586e502f6)))))) (q (q (q (q (q (w 0x1a042c886410c56 0x1ddc3d7892d0cb2 0x155448a80090d12 0x245c4e38cab0686) (w 0x49c05988a9002e 0x21844a4839d0606 0x2ce09b89170702 0x3652093c1e70405)) (q (w 0x5c166817b8fc2 0x196434081271362 0xe040598543059a 0x2ce00b8137122e) (w 0xaf43eb85f300cd 0xe7434a8659037a 0x120c083898c8303 0x95c09b889483cf))) (q (q (w 0x26d20ffc0170476 0x254c44a4203861a 0xd3410fc0a10cce 0x8d62ce8e2c8453) (w 0x1c32126c5c705f1 0x2cc44a421f843e 0x5c14c8ab50476 0x2e6c3fa42558142)) (q (w 0x5c1a6835b10fa 0x13bc71042578686 0x6f41a18257122a 0x5c16685431152) (w 0x96614f88dd0142 0xa7c05084eb1151 0x28d45f78c7084c7 0xedc1ee83131972)))) (q (q (q (w 0x98c15f82c51b2a 0x199446e80170e26 0x3682131c895122e 0x212427588a90596) (w 0x5c44a82631212 0x964487829f0142 0x27144664263922e 0x199c637890904cf)) (q (w 0x243c14f8017078a 0x119c1134285922e 0x1dfc1d483ab04ae 0x1ea40de88490ba2) (w 0x284421890908da 0xa7c46686670ada 0x22a428e8917121e 0x237412c8263050a))) (q (q (w 0x20f42778bd2844f 0x280c0dd881684af 0x13343fa89150d22 0x153c05084f109de) (w 0x21f42028291133a 0x95c3ae85850b0e 0x158c32d889511d6 0x243c11386590cba)) (q (w 0x89e46e801704b2 0x205c6598d6b1b41 0x1a443448a030e82 0x13bc26687f5122a) (w 0x10144ce854f09e2 0x161443e88cd07ea 0x22542b180a10eba 0x237432d88eb0cba))))) (q (q (q (q (w 0x5c32c8909121e 0x9662778cee84af 0x96432d8b7d1b95 0x1964113865d024e) (w 0x95e46e8257002e 0x237412b853316c1 0x2d8446e4257844e 0x21c45be8bee84b3)) (q (w 0x89c46e8259082e 0x153c43288dc84b3 0x325c6aa8c0684c7 0x26bc1f08d9519e2) (w 0x98c12c82270fc2 0x11544664227802e 0x245c05089090c6e 0x96448782570a3a))) (q (q (w 0x22a446e826309de 0x19a44758667044e 0x245411388a9005a 0x237412b826309de) (w 0x28401642278142 0x7ea12bc659122a 0x21f449e86ad1776 0x1a4412b88a90012)) (q (w 0x225405089150a06 0x199447583f107da 0x5020fdc2270972 0x4dc023845b08c2) (w 0x120c5468a8502ce 0x130c1ff83f70902 0x23dc421810314fa 0x1d3c48b88eb0142)))) (q (q (q (w 0x147434487410f5e 0x22a41d18a36826f 0x1c8409b887d0012 0x245c11380a108da) (w 0x13fc3fa88cd0a3a 0x225426d81fb0cb2 0x29ac332843707da 0x194c1a18a6e826f)) (q (w 0x154c5d083f30966 0x225405083a30a9e 0x7ee28e8917148a 0xa5402dc05b1445) (w 0x365415f82530e4a 0x2e5c52685f106e6 0x22a44d4854f0aa6 0x199432c8a4503f6))) (q (q (w 0x7ee4878137002e 0x95e3f089af1b29 0x35545d24259802e 0x11f2131c22b192e) (w 0x96414882cb151e 0x5c131890f026e 0x5d212cc1fb0aa6 0x243c48a86910142)) (q (w 0x365414c8c6f0596 0x8fc39281ff0312 0x5c050826304b2 0xf1448b81fb112a) (w 0x205c01081b6847f 0xafc1628eb88043 0x8fc12cc3e107ba 0x96400b423f802e)))))))) (q (q (q (q (q (q (q (w 0x31bc165817484b3 0x7fc64b8d950fc2 0x245434880170142 0x9643d583c5122e) (w 0x4dc11f8a9d03f6 0x820bac009121e 0x2a740ba815902c6 0x243c09b8895047e)) (q (w 0x2bcc004887d03f6 0x8401688a88043 0x19640fd89150142 0x2bd405940218cce) (w 0xb644a80a10476 0x2fbc0a084711835 0x17140db870501b2 0x26445e8c8f02d6))) (q (q (w 0x157401084b9012a 0x19944758bbb102e 0x28443e8667112a 0xa7209bc017044e) (w 0x205c0f78137005a 0x1b2c4d38bbb065a 0x40c1a583d10e42 0x199447583710fea)) (q (w 0x89c00b80a110fa 0xe7433388950042 0x291a016c8a90a86 0x39641e1837112de) (w 0xb410486591d66 0xb63338021002e 0xf8464b824d177d 0x12e44ed83b71b2a)))) (q (q (q (w 0x5c01682cd044e 0x199402d402d8042 0x16e14a860b0c1a 0x994027843d01bd) (w 0x1c843a985a50a2a 0x1ac73b404f973a 0x13c2908b7b07e2 0x9fc0598b310aba)) (q (w 0xb3c16183710be6 0x22a45ce87210d96 0x28414f8017059a 0xa440928136809f) (w 0x205c0dc81b7117a 0x1b2c027815902c6 0xb344548b9d0e42 0x16d411380a1053e))) (q (q (w 0x245c333802d112a 0x5c01086590a3a 0x10ca027c66511d6 0x16c12a406b90e2) (w 0x31c40ac82530bc6 0xfc4258847b0332 0x1ac5bd85510a9e 0x13c0168021002e)) (q (w 0x150c05081fc8043 0x1eb2016c87d078a 0x234c715890f0c46 0x254c1a1834d122a) (w 0xb43fa846d0e42 0x8448480a110fa 0xb61d183c50a86 0xb41048cd1191d))))) (q (q (q (q (w 0x158c11384b9002e 0x1cf454c402d8042 0x284525404f8b3a 0x89c08783c50a86) (w 0x29bc1c1892880b7 0x2ce1e28543129e 0xb448b805b15a9 0x8241ca8294805b)) (q (w 0x5c016887d00b7 0x26ea016c2270972 0x2d64087834d0fd6 0x68411380a110fa) (w 0x150c37187111296 0x245402d80df878a 0x89c25c8017009e 0x2e12027c0210ac6))) (q (q (w 0x16e104875d1b5a 0xd2c3fa80ef1cad 0x82c6ca89ad0ebe 0xa6c67a824f03de) (w 0x1b448a813d0532 0x10c5ac80df021e 0x1b8c4a5805b10fa 0x2254012804f121e)) (q (w 0x23dc42181a1005a 0x158c11380170142 0xb61e285430042 0xd34021c34b02f9) (w 0x40c0b2404f8686 0x7bc3718711065a 0x13c1e28543044e 0x323a02dc02d102e)))) (q (q (q (w 0x5c02d829b0132 0x842b182270972 0x21f202dc02d102e 0x205c02d802f805e) (w 0x89c25c8017005a 0x5e2016c0210ac6 0x22f4137825f004a 0x8414d829500b2)) (q (w 0x5c01688a907be 0x941008dfe804b 0x22a400b83df0fc2 0x80412b4025805a) (w 0x16e01688a9002e 0x32a4016817b1151 0x16c14a802d1152 0x275c48740ef802e))) (q (q (w 0x249c262869107ea 0x302c48a87f509c6 0x842b180a119ea 0x1d3c43e8817021e) (w 0xa6c0368b590d9e 0x22a4004801700b6 0x3bc0128227005a 0xee41338916804b)) (q (w 0xa7c010890907ba 0xb3448783c518de 0x9416282bf1b2a 0x16e1a1802d802e) (w 0xfd43888a290b11 0x138c3488a7d0dc6 0x1fd448a8a3d0206 0x16c016818906e6)))))) (q (q (q (q (q (w 0xafc43e890f1b2a 0x5c00482cd058a 0x940108563044e 0x5c027802e805b) (w 0x842b182270972 0x2840de802d1152 0x22a42a18025053e 0xc40de402f805a)) (q (w 0x89c25c80a1191e 0x22a42a18025053e 0x158c104858f005a 0x10a010c0170042) (w 0x21f40de80df0686 0x22a401788170042 0x9414f802d0a86 0x13fc12d40218142))) (q (q (w 0x24540de834b0fea 0x2841e289bb0a86 0x267433d8684804b 0x365442489170772) (w 0xb3416282bf121e 0xa7c13c80251152 0xb62308909002e 0x136c48a8a2f121d)) (q (w 0x36542a78ccd1956 0x24044d8899d076a 0xd0c3f083df0042 0x3992017c01707c2) (w 0xc64fb848b0b22 0x10e46e8a7f1199 0x245428084ef0fea 0x8448084db0062)))) (q (q (q (w 0x14741f0834307be 0xb6016802f04b6 0xaf46b887fd0fad 0x1184010884910b6) (w 0x1fd40818a38805f 0x298c5b084f711ba 0x248c017890f0063 0x2424010825b09b6)) (q (w 0x1d44236877f1152 0x16e0168543127a 0x153c26d80210061 0x35c423789f68063) (w 0x8427a84f7122a 0x9206fc4db0a86 0x37c66a87d7057a 0x26742a78031121e))) (q (q (w 0x22a418f805b122e 0xb42a1893d0ea2 0x245427f87f4804b 0x2840de89bb0696) (w 0x502016c3c50a86 0x5448a4025804a 0x1c4c70b864b11ba 0x60448b8953112a)) (q (w 0x2e43fa834b14de 0x242418f80a1002e 0x11b439086e3004a 0xc629d8a74802b) (w 0x26ec48a864b122e 0x28400a87d7057a 0x2dca00ac0251212 0xfbc00a890f14c6))))) (q (q (q (q (w 0x2abc2d8405b804a 0x24544dd829f01bf 0x16c57c85a70b56 0x5c00a890f14c6) (w 0xfb418f80210142 0x37a00ac02507de 0xb3457c8e3d0af2 0x16e1f783ed14c6)) (q (w 0xd3c06fcccb145d 0x243c48a80211202 0x5c010831f00b6 0x544548f050fea) (w 0xfb469e802507da 0x2e846b840ef804a 0x243c077846112d6 0x8400b891700b6))) (q (q (w 0x22a40128909063e 0x1ecc0714015802a 0x196c010890111d6 0x24f43a183ef1212) (w 0x105420d8461002a 0x10a00ac025119a 0x24042a98d2d09b6 0xfb478287f50042)) (q (w 0x147200ac025002a 0x5601280150062 0x20e2012c6590a39 0x11640dc8cc702b2) (w 0x3043a1806d00ea 0x23ac071893d07fa 0x8448088f71086 0x1184332840f07de)))) (q (q (q (w 0x11d448784150836 0x9423b87d7119a 0x38a021ca750a42 0x205c03c86650182) (w 0xfbc01089010086 0x11d448784150836 0x9423b87d7119a 0xb44544025802a)) (q (w 0x260c4f6829f059a 0xd3c517402d802e 0x154c3fa84db0087 0x243c69e89151e0a) (w 0x24041f68025005a 0x136c12d80258042 0xb60108901145e 0x11b439082290e19))) (q (q (w 0x16e00a85431152 0x8dc54a85c9192d 0x1e1c3f083e11b2a 0x5c16680150042) (w 0x18ec016890f00b6 0x27244f78f10805b 0x243c1dc8691122e 0xa7c16682bf1b2a)) (q (w 0x10941f0817707ba 0xd341a788a90fea 0x18ec01080170686 0x13c454402d805a) (w 0x22a42368721043e 0x3652027c0150a86 0xb1415f85af1896 0x940108017059a))))))) (q (q (q (q (q (q (w 0x96027802d122a 0xf8441882531559 0x9466680170042 0xb448a8015063e) (w 0x2a843fa4015809e 0x22a405084db153a 0x9600a887d0012 0x2a7448a8b810fe9)) (q (w 0x22a40108901148a 0x136c00a887d0012 0x242432d8442805b 0x13e2f988cd0cb2) (w 0x1e452187bf102d 0x32cc42b88dd07ea 0x196c3eb88eb0f66 0x13c487847108f6))) (q (q (w 0x1964484893d0e86 0x5443e80090a86 0x11840108901119a 0x38e29d854a80b7) (w 0x38a077c3ed15d1 0x3bc01240e380b6 0x150c236805b122a 0x8400a887d0012)) (q (w 0x1c6c027890f01c6 0xfb45f7404f80b6 0x150c48a846d004a 0x154400a887d0012) (w 0xb2012c5510c26 0x1544012890f0a72 0x242427580ae804b 0x1dfc3eb802f057a)))) (q (q (q (w 0x243c016846d08e6 0x2445485430142 0x13c48b801510fa 0x319444a402d804a) (w 0x3fc3908953102e 0x2c9c236835b01f2 0x2a7446e89150fea 0x11c45b08e75119a)) (q (w 0x136c0128923005a 0x150c01089010142 0x5443e80091152 0x96c012c04f122e) (w 0xb6012855308ea 0x242424985d114b1 0x6f444a83430cce 0x245c45480a109d6))) (q (q (w 0x11b43bf8025009e 0x150c010802d121e 0xbe00a887d0012 0x243c15e82f10fad) (w 0x21f400488a9005a 0x2bfc4b5405b802a 0x199c484805b1ae2 0x84012804f122e)) (q (w 0x86016890f005e 0x23ac02dc5310a9d 0x1b404a881712aa 0x254c046823b0532) (w 0xae43eb8021112a 0xbc14f82bd0566 0x22a4050801711ee 0x245c5b786ad004a))))) (q (q (q (q (w 0x1abc2368721009e 0x150c016890f0dc6 0x5600a887d0012 0x8dc6a840178cbe) (w 0x245da829519a2 0x6fc55c40218412 0x78c08b8a46804b 0x1312016c00904be)) (q (w 0x1c8c0c1402f96e2 0xc4c1b08b230cc2 0xb0c331800d1cb2 0x9c149809b00b2) (w 0x2360048d4e809f 0xc340ce861b0041 0x23411b804f136a 0x2442982091686))) (q (q (w 0x1c8c25b8ce48043 0x26d459184cd099e 0xbb418a831306c2 0x150402c82c3001a) (w 0x844f0802b0136 0x214c1048b43011a 0xbb40ce40218012 0x84027cdb7176a)) (q (w 0x860048b4310a6 0x82402c8bc11055 0x26e0048b4310a6 0x1dfc4e588571a75) (w 0x11ac2a1859118be 0x3602050c7c5114e 0x27841fa82f31396 0x5c452829f0142)))) (q (q (q (w 0x229c23588531686 0x243e2889b0042 0x2d0c04682930136 0x8600488530412) (w 0x236776822f1695 0x278c1368b4305ba 0x214c10480210536 0x1c8c5b0409b8012)) (q (w 0x1984645855a8143 0x226c0508c8f0aae 0x8ec4528543000a 0x844f1809b002e) (w 0x244298b430412 0x2863318a048137 0x214c10480210136 0x860048b43002e))) (q (q (w 0x28204dc0791135 0x8bc4bc40a180da 0x3bc46a840af8012 0x9b409980af1b6e) (w 0x28400580050536 0x1b44f182091686 0x2400b88530042 0x156c22b84c48017)) (q (w 0x323c49e85570ea2 0x46c3f384e31136 0x22942a180f90016 0x2d0c05080050476) (w 0x8403689e30412 0x2444e801710a6 0x26d413d8d508017 0x82414d89e31686)))))) (q (q (q (q (q (w 0xb72071c00910a6 0x2340048c850722 0x14071800b1156 0x9b45a180170142) (w 0x84036829b13c6 0x2e00488530412 0x236097809b1009 0x1b414d800904f6)) (q (w 0x2344da409b8412 0x2c04d8c8505da 0x1b44f1829b04da 0x214c10487c50042) (w 0x14a005cb430012 0x4a433186610e46 0xc4c4da8e59025e 0x2d0c1768db70412))) (q (q (w 0x214c16082c7190a 0xba010c00b0012 0x138c49e89f70ea2 0x1f9c4558021113a) (w 0x3e41a180af06c6 0x321417689b51b6e 0x214c2a182c1058e 0x860058b430012)) (q (w 0x652016c6630059 0xb46df826f04e2 0x36400b8ac7176a 0xbd44338c8f136a) (w 0xa5402c8b431056 0x2c01087850412 0x6c2005c00910a6 0x195c3fc402182c6)))) (q (q (q (w 0xbe0bf8014805b 0x52029c6630029 0x1d04659408d8cc2 0x11ac4a1868907ea) (w 0x5204dc5f30d22 0xbc5b040a18cae 0x1e0a06cc08d015f 0x1a2c344809b0eee)) (q (w 0x3643f987130f6e 0x2343f680a10ff2 0x1fc427787f709da 0x2a1a04dc7e9002e) (w 0x11ac3db866102fe 0x1fa43f88a4312d6 0x13bc3fb8593002e 0x1fcc016809b0fde))) (q (q (w 0x27ca016c0d9002a 0x241668e6518d6 0x3be16f8db681c7 0x2af208bc5491965) (w 0x49600a802d0cc2 0x293a094c4d50029 0x70c27541339236 0x151c4a94137857a)) (q (w 0x4cc0bf413d8746 0x1e45648ab88267 0x5d6354801482cb 0x1db20bccc910029) (w 0x91c4b1417b82d6 0xb84171807c82fb 0x1a240be86ff0eee 0xc043e0407d8dc6))))) (q (q (q (q (w 0x1f6403c88ce82fb 0xf7c74d8a608303 0x40c43d41838012 0x28476541898fe6) (w 0x67617b83810333 0x6743468a771d29 0x241a0cec2f70702 0x1a2c0cc41fb94ee)) (q (w 0x7ee13f81fb1416 0x24343458a771215 0x7ee48381fb0cba 0x1974448827f0339) (w 0x17cc36e868d121a 0x9c04e419d83f6 0x240db81b9189e 0x7ee2d688d0804f))) (q (q (w 0x7f63ed868d0fa9 0x24440868d10f5 0x1a3440a41ff8a86 0x1a340cc421f9036) (w 0x9f20ccc0531d2a 0x6741238a770142 0x21fa0ccc0530332 0x4920cec8810d16)) (q (w 0xf7c2a1422781fa 0x150c004819c8453 0x8be3188014833b 0x14043f08d030409) (w 0x8fe2b685431816 0x241be87ab13e9 0x8fc1888a770a86 0x240a11fc54307c2)))) (q (q (q (w 0x812126c9050d16 0x93476a83b70776 0x8a42a1823f14ee 0x2434345890a8453) (w 0x543478450847f 0x10b422f83fd049f 0x94e2a180090a0a 0x2d842308de708a1)) (q (w 0x9562a180090aa2 0x2a4c2a984210c11 0x2c8412a8e71149e 0x1d0c0fd807b04a6) (w 0xa7c12687790dfa 0x2d04169819d0332 0x8fc2a1822905b2 0x2b6c56b419d94ee))) (q (q (w 0x19842b18b8a849b 0x93459085510c0e 0x9fc004807b17de 0xb645a0829f05ae) (w 0x9f411f85430452 0x6745c18a7700a6 0x6760508a7703f6 0x7ee486868d120d)) (q (w 0x10b4174868d11d1 0xeec55941fb83f6 0x150c3f08ccd07be 0x674114c0a10b6e) (w 0x9360df8950847f 0x13fc1bd8dbb166d 0x29412687f304a7 0x16dc0cc827f0a86))))))))) (q (q (q (q (q (q (q (q (w 0xa7c0ce80a103fe 0xbc40fe4255847e 0x6742db825504af 0x303c55942558142) (w 0x3abc16882599312 0x1fe212dc5b70a86 0x96c0fe824d04a6 0x8fc14f82550d1a)) (q (w 0x16dc0cc827f0a86 0x7f60ce80a103fe 0x7ea0ffc5a30a85 0x9c03d898502e2) (w 0x3740ff84ef07b6 0xf8414f870b08c2 0x2940cc827f166e 0x2842db81fd043e))) (q (q (w 0x123a0ffc543033a 0x1ec4c281fb0a62 0x118414f827707b6 0x26241dd870b07be) (w 0x16dc0cc854303fe 0x67405081fd043e 0x2840ce85b704ae 0xdf45394199802e)) (q (w 0x6762a18009040a 0x520fdc2d91d21 0x18bc00a41fd959a 0x86044802083ff) (w 0x182a102c2270c91 0x8dc66f8c970b92 0xbdc2db82cd07c2 0x87e05085430332)))) (q (q (q (w 0xb34605866701c5 0x87c0cc82f70b6e 0xe4a113c0a10a86 0x87c1138237045a) (w 0x2842db8543059a 0x67210fc19905ee 0x2842db82cd0fc2 0x87c2a1819905ee)) (q (w 0x67605085b706e2 0xb3416282bf04b1 0x2842a1819905ee 0x6660ce8a770452) (w 0x33120cece5d0029 0x87e004886f1a56 0x24f2113c46b0f95 0x302c3fb422986ca))) (q (q (w 0x20640e181bf1156 0x5fc73d422d8fb2 0xbf20bfc4f10dea 0xf344fb423f885a) (w 0x1dfc2ca84670bfe 0x18f2126c19908da 0xf3c1a983590bb6 0x1cd45d882538332)) (q (w 0x664044822884ab 0x230c14188868453 0x1bc212bc22911a2 0x9666db8bb505da) (w 0x96e3e881c31145 0x201440d86051005 0x9960cc86d084c7 0x2d22133c19916a1))))) (q (q (q (q (w 0x1eda136c27704ea 0x1f72138c7b90382 0x9c613881c50386 0x22b449e81c314f5) (w 0x66446887db1d8e 0x23645d989d884f3 0x9ee0cc893d0d5a 0x7340e781cb13f5)) (q (w 0xa166b9890684fb 0xa1e0b183a30715 0x66429285d90f4d 0x2a1403f845a8523) (w 0xa4e1ff83f7198e 0x229a0f3c15d03cd 0x2cac22d42a39556 0xafe30c882c8553))) (q (q (w 0x62a161c5711195 0x27ac0f889fd15ea 0x14c3e182c9848e 0x21c3e787c70fa6) (w 0x1b414f807b0102 0x87c1688c5d04c2 0x221a169c19903d6 0x22bc62e806d0592)) (q (w 0x1bc03988c9118a 0xb4c02981990f92 0x87c1688261053e 0x1be00a865f03d6) (w 0x52039c2ed0029 0x6641ea421f8c42 0xb260cc83ce84c3 0x1902168c1990c89)))) (q (q (q (w 0x6642fe42d38332 0xb9e0cc85f885ab 0x17ea176c1990cf1 0x66433a42ef8332) (w 0xbee0cc867685f3 0xf4217ac2f50029 0x6642ff42fd8332 0xc0e0cc89268603)) (q (w 0x24c2182c1991251 0x24bc00a43078332 0xc760cc846c8617 0x1b8a192c1991265) (w 0x6643d743378332 0xd460cc8938868f 0x1a221abc1991279 0x6645b243618332))) (q (q (w 0xdd60cc894886cb 0x317a1c1c199129d 0x66452a43898332 0xe560cc87a68727) (w 0x378a1cdc1991365 0x6644ef43a98332 0xec60cc8da4875f 0x18aa1dac1990f51)) (q (w 0x66436a43b98332 0xf460cc89ea879f 0x38121e9c19913f1 0x6644f843d58332) (w 0xf6e0cc8c6087b3 0x28ca1f5c19910c1 0x6644fb43ed8332 0xfe60cc853c87df)))))) (q (q (q (q (q (w 0x292a202c1990e31 0x66428c44118332 0x10660cc891e882f 0x20e2215c1990a89) (w 0x66421c44318332 0x7e0cc801e8873 0x3ea0dec1990379 0x66438f40fb8332)) (q (w 0x10f60cc8a028877 0x322220c1991885 0x325400a40c98332 0x114e0cc8b268887) (w 0x167a22ac1990ab5 0x66456744678332 0x3a60cc80e888db 0x18a21c8c3910029))) (q (q (w 0x66406044738332 0xe5e1cb80148183 0x18b2245c7230029 0x664537448f8332) (w 0x124e0cc86f68923 0x1dca251c1990e7d 0x6640c544a78332 0x12ce0cc8b528317)) (q (w 0x65a19ec1990679 0x66405f41978332 0x111e0cc8446817f 0x2a8a204c1990811) (w 0x6645b544b78332 0x133e0cc89468997 0x2e5226ac19915b1 0x66451244f78332)))) (q (q (q (w 0x6be0cc81ae8a03 0x52281c1990bed 0x66450c45199c72 0x14a60cc86728a3b) (w 0xc82146c1990519 0x66410d43218332 0x14b60cc87a08437 0x242070c19901c1)) (q (w 0x13c00a40918332 0x45e0cc8116809f 0x4f2297c1990c79 0x4cc00a413d8332) (w 0x1f60cc807c8267 0x520bfc17f0029 0x2474257401584b2 0x9661048a528333))) (q (q (w 0x1242257c099162d 0xb0400645338696 0x32242d0400d858e 0x14c2ae8cb71056) (w 0x17437042c1802e 0x16460a89f28a6f 0x14f60028009059a 0xa3e62a828f0469)) (q (w 0x161a08cc1190b0d 0x222a2a1cd370c06 0x21ba2a2c88708ce 0x1514448454788ce) (w 0xc4418985368a93 0x2a4c12e8cdf1e26 0x28413985c904be 0x1cc66e453780a6))))) (q (q (q (q (w 0x15040278f130b62 0x17ac029825d04be 0x1ce13985c90142 0x227c302829f05d5) (w 0xbae44588ef0a7a 0x136c07c84d703b9 0x1d9c168832d0f3e 0x7b42c881ef1992)) (q (w 0xbac2b681190a86 0x1c443bb85bf0aae 0xcdc1b087210f2a 0x238c4738873063a) (w 0x97c11d85cf1166 0x17bc21b85eb04ba 0x23405085c904e6 0x46629b807300a6))) (q (q (w 0xb42175c54710f1 0x112c54985911c12 0x172413980a10bde 0x181444d44378f2a) (w 0x15246f5846711a2 0x27cc14f82cd09af 0x8ec2e78721086e 0x17ac029825d011a)) (q (w 0x46413985c90142 0x119c4524119863a 0xedc78944378eaa 0x17ac12e89f3024e) (w 0x14c05082730b92 0xd3421b89c7059a 0x97411d85cf05d6 0x2842e482730bd6)))) (q (q (q (w 0x4641a1807300a6 0xd343c9889e886f 0xd0c039843710e6 0x14c12e808d0232) (w 0x172413980a10bd6 0x242c23388ec80e7 0x8ec2e78073119e 0xe5a039c08d0b92)) (q (w 0x1c8208cc3910abe 0xd0c26b8391863a 0x8d47148dbd053e 0x3c4c117828f0b3a) (w 0x17bc225825d0676 0x28413985eb00e6 0x8ec2e48053011a 0x2e4426b42358b9e))) (q (q (w 0x34dc394829f0c06 0x8d429e8215066e 0x97c002823b0b9e 0xcec7898119045e) (w 0x17bc225805304ba 0x9cc05085eb00e6 0xb2211ac5c9011a 0xe8c14f86031722)) (q (w 0x14f410a889f1a6e 0x1ddc2df8557051e 0x222c19b83610e52 0x46411a88e711de) (w 0x1cc19d8f13045e 0x17bc2f580050896 0x234050825f04ba 0x172411d85cf00a6))))))) (q (q (q (q (q (q (w 0x8cc093400584e6 0x46604281b080e7 0x49e1f9844d1619 0x12c462780b11835) (w 0x6dc09383f109d2 0x14c453a85510372 0x25414d40b182e2 0x25a2100c201058e)) (q (w 0x38944114215823a 0x2fda117c40d196e 0x2d410342359092 0x154c42f841f007e) (w 0xfe06e84ff06f6 0x2fbc07a814b1699 0x30740a7403d807a 0x3766058b050462))) (q (q (w 0x21dc43c859103f9 0x21fc251813904ce 0x21bc23082b108a2 0x29d443d84f109fe) (w 0x2a041b8854f0aa2 0x5dc42780dd1002 0xdac1ee88691822 0x38dc3e080a11102)) (q (w 0x67c0348e6881bb 0x1a606e8b0b0776 0x21ec23082bd0469 0x1a443583710aa2) (w 0x38dc3e080a11102 0x21dc1e08bf280d3 0x213c03d80c101bb 0x21bc2288c1d0aba)))) (q (q (q (w 0x21cc15e815108c2 0x107420a841f09e6 0x14c443d84fd12e6 0x21ac4dc837117de) (w 0x38dc3e080a11102 0x288406e40f580d2 0x26bc427807b0562 0x55c4b88b0b10fe)) (q (w 0x107420a841f10e6 0x220443d847d0a62 0x38dc3e080f50142 0x1a4224892308c2) (w 0x3c1206ec37110de 0x1a603480dd0a72 0x6141ee814d0a9d 0x30740db8069030e))) (q (q (w 0x21fc251887681bb 0x13fc230817908a2 0x154443c887b09e2 0xe8c50d83710a9e) (w 0x21a406e886b055a 0x6dc0ac818702de 0x1ec60e80a11102 0x38dc3e08c7d109e)) (q (w 0x208c014802b10de 0x30740dd806901da 0x21cc1e08bf681bb 0x154c43d853108c2) (w 0x220415683710a9e 0x38dc3e0807b0142 0x6dc0a3855d109e 0x2fda07ac16d00d2))))) (q (q (q (q (w 0xb5c43d81478272 0xdac1f08c1110d2 0x51407a886b07ba 0x15740b6884f036e) (w 0x1f04050888101ba 0x37643780691c6e 0x1840b184270669 0x26bc63f809f10d2)) (q (w 0x14c45f88a1510e6 0x14840c8818f030e 0x3b4079854f1b76 0x11ac4dc817d00d2) (w 0x374400837110f6 0x3d671b87c110de 0xf8414f89c517ed 0x220407a814b829a))) (q (q (w 0x21ec4dc80690142 0x38dc3e080dd06e2 0x2fcc10840f590de 0x27c15880330782) (w 0x5141bb89af109e 0x105420f88731616 0x2fbc29883dd083a 0x22042a785530322)) (q (w 0x11ac4dc817d0142 0x374400837110f6 0x208c71b87c110de 0xce03480ed01ea) (w 0xca04fc147109d 0x26e41b8887b0296 0x284440886f01ba 0xce0348e370f82)))) (q (q (q (w 0x269411d8e6d05ed 0x2f5400b82eb0a3a 0xc943bf87430b2e 0x93418e835707de) (w 0x70440080b110e6 0x21b4410886b08de 0xcc3f180a11102 0x21ec437846109b6)) (q (w 0x1a6178887f08f6 0x80443c861d109d 0x21cc4348771002e 0x2b841f08c110776) (w 0x28444083df0162 0x21bc66a84b10066 0x1e54034847b10f6 0xbc41b08777063a))) (q (q (w 0x149414940698e26 0x21e40468873047e 0x4c43b784c5002e 0x1d443ac80691002) (w 0x208443a83570e86 0xcc3f180a11102 0x21fc437846109b6 0x1544389845105e2)) (q (w 0x9d460483c280d3 0x154425880bb016e 0x21ac0e088010b06 0x1f8c05080691a56) (w 0x181460c40698066 0x21ea05bc0a11102 0xf2c42c82ed0f4a 0x21ac23780b7053e)))))) (q (q (q (q (q (w 0x2204436882110ea 0x2ee43f80330142 0x34ac062819314c1 0xc7439087a30176) (w 0x103c21084fb0846 0x1a42908bef1246 0x1e8c17640698066 0x21ec18e832517aa)) (q (w 0x14e4256840f0076 0x21b4410852117de 0x85c26d80a11102 0x110c43c403b90fe) (w 0x284440844f1426 0x2ee3d187950efe 0x173c05d8a9510f5 0x136c050888105da))) (q (q (w 0x3163d1855108c2 0xa5442780170c99 0x306c0ac838d0476 0x12c419b8b050d5e) (w 0x21a4115847116f6 0x333401d85510766 0xe7460883e10686 0x20040e2886b07be)) (q (w 0xcc3f187c1037e 0x28c44b2856481bb 0x110c43c85d110b6 0x31429285231426) (w 0x21d43bf87950f46 0x21ac26d886d1042 0x22040588873038a 0x118443f82170142)))) (q (q (q (w 0x1f8c0df88010aa2 0x37443d831d0066 0x8dc66688690076 0x30441d983430456) (w 0x21ac1ef83e1073a 0xcc3f187c1038a 0x220409c886e8077 0x21a44278bf70142)) (q (w 0x298460883b3058a 0x21ac01d8d2910f6 0x1f8c03487c1038a 0x27c43440c58066) (w 0x21bc5f8816f058a 0x13d45f7826d024e 0x21ec06284fb0e16 0x2004435803b1a52))) (q (q (w 0x1a43e081bf038a 0xcc3f180a11102 0x12cc20e8a568077 0x1e042908bef136e) (w 0x1a62308a310a9e 0x7040df898110d5 0x21e204fc0330fc6 0xa7c440801700d2)) (q (w 0x1a601d80a10aa6 0x153c034885510f5 0xbc01340698076 0x2984608818d058a) (w 0x1f0429881c510d6 0x20040348e350a9e 0xec01987e3013e 0x1c7418e80ba80d3))))) (q (q (q (q (w 0xf841a1822b005e 0x71443583df1822 0x118420e84770f82 0x154c2908bef0a62) (w 0xec01987e30a9e 0x10cc2a7409f80d2 0xf7c6668c108177 0x38d43e081c510d6)) (q (w 0x21ec04f80330fc6 0xee01d80690176 0x5c36f824110f1 0x1ba42cb86ff1c2a) (w 0x1b6451783ef066e 0x213c43d871d0dae 0xb2c16c822f0392 0xcc4108875014a))) (q (q (w 0xf1414f81a105fe 0x303c1a18e4b10fe 0x5c72f40698076 0x32344118c090376) (w 0x19fa04fc03b0aba 0x34bc4c18421002e 0x2fbc29a809f0306 0x32e403480f118e2)) (q (w 0xedc7258c0f0626 0xec0f581e90066 0xc7439080b680d3 0x7143e082f108de) (w 0x1f8c14f806910d6 0x149442c40698066 0x3a4443d859504aa 0x1e8c31280b70796)))) (q (q (q (w 0xc7419287210efe 0x1c7443f846f07de 0x7143e0871305e2 0x21b4410887510d6) (w 0xec17f80330fc6 0x1a4050888110e6 0x23401d80690fc2 0x7043f0886a80d3)) (q (w 0xcc3f180691002 0x19344e8409f8076 0x11fc10f80530aae 0x1d4400b876f10f2) (w 0xc34389845106ae 0xf741b9887f062a 0xb6443d80a11102 0x1f046f9884f013e))) (q (q (w 0x70443583b7037e 0xcc3f180691002 0x11bc06440338076 0x58443489d310d6) (w 0x2f745418a9b05ee 0x21d409d80ff09c6 0x21fc019886d1042 0x164c59a846e8077)) (q (w 0x1e5443f88771426 0x2c243354069863a 0x21e45fe809f822e 0x27243bb8069002e) (w 0x284437887b1102 0x1c74230841b08f6 0x38d438982f11c6e 0x117c5a78514814b)))))))) (q (q (q (q (w 0x120c07c8101151a 0xff422988010902 0x208443a803b0b86 0xc7436187210fc6) (w 0x1d643a887430d5a 0x21ea01dc87706ae 0x21bc01d8513174e 0x5c43c84510e3a)) (q (w 0x14c4439853b1102 0x15442908f1f081e 0x1c4c1788e35014a 0xe6a01dcc191c6e) (w 0x1c0434b82e502ce 0x189c01a80eb0d76 0x20841928143027e 0xc74361803310da))) (q (q (w 0xd742fa852e806b 0xa7c694887b1c76 0xd0c1aa83e1181e 0x1dfc4368821006a) (w 0xd618e87a30f2a 0xd0c35f80eb027d 0xe941d383dd03be 0x12042418035073a)) (q (w 0x208443a80370986 0x1d4418e86c30066 0x330c228403586ae 0x2dcc43d8d931706) (w 0x118423585510282 0xd5c3a189a508be 0x21cc00b8879085a 0x234437803b0f82)))) (q (q (w 0x5c72f8bd6806f 0x6ec0dc8c5b1812 0x1ec03c884f1002 0xec3e0803700da) (w 0x524435403790de 0x4b4228871d006a 0x6ec0dc80f917ae 0x21d40368c0910d2)) (q (w 0xec3e0886d1042 0x21cc207852110fe 0x21ec35e88810a62 0x153c5f7853514c6) (w 0x1ac7e30aa6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2170470394864720200476963125854239),(1,14794586003383372562438),(2,1941675),(4,1581239),(5,127005874454574),(6,810745251450986635),(7,98967590600851),(8,657604719695413264),(10,69822255308818909634895902),(11,235),(14,827042477460455760500823244872),(15,71946493676246668789299004826024402958),(16,86441553765684210439544854),(18,10551893411576533925905),(19,64684652576308869406589072),(22,119311441264664),(23,14832845015),(24,2072777),(25,12214255649),(26,74961370629289404914909199),(27,14564114486),(28,86441110935733452277014553),(29,12215001142),(30,84122639933577),(31,9187473950338549227664),(32,8043600154838469697559),(33,4464621029226359218201),(39,1085494516138827951),(41,187),(42,103365569839243),(44,96768768655499),(45,1794264),(51,1139542662825083025),(52,614087779435475909629461528630),(53,16175046832),(55,869292046471782415),(57,1053970418393014441),(59,16175030425),(62,20771479611373917140677596261455773727),(65,16175038609),(69,1582191371073917348503010435743750),(70,219),(72,409868250168680467),(77,1040450825363849240),(79,492770078237738521112480372729886760632399),(80,253),(81,856730678146176985348222976092),(86,2039889),(87,16175022295),(88,986407627620868248),(89,19647221536770239666315286),(90,114910240563337),(92,13490135185),(94,16174424113),(95,409860003831472142),(96,4169428079254035374094),(101,2515288693821595278891962281033762),(107,30226207906616834150203432),(108,1974487),(109,747786512751789650465547075598),(111,936815250530689080),(112,18438295717155610491609113),(113,623996742093032378955101233304),(114,8486326528306385674384),(115,11437526291493953937430),(116,17044175241230),(119,1040432681274695731),(120,869294244556333200),(125,1072111387911702669827462397966),(132,11437373171306787553299),(137,118477903405421912725274630),(139,481935193277063238),(140,10551893411576601034759),(143,12618117929805699014681),(146,14429650968),(147,66498742439654141413507224),(148,118761685508243),(152,963870386419859479),(153,14832820433),(154,13577366650333038239821),(155,4612194960923368349713),(156,37783101309046414865981457),(158,7708108006276379231926934898696224),(160,1704136),(164,20771641885506027784754795814830170146),(173,117570471193471488694116358),(175,16616952421097869300463539164922773535),(178,6775032974612055878588697816588305),(180,9150422813657874776121),(185,14362001441),(186,1121528264047386837),(187,106114617516185),(188,129208120033446),(189,5866762756954025672728),(190,819734300642762767),(191,14429659281),(192,1116971880478400527),(193,74962256122560483270262928),(196,8855256894083166822423),(197,481917599077490714),(203,544999332492271641),(204,91280983714334314741415950),(206,136903694753973),(213,1288047087694594070),(214,1288047087694594062),(215,1393959929221801902705929776795895486736629794),(216,1288046537603203086),(217,1085473072976502815),(222,35737886392352),(233,72846414644858892733243558),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,981886983951990811),(238,14362820694),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(243,856757880895007686586643243027),(246,23757373539),(252,10846928735012546469894),(253,16174817425),(255,16712114389),(256,1040427732532715665),(257,8523229028602338467990),(258,83566574952471),(263,819750800968704134),(265,8486466127797655748697),(266,968388832339943577),(268,104576031409769848825667615),(269,20771621603098842279839977258726334498),(270,9135121246392914320891094153031535434934031302662),(271,134155586912434),(273,465522895143708307142464802077541291606022),(275,34155954825249060334985233),(276,355810211233259546),(278,74959894831216162702819361),(284,1080969473349263407),(293,247605539200129040543652315146),(294,36574175403863393710907425),(295,132505782370390),(297,34714767659307675242682291773636966080210702565410),(298,2329668621640077112017333238393589183991879524110379155490),(299,623987673119482211075583369242),(300,1040432130981879955),(301,8486367044206531452959),(303,1053944578930204810),(304,1441187618644951072),(305,792357794553666578273781809182),(306,11806425149670160793647),(307,62129386946608),(312,711652313672458273),(316,76170370280931168072204319),(317,539798078894301289120163684366),(318,247723820377620494),(320,4612194960923368480800),(321,37782289463144991374442527),(322,9150666053128802877545),(323,94905288935630121780789279),(326,3914752661462082455042698206429198),(328,563013732679770189),(331,792729752825872427),(337,886437612163876186140134916160),(340,454633859402235799525011484646539853447182),(341,76171181784504590567866398),(347,3691708065215589379378009461702673),(349,972862741932064904),(351,5387097863744825712655),(352,8523364141538559123520),(353,1080943082922696719),(356,1441187618913452080),(360,1693419987324829752),(361,1693419988130267192),(362,1657386792527724592),(371,1657386792527921232),(372,9298212975317508284491),(374,1711436585126035516),(375,1657386792527921200),(376,2039953),(377,12322933991431280402446),(378,12282388627),(379,1425454),(380,1711436585663037500),(381,1711436585662906428),(382,1441187618913452064),(384,1657386792259289136),(385,17594266599438),(386,30790016974870),(387,544983387359035417),(389,129208187412678),(391,9150449851754554531870),(395,475401317208959994908270387226),(396,9150449853955188408377),(398,413),(400,37782879758955350617096239),(403,9150666030035837517881),(408,91277847339953085911261201),(409,136901680381968),(411,432),(412,828762947891413043),(413,1121528812326477993),(414,931005871429635980159749652510),(418,614088988508747883508341940279),(419,420),(424,416),(427,428),(431,54408008319311277428695055),(432,424),(434,113652751979878863556247636),(435,264946674384318914057694560270),(436,96718677800160054364004384),(440,1974425),(442,32438948806682),(447,74960485190077466081837190),(449,17594266632214),(452,13577312602188029493265),(456,321),(457,13872496542762007986201),(458,68727262249052),(459,1121520566660423861),(460,579424551788798115483334361226),(461,32989308665882),(468,11806208974138932191257),(470,307042076660982373028500668450),(471,481918149437308975),(472,3732416480631746550397719739105311),(474,35738154827808),(476,113652751979878863555985460),(478,6490985157319089344654892337651744),(480,309519165923762285324668370958),(487,355801964828901393),(488,26391433527334),(489,74960116142554318387806238),(490,206716307021912),(491,132498466873425),(492,11806208971939372072977),(493,355810211233259542),(501,32989308600346),(502,508963937799495697),(503,66527433523256),(508,292764765259038737),(512,827018908129600988872463540271),(513,12027736550504451858438),(514,1059731987518848873676346228762),(515,7969961829224621981831),(516,34156139261156903793131568),(518,118208171483271),(520,409860003831472150),(523,2398346975798534291481),(524,4685689757393953241241532473016346),(530,106115221545105),(533,463901001343385614),(536,50583642456090),(538,12322780866295170981919),(540,65893320006343494056796182),(541,292764765258981393),(542,3357573164031870754841),(544,792356585258722879859044245536),(547,65893320177534713775898656),(552,14362787926),(553,463919145969901590),(554,58830449360938),(556,1504246261309063238),(557,1504246261309063182),(558,1504246261309030414),(559,1504245711217672206),(563,486447589735653418),(566,3948067152569081397327),(567,1116998272919207993),(569,55617339480852335115362330),(572,1085494517279613073),(578,1522263958689046546),(579,1522266157712302098),(580,118208171556999),(581,1810647),(582,8855301933380122583070),(583,8855220860884947009568),(584,35738154893344),(585,529893348768790964247219265566),(586,145657470238023674397888280710453490106374),(587,8633760840166997958711),(591,1292583126337929242),(595,13577312604387052888081),(597,9297870661063897899023),(599,118209245339783),(601,14020088509751939129436),(602,65893541556477996263014432),(603,3800385095994014294027),(607,1062178850905948235338357096462),(608,12618036865563303231567),(609,1540279456911474710),(610,1540279456911376406),(611,1540278906820018198),(612,684613669787197518),(613,247607957531388113819781029905),(614,14564253847),(615,481918149437284378),(616,124827457421761645696909391),(617,44131105699797613446176793),(618,247607957346974727824092749850),(620,1035946675981140177),(629,562985691509030944),(635,508942495779250208),(636,136903761952921),(640,8855220860884946976800),(641,7708107968795989421022639869624376),(643,1675407238955245620),(645,8855121781696299016225),(648,1558296054712647754),(649,37783101309053563839307835),(650,1558296054712582170),(651,1558295504352788506),(652,136905372786897),(653,24181431311140196295327758),(655,810744151738220686),(659,30226576990133590396829762),(660,1393961290351289868872409633434296028668166178),(661,74962256293718157952106630),(662,4612167953621134778447),(663,7708226811039945284971416212938800),(665,292766964819165209),(671,1080950779504091151),(674,8043618145048864440362),(684,23757406307),(686,11745353867),(687,15705358563),(688,7084369463005371957271),(702,13208332681419566997542),(704,132505983885488),(709,8855491084563197567006),(717,411078048925822023393198867443441444667426),(721,136903694753961),(724,1080990361923018823),(729,9150666051479267508390),(737,846820506821127387566534443087),(741,1035928531287400595),(758,2535600817310994151401200980156456),(770,11806479192865622130736),(778,136902151102633),(782,896306371543924372040243961903),(783,124807523197081),(793,24181431311140196295327761),(796,111225787599529898595065903),(799,69823804974935439404499078),(821,109412398870107956041179215),(830,9150296712868308394014),(835,111225640025575109828288529),(841,11806461178465904492561),(843,14351864145614343323654),(845,14499438098204019736582),(846,864777999538044961),(847,14315123789751604543522),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(853,74960485185570012660121622),(854,3514655),(855,3547451),(856,1058442130840871051),(862,2072792),(868,19949416080169151672434694),(869,3383583),(873,7627097171416228316220263823319101),(877,3318049),(882,3187043),(884,3186983),(887,8523413693229423755432),(892,594277717488516516380130017420),(895,3547439),(899,109411771653779054783848495),(900,104580717454782197068726298),(901,2040016),(904,3547447),(905,1761425),(906,2580783),(907,1794256),(910,9150548930945954291766),(914,106114617548942),(916,3547457),(920,3285347),(921,14942313105852063088706),(922,15052993570294320398402),(924,3318087),(925,8634040080387332194393),(926,1044962122311319761),(928,3481935),(929,3514703),(932,1035908187906162790),(936,3514711),(938,1116998272918601785),(940,3514715),(944,1080944184179867760),(945,1116972981198831736),(946,1053922586415644778),(949,3449191),(954,86446239720557494717898774),(955,3481963),(958,10551929453568162258970),(971,896344759624742097188811399210),(972,9187518997881305817257),(974,10551929459065653248025),(975,122408203798455938494070850),(982,563013732679901244),(984,27112849507),(986,6862837357200896417807),(990,1974477),(1008,12953493680),(1038,76171514199766513923891408),(1041,819735405792378934),(1043,837749804301860922),(1045,864771402066083904),(1046,80273610948686),(1047,1035945574924869696),(1048,8486322025807343861928),(1050,981864992377716826),(1056,8634058098081557733406),(1058,579425459663930101846375923726),(1059,10847144921538958262311),(1060,563012083009585200),(1062,1135006073687965820),(1064,136128068501605072126751667825461470355474),(1066,16712081629),(1067,12322906976431257542670),(1092,6641602578040927420431),(1112,96718529974000387191210001),(1129,1121528813870055577),(1130,16711606425),(1131,8855410051111288225936),(1135,16979796113),(1168,196819561537571),(1169,14832836817),(1170,309512515282083774287235506198),(1173,12885770304),(1178,13872496542763753201752),(1179,8486484160886587252763),(1183,3481959),(1184,864778000074915873),(1186,1932092074401251350),(1189,3547423),(1190,309519165923712734181814820878),(1193,11806479192865622130720),(1194,10551947470165694996494),(1195,11142315338119512449038),(1196,1504253408134668358),(1197,30225137972940911122120722),(1198,562985691509047338),(1199,11437526296992653131814),(1200,96718677547955175890878481),(1203,13577348635934796931113),(1205,563012083009781840),(1206,10551893420373029634070),(1210,118208171548814),(1211,118208171557017),(1214,76168193357941247314985006),(1215,851267199313641502),(1219,3449143),(1223,1072111691360620170398830813226),(1224,3416379),(1225,18136064199188363872485390),(1226,1134987379708313724),(1227,837756952268292154),(1228,1121530461929537689),(1229,9150233644879191466009),(1231,1139547058120065176),(1232,3481903),(1234,100953939833753197487767566),(1239,12953444525),(1242,1040432131183337622),(1243,3416445),(1245,544971292731113504),(1246,14315123807345938333762),(1247,10671562899),(1249,8043645194136902647841),(1250,4612194984014454849553),(1252,28455182449),(1253,3383631),(1254,34155991687204313848217632),(1255,3416411),(1256,563012083009732650),(1258,136905573802137),(1260,8043618185727237677083),(1261,16174817453),(1264,1044962120432017583),(1265,1040432130981970062),(1266,13208413754460270542886),(1271,3481969),(1278,2028404386284037923462673126735878),(1280,11142315338119445266446),(1282,8633913992245169733770),(1283,7121280980950369763386),(1284,1116976274834137143),(1286,70730204092622452745166912),(1287,6641602578037235966023),(1288,4464621008333423632416),(1291,828762947421618314),(1294,3416427),(1295,508942496047685664),(1299,1080943079768596527),(1300,1396207697464320022),(1301,14020088508102268911676),(1302,12885639232),(1303,544997684231733304),(1304,13577366650333239574576),(1307,96722588789153246367678496),(1309,127006881923177),(1310,136355549880488),(1311,9150296712869919252510),(1312,12885917760),(1313,14564384972),(1314,16711885004),(1316,7084387452663326171179),(1319,14832853192),(1320,8523224525001234538639),(1325,454635022720153215127120197213664087130129),(1329,16174973137),(1330,1441187618913386528),(1332,247606446115877198397983440914),(1333,1769677),(1334,136353804820632),(1338,1802441),(1339,2040049),(1340,96768432914478),(1345,10551929440923711389721),(1346,2028466291749516060052333485178886),(1347,14765629585),(1348,96768164479022),(1350,2028466290842674116885172300431366),(1352,1292566082363932698),(1355,13356005721448725102666),(1357,10551947470165694996502),(1359,132505110650929),(1362,747788327911460538984306098190),(1364,106115221495953),(1372,10551893412126692392977),(1375,136903963369680),(1377,136905573474361),(1378,13208413754460270772294),(1381,91277847448039477437923375),(1384,123314603015258981840576578),(1385,7084265879117853933632),(1387,264946674421302480245042307086),(1390,12765561280205473407007),(1391,11437373169657520209951),(1393,106115221553213),(1398,96718234826095207838384153),(1399,8855301933380123099169),(1402,10671472667),(1403,5030616995679302186667891280363672),(1406,136903963369553),(1408,109412078436487),(1409,16617114724944771795730637837180223498),(1410,120956950577291),(1411,101716906614955),(1414,8117522242974715674764),(1418,12507189738243388162054),(1419,118208171458695),(1420,127006881423399),(1421,127000640020519),(1425,963857191877664907),(1431,4612194960923368357905),(1433,100615985414279),(1434,124526480408516941180502096),(1435,8855306451275415355536),(1439,16107659376),(1442,12765556771658043711519),(1443,3408064),(1444,8117522258919379107980),(1455,87421443268750),(1456,16175038679),(1457,103375480398456633684475911),(1459,8855419042361449373723),(1460,11142342363015744405542),(1462,1630361895557636173),(1465,2072784),(1468,3506368),(1471,96718677800186443045756969),(1473,1135039612953878729),(1475,9150296712871999447073),(1476,1522267807113961490),(1479,1630431714076123171),(1481,1121528814004502732),(1486,11806479192865622065184),(1489,100615985504398),(1490,9150666051479267647654),(1491,9298244509318174679241),(1493,13097638680886774136866),(1494,86441553765684210439553055),(1495,8633940996796946661425),(1496,123616834470152191827386402),(1499,1053921484755820559),(1501,86441553801713007995387935),(1511,16711614617),(1514,2535600817311215543840439949131810),(1515,819742553758810166),(1517,869290946491195534),(1521,309519165923712737481087778833),(1523,11806479223652350337056),(1524,117269494144196338226946082),(1527,1810632),(1530,8671014658620905013302),(1537,8633913992795529773222),(1538,12214829110),(1541,106114684625049),(1547,1040437628540108969),(1549,8117486211428514922634),(1553,8633913992245169840270),(1557,1040432681274695830),(1558,98967590625448),(1561,9150404794861318774800),(1563,968361341193633816),(1567,8855274904080005603375),(1570,29922832695026112912244742),(1572,1040455773099180175),(1573,136904768495797),(1574,12617969311018801094687),(1575,963870386017198219),(1576,8523224525001234464906),(1579,11585118260682304167978),(1580,130872086713497819736834095),(1581,10671472779),(1582,86871082655759),(1585,87421443252359),(1590,864777994169081871),(1592,8117486230121823240336),(1593,869293696008708231),(1595,810744701695393960),(1597,96217938968711),(1598,96217938993287),(1600,810742502202261534),(1603,1072111691360831840131811246127),(1604,7084337941660231131200),(1612,995415378779332754),(1614,70729023469513376347185294),(1622,69520060742900351029821599),(1623,12483264570),(1624,30831298194872739230449698),(1627,14429708435),(1628,13758857364),(1629,7932924197847889428614),(1631,1121502422503882887),(1632,7932924197847889485967),(1635,2028466291749516073564784185065478),(1638,136902151110825),(1642,14228791441),(1643,96768768532615),(1647,1053944579802652841),(1648,13577348635934797389872),(1650,132505916866772),(1652,12765628834750780792858),(1661,9150422813659485626426),(1666,10604068894),(1667,7305734908138730094727),(1668,120407194738827),(1671,131955691233424),(1676,15771877406),(1678,869298643206914078),(1680,1085482419764977679),(1686,14430109900),(1695,108202698242195238399959087),(1696,27381284963),(1697,1135033558256771143),(1701,12282224787),(1705,4237642543515028428393549876454362307396730914),(1708,9298276032309361516649),(1710,100615985512601),(1714,6789226074074862731402),(1716,13960290441),(1717,96217938968721),(1723,869293696008708238),(1726,1116991675178483832),(1731,96217938968715),(1735,13355924648408021327914),(1737,14832836823),(1739,124806650757288),(1742,98967590600871),(1747,864770297587687439),(1752,136903225057464),(1754,8855148803289835233310),(1759,1121521114201645228),(1760,810742502202212376),(1761,1053941280395296874),(1763,98967590600782),(1769,7896044219949998620695),(1771,810742502202146832),(1772,1035926881885814886),(1773,11437373169657520111647),(1779,12322888959833724805134),(1781,792357796103220073476047437872),(1784,8486213926217247629345),(1785,106115489980561),(1787,9150688561780017922200),(1789,13577312602188029632529),(1795,14497251473),(1797,13959405657),(1798,2434178864563237361124119297794082),(1800,37783396502000237560561704),(1804,10847144907794660253719),(1806,96217939001489),(1810,10671497355),(1818,1769617),(1819,1253521),(1821,61147023406922231373257586619848196130),(1826,1080992561818869838),(1829,16711688373),(1831,12953493657),(1836,103916131229862),(1841,1080962878159519856),(1850,16712081628),(1853,14765203601),(1855,13872496542763753201720),(1861,9150639005135377129515),(1862,91282533294843413626478606),(1863,16174940336),(1866,8855491099955487432747),(1867,708177872841491411418101317646),(1870,837756396002205711),(1874,981883686357368922),(1876,9150566947541339070491),(1880,981863889644150799),(1891,9298140900131283918875),(1893,9298212957725321977899),(1915,100615985438855),(1918,120408805466259),(1923,1116971880478531599),(1930,91278068826982759924899854),(1935,1117010369292337304),(1936,9150666042131673710736),(1938,9150548933144977547322),(1944,8043492068451037167649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc38e830b00d1 0x11841ab8743134a 0x14c4439841d082a 0x2fbc29a8a6310f6) (w 0xd601a85530a9e 0x21bc4d280c117e9 0x15745af882280d3 0x1b403d884f18fa)) (q (w 0x1d0c10a845100d2 0x21ec4378357006a 0x1054531841d10e6 0x2fbc298853508c2) (w 0xec3e0854f0aa6 0x32fc1f04035806e 0x213c72589af18e6 0x21e45f1813910d6))) (q (q (w 0x2f5c0b78869002e 0x2844408b0d0066 0x11c4226886f10f6 0x13fc52284f51246) (w 0x1c2c230803b0f82 0x13443d14069806a 0x118400b88790966 0x21cc35e88810a42)) (q (w 0x215443d886f011a 0x2fbc20e864f0c46 0xd4034870b0a9e 0x1b2c4e58164806b) (w 0x122c01b854e80d3 0x1144046827a806f 0xcc01d817d006e 0x14c01ac0351002)))) (q (q (q (w 0x226c6d38844806f 0xcac70c83288077 0x2de0bb8c80814b 0x20aa054c0a912ad) (w 0x2ee65b8e25081a 0x31620983fb0aed 0x32604c820b0539 0x1bba06ec9cf06a1)) (q (w 0x3ae1b683631b7e 0xb22076c34d05f9 0xd4207ac3370e52 0x127a080ca2b136e) (w 0x23ba09cca9b02c6 0xd5a09fc3a30142 0x28440d4143928a 0x51e0b180e8828b))) (q (q (w 0x52e00b855f043d 0x36a0a6c6ff066d 0xbdc62e80e91b6a 0x65206dc3370dfe) (w 0x40c07340f381e6 0xe740ac84ce81cf 0xf8466f8c76829f 0xe7429741518fc2)) (q (w 0xd0c1f083dd053e 0x35458a848682af 0xff422981430936 0xc0c1c18045010a) (w 0xed42528e0c808b 0x3563d681010922 0x20420b2c2a908b9 0xfd42b985910b1a))))) (q (q (q (q (w 0x39c08f83ef03de 0xcdc38887dd069e 0x29920b3c3570ea2 0x59a0b7c805091a) (w 0x59e31d880b147e 0x2de4d78e4f016d 0x3a3a0c2c9af02a1 0x5c45b4187859e)) (q (w 0xf9c1f28b44831b 0x11641eb85bc831f 0x1dac3a087770aee 0xf941f1834706c2) (w 0x28445f419187d2 0x63e06e818e8327 0xfa41f28a970325 0x2e0c0a04193916e))) (q (q (w 0x45c4574195802e 0x22dc04688b307c6 0x2840ca8461002e 0x6340c888ae832b) (w 0x22e20c6c195116a 0x1ddc00b818d0326 0x63c459418d8eae 0x63e0298885011a)) (q (w 0x63e0c78af5100d 0xf940c7818d0a2d 0x63604688b307ce 0x63e22f874106c1) (w 0xf8c457818d00da 0x5840d6418d87ca 0x1414057419180fe 0x119c2e88a408327)))) (q (q (q (w 0x67e66a8abe832b 0x21140c98195114d 0x91c2da850518da 0x3bdc712882a8327) (w 0x117c2ba8a00832b 0x352c0ca41c99b4e 0x1d0c37f81c9032b 0x228c5bc833708aa)) (q (w 0x7260c9842d048e 0x34fc08482251889 0x64c62b80bb113a 0x369c2168455096e) (w 0x1abc388842b010e 0x9a41a3876b066e 0x91c0fa83d108ce 0x290445181c910d6))) (q (q (w 0x1fa43ce88c08177 0xaf40e181bc8213 0x72659f88928327 0x6aa0f4c26f1859) (w 0x6fc40241eb9522 0x7f613887e70f8a 0x2652103ca871485 0x82e6a58ef71c4a)) (q (w 0x21ec48883691125 0x1a5a108c913114e 0x2060c680870102 0x20da043c59305a1) (w 0x8560e581d10afa 0xbda117c18d1605 0x5344ab4231936a 0x1d0c0b2414d920e)))))) (q (q (q (q (q (w 0x2c642d4423586ae 0x47c16880e707ea 0xbc448884e3069e 0x1c4418e87950fe6) (w 0x236c1ab8751066e 0x363a11bc9bf196e 0x26f412486e503da 0x8d44838465045e)) (q (w 0x114c1fb8481002e 0x23d441f84c50986 0x1ddc1ab87511196 0x8fe0c688e906c2) (w 0x137c48880ad0469 0x6e4036823f09c6 0x236c0c482370faa 0x23d441f80c7196e))) (q (q (w 0x23447489bf0fe6 0x31e18f816b1196 0x7240638d4b10f5 0x6260fa80e6818f) (w 0x8d63ea8079017d 0x8de40a853f01d1 0x36c40ff8cd508f9 0xdec4ea855314d6)) (q (w 0x6343cf423f89fe 0xe0c680028493 0x1a9212ec18d0d45 0x6343994269831a) (w 0x9be0c6873484db 0x1a6a139c18d0d2d 0x6342934275831a 0xa3e0c68bd484f7)))) (q (q (q (w 0x56a149c18d13f9 0x634364415b831a 0xb1e0c68e3a8553 0x52200fc18d003d) (w 0x63410e4149831a 0x57e0c6815e843b 0x22a16bc18d15a1 0x634265408b831a)) (q (w 0xb960c684d485b3 0x14a20d7c18d035d 0x63414642eb831a 0x1f60c6807c851b) (w 0x94a12ac18d04a9 0x6340224253831a 0x6360178c98808b 0xdfa0cac0090329))) (q (q (w 0xe0421c42ff8012 0xbf415e8c328617 0xc3619b8729076a 0x18218ac2cb0309) (w 0x242a030c25104ee 0x21e4452889106d2 0x1ec1444251921a 0x2644be4277855a)) (q (w 0x38dc3fc432585ee 0x88c7058510866b 0x119403a807114b6 0x11b422f846108d2) (w 0xba405788e11a86 0x1d0c3a8875911a2 0x212c47d890d06ae 0x1c600b890511de))))) (q (q (q (q (w 0x15ec0578d4311c1 0x74c30781ef0b22 0xd8423d82cf127e 0x241402980710fb6) (w 0xc5c4704071802e 0x37456e852116c2 0x226400488d105d2 0x1c417b890d11de)) (q (w 0x14c40d8ec7002e 0x24641ad843a80eb 0x22b41b88a770ff2 0x37410587da81bb) (w 0x2403882f700ea 0x1d620888ec80e3 0x19f41f78a9f0c09 0xc743908819147e))) (q (q (w 0xeac1ac869e81bb 0x1c845f383b5037a 0x254c3ed41d3863a 0xe2c1a183388417) (w 0x38dc3f9422385fa 0x229c40a8aef0382 0xe6c1918382859f 0xc8e52488a485fb)) (q (w 0xce6467834f0fd1 0x393c4d781771bad 0xeec1db8dd686ab 0xdae63e8ad286bb) (w 0x47a0c7c3fd031d 0xbda1b9c7f30b52 0x80c615437f9856 0xe064f082f68407)))) (q (q (q (w 0xeae44f81631105 0x2a6c04282750225 0x52a089c19112aa 0x109417b414b85be) (w 0xf0e017854e876b 0x1ec14643d79486 0x153c2748b0c851b 0x5b40dc80510916)) (q (w 0x13a46c98b0c87c7 0x153c099855287cb 0x189c31282c687cf 0xb9444c82c79126) (w 0x2c5c036828b0396 0xf8459b829f03c2 0x1bfc18e877f04fe 0x914149428b866e))) (q (q (w 0x1abc1c583eb047a 0x30fc163423d866e 0x4c11e8899104a 0xa2c1be821703c2) (w 0xe7400483d5032e 0x1e543bf827f0306 0x85c11e4245863a 0x225c47c8d7d0026)) (q (w 0xedc1dd82450ec6 0x60c0ac839d077e 0x5043de8461024e 0x13b42778a431b26) (w 0x32dc13f84db09d2 0x2401983e307ce 0x4e0298713024a 0x85e244809d0371))))))) (q (q (q (q (q (q (w 0x370c1f0829f1389 0x17344cf837d109a 0x20b40f281e10022 0x12bc3b081d903aa) (w 0x5043de844b088a 0x2427684ef1486 0xf9c4d7855d196e 0x1c4c00982f703ab)) (q (w 0x58c33287cc8027 0xa6c11d806d1326 0xe744d782951806 0xf8411583b30f86) (w 0x31c20f2c35d058a 0x8ae1898cb90916 0xf7c1ee82c51bae 0xcc0df80fd03ca))) (q (q (w 0x1c4c09289af0012 0xb141158c80848b 0x8ae4d783df07ba 0x2044406809f1a09) (w 0x118440a8a2f011a 0x153c2a88b6109b6 0xd843bb848b14ea 0x33341f0822d0686)) (q (w 0x8ac4bf8d1d058a 0xf1438982451012 0x81c2a7409f8026 0x8b64cd8818840f) (w 0x100c02682750e6d 0x116c517859503e6 0xcac19680d308ba 0x3a43dd87c90faa)))) (q (q (q (w 0xd3c1f781bf01fa 0xcdc38883570e86 0x116c2dc8d0481fb 0x36d4404828905aa) (w 0x1d0c37f80fd102a 0xc741ab83370efe 0x11841168c5d0972 0x15445b084db09de)) (q (w 0xbdc389848b0a9e 0xcc0928013013e 0x13c41f340138012 0x2aa2009c013013f) (w 0x13c415d40fd86ee 0x6ec09681b70046 0x11ac56b4023825a 0x1f14453889f114a))) (q (q (w 0x8e4036889b1106 0x1f341b387d2845b 0x8b40e287c30f92 0x4945b082f70472) (w 0x6ec017806d0132 0x8c0968013081a 0x5c0db815900a6 0x7f2011c08d025a)) (q (w 0x8e01180130e26 0x4b614d8b070539 0x14c45f7818d080d 0x13c409080070a9e) (w 0x71444140078046 0x1941f240238f86 0x20aa032c4f102da 0x13c4016806509a6))))) (q (q (q (q (w 0x4c29c8cb70a9a 0xaea016cd2d000e 0x13c44bb8975016a 0x7840e28125186e) (w 0x1c009882b0022 0x2d8437c4007996e 0x144017801192ee 0xb4003816d18b6)) (q (w 0x2462003c713011a 0x29ac23e402d868a 0x1c4c04f81fc816b 0x1f4a003c013000e) (w 0x22aa009cd050386 0x140c1694121970e 0xabc00f8336831b 0x7bc51d83ee83c3))) (q (q (w 0x12c0268454845b 0x13607c84048097 0x1d2122c08117d1 0x14ca03ac4e301fe) (w 0xe842cd428b8746 0x9a46a080c4852b 0x40c22940c5998e 0xb1e19d82f68577)) (q (w 0x312212ec25d0dd9 0x1f0a169cd971b3a 0x8d440a432b9572 0x222a0e4c8e90392) (w 0x203447787cd026e 0x22045dd8898846b 0x1b6c0e3433b91de 0x4b60968c2a838f)))) (q (q (q (w 0xf4a06ac3a301a9 0x35443d435d8746 0x21d4410886910f2 0x86c0d7436790d6) (w 0xd761ae881a835f 0x864728021111d 0x239a1bbc3d511f1 0x80c096438b80fa)) (q (w 0x3e4036812d8412 0xd5c3568383035a 0xece46f82048407 0x10621ddc87f0302) (w 0x2bdc02743bf81f2 0x21415443c58412 0x8141818383060a 0x6f414f83c510d2))) (q (q (w 0x22645f3837102d2 0x64419b87290142 0x225c44183570d5a 0xdc43898dd2878b) (w 0xbdc1ed82d90f86 0x2e3c4468883078a 0x5c0d08b47143a 0x12140878036878b)) (q (w 0x24424e80030e96 0x944216821919d2 0x21417b812d0142 0x2fc5d680f900da) (w 0x6441e281630822 0x28743568729171e 0x2d1c1ab8337139e 0x2e9c5f74003802e)))))) (q (q (q (q (q (w 0xf162a885530a76 0x5c00181b308f6 0x1061b880408007 0x1fb21e9c0bd0f99) (w 0x227c0e083d586e2 0xd0c4a988ee87b7 0x7a027c04f0142 0x20cc04482d907a6)) (q (w 0x2ca00fc33711c6 0x13c439834d0082 0xcdc394801f05ee 0x222c44f88ed07b6) (w 0xd0c07740038006 0x1b344c88925050e 0x58c1d183bf1536 0x21bc1b488d0803f))) (q (q (w 0x10644d8887119e 0x7e141801f05ed 0x1fa2027c89b11a2 0x13c437841706e2) (w 0x221c0ed88d10746 0x28400181a11136 0x2ce1b887f8809f 0x13e001804f1185)) (q (w 0x3be0d083711281 0xbda001c003009e 0x8a6114804f8406 0xeb2141c2b90439) (w 0x64c34984a706a6 0x19a16cc31d0efe 0xb643e183ad8cb2 0xe744498825111a)))) (q (q (q (w 0xe8414142d98cda 0xc343dd87cf1376 0x4fc51b417d82fa 0xcdc39488e91116) (w 0x77427886bc827f 0x1ca408782050422 0x8a419b841110f6 0x232c4498b6711d2)) (q (w 0x4b417b42838006 0x225c0b18228861b 0x2ec40e943bf919e 0x2f9c0f687690dca) (w 0x10b416c8899152e 0x58c4468891146e 0x1ca42b68229171e 0x31720e9c017066e))) (q (q (w 0xe7446882f7075a 0x28dc05f801f0406 0x28740e9888703b6 0xcdc5a383bf0e52) (w 0x7e00182830342 0x4fa0e9c3ad0f99 0x97200fc003003e 0x29a418280a50216)) (q (w 0x10b415982b90122 0x22444dd80ed1422 0x223444b88690632 0x252c0c887110e52) (w 0x2d1c50e8b8f066e 0xd141dd8918814b 0xecc128410b90fe 0x43c01a413f90f2))))) (q (q (q (q (w 0x1274134874d090a 0x10b410c8ce90122 0x214085817d027e 0x58c05f8411079e) (w 0x1ca40c88b8f014a 0xd5c3ac83371296 0x74a01acb47143a 0x3b40c988ef073a)) (q (w 0x23b4439834d06d2 0x7c19b87291116 0x1f22052c0030506 0x111c020819311be) (w 0x1ca405280350eaa 0xa0c00b801f066e 0x246200fc56d0342 0x15a417740358142))) (q (q (w 0x449540a58ace 0x227c2b6831f0016 0x1d345c440019106 0x4fc134870919d2) (w 0x1fc00b8105021e 0x10443948759010a 0x12d419b8357017e 0x68444d800110d6)) (q (w 0x220c1d5889f1052 0x38dc3f24001803e 0x40e081c30f86 0x4160d082ce803f) (w 0x42e0908e370fb1 0x38dc3f841218342 0x4e0e081a10026 0x2dfc1f585ed0f59)))) (q (q (q (w 0x1a7413c83a30cd6 0x287419b872902c6 0x3ca09fc1a1168e 0x1740318b231cb2) (w 0x28144f1812d001a 0xd02006c2090536 0x6c40ec80f905ea 0x1b4624808f0126)) (q (w 0x284009813f001a 0x252c003856d0412 0x5c0828121066e 0x6840e1801f02c6) (w 0x2342006c0030002 0x250434e83a311be 0xbdc0098317099e 0x7c0b18017001a))) (q (q (w 0x40d0800702e6 0x270c71b87ec801b 0x7040d0800d00bb 0x28409f400d8002) (w 0x43c0b180e90302 0x18e00381730066 0x18141f5829f052d 0xcdc39483350746)) (q (w 0x2342047c06d02c6 0xbdc15780890642 0xd346ed81ef011e 0x4c03180a1005a) (w 0x7c0b180e9020a 0xcc08781c10ada 0x1c19b871102e6 0xc000800d002e)))))))) (q (q (q (q (q (q (q (w 0x40e081a100ba 0x22b40f6866a801b 0x1fc13480a10ed2 0x1c2421684bf010a) (w 0x28740f38017114a 0x2d1c4a587510eb2 0x15b444d833706ae 0x229c1d5889f1052)) (q (w 0x1c0b9800d0006 0x26ec44040018002 0x17c502400389d6 0x234000400d93c6) (w 0x72c5b4883e8003 0x7e1c3832e8027 0x20944498e9d03c1 0x14ba02fc1a1111a))) (q (q (w 0x259c23182eb0792 0x22642e882af0c72 0x221c44b88911126 0xc743d1877f111a) (w 0xc9c1a6802c80c7 0x3a41ff815a8113 0xad403c82f30d3e 0x25ac51887c5044a)) (q (w 0x20a4087846119aa 0x27243a089ef1142 0x56c471869e811f 0xdc43f7409382c6) (w 0xc0413580ca81e7 0xd4c1ac83c719c2 0x28476340cb8b26 0x1e441dc4121811a)))) (q (q (q (w 0xacc10e412d8d4e 0x4fe0af807f0572 0x27920adc34308e5 0x39fc1fe835903f2) (w 0x1214134874c82bf 0x864048849d02fb 0x5c48680a305d2 0x212c0d088d100fe)) (q (w 0x1d6447780bf0032 0x32bc25c838306ae 0x33a2051c0a10242 0x15640af839f0a0e) (w 0x1da43c886eb0446 0x2b14134827503de 0x23446a1807f13ca 0x2414477884b04ae))) (q (q (w 0x28c0ee8107063e 0x2fc00c80711226 0x1e543908caf11de 0x1dac1ab8759063a) (w 0x3e419b86af068e 0xd400080a10706 0x2d8448940358242 0x23ec468802f027e)) (q (w 0x77447780bf1096 0x1ab401a88810676 0x2fc1ab83830032 0x32bc09080a111de) (w 0x56c2484035811a 0x5840fb82a880e3 0xc643be8ddb15be 0x4447888b10d2))))) (q (q (q (q (w 0xacc15c824a8147 0x17c2e88ce108ce 0x22340178b6116ce 0x2f9c3bf8891111e) (w 0x58444b831d0e42 0x17e0d081db1116 0x24428b852302f9 0x1d6403f842d19d2)) (q (w 0xd5c35681ad0032 0x224402f88870706 0xd400088251116 0x8d202fc4b9002e) (w 0x54c0aa8b67007a 0x48c0d084f106e2 0x12441a1835b0fda 0xe8c336816311da))) (q (q (w 0xd402f83a300e2 0xb5c1b88892807b 0x114c1348cfb0123 0x14b40c781a9010a) (w 0x2094446846d085a 0x6840ed815d02c2 0x9a404841219116 0x223423681910a5a)) (q (w 0x221c54187e5104a 0x4841c18107021a 0x774447888b1122 0x2d9a048c3570d5a) (w 0x43404983710566 0x23942758221008a 0xd6c3f68be71066 0x58c18e872112a6)))) (q (q (q (w 0x6840b188ed03b6 0x77404883a300e2 0x5c01a8001007a 0x27640b183bc807b) (w 0x22c0898872808b 0x73c06780470032 0xfac0d684cf05fa 0x11415b83830736)) (q (w 0xe8c4a9846f0276 0xd5c35684b900be 0x19b418e872104a2 0x11e01e8017006a) (w 0x17e44b8be70145 0x17c022877d006d 0x1ab44c3804703ba 0xc741ab83470e42))) (q (q (w 0x1ec201ac035007a 0x23401a403d8492 0x15ac2b482f8806b 0x3fc73d87e6808b) (w 0x1484134874d090a 0x33a403f80d1093a 0x68444d84b50e12 0x6445283ab1052)) (q (w 0x220c44f8411017e 0x5c00cc3570eb2 0x2a1201ac08d006a 0x21403f845309c2) (w 0x5cc28b818f034e 0x13844284047800e 0x11c28484c10286 0x1d440f385250a46)))))) (q (q (q (q (q (w 0xff41ab87590d5a 0xd9202fc00702e6 0x145424084290492 0x1d6418e87950862) (w 0x1cc43c6876706ae 0x92428484c080e3 0x1d9c0388959008e 0xd5c3ac87510e86)) (q (w 0x1c6003817307fa 0x33a42168959008d 0x11e003817307fa 0x279203fc43f05cd) (w 0x12ec0d88a850036 0x3382042c4bd09c2 0x24d4517866f079a 0x5cc270824c8117))) (q (q (w 0x189c0c64091800e 0x38dc6f8409386a6 0xd40d0800104b6 0x6840e1810a8147) (w 0x143c26340bf806a 0x33e0ed83fd031e 0x6840b981a3034a 0x1c1ab87510146)) (q (w 0x3146f340d1806a 0x114c21781a7021a 0x1d643a18215008e 0x120c1a3876b06ae) (w 0x3bc062c00702e6 0x136c218851506ee 0x11ec04185530a42 0x1d6418e87950366)))) (q (q (q (w 0xf3418040ef86ae 0x154426d8461145e 0x3fe2c9853b0d7a 0x1d0c02380710ab1) (w 0x1dac49083570eb2 0x2b1447d8047868e 0x164c07f88d11a86 0x6840038173059e)) (q (w 0xd1c3b5831d0efe 0x344077810480e3 0x401a80a3017e 0x10bc04280c481ff) (w 0x1dfc0038173026a 0x164c49086ad063a 0x145421883470ed6 0x422042c3570eb2))) (q (q (w 0x684042869d1c6e 0x3bc03883570d5a 0x1c05180bf01a2 0x31607f8001006a) (w 0x13841d1809304a9 0x148c02f808b110e 0x1c840b980c50a4a 0xc743d187950efe)) (q (w 0x248406880ef00e2 0x28c05f80ff0b26 0xd400383470ed6 0x1b4c02240c58002) (w 0x3fc062856b0ad2 0x1e8c3ca877f00e2 0x2fc06880ef063a 0x1c600080350146))))) (q (q (q (q (w 0x52413d84a10115 0x1e543bf8091026a 0x172045c593063a 0xd40d081c100e2) (w 0x17c042405d811a 0x229c1518593008e 0xeac1a380ef0ed6 0x22ac4508829113e)) (q (w 0x174417889b1146 0x2340008035000e 0xd60c382f68003 0x370c75281171b8d) (w 0xd2415c8260808f 0x16002860c80bb 0xec414382b901ad 0x1b341a182431322))) (q (q (w 0x2a6c49281eb0272 0x212a02fc3a3063e 0x7340e8883b13a2 0x216389830a80e3) (w 0x214051c3150f85 0x81401c802505ee 0x153c278809b088e 0x68400483570d5a)) (q (w 0x1f0a012c02f002e 0x2ae417b83150616 0xe0c35681db0eea 0x940ee810f06ae) (w 0x2401b80170342 0x13bc1e14025811a 0x2161aa87b68073 0x8fa04dc1ff1331)))) (q (q (q (w 0x242a05fc37b11a6 0x132446740c5892e 0x154453a847c81a3 0x5dc7278a0681af) (w 0x1c5a077c1bf0fca 0x1f940df87c308f6 0x11ec3e140ff80ee 0xb3407781059d1e)) (q (w 0x238c1c5410785ee 0x58c5b38ec704fa 0x1c0b9810f034a 0x231403e88d08213) (w 0x42411b896d00e2 0xd5c356810f0342 0x2b8a03ec00702e6 0xcb41c6810b8686))) (q (q (w 0xa6c14c81ef0476 0x261c08780e900da 0x5cc19b86af068e 0x4360048033000e) (w 0x42403e896d1191 0x5cc1ab86ad021e 0xbdc04680a1000e 0x1f600480250066)) (q (w 0xedc0f281bf1b81 0x5cc0048033021e 0x18fa084c9af000e 0x26bc727861f18e6) (w 0x1c089c177030a 0xc4c02a4121804a 0x7bc28f8a05053a 0xd0c0748ddb00da))))))) (q (q (q (q (q (q (w 0x42479883dd02c6 0x6144d782c50596 0x261c046810f0342 0xcc0038173068e) (w 0x1f40908009004a 0x1f61b88055802e 0x20c69081471e61 0x43c0d08bef1e3e)) (q (w 0x42653b800702e6 0x1f408480a11705 0x9401982f7011a 0x61203ec00900aa) (w 0x5c02a807d059a 0x136c2408c4c80ab 0x118c21a8553045e 0x215c216816108c2))) (q (q (w 0x25b4046888b03ce 0x68417b88871d3a 0x2244412888d021e 0x1d443a186ad00aa) (w 0x1c0b983570eb2 0x1f600480250066 0x9403e80ef0145 0x1f600b80551126)) (q (w 0x3a7442b84610789 0x2244443888b0342 0x5c1ab8743020e 0x9402a807d01fe) (w 0x26bc0bb8dd8804b 0x7c21540559c9e 0x42c196401f83ea 0xa6c11d81ef07d6)))) (q (q (q (w 0x1f61a389870532 0x3aa43f680750085 0xe0c2088b67126e 0xce4068808680eb) (w 0x21e46588c7119e 0x225a051c34f05a1 0x3460fa87e501ce 0x2a32077c0ef0f85)) (q (w 0x2b7403c84810f9e 0x148407481190862 0x58c0f38215081e 0x3cc40438f2101ae) (w 0x5cc08781a114da 0x1d643a886ad000e 0x1dac18e879506ae 0x114c01040ff868e))) (q (q (w 0x38dc71a808709b6 0x1e541ab86ad021e 0x1f0a010c2f1063a 0x41e4478887044e) (w 0x224c3f28043112d 0x136c03a8043911e 0xbc471a81dd0262 0x2340d087131c6e)) (q (w 0x1d60128009006e 0x814087809f03b9 0x76a04fc009006e 0x27c0d5830b0656) (w 0x1ab404681a100ea 0x24dc086407586ae 0xbdc22980430596 0x38d4010808709b6))))) (q (q (q (q (w 0x1e540468e3705e2 0x5cc0878025063a 0x2401b8075000e 0x3bc08382f68043) (w 0x1c0b980251126 0x371c1af80c0813f 0x21402a8e4f1cc6 0x21609d89af02ee)) (q (w 0x36c62e801f126d 0xcdc38881a105ee 0x168c0ce8888803f 0x35dc2d78c4a81b7) (w 0x36c27d807d058a 0x3fc0b180e900da 0x7c4d780851e62 0x5cc0878021013e))) (q (q (w 0x68401b8075000e 0x5c012808d0012 0x86188837c803f 0x111c181830b0f69) (w 0x33c49b40758342 0x1c0b981a1034a 0xb3403e80ee810b 0x3a40368c5d05ee)) (q (w 0x1d4403a8f31010a 0xdc410281fb06ae 0x2401281a1006e 0x346400fc01f011a) (w 0x6e40a783de804b 0x28041e8806d053e 0x1d612383370dfe 0xf8203ec09517b5)))) (q (q (q (w 0x21600482cd195a 0x2143f081e907bd 0xb340a84085859a 0xbdc0fa8074813f) (w 0x1f940518896819f 0x36e235846c8147 0x1bfc03a8bb71549 0x3c9402140e9866e)) (q (w 0x242c08f87f081df 0x13fc01f854e81ff 0x221c2c98d3e807f 0x41e449888f112e) (w 0x164c1c4811f0f6d 0x235a084c3fd06e6 0x42e08e84f114d6 0x2fbc38984fd0925))) (q (q (w 0x11ac2a885530f72 0x20242c982ab08c2 0x205440888191026 0x11ac4b5410d8012) (w 0x4660fa80e8821f 0x244448c89c50fb1 0xb2c17b41098212 0x42e0bf810a823b)) (q (w 0xff459a803d1589 0x1f4c464813508d6 0x242c483890d050a 0x1f0a01ec77f11e6) (w 0x43e44c8887021e 0x350c477846b022d 0x37a08bc7db11a2 0x17444b5815708c2)))))) (q (q (q (q (q (w 0x1e8c3bf8593022e 0x15743b040df863a 0x36c3ec4121818e 0x48406f88cf11da) (w 0xc7463e8e37007a 0x42c0ee83470ed6 0x232201ec01f021a 0x7d403a82851a7e)) (q (w 0x1dac01e82f7020e 0x42c0ee808d068e 0xbda01ec01f021a 0x23f4482861d00aa) (w 0x223c47f88e5118e 0x2341a88a1d007a 0xbc10381d5007b 0x15600f810d011a))) (q (q (w 0x81c02a811905ed 0xbc2a784db0086 0xf400f810d011a 0x165c15a8e108087) (w 0x2cd40cb866b1092 0x231c47e89050fa2 0x10c47f890311ca 0x81c2a884db08c2)) (q (w 0xc74092802f0a9e 0xf40468351143a 0x25464e80208087 0x8600484251be6) (w 0x15741f0825f1959 0x84084829f135e 0x3fc00f810d0efe 0xc743ca808707fa)))) (q (q (q (w 0x1d4402181dd007a 0x3fc067800906ae 0x4341ab875107fa 0x77404380ef003e) (w 0xc743ca803d0086 0x2d8c1fb84948043 0x47c2e185250b82 0x84c289842d0ba2)) (q (w 0x239447e89050fde 0x8447f88f11206 0x7740778087042a 0x1d0c046803d0086) (w 0xc743ca83570ea2 0xd4450e83470ed6 0x8605080170012 0x40c01ec1590519))) (q (q (w 0x10e0ee802705ee 0xa7c1ef8ccd1a39 0x202440a87b9138a 0x7c40d881305e2) (w 0x2c42a74055802e 0x1162043c0090a62 0x10b4335856f08d6 0x221c448810f0f86)) (q (w 0x2c644988991116 0x1c2c4d78461008d 0x26bc50786151c96 0x244a023ce4b0c2a) (w 0x11c17b40cf822e 0x2c401c81dd0232 0x28741ab874305e2 0x23402a801706a2))))) (q (q (q (q (w 0x26bc30a8dd8808f 0x241430e82f71c96 0x23fc47288c711fa 0x28740468047111e) (w 0x84023c01706a2 0x6243f840218142 0x2bc24940db9216 0x2064404808d06e2)) (q (w 0x37e004801f1022 0x2bc06f8077010d 0x34403a80da80ef 0x21e19b871103ea) (w 0xbdc042807301c5 0xdc403b81dd010e 0x27c021407381be 0x7ec4ed80d90fa2))) (q (q (w 0x23c446380f30276 0x5c06f8073111e 0x8453b80a10042 0x335468e822a8043) (w 0x154460b816709d2 0x148411d80b70a9e 0x1874289846705ee 0x2024050881b0b16)) (q (w 0x2054401808d101a 0xd4450e88131032 0x960108025003e 0x83a021c1d90a55) (w 0x26417b407384fe 0x21613f809c80ef 0xbda043c20905ed 0x25c17b4099858a)))) (q (q (q (w 0x25604a82f6812f 0xbda04ec27f05b5 0x31f417b40b78d62 0x36e64e82f681a3) (w 0xbda06fcc8905ed 0x16417b40e39a0e 0x3be6b282f680b3 0xbda079ccd705ed)) (q (w 0x26bc17b40ff9ad6 0x42613f85ca820f 0xbda086cdf305ed 0x1e6417b411788f2) (w 0x48628f82f68233 0xbda072c27f01c9 0x1c9417b41239062 0x4e613f848e826b))) (q (q (w 0xbda09fc27f0a01 0x157417b41438732 0x53e70e82f6828f 0x9a0a8c27f0305) (w 0x5417b402784fe 0x54e13f8198802b 0xbda0aac20105ed 0x32417b41578582)) (q (w 0x56e6c382f68193 0xbda0aecc2305ed 0x96417b415f830a 0x18603082f682c3) (w 0xbda0bbc36b05ed 0x9fc10b417d98f6 0x60625782f682ff 0xbda04fc09f05ed))))))))) (q (q (q (q (q (q (q (q (w 0x1f417b400d801a 0x44e08982f680fb 0x5ca0c1c61505ed 0x25453c4173800e) (w 0x36c0f4811d030b 0x25408683b50fc2 0x4d46ce40db823a 0x47404a807d0fc2)) (q (w 0x51c413407d82aa 0x3a086c0d1137e 0x264064804301e2 0x1f4083815f04be) (w 0x41c1698120801f 0x28aa03ec1831c96 0x2a204ccd53074e 0x1bc4ab40a98156))) (q (q (w 0x161c1198c0a80df 0x2c6c07340ab8b66 0x1f9467d80a3023e 0xfd411640a3912e) (w 0x1f32078c0e70193 0x41e4748eb11e2a 0x224c3e18c3f1389 0x38442908394823b)) (q (w 0x259c08e82411cf6 0x1dfc2b6810b0226 0x17442a28897063a 0x2874443888b0cd6) (w 0x224444c889306a2 0x11ac2ca801c8227 0x36c3e1810f0146 0xd5c3a887430f2a)))) (q (q (q (w 0x221c2b683370e22 0x225c00b8891063a 0x9b200ec0210142 0x65c14884e509ce) (w 0x744b382411c22 0x1d9c39c81130fca 0x1514216866b03da 0x221c2e8808d1116)) (q (w 0x226444888971126 0x287418e877f111a 0x94050856d06a2 0x3a00ec0170042) (w 0x8400b8025028e 0x10c41c282fa801f 0xb9206dc31d0f46 0xa3c06d86710a1a))) (q (q (w 0x116c16a8595198e 0x1ec23582670512 0x1f4c0f981f10562 0x1d0c18e877f01d2) (w 0x232419b86ff06ae 0x5c483883b11e6 0x28f4039858c81b7 0x318c07e80b90816)) (q (w 0x24085845101b6 0x3c010801d004a 0x243404688e71216 0x47a039c0a1002e) (w 0x114439d80b981e2 0xcdc38883570ea2 0x56417240db8fe2 0x3a40a88011073a))))) (q (q (q (q (w 0x741eb8713089a 0xbc2a888f3001e 0x242c03980c501b6 0x84012808d0012) (w 0x155c3cb4011802e 0x91c71b80ab020e 0xd4450e83370dfe 0x1d40f7808d0142)) (q (w 0x5c01080250022 0x130a039c01d001e 0x40c04c85c10a12 0x233c46888cb1c8a) (w 0x1e8c3bf87e91186 0x28741ab8751063a 0x2eaa04cc24706a2 0xc1c2e981ed05c2))) (q (q (w 0x23bc3fc87071b1e 0x2ae12389191226 0x1704152845712ad 0x1fb42e88d53023e) (w 0x3a612388e911da 0x1c1c6c785d71961 0x2640558c5701d2 0x38d422884db06ee)) (q (w 0x1e8c3ca877f0e26 0x1bfc1ab8751063a 0xd4450e83370d5e 0x1942a74099848e) (w 0x9c0bf802f07ae 0x5441ce84cf02b2 0x7c40e580090132 0x3c008807300ea)))) (q (q (q (w 0x5c012801d011a 0x3e05080210ada 0x4604680a3049d 0x1d4418e879506e2) (w 0x2419b871106ae 0x3a00ec021001e 0x2d840b3402586e2 0x36a032c81917de)) (q (w 0x23448580c5015e 0x240078021004a 0x5740dc4073802e 0x1b403d81ef0133) (w 0x23443fc885701ce 0x2ae48c88ef0fb6 0x102a04fc9db013d 0x255c2c6806d1602))) (q (q (w 0xe741ef829f0c0e 0x9c0f78159099e 0x2bc78f809f00ea 0x23403281fb00e6) (w 0x3c5c1801d004a 0x5c00f83370dfe 0x152007c0a10042 0x1f200ec00f0142)) (q (w 0x23401c82f1023a 0x5c44c8891110e 0x7e00780a1008e 0x3a010c06f0139) (w 0xf4013402585e2 0x40c01287d300fa 0x2fc01c87f108a2 0x2400b88c911e6)))))) (q (q (q (q (q (w 0x7400780a1008e 0x8201ec08d003e 0xf7c1ee829f06f2 0x9c0ac83eb073a) (w 0xcdc37f807d048e 0xf4012803f0072 0x11c00e801f011a 0x3c53b800f0142)) (q (w 0x4b2004c009006e 0x1e5415c82b3073e 0xd3418e89bb0922 0x761d18490801f) (w 0xe1c0da806d0855 0x44400fc23d02b2 0x7d44af832d01f2 0x3d415383370e22))) (q (q (w 0xa9c00f4021869a 0x3d419480f90222 0x7e19b8711065a 0x952012c46b1399) (w 0xcf4049828f00fe 0x1c843ca82b90292 0x137427089ef136e 0x27245a3831d01ea)) (q (w 0x203c3fd8593145e 0x9e40283a31022 0x3a3c23d837104e1 0xe61d180f5053e) (w 0x3440bb81151055 0x604094882a807b 0xf43f384e3113a 0x3cc4cb403f89b6)))) (q (q (q (w 0x11e3e180ff029e 0x3e47d8d59001d 0x3641b8856108a1 0x164c15e802480ab) (w 0x223c44988870f86 0x1960688760804b 0x1f9479282bb110d 0x1f92037c173000e)) (q (w 0x11ec3e8407386e2 0x1d614f82ad1d1e 0xe8c27580bd0881 0x200c0e1833280fb) (w 0x195203fc0091106 0x27627c809b1726 0x1fe41a580e10751 0x27e18e87211036))) (q (q (w 0x206a05ec3f90415 0xdc43ee40bf8676 0x386627815a818b 0x10a01ec1470079) (w 0xaf40de4043996e 0x6040a3804281d3 0x11ec08b8f1e8087 0x2652078c00704e2)) (q (w 0x3460a380d1137e 0x40c0db817d02f5 0x412079c14701f2 0xe8c0b740fd853e) (w 0x2cbc3e841039036 0xe740334105920a 0x70c17887d280cf 0x3043e941079026))))) (q (q (q (q (w 0x492060c8c911fa 0x1fc000410b979e 0x25aa03fc0091006 0x1c2c230873d0b22) (w 0x70c17887da821f 0x73400941139036 0xa7c15e80468027 0x444b88031376)) (q (w 0x1f0a023c0091106 0x11c44382f1094e 0x24441831d0efe 0x224c05088990ba2) (w 0x2122023c0171122 0x22641578891015a 0x220c00b8a11112e 0x224c02380a10012))) (q (q (w 0x3e4514815c808f 0x25607f814f012a 0xc6444384a70f86 0x17440048883063e) (w 0x2b600b88911132 0x1f0c14f823b0309 0x23425388490a8a 0x2b4385888708c2)) (q (w 0xcdc2e8877f0e22 0x1fc0508899063a 0x2444180171122 0x116a056c0471126) (w 0x129c03d846b0b72 0x1c2c03140f984ee 0x28444c884908c2 0x224c02380ad055e)))) (q (q (q (w 0x2441288911106 0x51c0324047802e 0x196046884080c7 0x18a056c2b10661) (w 0x254c0074063818e 0x8440388089005a 0x5c18f831d0e42 0x2d9a007c009008e)) (q (w 0x7cc19640ff811a 0x45e004803c822b 0x11bc5178147007d 0x22ac45388a3022e) (w 0x2418f8001100a 0xf601e8804822f 0x39c27180c9023d 0x114401e87e708de))) (q (q (w 0x1d4408b80c982ae 0x201419b83570e22 0x2418f80011156 0x47621e8a2c822f) (w 0x1184277846d08a1 0x144c290870b0a9e 0x228c44d808d113e 0x22944538047063e)) (q (w 0x5c08b80a1115a 0x16c25a41218012 0x13fc01e81a11c6e 0x11a01ec009022e) (w 0x16e00487e7023a 0x226c5068557021d 0x16c4028157011a 0x22b42e88121007a))))))) (q (q (q (q (q (q (w 0x5c45288a70142 0x206a01ec1170012 0x1ba4423401d803a 0x114434f80e7023e) (w 0x2464021805d0ff2 0x84442588fb01a2 0x1d441d1839f0742 0xd5c24887210e22)) (q (w 0x3c2b6831d066e 0x418f8089003a 0x11c01e80a10012 0x2fc228400f802e) (w 0x14840998531027a 0xc7c27f870b0a9e 0x1c84007803d008e 0xcdc4a5831d0f46))) (q (q (w 0x1f7c06a40438142 0xa2c02287f10fe6 0x10c04f805b8746 0x3c31d831d0f46) (w 0x5c023803d0142 0x148409e80d08087 0x1e8c39084ff0a9e 0x3a43ed405d863a)) (q (w 0x244c3fc82f10696 0xc743d1805a817f 0x11c02e80bf00b7 0x18ec00b80a1007a) (w 0x18ca007c043001e 0x206c46887db05d2 0x28b201ec81b1d8e 0x22b402080438c3a)))) (q (q (q (w 0x9441088351143a 0x284004831d0e42 0x3c023831f002e 0x104508802c8083) (w 0x28418e87210422 0x5c007831f0012 0x10e021889a8083 0x2445388a5115a)) (q (w 0x3c1a88a1d008e 0x2d205fc0a1002e 0x1c2c27f80b59b62 0x13dc3fc83431c6e) (w 0x1c84023828115da 0x2840078041063a 0x26c70340e7817e 0x4e427f834301d3))) (q (q (w 0x244c1d1805b12a6 0x1c8431d804701ce 0x5c0078041063a 0x1f6a007c0bf0142) (w 0x3c82020c90d01f2 0xfba018c0070062 0x2db4124826f0b2a 0x2ec40ef84a51c22)) (q (w 0x28ac2b682b30f5a 0x98c5bf83a30126 0x1fec407881b004e 0x206440288151026) (w 0x11c18f8001061e 0x245a389b7143a 0x5cc18e87950e42 0xbb202dc017001e))))) (q (q (q (q (w 0x23c2a783a50a42 0x17440fe8d0f09fe 0x201444d870b05e2 0xb3c0b988a5115a) (w 0xc1427f8130811f 0x148418482e10a9e 0x11417687ad035e 0x44c08383a30ba2)) (q (w 0x18ec1678071011e 0x245a389b700b6 0x3c0038047063e 0x254047c0170142) (w 0x25600b83370e22 0xacc15e81c703bd 0x1143028b7f0126 0x1c840d080d10746))) (q (q (w 0x23c09d87a30f2a 0x1c4004831f0112 0xc7408b802d008e 0x24e00b80a1001e) (w 0x2fe3ed81c50ff1 0x35c20785210291 0xe8c0228a6d1e42 0x1c0498095017e)) (q (w 0x1c4004831f0112 0x1e8c08b802d008e 0x5c050800f063a 0x18e031850a805b) (w 0x45c044802d012a 0x3c00b831f0012 0x215a016c08f0142 0x11843e28a31014e)))) (q (q (q (w 0x23444f870b05e2 0xd5c3bf87431136 0x229c45288ad063a 0x5c050800f0012) (w 0x13fc0744093805a 0x39e178802c814f 0x2b0a074cbaf1bd5 0x40417d80e90c46)) (q (w 0x153c29080d10746 0x3e63d1872109fe 0xc142e882e10435 0x1c439080e90c0a) (w 0xc743d183a3008a 0xd2c51887f081d3 0x1c2c23080e9079a 0x39c07c80bf01e6))) (q (q (w 0x18ec04780470012 0xc743bf8093005a 0x5c050800f02e6 0xd2c05387f281cf) (w 0x39c03180950686 0x24c016808f001e 0x287402188a6805b 0x229405088ad06a2)) (q (w 0x5c01680470012 0xc1406683748087 0x1154024829304e6 0x1a9c34f876903da) (w 0x255c5b4801b03e2 0xe8447d8ecb1596 0x9943028deb073e 0x1c840238009055e)))))) (q (q (q (q (q (w 0xcdc37f8013063a 0x10c01680170142 0xa4c08881148037 0x2fa437281ed0096) (w 0x8426782a1054e 0xe8c1908c5712ba 0x244c4838e951222 0x16c044801b11ea)) (q (w 0x1c44023831f0012 0xcdc37f80130d5e 0x5c00781730142 0x1fc2024c043005a) (w 0xbc45e780bf0642 0xabc00d83430696 0x5c00780a1008e 0x3e0248043005a))) (q (q (w 0x241c19082f1144d 0x284024800f1226 0x5c023802d0086 0x6e01187e4801f) (w 0x48a016c0d1017d 0x11b2002c2c7000a 0x222c228804388c2 0x23406c8e8f110e)) (q (w 0x224418f89bb053e 0x3c0048883002e 0x11c53b8896808f 0xd72023c88f001e) (w 0x28418f80090002 0x201404680188093 0x27a025c0170012 0x2341ea405b86e2)))) (q (q (q (w 0xa2c4a982fd02c6 0x1c84007805b0746 0x11c02580a1063a 0x26c2c08ce480b7) (w 0xa7c1a184ff013a 0xa2c27589530fba 0x12c024805b1036 0x11c050831d0e42)) (q (w 0xfc229404b801e 0x3640a3889b08a2 0x228c007831f00aa 0x29dc455403f8012) (w 0xfe0078009007e 0x118423d80ab08a1 0x3a3c068808d01b2 0xc7c48c8003053e))) (q (q (w 0xd5c3a183370e22 0xfc00b80a1121a 0x29dc007804b008e 0xdc43fb4003801e) (w 0x1fa2044c00f00b7 0x1fc43f6846108da 0x23400284510fde 0xd0c044810b00ba)) (q (w 0xa2c2758953053e 0x12c01f800306d2 0xc74390800f063e 0xe02380170142) (w 0x227c5278d690185 0x369c05d847b0106 0x10ac14f806d1136 0x229445182471596))))) (q (q (q (q (w 0x1bfc0078009000b 0xc0238017066e 0x2fa404088d08097 0x3b44af839f05c6) (w 0x246456581f50856 0x91c42588fb120a 0xda4145808880bb 0x24128805d0103)) (q (w 0x1bfc18e8721063e 0x5c05083370e22 0xe0258003008e 0xc023ca77001d) (w 0xf2c1e6801e8007 0x23ec4828acb03ea 0x29dc000404b82e6 0x3c004803f100a))) (q (q (w 0xc3c01c881a807f 0x28418f80090002 0xc03f803f001e 0x1ba01cc00f14ee) (w 0x3c001888f06e2 0xd623d803480bb 0x12a40a5402d805a 0x3cc2a783051bee)) (q (w 0x298c23a837100d6 0xc7c1b8846f1d1e 0x2822035c173000e 0x1ac14f860506e2) (w 0x2402e831d0e42 0xc01f8039005a 0x222a01cc00f0142 0x223c443870b0086)))) (q (q (q (w 0xe201fc1731122 0x31201cc00f14ee 0x440c88110312 0x5cc19b8711001e) (w 0x29dc00480030072 0x144414043801e 0xcdc37f800f0012 0x82002c039002e)) (q (w 0x23cc486890b0746 0xf34022801e8043 0x840258acb0746 0xc8200fc17303ea) (w 0x7c47e890500ea 0xcdc37f831d0f46 0x284007800500ba 0x10c01c8003002e))) (q (q (w 0x3244554003808e 0x1c440008003100a 0x241ab8751066e 0x1244014005863e) (w 0x4200fc0090002 0x1e54001831f021a 0x1d4419b8711063a 0x1400f800f06ae)) (q (w 0x50423080aa8023 0xd4057845106e2 0xd5c3a183370e22 0x2418e872104a2) (w 0x5c0508b83063e 0x1400f800f011a 0x1c84040401f8006 0x7c0088005063a)))))))) (q (q (q (q (q (w 0xb8c6d381648023 0x1aac230847b0932 0xdc40a083f308a2 0x227c3de80d900aa) (w 0x22845c1889b011a 0x1d0c00188831052 0x284004800f06ae 0x7e008831f002e)) (q (w 0x225c4dd88b101f9 0x44007831d0e42 0x11ec0a04021803e 0x1f448c88b10fb6) (w 0x4400f8b830042 0xc743908003063e 0x4600b80a1001e 0x3c001837101e1))) (q (q (w 0x1ca00fc0050022 0x8600480350046 0x1c18f837101b5 0x5ac0a14023869a) (w 0xb7c0f78c1b043e 0xcb46fb84b10952 0x384079854f060a 0x11c4531837117de)) (q (w 0x1c18f80351d1e 0x181414f8b8302e6 0xb41a6831d0e42 0x4400287110042) (w 0x5c050800f066e 0x16a00fc01f0006 0x7c01a87d9038a 0x16008800f000a)))) (q (q (q (w 0xcdc388834f0171 0x1f9c27183570ea2 0x2400188ab06e2 0x7e0088173001e) (w 0x1e5400183710145 0x1d4419b8711063a 0x440b9800f06ae 0x50423d80be8043)) (q (w 0x28400b8b8306e2 0x3c001801f0022 0x34c1228164805b 0x133c1d787cd18ae) (w 0x1eec24c808d048e 0x11ec53180230f92 0xa7c1568e8f08c2 0xb41d18605008a))) (q (q (w 0x1e8c390834d0042 0x1d0c19b86af063a 0x14008817306ae 0x3c00b8003003e) (w 0x3a3c23d87d88023 0x242c190829f055a 0x7c00888971232 0x3c00b80a1000a)) (q (w 0x39d428c881c800b 0xc0508017000a 0x7143f84003801e 0x2ebc27540058fa6) (w 0x24191400f921a 0x7e08d80fa8023 0x3a2c3ec82ad0511 0x8e06e881a8043))))) (q (q (q (q (w 0xb600480011a31 0x13dc37f839f0529 0xd61578337143e 0x146a01bc003006d) (w 0x226c1d5889f085a 0x8e407d40398012 0x10e097806d1982 0x8c403b809703ad)) (q (w 0x2ec4954047861a 0x369c56b4049913e 0x226c44181950472 0x12e001800910d6) (w 0x221c44786870f85 0x1dc3b04055912e 0x16606380591512 0x15446ae83f1024d))) (q (q (w 0x14c40b880d714ea 0x5d4017819e80b7 0x19f451f8a2e80bb 0x1c4c0ee8e371032) (w 0x164c4f78dfb0f72 0x2014404881506c2 0x1ae00480011032 0x1f1445280790071)) (q (w 0xe600488051136 0x224415e80790781 0x200c443888b0f86 0x1f245f188c880df) (w 0x1d64026805e80e7 0x1f4c0b18219085a 0xe8c3dc87cd0f9e 0x204c0348720809b)))) (q (q (q (w 0x13415e8be3173a 0x11fc01c806f00e6 0x2afc57e803d09b2 0x13bc017805d0142) (w 0xbe01b808d002e 0x6600480191009 0x35201cc2f100d5 0x1c406781370f9e)) (q (w 0xe4058800f0206 0x1ddc39480190142 0x7741b083370e82 0x18ec0468009005e) (w 0x722007c06b002e 0x1ac00788cb05e2 0x354482400f811a 0x18ec00b88fd0142))) (w 0x223c41b88f10002 0x3c40888ff1146 0xf8012 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,1523767),(2,8633760852811381743649),(3,1761313),(4,1581242),(5,127005874454574),(6,579425761341856577560853463086),(7,1080990366889656352),(8,1053944571681431595),(9,1360219033223684131),(10,69822255308809562912833566),(11,235),(13,7084387477407706595361),(14,76168156099615345355259934),(15,8782736492495998068878204916203534),(16,6125901789291313301483967928983566),(17,41875712501556524518764036804309377054),(18,4868347813514835996018571812995104),(19,337598327185063642823944980567627525455902),(22,136355213951134),(24,9335169525956218060833),(25,12214255649),(26,18777414493849164253753330968952061984),(27,1523894),(29,579425459663930101850737999919),(31,75264266383184935740981281),(32,500951145502357131265859124032465132855343),(33,589408940708132455269169631046740662935584),(34,208915598712892),(35,8523220008206863581230),(36,69521278272991878369992751),(37,594267439774141162841117818927),(39,8523219946076536823834),(41,187),(42,911198830801196011944092901434),(44,8855229880185138315310),(45,1080984319374385296),(48,61057284817148273964965934),(49,72541415890073113474744353),(50,1053929179525505054),(51,1139542662824730685),(65,16175038609),(66,648596970684858415),(67,127005875298350),(69,170161290326072809671462780159445197668385),(70,219),(72,4464621016031213133857),(75,87420772114478),(76,8633913987296897646638),(80,253),(82,202317723639856),(84,91277847348960285098778641),(86,91278068826993755846729745),(87,16175022295),(89,138554639351832),(90,9187559531379208683664),(91,1058437182568620078),(94,792357792782234157216927440928),(95,9297843639466133561377),(96,70730646598310188976627726),(99,131952066846832),(101,500916249596007452945182747851300016693282),(103,623994323835492674097961066583),(107,131956160954512),(111,7084265876919165648942),(113,7305734899341093560366),(114,8486326520059243135023),(117,9187518997881440100524),(119,6789226065277897228334),(122,35738154893360),(127,1080966172666748955),(129,53174231592886008263242832647150632990),(130,623991298347630755792403521568),(132,1035928530280669231),(140,9187518997881305767982),(156,8855085709465080946720),(159,8855085709464812511264),(160,1704136),(162,10604216350),(163,10671448110),(164,2535600816101810032318700593831970),(166,72544182757539843632652302),(167,87421510361134),(169,91280983579209279060885518),(174,8633913987296629211182),(176,1040432129908039726),(180,9150422813657874776121),(185,704545),(188,129208120033446),(190,87421241843758),(197,481917599077490714),(202,100615985438784),(222,35737886392352),(238,14362820694),(241,95117554827398),(254,864778000075456545),(284,1080969473349263407),(297,4237642536536581450522740695024043160871764002),(305,792357794553666578273781809182),(307,62129386946608),(320,4612194960923368480800),(351,5387097863744825712655),(353,1080943082922696719),(356,1441187618913452080),(376,2039953),(377,12322933991431280402446),(383,9150409306712719835270),(398,413),(402,9297875165764312334382),(411,432),(424,416),(427,428),(432,424),(435,4868357718850088809737473149550624),(440,1974425),(442,32438948806682),(447,1040432681274490926),(448,1044962120432017454),(452,13577312602188029493265),(456,321),(457,13872496542762007986201),(459,1121520566660423861),(492,11806208971939372072977),(502,508963937799495697),(512,827018908129600988872463540271),(516,34156139261156903793131568),(558,1504246261309030414),(566,3948067152569081397327),(582,8855301933380122583070),(584,35738154893344),(597,9297870661063897899023),(601,14020088509751939129436),(614,14564253847),(615,481918149437284378),(629,562985691509030944),(635,508942495779250208),(645,8855121781696299016225),(663,7708226811039945284971416212938800),(687,15705358563),(709,8855491084563197567006),(724,1080990361923018823),(770,11806479192865622130736),(830,9150296712868308394014),(854,3514655),(862,2072792),(895,3547439),(901,2040016),(906,2580783),(928,3481935),(929,3514703),(932,1035908187906162790),(944,1080944184179867760),(946,1053922586415644778),(955,3481963),(1045,864771402066083904),(1046,80273610948686),(1050,981864992377716826),(1062,1135006073687965820),(1067,12322906976431257542670),(1130,16711606425),(1135,16979796113),(1173,12885770304),(1190,309519165923712734181814820878),(1193,11806479192865622130720),(1195,11142315338119512449038),(1197,30225137972940911122120722),(1198,562985691509047338),(1200,96718677547955175890878481),(1223,1072111691360620170398830813226),(1226,1134987379708313724),(1232,3481903),(1243,3416445),(1250,4612194984014454849553),(1271,3481969),(1291,828762947421618314),(1295,508942496047685664),(1307,96722588789153246367678496),(1314,16711885004),(1320,8523224525001234538639),(1339,2040049),(1410,120956950577291),(1414,8117522242974715674764),(1433,100615985414279),(1444,8117522258919379107980),(1465,2072784),(1468,3506368),(1473,1135039612953878729),(1489,100615985504398),(1490,9150666051479267647654),(1511,16711614617),(1527,1810632),(1538,12214829110),(1576,8523224525001234464906),(1580,130872086713497819736834095),(1581,10671472779),(1603,1072111691360831840131811246127),(1628,13758857364),(1629,7932924197847889428614),(1666,10604068894),(1668,120407194738827),(1671,131955691233424),(1701,12282224787),(1708,9298276032309361516649),(1710,100615985512601),(1747,864770297587687439),(1752,136903225057464),(1781,792357796103220073476047437872),(1810,10671497355),(1862,91282533294843413626478606),(1867,708177872841491411418101317646),(1915,100615985438855),(1918,120408805466259),(1923,1116971880478531599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x51c06f8b331055 0x4ac0be40199a96 0x352c0a382ff005f 0x3c01ec0370073) (w 0x18ec1b38c04809b 0x13400b80030012 0x1d84259899480bb 0x193c07186230eca)) (q (w 0x105420e841f0a42 0x29141f980d70d7a 0x124407b839d1972 0x3bc687834306de) (w 0xbc400c81470e16 0x1e8c00b80091a96 0x157c1cb800f063a 0x13402e808d002e))) (q (q (w 0x1d2423681dc8033 0x1d9465d8835105a 0x51c3858461005e 0x15cc179404d9a96) (w 0x3bdc415405d82a6 0x1f1202fcefd1a12 0x22ac2c9805f07da 0x24453889b1146)) (q (w 0x5a403d801e80bf 0x15401287c30f12 0x3c4498897110e 0x2400c8239006e) (w 0x369c02e83ec804b 0x12444d405d8f8a 0xbfa024c0091106 0x3bdc08480699c4a)))) (q (q (q (w 0x6401b800f00d7 0x41406780ca80df 0x6ea038c36113de 0x2409783370086) (w 0xdc00c800f01ca 0x10040508070801f 0x26843a080a50026 0xd8450f84f713de)) (q (w 0x9414080090472 0x3e00781dd0032 0x53427586591225 0x9644980138586) (w 0x1240378239001e 0x3e04680190012 0x174451404385e2 0x17600488a71136))) (q (q (w 0x11345a4831b0ca1 0xfcc5f785911972 0x11846878db104ce 0x8e4037c70b179e) (w 0xe7409f83430012 0x26843a0805d0272 0x64007804306c2 0x10c11c805d004a)) (q (w 0x241b089a10e82 0xd0c00e400f8032 0x200c00780a1002a 0x40018801100a) (w 0xe4408140198012 0x200c40280a10032 0x6601e80090002 0x226444882bd1389))))) (q (q (q (q (w 0x3a5a00ec8870f86 0x741d188d10956 0xbc40508017011a 0xc743568721146e) (w 0x6401b800b06ae 0x3fc0274025801e 0x9440a8037001e 0x1954266837e804b)) (q (w 0x6f42c883430702 0x221c3e182bd0712 0xf61b089ef0016 0x5c0b083250131) (w 0xbc401e83a30142 0x6418e8721146e 0xdc0058087004a 0x53c16e403d801e))) (q (q (w 0x2dc0ae800d00c2 0x4bc3b08119012e 0x31c02c80470256 0x9401b8087007a) (w 0x3600780090032 0x15b401a82471a09 0x200c402880f0ff6 0x6600480010006)) (q (w 0x6543e280ad1255 0x6401b83611342 0x226c441800f001a 0x29445d140258012) (w 0x14ec02040359aba 0x1b400b819b1d1a 0x316c02b80511c4a 0x5a41408d4b18a2)))) (q (q (q (w 0xd0c4f789a1006a 0x13dc1b08743073a 0x640048b79143e 0x941578037001e) (w 0x8e4009400f801a 0x4e4498009114e 0x6677b8e250ec1 0x3c40a80c70026)) (q (w 0xdc00680090002 0x2b417887c4801f 0x220c44d8017114a 0x3c1b089a10012) (w 0xbc40374025801a 0x287c27b839d0686 0x340078025055e 0x941788012804b))) (q (q (w 0x12a006c00d001e 0x1f1444f88a508d6 0x94a007c0091136 0x26dc39083cd0a46) (w 0x9c1d1814913de 0xd841a8831d0122 0x5cc050881b0116 0x203c3fd88031032)) (q (w 0x44088809100a 0x16f2009c00d0012 0x2e942c5855700ca 0x21c05080151036) (w 0x204c00180331012 0x400683610eee 0x19c13140158012 0x1c84402867d0592)))))) (q (q (q (q (q (w 0x960048001063a 0x98c2c583a30a5d 0xabc01288df1036 0x27bc4db8721002a) (w 0xb41b08351063a 0x440288031032 0x512009c0130012 0x1ee40168813138a)) (q (w 0x44048013091a 0xcc01c80138012 0x12200ac003001a 0x34001803300be) (w 0x340358032804b 0x9e00980150006 0x242c3f8835b1bd5 0x23441f687da805b))) (q (q (w 0x1c8402a86051ab2 0xf61b0831d13de 0x2e8c62c806d0181 0x91c00240418236) (w 0xd0c1e48041131e 0x28400e803d066e 0x5411c8025002e 0x4c0b98009004e)) (q (w 0x56001800d0066 0xb2012cd4b00d1 0x3d43908343190e 0x92013c31d066e) (w 0xcc00980259dee 0xdd2016c003001a 0x4600488830022 0x741d1818b1219)))) (q (q (q (w 0xb7c00880a101ea 0x834015834102f2 0x56402b80850686 0x46c6ae8ba3006a) (w 0x4c00a80390472 0xb400680030066 0x16c00740118012 0xc0068033002e)) (q (w 0x741d18026802b 0xc405f80170012 0xe411c8011002a 0xcc0048013005a) (w 0x62008c003001a 0x240008815018e 0x4e001800d0066 0x18142308b731225))) (q (q (w 0x1d04390834308ba 0xa41b0831d067e 0x35745d180570ec2 0x142c16182390236) (w 0x5cc2d4801300c6 0x31c4658893114e 0xcc0048001102a 0x532009c003001a)) (q (w 0x1d84106802b02f2 0x8e46ae8ba300ae 0x94031850b0586 0x224c40a80c70026) (w 0x240008011114e 0x46001800d0066 0x1c2c27f836f0169 0xcc008800903fa))))) (q (q (q (q (w 0x441788003001a 0x6617880108027 0x1134586816d142d 0x23546d8847d17de) (w 0x763858d0f1a96 0x132014c50b114d 0x1744204402b802e 0xfc05f80050746)) (q (w 0x1c2c23080a1001e 0xac11c801d0686 0x4c02d88d50052 0xc00680330022) (w 0x6a007c0090032 0x5c007401b8012 0x51c0f180ea801f 0x2534426402b805e))) (q (q (w 0xb60f182bf0142 0x1b429d894d017d 0xe3a017cc5b160a 0x1b416f89570e2a) (w 0x6dc0dd834102b2 0xbc016812b041a 0x8e400a8005048e 0x3dc00780170056)) (q (w 0x343c00e836d06c6 0x1c6a5870b08c2 0x235400d80090052 0xc01980110026) (w 0xdc4003c00d0032 0x200c4a98144801b 0x19f41c88009100a 0x240008805001a)))) (q (q (q (w 0x11ec29d8022801f 0x1c00681fd0106 0x3c0b988051006 0x21aa000c0090002) (w 0x2e00180090016 0x60038a770001 0x244558f070041 0x3e004803a801b)) (q (w 0x463e1816907b1 0x4e18e87210179 0xd6c05989610f6d 0x4e18e87210026) (w 0x4403d82ad003d 0x200ac8870f86 0x2840094019804a 0x2bc007800d0022))) (q (q (w 0x1c841b880390032 0x5c19b86ff063a 0xdc000808d000e 0x5042308856801f) (w 0x22946d38b790e86 0x226c0ca800b113e 0x2845c1808d0012 0x3c0038037002e)) (q (w 0x4c006400b8002 0xcdc39086ff002a 0xdc401c8019063a 0x1c01b80170142) (w 0x215a005c00b0002 0xcdc3a186ff0152 0x22943e28da716f2 0x3e004889b113e))))))) (q (q (w 0x256c3db86270725 0xf3415382a1055a 0x114267802701a6 0x1e8c37f800d12ba) (w 0x2418e83370f2a 0x91c001803302e6 0x6c05f83a3000a 0x6400d800f0142)) (w 0x5c04683710072 0xc00580330002 0x14c0038a77000e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h55 h57 h59 h78 h80 h97 h103 h112 h114 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3964,(R u1 Z9 1),(R u1 Z9 1)⟩,Z950,Z1769,Z2897⟩,⟨⟨Z316,Z4049,Z316,Z316⟩,Z1130,Z2065,(R u125 Z3212 125)⟩,⟨⟨Z521,(R Z4155 u57 57),Z521,Z521⟩,(R u18 Z1290 18),Z2269,Z3553⟩,⟨Z660,Z1447,Z2630,Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),(R u98 Z1839 98),(R Z2962 u123 123)⟩,⟨⟨(R Z351 u103 103),Z4071,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1184,(R u34 Z2128 34),Z3324⟩,⟨Z547,Z1343,Z2329,Z3614⟩,⟨Z724,Z1502,Z2680,Z3868⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4010,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1027,(R u34 Z1917 34),(R Z3093 u59 59)⟩,⟨⟨(R Z403 u80 80),(R Z4103 u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1211,(R Z2191 u59 59),Z3424⟩,⟨Z589,(R (R Z1393 u95 95) u123 123),(R u63 Z2398 63),Z3684⟩,⟨Z783,(R u78 Z1545 78),(R (R Z2724 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨Z244,Z4030,Z244,Z244⟩,Z1076,Z2011,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1236,Z2231,Z3491⟩,⟨Z633,Z1423,(R (R Z2538 u97 97) u114 114),Z3763⟩,⟨(R u82 Z901 82),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2781,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3969 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,Z1792,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z320,Z4054,Z320,Z320⟩,(R (R Z1153 u31 31) u55 55),Z2091,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z528,(R Z4159 u57 57),Z528,Z528⟩,(R u18 Z1303 18),Z2281,Z3572⟩,⟨(R u78 Z705 78),(R (R Z1469 u31 31) u61 61),(R Z2643 u119 119),Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3987,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),Z1854,(R Z2989 u57 57)⟩,⟨⟨Z362,(R Z4076 u57 57),Z362,Z362⟩,Z1188,(R u98 Z2145 98),Z3333⟩,⟨Z554,(R (R Z1363 u31 31) u59 59),(R (R Z2355 u14 14) u48 48),Z3619⟩,⟨Z735,Z1513,Z2691,Z3880⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4014,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1043,(R u98 Z1942 98),Z3112⟩,⟨⟨(R u1 Z411 1),(R Z4109 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1215,Z2198,Z3449⟩,⟨Z601,Z1399,(R u112 Z2472 112),Z3699⟩,⟨(R (R Z801 u14 14) u48 48),Z1618,(R u125 Z2735 125),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4034,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u18 Z1089 18),Z2018,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,Z1262,(R u112 Z2250 112),Z3498⟩,⟨(R Z643 u14 14),Z1427,(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1669 1) 34),Z2795,(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3975,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z965,(R u34 Z1802 34),(R Z2911 u128 128)⟩,⟨⟨Z331,Z4060,Z331,Z331⟩,Z1161,(R Z2111 u97 97),(R u63 Z3269 63)⟩,⟨⟨Z532,Z4163,Z532,Z532⟩,(R u82 Z1325 82),(R Z2297 u61 61),Z3579⟩,⟨(R u78 Z716 78),(R u125 Z1480 125),Z2647,Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),Z1868,Z2995⟩,⟨⟨Z383,Z4081,Z383,Z383⟩,Z1192,(R u98 Z2158 98),Z3341⟩,⟨Z558,Z1369,(R u112 (R u78 Z2359 78) 112),Z3637⟩,⟨(R Z750 u31 31),Z1528,(R Z2697 u114 114),Z3884⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4018,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1052,(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4113 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1222,(R (R Z2217 u111 111) u123 123),Z3464⟩,⟨(R Z613 u80 80),Z1406,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1629 u31 31),Z2755,Z3912⟩⟩,⟨⟨⟨Z304,Z4039,Z304,Z304⟩,(R u82 Z1108 82),(R u112 Z2051 112),Z3197⟩,⟨⟨(R u78 Z491 78),Z4141,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1273,(R u112 Z2256 112),Z3517⟩,⟨(R u78 Z648 78),Z1432,Z2598,Z3800⟩,⟨Z922,(R u98 Z1739 98),(R Z2805 u114 114),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3979,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z971 18),(R u98 Z1828 98),(R u125 Z2955 125)⟩,⟨⟨Z343,Z4064,Z343,Z343⟩,(R (R Z1179 u95 95) u119 119),Z2117,Z3318⟩,⟨⟨Z543,Z4167,Z543,Z543⟩,(R u82 Z1332 82),(R u125 Z2308 125),Z3595⟩,⟨(R (R u78 Z720 78) u80 80),(R u125 Z1493 125),Z2670,Z3860⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4006,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1012 82),(R u34 Z1906 34),(R Z3016 u114 114)⟩,⟨⟨Z392,Z4095,Z392,Z392⟩,Z1200,Z2170,Z3397⟩,⟨Z563,(R Z1388 u95 95),(R u112 (R u78 Z2370 78) 112),Z3649⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1539,Z2710,Z3897⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4024,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1065,(R Z1979 u55 55),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1228,(R (R Z2222 u111 111) u123 123),Z3471⟩,⟨Z618,Z1412,(R Z2512 u57 57),Z3739⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1653 u80 80) u95 95),Z2767,Z3916⟩⟩,⟨⟨⟨Z309,Z4045,Z309,Z309⟩,(R u82 Z1115 82),Z2056,(R Z3201 u61 61)⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,Z1283,Z2265,Z3539⟩,⟨Z656,Z1438,(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨Z938,Z1752,(R Z2880 u55 55),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3965,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,Z1770,Z2898⟩,⟨⟨Z317,Z4050,Z317,Z317⟩,Z1132,Z2077,Z3220⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,(R u18 Z1293 18),Z2273,Z3559⟩,⟨Z670,Z1453,Z2636,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z982 18),(R u98 Z1840 98),Z2965⟩,⟨⟨(R Z352 u103 103),Z4073,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1185,(R u34 Z2131 34),Z3325⟩,⟨Z548,Z1344,Z2335,Z3615⟩,⟨Z725,Z1504,Z2681,Z3873⟩⟩,⟨⟨⟨Z194,(R Z4011 u57 57),Z194,Z194⟩,Z1032,(R u34 Z1922 34),(R Z3094 u59 59)⟩,⟨⟨(R Z404 u80 80),(R Z4104 u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1212,(R Z2193 u59 59),Z3432⟩,⟨Z590,Z1394,(R u63 Z2399 63),Z3686⟩,⟨Z785,Z1548,(R (R Z2726 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u78 Z275 78),(R Z4031 u57 57),(R u78 Z275 78),(R u78 Z275 78)⟩,(R u18 Z1081 18),Z2014,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u65 Z447 65),Z4125,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1247,Z2233,Z3493⟩,⟨Z634,Z1424,(R (R Z2539 u97 97) u114 114),Z3765⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1663 1) 34),Z2783,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3970,(R u65 Z28 65),(R u65 Z28 65)⟩,Z962,(R (R Z1794 u97 97) u103 103),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z323,Z4055,Z323,Z323⟩,(R (R Z1154 u31 31) u55 55),Z2093,(R u63 Z3265 63)⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,(R u18 Z1305 18),Z2283,Z3574⟩,⟨(R u78 Z706 78),(R (R Z1470 u31 31) u61 61),(R Z2644 u123 123),Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3988,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),Z1855,(R Z2990 u57 57)⟩,⟨⟨Z373,Z4077,Z373,Z373⟩,Z1189,(R u98 Z2148 98),Z3335⟩,⟨Z555,(R (R Z1364 u31 31) u59 59),(R u112 Z2356 112),Z3620⟩,⟨(R Z747 u31 31),Z1515,Z2692,Z3881⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4015,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1044,(R u98 Z1943 98),Z3113⟩,⟨⟨(R u1 Z414 1),(R Z4110 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1216,Z2200,Z3460⟩,⟨Z606,Z1400,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3703⟩,⟨(R u18 (R u1 Z833 1) 18),Z1620,(R u125 Z2744 125),Z3907⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4035,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),Z2021,(R u125 Z3175 125)⟩,⟨⟨(R (R Z484 u2 2) u14 14),(R Z4130 u57 57),(R (R Z484 u2 2) u14 14),(R (R Z484 u2 2) u14 14)⟩,Z1264,Z2253,Z3500⟩,⟨(R u78 Z645 78),Z1428,(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u82 Z910 82),(R u34 (R Z1729 u2 2) 34),(R Z2801 u114 114),Z3929⟩⟩⟩,⟨⟨⟨⟨Z88,Z3976,Z88,Z88⟩,Z966,(R u34 Z1811 34),(R u125 Z2943 125)⟩,⟨⟨Z332,Z4061,Z332,Z332⟩,(R Z1176 u95 95),(R Z2112 u97 97),(R u63 Z3271 63)⟩,⟨⟨Z536,Z4164,Z536,Z536⟩,(R u82 Z1328 82),(R Z2299 u61 61),Z3589⟩,⟨(R u78 Z717 78),(R u125 Z1482 125),Z2652,Z3854⟩⟩,⟨⟨⟨Z139,Z3997,Z139,Z139⟩,(R u82 Z1009 82),Z1887,Z3003⟩,⟨⟨Z385,Z4083,Z385,Z385⟩,Z1197,(R u98 Z2160 98),Z3352⟩,⟨Z560,Z1370,(R u112 Z2367 112),Z3639⟩,⟨Z761,(R u78 Z1529 78),(R Z2699 u114 114),Z3885⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4019,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1053,Z1962,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4114,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1223,(R Z2218 u111 111),Z3465⟩,⟨(R Z614 u80 80),Z1407,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3733⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1630 u31 31),Z2757,Z3913⟩⟩,⟨⟨⟨Z306,Z4040,Z306,Z306⟩,(R u82 Z1109 82),(R u112 Z2052 112),(R Z3198 u61 61)⟩,⟨⟨(R u78 Z497 78),Z4143,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1274,Z2258,Z3525⟩,⟨(R u78 Z650 78),Z1433,Z2604,Z3801⟩,⟨Z934,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2859,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3980,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),(R u98 Z1836 98),(R u125 Z2956 125)⟩,⟨⟨(R Z348 u103 103),(R Z4067 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),Z3319⟩,⟨Z544,(R u82 Z1334 82),Z2309,Z3596⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1494 u95 95),Z2671,Z3861⟩⟩,⟨⟨⟨Z184,Z4007,Z184,Z184⟩,Z1023,(R u34 Z1910 34),Z3071⟩,⟨⟨Z395,(R Z4097 u57 57),Z395,Z395⟩,Z1201,Z2172,Z3412⟩,⟨Z565,(R (R Z1389 u95 95) u123 123),(R u112 (R u78 Z2371 78) 112),Z3680⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u78 Z1540 78),Z2719,Z3898⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4026,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1070,(R Z1982 u55 55),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,Z2223,Z3473⟩,⟨Z630,Z1413,(R Z2513 u57 57),Z3741⟩,⟨(R u18 Z890 18),(R (R Z1654 u95 95) u128 128),Z2768,Z3917⟩⟩,⟨⟨⟨Z310,Z4046,Z310,Z310⟩,(R u82 Z1119 82),(R u112 Z2057 112),(R u125 Z3209 125)⟩,⟨⟨Z513,Z4151,Z513,Z513⟩,Z1285,(R u112 Z2266 112),Z3540⟩,⟨Z657,Z1439,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨Z940,Z1754,(R Z2881 u55 55),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3966,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,Z1780,Z2901⟩,⟨⟨Z318,Z4051,Z318,Z318⟩,Z1135,(R Z2088 u57 57),(R Z3229 u128 128)⟩,⟨⟨Z524,Z4157,Z524,Z524⟩,(R u18 Z1297 18),Z2276,Z3560⟩,⟨(R u78 Z703 78),Z1455,(R (R Z2641 u119 119) u123 123),Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3985,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),(R u98 Z1841 98),Z2977⟩,⟨⟨Z353,Z4074,Z353,Z353⟩,Z1186,(R u34 Z2134 34),Z3327⟩,⟨Z550,Z1349,Z2337,Z3617⟩,⟨Z726,Z1507,Z2682,Z3874⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4012 u57 57),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1037,(R u98 Z1932 98),(R Z3096 u59 59)⟩,⟨⟨(R Z405 u80 80),(R Z4106 u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1213,(R Z2195 u59 59),Z3437⟩,⟨Z594,Z1395,(R u63 Z2401 63),Z3688⟩,⟨Z794,Z1606,(R u125 Z2731 125),Z3903⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4032,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u18 Z1083 18),Z2015,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u65 Z449 65),Z4127,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1259 u57 57),Z2239,Z3495⟩,⟨Z637,Z1425,(R u34 (R u18 Z2551 18) 34),Z3771⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1666 1) 34),Z2793,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3971,(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,(R (R Z1795 u97 97) u103 103),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z328,Z4057,Z328,Z328⟩,(R (R Z1155 u31 31) u55 55),Z2102,(R u63 Z3266 63)⟩,⟨⟨Z530,Z4161,Z530,Z530⟩,(R u82 Z1316 82),Z2285,Z3575⟩,⟨(R u78 Z707 78),(R (R Z1471 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3994 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z1866,Z2992⟩,⟨⟨Z378,Z4078,Z378,Z378⟩,Z1190,(R u98 Z2154 98),Z3337⟩,⟨Z556,(R (R Z1366 u31 31) u59 59),(R u112 Z2357 112),Z3632⟩,⟨(R Z748 u31 31),(R Z1525 u14 14),Z2693,Z3882⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4016,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1046,(R u98 Z1944 98),Z3117⟩,⟨⟨(R u1 Z417 1),(R (R Z4111 u57 57) u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1217,Z2205,Z3462⟩,⟨Z607,Z1401,(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),Z1623,(R Z2749 u119 119),Z3908⟩⟩,⟨⟨⟨Z300,Z4036,Z300,Z300⟩,(R u82 Z1103 82),Z2027,Z3177⟩,⟨⟨(R u78 Z486 78),Z4131,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1265,(R u112 Z2254 112),Z3505⟩,⟨(R u78 Z646 78),Z1429,Z2594,Z3789⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1735 98),(R Z2802 u114 114),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3977,(R u1 Z89 1),(R u1 Z89 1)⟩,Z967,(R u98 Z1826 98),(R u125 Z2944 125)⟩,⟨⟨Z334,(R Z4062 u57 57),Z334,Z334⟩,(R (R Z1177 u95 95) u119 119),(R Z2114 u97 97),(R u63 Z3273 63)⟩,⟨⟨Z539,(R Z4165 u57 57),Z539,Z539⟩,(R u82 Z1329 82),(R Z2300 u61 61),Z3591⟩,⟨(R (R u78 Z718 78) u80 80),(R u125 Z1491 125),Z2664,Z3858⟩⟩,⟨⟨⟨Z146,Z3998,Z146,Z146⟩,(R u82 Z1010 82),(R (R Z1900 u97 97) u103 103),Z3004⟩,⟨⟨Z386,Z4091,Z386,Z386⟩,Z1198,(R u98 Z2161 98),Z3353⟩,⟨Z561,Z1375,(R u112 (R u78 Z2368 78) 112),Z3641⟩,⟨(R (R Z772 u80 80) u111 111),Z1530,Z2700,Z3886⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4022 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1063,Z1965,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4116,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1225,(R (R Z2219 u111 111) u123 123),Z3467⟩,⟨(R Z616 u80 80),Z1410,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3735⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1631 u31 31),Z2761,Z3914⟩⟩,⟨⟨⟨Z307,Z4042,Z307,Z307⟩,(R u82 Z1113 82),(R u112 Z2054 112),(R Z3199 u61 61)⟩,⟨⟨(R u78 Z498 78),Z4145,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1277,(R u112 Z2261 112),Z3536⟩,⟨(R u78 Z652 78),Z1436,Z2610,Z3803⟩,⟨Z935,Z1746,Z2871,(R Z3937 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3981,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z973 18),(R u98 Z1837 98),(R u125 Z2957 125)⟩,⟨⟨(R Z349 u103 103),Z4068,(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),Z3321⟩,⟨Z545,Z1337,(R u125 Z2321 125),Z3602⟩,⟨(R u78 Z722 78),Z1500,Z2678,Z3862⟩⟩,⟨⟨⟨Z185,Z4008,Z185,Z185⟩,Z1025,(R u34 Z1911 34),Z3086⟩,⟨⟨(R Z400 u80 80),Z4099,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1202,Z2174,Z3415⟩,⟨Z585,(R (R Z1390 u95 95) u123 123),(R u63 Z2394 63),Z3682⟩,⟨(R (R Z776 u95 95) u111 111),Z1541,(R (R Z2721 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4028,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1071,(R Z1983 u55 55),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u65 Z440 65),(R Z4121 u57 57),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1234,Z2226,Z3488⟩,⟨Z631,Z1414,Z2525,Z3745⟩,⟨(R u18 Z891 18),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2776,Z3919⟩⟩,⟨⟨⟨Z314,(R Z4047 u57 57),Z314,Z314⟩,(R u82 Z1120 82),(R Z2060 u103 103),(R u125 Z3210 125)⟩,⟨⟨Z518,Z4153,Z518,Z518⟩,Z1286,(R u112 Z2267 112),Z3542⟩,⟨Z658,Z1444,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z941,Z1763,(R Z2883 u55 55),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,Z1781,Z2904⟩,⟨⟨Z319,(R Z4053 u103 103),Z319,Z319⟩,(R (R Z1151 u31 31) u55 55),(R Z2089 u57 57),(R u63 Z3235 63)⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,(R u18 Z1299 18),Z2280,Z3561⟩,⟨(R u78 Z704 78),Z1464,(R (R Z2642 u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3986,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),Z1852,Z2978⟩,⟨⟨Z361,Z4075,Z361,Z361⟩,Z1187,(R u34 Z2137 34),Z3328⟩,⟨Z551,Z1355,(R (R Z2351 u14 14) u48 48),Z3618⟩,⟨Z729,Z1509,Z2690,Z3875⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4013,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1038,(R u98 Z1936 98),Z3111⟩,⟨⟨Z406,(R Z4108 u103 103),Z406,Z406⟩,Z1214,(R Z2196 u59 59),Z3439⟩,⟨Z595,Z1397,(R u63 Z2402 63),Z3697⟩,⟨(R (R Z799 u14 14) u48 48),Z1617,Z2733,Z3904⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4033,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u18 Z1087 18),Z2017,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1260 u57 57),Z2243,Z3496⟩,⟨Z638,Z1426,(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1668 1) 34),Z2794,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,Z1799,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z329,Z4059,Z329,Z329⟩,Z1156,Z2106,(R u63 Z3268 63)⟩,⟨⟨Z531,(R Z4162 u57 57),Z531,Z531⟩,(R u82 Z1319 82),Z2294,Z3577⟩,⟨(R u78 Z715 78),(R (R Z1473 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3995,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),Z1867,Z2994⟩,⟨⟨Z382,(R Z4079 u103 103),Z382,Z382⟩,Z1191,(R u98 Z2157 98),Z3339⟩,⟨Z557,(R (R Z1367 u31 31) u59 59),(R u112 Z2358 112),Z3635⟩,⟨(R Z749 u31 31),Z1527,(R Z2696 u114 114),Z3883⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4017,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1051,(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4112 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1218,Z2211,Z3463⟩,⟨(R Z612 u80 80),Z1404,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3719⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1628 u31 31),Z2753,Z3910⟩⟩,⟨⟨⟨Z303,(R Z4038 u103 103),Z303,Z303⟩,(R u82 Z1107 82),Z2030,Z3194⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,Z1267,(R u112 Z2255 112),Z3506⟩,⟨(R u78 Z647 78),Z1430,Z2597,Z3794⟩,⟨Z917,(R u98 Z1736 98),(R Z2804 u114 114),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3978 u57 57),(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,(R u98 Z1827 98),Z2947⟩,⟨⟨Z340,Z4063,Z340,Z340⟩,(R Z1178 u119 119),(R Z2115 u97 97),Z3317⟩,⟨⟨Z541,(R Z4166 u57 57),Z541,Z541⟩,(R u82 Z1331 82),(R Z2302 u61 61),Z3594⟩,⟨(R (R u78 Z719 78) u80 80),(R u125 Z1492 125),Z2665,Z3859⟩⟩,⟨⟨⟨Z158,Z4005,Z158,Z158⟩,(R u82 Z1011 82),Z1905,(R Z3015 u114 114)⟩,⟨⟨Z389,Z4093,Z389,Z389⟩,Z1199,Z2166,Z3385⟩,⟨Z562,Z1381,(R u112 Z2369 112),Z3644⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u78 Z1538 78),Z2707,Z3895⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4023,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1064,Z1971,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u1 Z426 1),Z4118,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1226,(R (R Z2221 u111 111) u123 123),Z3469⟩,⟨(R Z617 u80 80),Z1411,Z2488,Z3738⟩,⟨(R u82 (R u65 Z864 65) 82),Z1643,Z2762,(R Z3915 u57 57)⟩⟩,⟨⟨⟨Z308,Z4044,Z308,Z308⟩,(R u82 Z1114 82),(R u112 Z2055 112),(R Z3200 u61 61)⟩,⟨⟨(R Z509 u66 66),(R Z4147 u57 57),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1282,(R u112 Z2262 112),Z3538⟩,⟨(R u78 Z654 78),Z1437,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z937,Z1751,Z2872,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z974 18),(R u98 Z1838 98),Z2958⟩,⟨⟨(R Z350 u103 103),Z4069,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1182,(R u34 Z2125 34),Z3323⟩,⟨Z546,Z1341,(R Z2324 u111 111),Z3613⟩,⟨(R (R u78 Z723 78) u80 80),Z1501,Z2679,Z3866⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4009,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1026,(R u34 Z1916 34),(R Z3092 u59 59)⟩,⟨⟨(R Z401 u80 80),Z4101,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1210,Z2185,Z3418⟩,⟨Z588,(R (R Z1392 u95 95) u123 123),(R u63 Z2396 63),Z3683⟩,⟨Z782,(R u78 Z1542 78),(R (R Z2722 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4029,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1074,(R Z1984 u55 55),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u65 Z443 65),Z4122,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,Z2227,Z3489⟩,⟨Z632,Z1421,(R (R Z2537 u97 97) u114 114),Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2778,Z3920⟩⟩,⟨⟨⟨Z315,Z4048,Z315,Z315⟩,Z1129,Z2064,(R u125 Z3211 125)⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,Z1288,(R u112 Z2268 112),Z3543⟩,⟨Z659,Z1446,Z2624,Z3826⟩,⟨Z948,Z1764,(R Z2884 u55 55),Z3963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
