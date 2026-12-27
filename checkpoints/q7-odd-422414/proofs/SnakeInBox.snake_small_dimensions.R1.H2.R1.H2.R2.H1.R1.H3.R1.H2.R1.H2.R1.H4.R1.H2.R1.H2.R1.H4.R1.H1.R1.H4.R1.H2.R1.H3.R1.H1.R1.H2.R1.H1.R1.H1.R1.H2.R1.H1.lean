import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3342701) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 13490512009) (lf 1117024664621220008)) (node (node (lf 43432789794823) (lf 86871887822876) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510351) (lf 53331750412361) (lf 1666395641519816786)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501828630) (lf 1761367) (lf 8658067577)) (node (node (lf 10478020867438799962124) (lf 128658296356966) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 7084401006900703232156) (lf 6510338127) (lf 3178821))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (lf 7046766631) (lf 120410416455883) (lf 129207784521898)) (node (node (lf 6420178585566483398790) (lf 100066161770526) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751783057) (lf 132506252353743) (lf 68727329415221)) (node (node (lf 118209782145171) (lf 131953878499386) (lf 118209782145171) (lf 118209782145171)) (lf 11511025036863824265240) (lf 14430027926) (lf 3482023)) (node (lf 10805829775) (lf 12953460897) (lf 1859683) (lf 3490127))) (node (node (node (lf 900812294652502150) (lf 3539325) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 7315529805) (lf 132507057873069)) (node (node (lf 7674638247921714299016) (lf 1425571) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610002451) (lf 63227757764691) (lf 1135041812513849524)) (node (node (lf 828746454143238280) (lf 117661569302606) (lf 828746454143238280) (lf 828746454143238280)) (lf 9150449853405433495704) (lf 1794139) (lf 3178789)) (node (lf 88521357598865) (lf 1630279) (lf 1612345848116297766) (lf 3490139))) (node (node (node (lf 13624369291) (lf 123154966773776) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 12322848423588720623686) (lf 13577380161132188991536)) (node (node (lf 14161191059) (lf 16912449571) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 133605092909203) (lf 16712007864)) (node (node (lf 87421711769747) (lf 136353804124246) (lf 87421711769747) (lf 87421711769747)) (lf 846779546229620890) (lf 14698520733) (lf 3359031)) (node (lf 8265006124671624773776) (lf 127007083520135) (lf 66527500754985) (lf 3408231)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (lf 10847144904496058220550) (lf 1044949476249747592) (lf 1630362445917470794)) (node (node (lf 113809185431691) (lf 102265050841116) (lf 113809185431691) (lf 113809185431691)) (lf 11745452175) (lf 53331750412305) (lf 134706483716307)) (node (node (lf 47830836371475) (lf 119858981978166) (lf 47830836371475) (lf 47830836371475)) (lf 101717107957927) (lf 52232775720983) (lf 8658034785)) (node (node (lf 12684861589) (lf 136355548954736) (lf 12684861589) (lf 12684861589)) (lf 1581215) (lf 6376087583) (lf 3293509))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 120410282221707) (lf 62129722712109)) (node (node (lf 7600842271574514024582) (lf 113260301500446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030833297) (lf 123709085556881) (lf 112434676543674628493180980)) (node (node (lf 6715326495144419672198) (lf 13825998926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297257) (lf 53332287348809) (lf 3244303)) (node (lf 1318945) (lf 581699) (lf 106994141370980030466244642) (lf 3277139))) (node (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 15906480331) (lf 139104396091597)) (node (node (lf 1204243) (lf 1572899) (lf 1204243) (lf 1204243)) (lf 133603213615283) (lf 63227757748243) (lf 66528306077753)) (node (node (lf 17044376608787) (lf 128656685744206) (lf 17044376608787) (lf 17044376608787)) (lf 33539064422427) (lf 1558297154224209946) (lf 3309861)) (node (lf 88521223381137) (lf 56630687948871) (lf 128108608413863) (lf 3408225))) (node (node (node (lf 95117487743115) (lf 86871619387416) (lf 95117487743115) (lf 95117487743115)) (lf 7315267629) (lf 114912858300615) (lf 132507057856689)) (node (node (lf 12013756563) (lf 1425475) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 1089990970819895442) (lf 1711438235534524524)) (node (node (lf 102814874558603) (lf 128657491050586) (lf 102814874558603) (lf 102814874558603)) (lf 68723570860061) (lf 16980385997) (lf 3506487)) (node (lf 811043) (lf 127008023044231) (lf 108807751488355205353373736) (lf 3539303)))) (node (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 58829979623499) (lf 130307900334283)) (node (node (lf 113811198713999) (lf 119857237147676) (lf 113811198713999) (lf 113811198713999)) (lf 62125695672337) (lf 62128917192721) (lf 134156727894194)) (node (node (lf 47832447049751) (lf 131953610063926) (lf 47832447049751) (lf 47832447049751)) (lf 101717107859607) (lf 12617996333166656897046) (lf 3195139)) (node (lf 18144022454287) (lf 1499311) (lf 1843297) (lf 3342663))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 129206509461643) (lf 68727060930637)) (node (node (lf 44533509398543) (lf 10604027934) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607889) (lf 132505178546321) (lf 136905641320629)) (node (node (lf 48932092846103) (lf 1572965) (lf 48932092846103) (lf 48932092846103)) (lf 136901614280857) (lf 66526426882073) (lf 3490077)) (node (lf 18144022437905) (lf 630857) (lf 133056612294818) (lf 3408215))) (node (node (node (lf 5033517067) (lf 83572547584016) (lf 5033517067) (lf 5033517067)) (lf 129205167022219) (lf 1941709) (lf 1080994218401956012)) (node (node (lf 3422740499) (lf 14631067738) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 102158438020455122562727954) (lf 13872528070710125199416)) (node (node (lf 32437673615379) (lf 138552290541646) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272302936090) (lf 120410617757850) (lf 3309863)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 3514795))) (node (node (node (lf 918820095555379338) (lf 12886147096) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906218155) (lf 114363102478534) (lf 132506990739632)) (node (node (lf 99516071190675) (lf 15033811040) (lf 99516071190675) (lf 99516071190675)) (lf 16443187381) (lf 7852466261) (lf 1711436585663037500)) (node (node (lf 120409073868947) (lf 126458870415456) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021021) (lf 16980222109) (lf 3359035)) (node (lf 1859747) (lf 1646665) (lf 136904835915977) (lf 3342697)))) (node (node (node (node (lf 2617434119) (lf 3539315) (lf 2617434119) (lf 2617434119)) (lf 8486322021408760414342) (lf 58829979607051) (lf 129758144512170)) (node (node (lf 96217938911367) (lf 136349911810076) (lf 96217938911367) (lf 96217938911367)) (lf 97318524526737) (lf 114912858316945) (lf 68727597867123)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 14430126278) (lf 3326211)) (node (lf 10551960966121102950414) (lf 12953559217) (lf 12987084341976450596896) (lf 3359055))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (lf 15637749897) (lf 1053962173263995018) (lf 110016824868412175078228012)) (node (node (lf 97317584773263) (lf 133051511095326) (lf 97317584773263) (lf 97317584773263)) (lf 8855301943827497287824) (lf 8855378520966094717072) (lf 139104933028053)) (node (node (lf 101715631349897) (lf 16241918066) (lf 101715631349897) (lf 101715631349897)) (lf 136901614182553) (lf 66526963769417) (lf 3440927)) (node (lf 53328528777241) (lf 1679561) (lf 958565) (lf 3359067))) (node (node (node (lf 10403045515) (lf 11678122000) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 44535523139655) (lf 70926084186217)) (node (node (lf 5570453523) (lf 15436374118) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 133605361361107) (lf 16712106216)) (node (node (lf 50031738740763) (lf 126458199326806) (lf 50031738740763) (lf 50031738740763)) (lf 12550824107) (lf 15101288605) (lf 3326251)) (node (lf 123708011454617) (lf 127007486189767) (lf 66528037642343) (lf 3260771))) (node (node (node (lf 1171471) (lf 123155503644696) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 113813011087502) (lf 1990771)) (node (node (lf 954862087519248530) (lf 16107552880) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 16443416787) (lf 16980484285)) (node (node (lf 8043618172539944263826) (lf 136354475212896) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 139101174472877) (lf 1135026967093543068) (lf 3522875)) (node (lf 1417385) (lf 7047094345) (lf 132506789159081) (lf 3506539))))) (node (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 15638077641) (lf 1925227)) (node (node (lf 9961593089371192508422) (lf 10940022812) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11879702695) (lf 62127843434569) (lf 1666395641519816754)) (node (node (lf 47830836387863) (lf 12886392886) (lf 47830836387863) (lf 47830836387863)) (lf 1396146674501730326) (lf 52232775721043) (lf 8658067569)) (node (node (lf 86322065875085) (lf 131956831289446) (lf 86322065875085) (lf 86322065875085)) (lf 1581243) (lf 6510338079) (lf 3195205))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 129206509478091) (lf 1941613)) (node (node (lf 7600770206283894702214) (lf 102265185058846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030849681) (lf 123709085573265) (lf 68727597867093)) (node (node (lf 118208171532423) (lf 136351925076026) (lf 118208171532423) (lf 118208171532423)) (lf 11511308765289616048152) (lf 118211594469526) (lf 3514795)) (node (lf 10671579279) (lf 106115557105825) (lf 63229100089443) (lf 3539279))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (lf 10994520700901422022666) (lf 5436448781) (lf 139104127639757)) (node (node (lf 7674638256168252850316) (lf 12214255651) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878437907) (lf 63228026200147) (lf 1135043461982617780)) (node (node (lf 828750302635278472) (lf 119860592590926) (lf 828750302635278472) (lf 828750302635278472)) (lf 1531963) (lf 50033349713947) (lf 3195173)) (node (lf 123705863954585) (lf 47834058006599) (lf 1612345848116068390) (lf 3539291))) (node (node (node (lf 13624500363) (lf 128652524994576) (lf 13624500363) (lf 13624500363)) (lf 3020251149) (lf 12322848423588720623630) (lf 13577380161132188794928)) (node (node (lf 10403111059) (lf 12215238710) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 133605361344659) (lf 136905574121656)) (node (node (lf 87421711769739) (lf 138552827412566) (lf 87421711769739) (lf 87421711769739)) (lf 1548349) (lf 16980336797) (lf 3408183)) (node (lf 319523) (lf 127008023109831) (lf 66528037642281) (lf 3424615)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 1663051) (lf 1630362445917470762)) (node (node (lf 96216999387271) (lf 12886179868) (lf 96216999387271) (lf 96216999387271)) (lf 11745419407) (lf 62127843434513) (lf 134706483716275)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957911) (lf 52232641470487) (lf 8657969249)) (node (node (lf 6936696433977169445004) (lf 138555109113976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1532087) (lf 6376054863) (lf 3342661))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 129206375243915) (lf 68726792478797)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 132505178579089) (lf 112434676557187076642734132)) (node (node (lf 7896026205551422750854) (lf 14362869846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297241) (lf 66526963769431) (lf 3326223)) (node (lf 18144022470681) (lf 614467) (lf 133606435250403) (lf 3293523))) (node (node (node (lf 5033287691) (lf 3473791) (lf 5033287691) (lf 5033287691)) (lf 129204227498123) (lf 1712333) (lf 139104396091565)) (node (node (lf 1543675923) (lf 1573027) (lf 1543675923) (lf 1543675923)) (lf 133602810945683) (lf 63228026183699) (lf 66528305946681)) (node (node (lf 32437673631771) (lf 131955220676686) (lf 32437673631771) (lf 32437673631771)) (lf 32439015923739) (lf 12765570287405265141786) (lf 3326245)) (node (lf 106113677893785) (lf 47834057990151) (lf 127008828350631) (lf 3440993))) (node (node (node (lf 112709673787531) (lf 11678187544) (lf 112709673787531) (lf 112709673787531)) (lf 7315365933) (lf 114912858300559) (lf 132507057660081)) (node (node (lf 14161240211) (lf 13825851470) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 1744981) (lf 14020102025498824900668)) (node (node (lf 120407060603019) (lf 131956025983066) (lf 120407060603019) (lf 120407060603019)) (lf 11658900734476825231388) (lf 15101173917) (lf 3522871)) (node (lf 1368227) (lf 963883583378350214) (lf 136905372803303) (lf 3211625)))) (node (node (node (node (lf 1543626759) (lf 3424627) (lf 1543626759) (lf 1543626759)) (lf 127005338427527) (lf 58829979639883) (lf 130307900137643)) (node (node (lf 96217938911371) (lf 123155772080156) (lf 96217938911371) (lf 96217938911371)) (lf 62125695639569) (lf 101553310987325458780586000) (lf 134156727763122)) (node (node (lf 47832446984199) (lf 138550679928886) (lf 47832446984199) (lf 47832446984199)) (lf 12282388631) (lf 12617996333166656798742) (lf 3227907)) (node (lf 18144022421519) (lf 1499295) (lf 53332287299617) (lf 3162443))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 129207314768011) (lf 68727060930605)) (node (node (lf 44533509529617) (lf 126454441230366) (lf 44533509529617) (lf 44533509529617)) (lf 7084346957107568115856) (lf 132506252353681) (lf 139104664576213)) (node (node (lf 84628054252200188107210772) (lf 15436611686) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288604825) (lf 66526963769429) (lf 3522845)) (node (lf 53328528793625) (lf 696393) (lf 827491) (lf 3424599))) (node (node (node (lf 9597722763) (lf 85771570872336) (lf 9597722763) (lf 9597722763)) (lf 6862972516324592599178) (lf 1679501) (lf 1135037413930401964)) (node (node (lf 5570224147) (lf 15033172003) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 120410953392339) (lf 13872528070710125068344)) (node (node (lf 50029859659795) (lf 119861129461846) (lf 50029859659795) (lf 50029859659795)) (lf 1414162721943142426) (lf 15101288661) (lf 3326247)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 127558852591782) (lf 3539297))) (node (node (node (lf 918828891648401546) (lf 113259898847256) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 936862535504150670) (lf 132506990543024)) (node (node (lf 117108257235091) (lf 1425509) (lf 117108257235091) (lf 117108257235091)) (lf 12685058197) (lf 5973385237) (lf 16980549869)) (node (node (lf 120409073868939) (lf 128657893703776) (lf 120409073868939) (lf 120409073868939)) (lf 106115557138589) (lf 1135030266031145164) (lf 3391803)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 136904835915945) (lf 3359083)))) (node (node (node (node (lf 4764917767) (lf 3178869) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 99739700883462732043010058) (lf 1062978719843958954)) (node (node (lf 113810124955783) (lf 10603487262) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849709) (lf 123709085573321) (lf 66528306159701)) (node (node (lf 118207768879239) (lf 119859250413626) (lf 118207768879239) (lf 118207768879239)) (lf 66524279136309) (lf 118211594469526) (lf 3350935)) (node (lf 10551960965571011592206) (lf 12953559201) (lf 106390194929471083827036192) (lf 3408207))) (node (node (node (lf 756688309946753158) (lf 3441021) (lf 756688309946753158) (lf 756688309946753158)) (lf 8560118009301034123400) (lf 1679437) (lf 110016824881924623227781164)) (node (node (lf 114909770817679) (lf 136350046027806) (lf 114909770817679) (lf 114909770817679)) (lf 1466419) (lf 8855446076609772716176) (lf 139104933028021)) (node (node (lf 6789122479188201341064) (lf 16644571256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7084382990303170461848) (lf 53332287234073) (lf 3473695)) (node (lf 53328528777233) (lf 1745097) (lf 1892455) (lf 3391835))) (node (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (lf 8633913991695749628042) (lf 44535523139599) (lf 62129722695761)) (node (node (lf 10134659219) (lf 15704342563) (lf 10134659219) (lf 10134659219)) (lf 3557187605) (lf 133604958691475) (lf 136905574121656)) (node (node (lf 50031738707987) (lf 128657222615126) (lf 50031738707987) (lf 50031738707987)) (lf 12550824091) (lf 16980336853) (lf 3211569)) (node (lf 123708011454609) (lf 113812943986823) (lf 62129454243913) (lf 3309923))) (node (node (node (lf 43431850270727) (lf 128653061865496) (lf 43431850270727) (lf 43431850270727)) (lf 8707709976289488486540) (lf 1712209) (lf 64329148555347)) (node (node (lf 1237015) (lf 16241770610) (lf 1237015) (lf 1237015)) (lf 31339772698647) (lf 14295916693) (lf 139104597409980)) (node (node (lf 8043618172539944263818) (lf 138553498501216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 139101174472861) (lf 1135030265628426396) (lf 3178813)) (node (lf 1482921) (lf 7047159881) (lf 136904835670185) (lf 3178861))))) (node (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 14027399305) (lf 59930565173323)) (node (node (lf 87420906365067) (lf 11678220316) (lf 87420906365067) (lf 87420906365067)) (lf 11879702671) (lf 44535523123217) (lf 1666395641519685682)) (node (node (lf 47832447000599) (lf 113261912113206) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 48934106587207) (lf 8658067553)) (node (node (lf 103914386137229) (lf 131957099724906) (lf 103914386137229) (lf 103914386137229)) (lf 1581239) (lf 6376087639) (lf 3227973))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 113813212455051) (lf 68727060930667)) (node (node (lf 7600842271574581174410) (lf 12886196254) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 106114751766673) (lf 132505178595473) (lf 68727597867061)) (node (node (lf 118209782210711) (lf 138550948364346) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297269) (lf 53332287348821) (lf 3547567)) (node (lf 10671546511) (lf 106115288670369) (lf 106993846205060452603936802) (lf 3244369))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (lf 10994736873683535806474) (lf 14027432139) (lf 139104127639725)) (node (node (lf 7674638256168252850312) (lf 12215148598) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92487031301390908245950482) (lf 63228026216531) (lf 2039929)) (node (node (lf 828750302635262088) (lf 123159127523406) (lf 828750302635262088) (lf 828750302635262088)) (lf 33539064487979) (lf 1558297154224275530) (lf 3227941)) (node (lf 123705863954577) (lf 56630151028807) (lf 1612345298024710182) (lf 3318163))) (node (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234859) (lf 12322848423588720590862) (lf 13577380161131920359472)) (node (node (lf 12013723795) (lf 12483674170) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 981902380739747986) (lf 2072701)) (node (node (lf 102814874558611) (lf 123159932829786) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860085) (lf 16980386005) (lf 3424567)) (node (lf 352291) (lf 118211393151111) (lf 108807456308923179341512744) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 50033081294923) (lf 1630362445917274154)) (node (node (lf 113809185431687) (lf 113260167282716) (lf 113809185431687) (lf 113809185431687)) (lf 792729753094504590) (lf 62128917192781) (lf 134706483585203)) (node (node (lf 30238650327047) (lf 12214640694) (lf 30238650327047) (lf 30238650327047)) (lf 12416639143) (lf 47834326425623) (lf 3162371)) (node (lf 1302559) (lf 1532079) (lf 6376054815) (lf 3162439))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 26940249612303) (lf 119857371365406) (lf 26940249612303) (lf 26940249612303)) (lf 132504104607913) (lf 132506252353737) (lf 139104933028083)) (node (node (lf 1253401) (lf 14631305306) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 53332287348761) (lf 3522841)) (node (lf 18144022470673) (lf 680003) (lf 128658297348258) (lf 3342675))) (node (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (lf 129205167055019) (lf 15906513101) (lf 132507057627309)) (node (node (lf 3422724115) (lf 13825761358) (lf 3422724115) (lf 3422724115)) (lf 133603213631667) (lf 102157552558725185994768402) (lf 70926621024345)) (node (node (lf 50029859676187) (lf 133054732320846) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272303001642) (lf 14698569931) (lf 3211559)) (node (lf 123705863938201) (lf 56630151012359) (lf 127558852821190) (lf 3473761))) (node (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 114912858267791) (lf 132506789224625)) (node (node (lf 14161436819) (lf 14362722390) (lf 14161436819) (lf 14161436819)) (lf 12685090997) (lf 5973385299) (lf 1711438235534524476)) (node (node (lf 120407194820755) (lf 138553095848026) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021045) (lf 16980385949) (lf 3211577)) (node (lf 1400995) (lf 1035941177416278150) (lf 132506789404873) (lf 3228009)))) (node (node (node (node (lf 2617368583) (lf 3473779) (lf 2617368583) (lf 2617368583)) (lf 6715398561535624495238) (lf 50033081278475) (lf 129207851638955)) (node (node (lf 113810124955787) (lf 128653330300956) (lf 113810124955787) (lf 113810124955787)) (lf 1369121227708629008) (lf 123709085573325) (lf 133605831098546)) (node (node (lf 87421443301523) (lf 12886425658) (lf 87421443301523) (lf 87421443301523)) (lf 12282290327) (lf 12617996332616565440534) (lf 3260675)) (node (lf 10551960966121102983190) (lf 1433759) (lf 12987084341976450662480) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 1053962173398221003) (lf 68726792233005)) (node (node (lf 97316511015053) (lf 128653464518686) (lf 97316511015053) (lf 97316511015053)) (lf 8855234388183685070992) (lf 8855446076609906966728) (lf 139104664576181)) (node (node (lf 101715631349911) (lf 15705047146) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184553) (lf 53332287332377) (lf 3359007)) (node (lf 53328528793617) (lf 696397) (lf 860261) (lf 3490135))) (node (node (node (lf 11476770955) (lf 86871082516496) (lf 11476770955) (lf 11476770955)) (lf 8633913991695816810658) (lf 15906480269) (lf 1135039063399170220)) (node (node (lf 3422773267) (lf 15033720928) (lf 3422773267) (lf 3422773267)) (lf 8929061900174174208146) (lf 133605092925651) (lf 13872528070709319761976)) (node (node (lf 32437673615371) (lf 123159664394326) (lf 32437673615371) (lf 32437673615371)) (lf 12685107379) (lf 15101288653) (lf 3244331)) (node (lf 106113677861009) (lf 98531217821732469624815622) (lf 127008761233574) (lf 3162467))) (node (node (node (lf 918828892453707914) (lf 117657945423896) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 114363102478478) (lf 132506722107568)) (node (node (lf 99516339658901) (lf 15436464230) (lf 99516339658901) (lf 99516339658901)) (lf 16443154581) (lf 7852433429) (lf 139104664527037)) (node (node (lf 6862900449933387776138) (lf 131956428636256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 139101174472885) (lf 1008926177527169180) (lf 3473723)) (node (lf 1417379) (lf 7047028807) (lf 136905372803273) (lf 3391851)))) (node (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 99740291179273090748661770) (lf 129758144315562)) (node (node (lf 113811198697607) (lf 10940039198) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 132505178595529) (lf 66528306159669)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 14430126230) (lf 3416479)) (node (lf 88521357582479) (lf 12953526449) (lf 15101206689) (lf 3440975))) (node (node (node (lf 900803498022609030) (lf 3473789) (lf 900803498022609030) (lf 900803498022609030)) (lf 1400875) (lf 5436448843) (lf 139104396091627)) (node (node (lf 6493974569610265067656) (lf 138549069316126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225878454323) (lf 1728595) (lf 136905641074869)) (node (node (lf 720660063086346376) (lf 16913006716) (lf 720660063086346376) (lf 720660063086346376)) (lf 9150449853405433594024) (lf 66526963769369) (lf 3490079)) (node (lf 53328528744465) (lf 1745101) (lf 57731273482311) (lf 3440987))) (node (node (node (lf 13624270987) (lf 12886081552) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 44535523106831) (lf 70926084153425)) (node (node (lf 10403094675) (lf 15704809578) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 133605361377491) (lf 16712106168)) (node (node (lf 50031738707979) (lf 131955757547606) (lf 50031738707979) (lf 50031738707979)) (lf 12550758555) (lf 14698586269) (lf 3326257)) (node (lf 7084274890716363292816) (lf 127008023060679) (lf 62129454243881) (lf 3342691))) (node (node (node (lf 43432789811215) (lf 131951596797976) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510375) (lf 53331750412365) (lf 64329148424243)) (node (node (lf 17044108140563) (lf 16644423800) (lf 17044108140563) (lf 17044108140563)) (lf 30239992635415) (lf 2007253) (lf 1056863)) (node (node (lf 33537051025429) (lf 16107044965) (lf 33537051025429) (lf 33537051025429)) (lf 139100905971869) (lf 6510338139) (lf 3350935)) (node (lf 1482925) (lf 14027399367) (lf 1080992019110232232) (lf 3244397))))) (node (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (lf 10846928731713944436742) (lf 15638012041) (lf 59930564976683)) (node (node (lf 96216999387275) (lf 100066027552796) (lf 96216999387275) (lf 96216999387275)) (lf 11745452199) (lf 62128917192783) (lf 1666395090623021106)) (node (node (lf 30238650327059) (lf 117659958689846) (lf 30238650327059) (lf 30238650327059)) (lf 12416639155) (lf 48934106587159) (lf 8658034801)) (node (node (lf 10537312397) (lf 136355146301546) (lf 10537312397) (lf 10537312397)) (lf 1581231) (lf 6376087631) (lf 3260741))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 129207314784459) (lf 62129722712141)) (node (node (lf 7600842271574581174406) (lf 10603749406) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 132504104607917) (lf 132506252353741) (lf 112434528969722038816768052)) (node (node (lf 118209782145159) (lf 1572931) (lf 118209782145159) (lf 118209782145159)) (lf 136902151184567) (lf 66526426882133) (lf 3383707)) (node (lf 720663361889681550) (lf 869298094524989600) (lf 106994141352965631956762658) (lf 3162451))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 1679563) (lf 130307900154029)) (node (node (lf 7674638256168252833928) (lf 12483584058) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602945179827) (lf 50033618214931) (lf 66528306077785)) (node (node (lf 1269787) (lf 126457662455886) (lf 1269787) (lf 1269787)) (lf 33539064487963) (lf 1558297154224275482) (lf 3260709)) (node (lf 123708011454623) (lf 56630687899719) (lf 128108608643271) (lf 3375457))) (node (node (node (lf 86321394720907) (lf 85772107743256) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 12322848423038629232654) (lf 132507057856721)) (node (node (lf 14161207443) (lf 1573038) (lf 14161207443) (lf 14161207443)) (lf 12685058227) (lf 1089988771796639890) (lf 68727329366077)) (node (node (lf 120407060603027) (lf 14630559834) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860077) (lf 15101239453) (lf 3473719)) (node (lf 417827) (lf 127007486173319) (lf 108807751456828358694338600) (lf 3506535)))) (node (node (node (node (lf 89070240874630) (lf 3359091) (lf 89070240874630) (lf 89070240874630)) (lf 127004935774343) (lf 58829174317131) (lf 1630361895557480490)) (node (node (lf 113810124972175) (lf 117658213859356) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 62128917192777) (lf 134156727894226)) (node (node (lf 47830836371463) (lf 128655075131446) (lf 47830836371463) (lf 47830836371463)) (lf 12416639127) (lf 12617996333166656897094) (lf 3187075)) (node (lf 18144022454295) (lf 1532063) (lf 6375989279) (lf 3211591))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 120410416439435) (lf 59930564993069)) (node (node (lf 44532435656719) (lf 123155906297886) (lf 44532435656719) (lf 44532435656719)) (lf 132503030800529) (lf 123709085524113) (lf 136905641320661)) (node (node (lf 48929945346069) (lf 15033958496) (lf 48929945346069) (lf 48929945346069)) (lf 136902151184565) (lf 66526426882121) (lf 3293467)) (node (lf 53328528793629) (lf 811075) (lf 133056343859362) (lf 3359063))) (node (node (node (lf 5033385995) (lf 3539327) (lf 5033385995) (lf 5033385995)) (lf 129204361715851) (lf 14027432077) (lf 1135039063399416012)) (node (node (lf 1812127763) (lf 14362632278) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 102158438002440724053245970) (lf 13872528070710125199448)) (node (node (lf 50031738724379) (lf 136353267253326) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001626) (lf 14698569883) (lf 3227943)) (node (lf 106113677893777) (lf 56630687883271) (lf 127558852821158) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 102264782405656) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 113813078204559) (lf 132506990739664)) (node (node (lf 86321931657363) (lf 14631157850) (lf 86321931657363) (lf 86321931657363)) (lf 12416622741) (lf 7852433491) (lf 1711438235534458940)) (node (node (lf 120407194820747) (lf 15033213024) (lf 120407194820747) (lf 120407194820747)) (lf 139100906021037) (lf 16980287645) (lf 3277113)) (node (lf 1466531) (lf 1035945575462789254) (lf 132506789404841) (lf 3309929)))) (node (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (lf 8486285992611741450374) (lf 58829174300683) (lf 129758144512202)) (node (node (lf 113811198697611) (lf 131951865233436) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783085) (lf 132505178595533) (lf 2007157)) (node (node (lf 118207768879251) (lf 113262180548666) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 118211661586583) (lf 3293443)) (node (lf 10551960966121102983182) (lf 864793395251757214) (lf 12987084341976450662432) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 981897982156300426) (lf 110016382146554406048989228)) (node (node (lf 114908697059465) (lf 131951999451166) (lf 114908697059465) (lf 114908697059465)) (lf 8855301943827497320592) (lf 8265082710607389065360) (lf 134706483601589)) (node (node (lf 101715094446217) (lf 16107700336) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184537) (lf 66526426865689) (lf 3408159)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 893029) (lf 3178841))) (node (node (node (lf 13624254603) (lf 10939924496) (lf 13624254603) (lf 13624254603)) (lf 8633859947400709554314) (lf 1695823) (lf 1974385)) (node (node (lf 5570256915) (lf 15435874339) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 118211795902611) (lf 136905641238713)) (node (node (lf 50029859659787) (lf 14362124374) (lf 50029859659787) (lf 50029859659787)) (lf 12685107371) (lf 16980386011) (lf 3309867)) (node (lf 123705863905425) (lf 118211393167559) (lf 1908841) (lf 3228003))) (node (node (node (lf 918828892453732493) (lf 119856968712216) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906349229) (lf 114363102445710) (lf 1085497268139327664)) (node (node (lf 117108525703317) (lf 15704899690) (lf 117108525703317) (lf 117108525703317)) (lf 9002857885867424759956) (lf 1745107) (lf 16980549821)) (node (node (lf 8043492070650799079562) (lf 133055940280416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115557073053) (lf 1135030266031079580) (lf 3506491)) (node (lf 1482915) (lf 5973352521) (lf 136905372803241) (lf 3457387)))) (node (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 99740291233316286277107722) (lf 1062978719843958954)) (node (node (lf 113811198828687) (lf 11678236702) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 114912858284177) (lf 68727329415253)) (node (node (lf 118208171532435) (lf 128655343566906) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136281) (lf 118211594469526) (lf 3449251)) (node (lf 10805829783) (lf 12953526433) (lf 15101198496) (lf 3457359))) (node (node (node (lf 900812294115631238) (lf 3506557) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831877675) (lf 7315497035) (lf 132507057873101)) (node (node (lf 7674566190327676371080) (lf 1425443) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878470707) (lf 50033618231379) (lf 1117027414004367540)) (node (node (lf 828750302635278484) (lf 16107044931) (lf 828750302635278484) (lf 828750302635278484)) (lf 9150449853405433594008) (lf 103972048106303450790821912) (lf 3522847)) (node (lf 123705863954589) (lf 14228750536) (lf 1612345848116297798) (lf 3473755))) (node (node (node (lf 11476885643) (lf 119856431841296) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 43435743043599) (lf 13577380161132188991568)) (node (node (lf 12013707411) (lf 16107044899) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 120410953375891) (lf 136905574121656)) (node (node (lf 85231410240267290920763402) (lf 133055269191766) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 102816351084699) (lf 16980336845) (lf 3309875)) (node (lf 8265006124671624773784) (lf 118210990497927) (lf 66527500755017) (lf 3359079))) (node (node (node (lf 43432789794827) (lf 136349643374616) (lf 43432789794827) (lf 43432789794827)) (lf 11879702699) (lf 62127843434573) (lf 63228563054643)) (node (node (lf 17044108140551) (lf 16912859260) (lf 17044108140551) (lf 17044108140551)) (lf 1396146674501828646) (lf 1745045) (lf 25636634718)) (node (node (lf 10478020867438799962132) (lf 16241279077) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 139100905906333) (lf 6510338135) (lf 3547567)) (node (lf 98967590600866) (lf 15638012103) (lf 1117020816129196200) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e24c6c4dd0a31 0x1604230498f8b6e 0x7a42e04991890e 0xff423a499383c6) (w 0xf0428c499588f2 0x266642287de932f 0x21f24cdc8450e69 0x26764c489750a7a)) (q (w 0x2824cfc1590329 0x126423a49a180b6 0x20a24d2c0911347 0x56448e49a79056) (w 0x26ae2d585cc9353 0x1f1a4d6c5d90d9d 0x26c60cc89af9336 0x26ce39388430dfd))) (q (q (w 0x210a4dac8451049 0x26e63e389b7908a 0x26f62cd89bb8dfe 0x1d223b8c8450ee1) (w 0xedc0f987890f8a 0x270639087e4937f 0x26dc41249c38b8a 0x26b44e2c6ff136f)) (q (w 0x1d864da8760938f 0x11da4dac22d0c01 0x109400749c9804a 0x272e1eb83e5077e) (w 0xefa4e6c8451009 0x1cfa4e7c499093e 0x208c3fe49d18e4a 0x18e61db86390f0a)))) (q (q (q (w 0x213a4e9c84d0dfd 0x1cfe39f86ff0e4a 0x228a4eac3c108f1 0x11da4ebc89f049a) (w 0x46c29049d9893e 0x27760ac819693b7 0x277e2be85831159 0x277c4b28589115d)) (q (w 0x7bc168800e93bf 0x278e251847693c3 0x1baa4f2c2f10d85 0x279e38086a506ca) (w 0x1f7a4f4c3fd0a41 0xefa4e6c65f139a 0x27ae1fe83ed092e 0x1bea4f6c2e505a5))) (q (q (w 0x24ba4f7c26f04e2 0x24f20e5c1cb039a 0x27c6496892f0aae 0x1e124f9c63d0cdd) (w 0x1ab434949f59046 0x27e631e861693ef 0x27ee41b88390f91 0x227a4fec4a10b3d)) (q (w 0x3a4ffc389070e 0x1c9c41a48cf919e 0x280e3e887ce9403 0x167a502c80b0f3d) (w 0x1f443d04a07895a 0x1c7e38f87648f43 0x166239aca010e69 0x16144564a09935e))))) (q (q (q (q (w 0x59c0b5800e9417 0x283e42287b8941b 0x1c8c3bb4a118f8e 0x1dce41c87729427) (w 0x284c3e04a158e6e 0x2346468800e9427 0x3a50bc8cb001d 0x231c0074a1991aa)) (q (w 0x286e24d83be918f 0x167c50ec5690aca 0x28861f18470943f 0x1bfa50dc5551435) (w 0x15941df4a239092 0x10bc4944a258ad2 0x24bc2bf892a944f 0x5ec00481789453))) (q (q (w 0x5ee24a83be82f3 0x16344b14a2b9252 0x16344a04a2d917a 0x163449549419152) (w 0x162c4554a2f914a 0x3a4a0c9410b1e 0x1eca518c16d02de 0x28d639c8a339056)) (q (w 0x21143d74a378a26 0x1ce251dc8251473 0x23140074a3d8e3e 0x28fe519879c918b) (w 0x1f1a520c55f077d 0x20e441b4a439472 0x1c8e391873c948b 0x7cc3b688330e85)))) (q (q (q (w 0x291e3c083b68e7b 0x1c6e0f9871b0e95 0x24523a5c6ad0db9 0x15fc4574a49871e) (w 0x145c23c4a4b8b1a 0x293e04a8a16949b 0x24e04a809311d5 0x1a42527ca4f1251)) (q (w 0x16ac30c4a518d5a 0x1c743dd854694a7 0x295e2bf859894ab 0x1f1c52cc8450f31) (w 0x29762568a2494b7 0x1ec452fc8390f75 0x24ea531c54714c3 0x17d45124a658e02))) (q (q (w 0x1b62534c6e114cf 0x1c1c49d4a6b8d5a 0x29be502873a94db 0x1c2445d4a7188ca) (w 0x19243394a73915e 0x24bc384893a94eb 0x29e608b814094ef 0xbcc27f818901f1)) (q (w 0x227c2c688ec85e7 0x11c402e80a094f7 0x28dc0cc4a7d88ee 0x227a53fc89f11da) (w 0x22aa540c8eb0b1e 0x16244a94a0b9416 0x170a505ca0b0b1a 0x163c4a74a838bb2)))))) (q (q (q (q (q (w 0x16344b04a859176 0x230400749619176 0x2336466800e950f 0x292c4aa85831155) (w 0x25c42c188b292ab 0x2a262d188b492e3 0x168c4b94a8b9172 0x2a36545858312ee)) (q (w 0x235646a85831139 0x186a4f5c9eb0ce9 0x191e21182470c8e 0x85a547c4d70a39) (w 0x8b433a421783d6 0x100c2ff4a918452 0x2132549c6730ce2 0x1cfc0cc484d8fa2))) (q (q (w 0x2a5e3908808952b 0x2a66476852b11f9 0x2a6e24e85ed0811 0x2a7613782770c39) (w 0x12ea54fc44d0ca9 0x1fca550c3bb077a 0x7ec19f47f3908a 0x20ac409433f8682)) (q (w 0x11e422284388683 0x16c05e481388ee 0x21144074aa380aa 0x2a9e11782b2954b) (w 0x2aa630487f31069 0x2044555c8390ec5 0x2806500880e955b 0x8dc2044aaf8dda)))) (q (q (q (w 0x48c08f800e9563 0x2ad623d84769567 0x1b443748a45104d 0x2ae6418870c956f) (w 0x2aee0f980010e82 0x204255ec6991175 0x14241804abf9072 0x1c7441287630da6)) (q (w 0x1bf440788110e4e 0xc043b086d28a13 0x1424342850b0a06 0x20e43f045038dfa) (w 0x2af445e45099022 0x1c3c38680008a17 0x1c3e1fe83ee8e1b 0x1a1238eca45100d))) (q (q (w 0x1c3c23a47618d32 0x12741df470f88f2 0x94071800e8ec7 0x1c963928778900f) (w 0x20d22d7c1f10b5d 0x2af61a788118ee2 0x1bb2390c7210ecd 0x10b423c4abd957a)) (q (w 0x16c02e86209583 0x140e34c85029587 0x22a2562c63d0c31 0x22ba563c5810b06) (w 0x2b1e56389450b1e 0x2282564c9df085a 0x2902565c90b0b06 0x23540074a418ab6))))) (q (q (q (q (w 0x23c42c1889e91ab 0x2b3e08b851a959b 0x7cc3d388310e81 0x2b4e04b8acc95a3) (w 0x2b564b985831169 0x1f9256bc80b0fed 0xafc1a747218e42 0x1fd641c87f495b3)) (q (w 0x19ba273c4f909cd 0x8042e84adb8bda 0x2b76311866e8ba3 0x1e043d3c8310f4d) (w 0x1e4e418879295bf 0x2a1a50dc5531435 0x1542570c09b013e 0x18943774ae3885a))) (q (q (w 0x2b9e0d0859e95cb 0x239a574c31f1275 0x2bb65178aeb872a 0x1482577c3d908ed) (w 0x13dc1df4af187ae 0x2bc457ac51d15e7 0x2be626e855095ef 0x1f8a57dc6250cc5)) (q (w 0xf8c23c4afd9056 0x24a424d8a2a95ff 0x2c0602c84749457 0xefa581c3d7077d) (w 0xda44454b058aaa 0x2c2604f8474960f 0x11c2585caf11251 0x24a45158b0d87ae)))) (q (q (q (w 0x24a404d8a4e961f 0x293e57588a48137 0x38c28e4b118b1e 0x1a6436c893a9627) (w 0x289c4964b158d2e 0x2bb2513c57d0b02 0x8cc2ff4b178a42 0x148a58cc66f0ce6)) (q (w 0x272c2904b1b87ca 0x147446584d309be 0x272e5768b111252 0x2c464968589149d) (w 0x2aac3dd49cb9396 0x229426f809a9557 0x2c762be8583125a 0x146a04cc09911cd))) (q (q (w 0xbc43604b1f8a9a 0x2c2a590c6d90dc2 0x2c2e4528a2f0b1e 0x285c51780eb0a39) (w 0x11d401480591462 0x24b458b89cb1196 0x2c162a98b049647 0x22944958a3107be)) (q (w 0x2c8c494858f0b16 0x2c8e4968b171196 0xafc592c3931205 0x20d4393880f0d0a) (w 0x292437e83690dda 0x147449c84bd162a 0x156444589cb15f2 0xefc5858b1707fe))))))) (q (q (q (q (q (q (w 0x11d2393c5530aaa 0x24ac2c5892915ce 0x15541df8b0b0e4e 0x16444e589f10aa6) (w 0x239a393cb23125a 0x162449488a51612 0x1c9e4e587270b0e 0xade15c81f9056d)) (q (w 0x24b451584d30a39 0x229451785890b1e 0x2bd215cc72715d6 0x1542393c3d70896) (w 0x28c43938475163a 0x232c2c188a507ca 0x24a42be892d1396 0x28a458b892f0b02))) (q (q (w 0x25452642b98572 0x22944658ab3144e 0x24bc2c089290b06 0x289c0b785510572) (w 0x24bc2c188a51566 0x2c3a393c2b91196 0x115c1eb85190a9a 0x1c9c2aa8553077e)) (q (w 0x24cc2d18934901f 0xda455786849197 0x2c524e5c6fd057e 0x24542cf89cb0806) (w 0x137449c838f033e 0x16442a089f1097a 0x154c1df85591116 0x49448187270aaa)))) (q (q (q (w 0x203c494858f114a 0x67c2cf49cb8572 0x14641fe82b9144f 0x24a42c788a51396) (w 0x154c2aa83bf101e 0x1a5c36c42b98e4e 0x203e172833a8e4f 0x1b6436e82370bf9)) (q (w 0xae615c8b109397 0x28a637e8aa90ddd 0x5ea15cc2b915d9 0x1284238417b8936) (w 0x455c87809457 0x13dc28e4781876e 0x292625683be945f 0x23b2526c44b0b3d))) (q (q (w 0x23ba554c8eb0b16 0x24f2557c8ed0b0a 0x1f444064ab98e0a 0x2bb626e851c95cf) (w 0x136457ac4fd0d1d 0x2c3e21684709617 0x23d41e488eb02f6 0x1b72588c3c10b56)) (q (w 0x1bea58ac6d9046e 0x26bc2cb435786ae 0x2c762238550962f 0x2c8e2c681030329) (w 0x1cda2e5c5cb0b5d 0x6c40ca4b279072 0x1b4a594c6fd02b2 0x1a644dbc6ff136e))))) (q (q (q (q (w 0x2cb64dd85969657 0x1514597ca5f108d 0x15f43828b318dfe 0x151c55583009667) (w 0x1e02555c4c5057e 0x174a59ac40d082a 0x1a3a59bc40307fa 0x28f40cc4b398b56)) (q (w 0x11443294b3b8602 0x2cfe1568670967b 0x182252dca5b0b29 0x10040204b418c4a) (w 0x2d1611a8b438046 0x166a5a3c5eb0ce9 0x1eea5a4c5131486 0x15244cf8b27964e))) (q (q (w 0x27d43d24b4b82b2 0x1e02249c493076e 0x143c08487a5897e 0x131c3d249f58a26) (w 0x2d3642586fe8f4b 0x2d463f28b4f9016 0x1522524c4a71491 0x2cf25a9c413029a)) (q (w 0x2cf633a866f04ea 0x2d563e087d113a5 0x15143fb880b0f7d 0x26bc2cd47f78c1e) (w 0x2d660a5819496af 0x2d6e1df84d3086d 0x2d7642881ad10cd 0x31c061801f0081)))) (q (q (q (w 0x2d7e1f185228083 0x205a580c0611601 0x2d863e086810fa2 0x1e5a5b1c235007d) (w 0x420e87190efa 0x2d9e321861696cb 0x2b9c3e74b698846 0x176c247865e95cf)) (q (w 0x2db626e88ee96d7 0x6545b7ca3d0601 0x2dce31e88fe96e3 0xb945bac64103fd) (w 0x2dde36e8b151396 0x1c1c3808b7311f1 0x2d5e5ab819496e7 0x6525bcc4870cbd))) (q (q (w 0x2dee0888a37946e 0x173a5bec06700c9 0x12042cd4b7f8bde 0x2e060d788848b37) (w 0x1ed25c1c1b310d5 0x144c426c6ff109a 0x2e1e39f899e970b 0x23925c4c8470dfd)) (q (w 0x22125c5c89f170e 0x30442c437186e2 0x20dc41c8846971b 0x1ba45c7c6ff106f) (w 0x1a5c35988ff1723 0x1e2e3c583b69727 0x1d4c230877d08fa 0x17842ef8207166a)))))) (q (q (q (q (q (w 0x143c2df85c5098e 0x202c3d987e30f3e 0x212442585a11056 0x23a45c986ff0d1e) (w 0xf2427588f3117e 0x2e5641a86ea8ea7 0x7fc32a820f16fd 0x1a4c189851c841f)) (q (w 0x16240d98b8a96ff 0x1cfc0ca4b97913e 0x2e6e5a885be9733 0x2dfa5cec8f90bb2) (w 0x2dd44e54b7f89fa 0x2e7e1648b75962a 0x2e7c5d0c9ed0db9 0x1a4c28e80e5173f))) (q (q (w 0x27fc4734ba38d5e 0x2e9e1c188e6974b 0x15bc23a84a50ca9 0x7f442c88850112) (w 0x2e2c16981b5035e 0xef4460889f174e 0xe244734b8b8afa 0x39407d8b8b1753)) (q (w 0x11ec2cc4b8b8a3a 0x3945c5800e9757 0x230427e86930a3a 0x23d25c5c8ef16fe) (w 0x7644734b9d973a 0x16245ce84a10b3e 0x16fa5d6c89f0252 0x2ebe2ec89cd939a)))) (q (q (q (w 0x11d423d84a111f2 0xf040078bad012a 0x23c428e851901ca 0x1a3c34985a11716) (w 0x2dfc5d188fd09fa 0x23bc47a86231182 0x2e2e33386d896ff 0xfbc23886af1396)) (q (w 0x16544fd86e89747 0x27ee34b86b311fe 0xc6440587670601 0x227c09d88090222) (w 0x23c05d80b70cbe 0x23d447c84bb0bb2 0x6d459640b788f6 0x129442c8ba50177))) (q (q (w 0x164431180b70277 0x24c09540b78576 0x1d9e46080e5001e 0x37c5cb80b710d5) (w 0x444460800f13c2 0x6d44de4b97913e 0x227c5cb808910b2 0xe2419f4b9788f6)) (q (w 0x2dc0ff803d0476 0xb2c32086670cd6 0x23c00784bb01be 0x86c3b38b97012a) (w 0x23b422b88c111c6 0xf654c859111fa 0x22444f80bb10b1 0xf4167800f0126))))) (q (q (q (q (w 0x115c1de88c10d26 0x188c23d8a9913f6 0x2e8c1f7847108f2 0x24e1c188e4807b) (w 0x197c05bcb4f1011 0x28ac47c85d90177 0x2e8c47e803d11e2 0x2abc1f7847108f6)) (q (w 0x23bc47a862316fe 0x16fc2eb86d8807b 0x212441587e301bf 0x2ddc349421b8dfe) (w 0x1ed211dc8c10d5e 0x4445c2433f8fa2 0x238c3dacba50ecf 0x66a404c3c90b0e))) (q (q (w 0x1d4c39f810f0102 0x188c2c3889f02b2 0x20dc377475391ca 0xe4c3a948378dfe) (w 0x1a4c40482f9059a 0x1d4e31185871726 0x1d4a4f0c25113c1 0x27ee47e88ed1532)) (q (w 0x23d4404c80911d5 0x2dfe1c288e6969f 0xfb428c88ed169e 0x167a5c2c8ef007a) (w 0x122c42c8b9383ae 0x2114402865f08f6 0x1f7e2ec85bf0fbe 0x1f8c2df86c70dd1)))) (q (q (q (w 0x2124422882b106a 0x23fc5cbc6ff1086 0x16843ef88f90c7a 0x14c443584fd0d1e) (w 0xf242c38623170a 0x8ec4fd88f111fa 0x23ac1f6851911da 0xf647a88ef007a)) (q (w 0x213a11dc47b08c1 0x1bfc1a987df8e4a 0xd3c40886ee93f7 0x5cc4728b8586d2) (w 0x51c15d80e9001e 0x1a4c4608a0d110a 0x15442ad84fd11fe 0x3a01ec623007a))) (q (q (w 0x14741f680e50862 0x271c47c4a0d8a32 0x2eb61c7889e9747 0xf601e861115e9) (w 0x213c3b5c77f0ed5 0x22125d8c6ff0602 0xb428e4bb386d2 0x11ec2384bb58a32)) (q (w 0x11c25dcc3c1176f 0x16525ddc4750052 0x2efe23d8bbd9376 0xf243da4bc19776) (w 0x1ed64718bc111d6 0x7f45e0cba705a5 0x23045dd84a10caa 0x1a4c5a78bc3800a)))))))) (q (q (q (q (q (q (q (w 0x2dfc3da88f109fa 0x23b455786e5077a 0x23d401e88ef176a 0x1abc4608b9e8f6b) (w 0x2f1619586dc969f 0x1abc4358693169e 0x23b40028a990a5a 0x23f25a7c03d176a)) (q (w 0x23ac1e48b9f172e 0x1a3c34985a11786 0xef431188c109fa 0x2ed447686e5000a) (w 0x2d3c47888f5007a 0x2e5e18c86d0969f 0x2abc3da8b7f169d 0x11e23dac03d176a))) (q (q (w 0x2d3e58d83e5004a 0x23f25cfc63d1395 0x11e41e08b9f175e 0x2eec23d84bb011a) (w 0x23e447a83bd0c46 0x202647a88090c7a 0x27325bac8c116e9 0x12ec04684790782)) (q (w 0x27362ec8bbb08f6 0x23f44e6875311d5 0x23c440482c716ea 0x2ed44768693077a) (w 0x23e4359868f0b42 0x188c47a803d0c7a 0x1d4c4e58a988ea7 0x1acc5da8a2511e2)))) (q (q (q (w 0x1ed447f803d0c7a 0x23045e0475391de 0x1a3c34a86b716fe 0xf400287530c22) (w 0xd6c5d481748ea7 0xd3a3dac0050006 0x1ed4349480986d2 0xf42a8855d09fa)) (q (w 0x1844585403d8ea6 0x165201ec753007a 0x1ef23a9c65f15ce 0x227a3dac8291056) (w 0x1dac18248298232 0xf42d58af4939b 0x1a4c2d58b76807b 0x2dcc47e86af0d1e))) (q (q (w 0x146201ec8c1007a 0x227a573cbb507da 0x2eec1f74b75811e 0x26bc0cb4b7788e2) (w 0x56424881b50b32 0x254044889f10b2 0x11d45dd8079001e 0x2e7e472857d1182)) (q (w 0x94a5d4c3290dc1 0x23b25d7c05b13c2 0x11441df4bc18a3a 0x272a01ec03d1787) (w 0x227a5e3c3bf09f2 0x4440ca4bc9836a 0x2f36426850e9797 0xf601e845115e5))))) (q (q (q (q (w 0x14425e7c5d90b7d 0x1b725e8c7cb1466 0x8ac3704bd3860e 0x1a425eac5f30b9e) (w 0x8342e74bd7860e 0x13dc2724bd98be6 0x1e163c283b697b7 0x1ba25dec4871779)) (q (w 0x2f7632f871d8e3a 0x2f7e2e7802f07d5 0xf9c2ea4be18b9a 0x17344da85d497c7) (w 0x2f962f586d8936b 0x239c18f81d910d5 0x5645d24be791c6 0x108c573435386a6))) (q (q (w 0x11d25f4c03d0c2e 0x108c30e805b0896 0x1c9e39386e897d7 0xf042df85d70cb6) (w 0x1f8c2ca847b08e2 0x211441587c7106a 0x23d437f88431092 0x94a5f6c57d11f2)) (q (w 0x23fc356835713de 0x18744608beb17da 0x2a5444f43578846 0x216403c808f17d7) (w 0x11ec248859308ea 0x2e0e5c1889e97db 0x23040078ab3022e 0x2fc60da8ba497df)))) (q (q (q (w 0x2e7c24c8bf390b2 0x16645f7800904a2 0x210c42287c717da 0x3ec211857d0dfe) (w 0x18745a783570a3a 0x168447c803d0846 0x102c30e435797d2 0xefc1ab8ae6973f)) (q (w 0x2c04403851c86af 0x112c57388c108ea 0xd5c4778b1d084e 0x162454a4357877e) (w 0x6a444f88ef100f 0x167c03c81a10aaa 0x3ec0bd842308ea 0xd5c478851d15ce))) (q (q (w 0xf0428f4357877e 0x2fa651288f08a3f 0x2fb6381870b11fe 0x1e9459a810b0a29) (w 0x1f6c2d485c5040a 0x10541db87890f8a 0x16544c885290a4a 0x1f1c3d987e30f3e)) (q (w 0x212c422882b1016 0xf242bf88431092 0x2fcc52b4bf5890e 0x108c5bb847b0932) (w 0x2fd442288eb0f8e 0x22fc47486ff1086 0xefc21d860311e6 0x15fc47188f511f2)))))) (q (q (q (q (q (w 0xc405f4bf791da 0x227c42c8a3117f3 0x6bc0dd807910d6 0x295c232852d0352) (w 0x202c3e3879f0b2a 0x2304421884b108a 0xf2424386ff0afe 0x112c4428b7711d6)) (q (w 0x2c74213856108a6 0xefc2bf8bf711de 0x28c647a88ed11f2 0x5ec52bc42316ed) (w 0x71c4734bf7877e 0x112c5fec59f17f7 0x1ba434b89ca97ff 0x185c2d085bf0cb6))) (q (q (w 0x211441a83c9088e 0x212441587e31086 0x23e45f688f50dfe 0xe3c4724c01807a) (w 0x44417e889f06a6 0x176c10287a50a2a 0x168411e85bf0b8a 0x102c20a86170c3a)) (q (w 0x1f8c3cf8c0108c2 0x20ac40587790f66 0x213c424884b0efe 0x23cc45f88e90dfe) (w 0x2aa447183bf0876 0x23c45fb88eb0792 0xd5c47686791462 0x23d401e88f917da)))) (q (q (q (w 0x176e2aa88ee85fb 0x19e451888f105fa 0x23e45f68357077e 0x23ac5fa86fe85fb) (w 0x2ddc4778aaf11e2 0x111c2258a410ad2 0x23a447182fd11fe 0x180c33c88f3117e)) (q (w 0xd5c47683bf0876 0x2dfc47a88f917da 0x2cd40ab854885fb 0x131c25f810f13ea) (w 0x20e43dd850f0a26 0x212441587b3108e 0x1ece34b86e886af 0x15224fac5a10b7d))) (q (q (w 0x290c2ca4a3182b2 0x265c2df4a438a26 0x1bfc424882b0fc6 0xefc21186170b42) (w 0x1c1c4cbc57d007a 0x2fd647888fd0bb2 0x94c34981fd0d85 0x17c007817101d2)) (q (w 0x18745fa88ef163a 0xf44608423169e 0xeda5fac6e5077e 0x1f141e28c018f12) (w 0x7cc2d087490b7e 0x1a8c35282230d1e 0x26b436a86650d2e 0x1f4441687e7101a))))) (q (q (q (q (w 0x1d4c2ca86330f9e 0x203624385d90e0e 0x23e447a8bf515cd 0x2acc28e482d85fa) (w 0x1bfa559c8c1113e 0x2acc2ed8bf58b12 0x16fc3f2880b1096 0x11d42d083c100b6)) (q (w 0x125430b861d08e2 0x23e42ec87070846 0x168434747e591ea 0x16fc602c6971807) (w 0x20ac41287e3135a 0x1c1c4218849108a 0xbac3614c078bb2 0x1bfa604c68f0d2a))) (q (q (w 0x1b52603c707180e 0x1f9457349c5938a 0x23f41df803d105a 0x2efc5bb47e585fa) (w 0x2a6440688eb0846 0x10ec47988bf11d2 0x161447a88fd0e0e 0x71c526482d91da)) (q (w 0x23ac1e48b9a9817 0x20b44788bf71737 0x176438383bf0b0a 0x168447a88f911fa) (w 0x23b417e86e51812 0x2a64406482d8fca 0x2ddc47888eb1552 0x23bc213844b0aaa)))) (q (q (q (w 0x22fc47487e5105a 0xefc21d88f511e6 0x1f9617e88fd11f2 0x23d2406c99711e1) (w 0x20b647c857d180e 0x1764383880d15cd 0x23d447c82fd11fa 0x20363f288ff144a)) (q (w 0x265e211844b16ed 0x265c47583c91059 0x23bc47e88f51532 0x2fa447f8a4111da) (w 0x23fc52088ef101a 0xbf617e83bf0fca 0x7fc5d786b10d25 0x19bc33985f704da))) (q (q (w 0x125c30e84751776 0x12ac33947e58846 0x20b60d98ba4901b 0x165424083571749) (w 0x161c47988bf11d2 0x210c42287c70e0a 0x171411085e886af 0x1fbc2d485e98b7e)) (q (w 0xedc3c487c50fb6 0x1f8c1ab85290a4a 0xf2437f88491056 0x23a43828ae711da) (w 0x180c33c88f3117e 0x23d436286570876 0xbf43f288eb0b0e 0xd5e460803d077e))))))) (q (q (q (q (q (q (w 0x1e2647383a10b3d 0x23c43f2c4a70ce6 0xbf41df803d06ae 0x147408b886a86af) (w 0x125c58c49978a7a 0xd5c17e83bf007a 0x2a645df8b18975f 0x23c42be8baf15ce)) (q (w 0x23f438082fd007a 0x129c58c4baf86ae 0xf41ab8baf17d3 0x7fa1abc2fd077e) (w 0xb9c54e866f0bee 0x1a4c37d84470896 0x112c58c4baf8d5a 0xd5c47f8baf180f))) (q (q (w 0xbf41df803d1182 0x5341b888e486af 0x12fc59a437182b2 0x143c2ef8019098e) (w 0x1ebc2df85c508c2 0x1f4442287e70f32 0x165452187cf0f8e 0x19ca3ccc3c90e12)) (q (w 0x17c225825304da 0x18744608b1d06ba 0x2b7c1db47af884e 0xd5c3d788ee9487) (w 0xbf601e83bf05fa 0x187412883131741 0x2ed40728a0d001e 0x272a1abc8c10a3a)))) (q (q (q (w 0xac442c47af8d5e 0x2ebe0da8adf91ce 0xe744734c0d974a 0x1abc33986dd181f) (w 0x2392608c03d0f5e 0xaec11e835906a6 0xc1c18088e286a7 0x2cb428386dd0632)) (q (w 0xd4c30e840b0a8a 0x21143b487770f72 0x16643e787c70fa2 0x11ec252885917e2) (w 0x1ebc15d86af1822 0xf42a08aaf11da 0x102c11d866e8ed3 0xd4c2df861d0bae))) (q (q (w 0x202c3bc87e30f3e 0x2124425877f1056 0x23ac1e486ff109e 0x23d447687af0ed2) (w 0x1da601e8541155e 0x15223dcc7d10f81 0x53c205834f1426 0x22140ff88e5153a)) (q (w 0xd8c1738355162a 0x1abc46086fb0ade 0x1c143b447c18576 0x2abc01e87c111fe) (w 0x19ca3b4c8f10a82 0x1f065cd84a1181e 0x216441587391651 0x21ac18084b30eca))))) (q (q (q (q (w 0xcdc08888e50ce6 0x239c4ff8383073a 0xc6418388e30f82 0x1b644e586dd0bae) (w 0xd5c4768aaf0ed2 0x168447a803d0a82 0x1abc34982bb0d1e 0x5cc2a8435785fa)) (q (w 0x28340078ba10ecb 0x2ed436e80e5061e 0x2f4c5d047698a3a 0x18742a8835901d2) (w 0x1f3e5d688e48f83 0x86c382855311e1 0x10b447583c91552 0x23043b488ed0f82))) (q (q (w 0x1f7c37f421b91ea 0xd7c4fd88e48ed3 0x18742a8823d028e 0x86c47f435f8576) (w 0xf41ab88ef0ab6 0x1abc34785a10d26 0x444180421b85fa 0x1f065d188f486af)) (q (w 0x1e923efc4fd05f9 0x2ccc2a4889f02ae 0x11dc42c840b011e 0x11ec248848d16ee) (w 0x20e43e387bb0b2a 0xf3c4218847108a 0x2e7437f83c1078e 0x23cc45f88e911f2)))) (q (q (q (w 0x2c623f1c8ed11ea 0x23f401e87e30276 0x11841a98b9e8277 0x202c23d87790f3e) (w 0x213c4258b190efe 0x23f41e486ff173a 0x53c3e747e391ea 0x159c44247cf829a)) (q (w 0x187420585490f9e 0x20e43bc87bb06a6 0x1bfc42788470efe 0xf43ef82fd0d26) (w 0x23c454c813a86a7 0xf43f188eb06a6 0x1a3c2d086930436 0xd3a09dc8ed0fbe))) (q (q (w 0x23943e783538ed2 0x15bc1b18355110a 0xf409d88ff0df6 0x1f7c34982bb05fa) (w 0xacc1d0818a8277 0x1bec25084a50aee 0xba41738b9d1526 0x92c169847503f6)) (q (w 0x94402f805b00aa 0xf04506800f0c3a 0x2ed457380e50626 0x150409d851d0a32) (w 0xbf41de803d1182 0x1684349821b11fa 0x118202ac7df0d1e 0x2e7458c847b14b6)))))) (q (q (q (q (q (w 0x23f41e4835f0816 0x23c454c88ed11ea 0x7f4169413b8aa6 0x3a40ba82530726) (w 0x18742a8835900be 0x4ea174c42d0aba 0x23bc17488eb15ce 0xbf401e88c100aa)) (q (w 0x1a3c2d086930436 0x2b9c55440558fbe 0x23bc2c48ba48277 0x1a4c02a813b05d2) (w 0xbf401e88c10fbe 0x185c031843680ab 0x2f3c47c413b8c32 0x159447842e991ea))) (q (q (w 0xd56380870911fe 0x23cc45f88e90f31 0x15de08888e286bf 0x1da62d0840b0c2d) (w 0x1de65fa89b90b31 0x86c47e835500a9 0x2cbc2a3405585fa 0xf24230421b8dfe)) (q (w 0x2bd422383be85fb 0xf402a85ab0c2e 0x2a642eb86ce80ab 0x14621aac8fd17c2) (w 0x17ac337479987c6 0x239c0ed88588f77 0x1f8e03e81968fbf 0xf04232482b829a)))) (q (q (q (w 0x3ec40585210f3e 0x1f437f8a951096 0x1f453881968f3f 0x151c3e788849017) (w 0x16b60f885ac9073 0x85216ac1ef05a9 0x7c42d8421583d6 0x94e0f682528b63)) (q (w 0x96212ac1ed04a9 0x7b412b425983da 0x8660f5821884af 0x96a169c1ef05a5) (w 0x7bc4f6425b83da 0x211604a8ae09087 0x26b2122c1e50489 0x16d42f248478e0e))) (q (q (w 0x1aa62dc86a88bcb 0x107a1eac3a907a9 0xeac20e441f8756 0x106e1d5841a883b) (w 0x1aaa2f3c5b50bcd 0x16e435346ab8b72 0xb160f382c48d4f 0x18ea103c1e3040d)) (q (w 0x16dc31b463b8b6e 0x13461d684d08c6f 0x133a266c3ad0999 0x79412144cf875a) (w 0x8260f182088487 0xf421e9c3a907a5 0x7a42d343a98752 0x16960f485a487a3))))) (q (q (q (q (w 0x2a3a2d3c1e90b51 0xf6454d45a9822e 0x212e2c4899e9093 0x2d92460c57d0a91) (w 0x15fc5a4499f8756 0x26e61d58b34935b 0x1e924f6c57d1659 0x160c5ab43ad875a)) (q (w 0x1d4e38587528f4b 0x1de2405c58f1015 0x29ec53f47798b06 0x83e003820e941b) (w 0x238bc7170001 0x1c4400047198e32 0x1c4e38980008e23 0x7ca000c7150001))) (q (q (w 0x1d0c0f947158e82 0x1d0e3a281f28e83 0x7ca3a2c74703e5 0x1e0c1db41f38e92) (w 0xede3c383b68e8f 0x1cc237fc84f0dfd 0x1dfc39647318fa2 0x1cce3bf87328e5b)) (q (w 0x1e323a4c8310fa9 0x20cc388477f9062 0x1d0641987408e23 0x1f5a3a3c8330e8d) (w 0x208c3a747839046 0x1e1e41187ec8e9f 0x1d0a389c8230e25 0x208c3c247439046)))) (q (q (q (w 0x1e3640187d88f0b 0x1d12000c8030001 0x200c1db47459006 0x1cbe3e2872e876f) (w 0x1c5a3d5c7c50f55 0x1f1460047178f8a 0x1cae3be872a8f8b 0x1d723acc77d0eb1)) (q (w 0x1df438c475d8efa 0x7ae0f5800e8e33 0x3a0fbc1f7001d 0x7b400741f183e2) (w 0x7be0f7800e83db 0x3a0fac1f5001d 0x2364007477d913a 0x1f56441800e8fa3))) (q (q (w 0x3a3ebc8dd001d 0x1c0ff400f90ae 0x2e00581fe800f 0xf42006c00d03fd) (w 0xebc2d241ff875e 0xebe1d785a687a3 0xf420ffc5b303fd 0x16cc1d743d18b66)) (q (w 0x16962c68bca875f 0x27b22d3c5891695 0x16343b347d98e0a 0x1fb62c28aaa8ecf) (w 0x1523bcc7050ef1 0x2fa4174480395e6 0x16fc2eb86d911fa 0x1a442d08a2315fa))))))))) (q (q (q (q (q (q (q (q (w 0x208e47a8803007a 0x1a24418c4470c2d 0x200c01e88231067 0x149c3e2482380aa) (w 0xbdc006484f8a5e 0x239c1cc839d054e 0x8cc4198bed11f2 0x23e4253866f0ce6)) (q (w 0x23ac1e4882317da 0x13945fb80e101da 0x15401e8aaf11da 0xbde40183bd11ea) (w 0x22141ccc7cf0435 0x200c25e839d8ad6 0x16c543482380aa 0x211423a483388ea))) (q (q (w 0x227c24a842310af 0x220e2c3858911d6 0x208a44ec3c108e1 0x200c02a84e11106) (w 0x2fb43f288f89047 0x200c01e82f71046 0xbde401855511de 0x1543f2c44715e5)) (q (w 0xbdc01e85ab0c2e 0xbf620982fc85ef 0x1e6a401ca2511fd 0xbf4475482394be) (w 0x19d2441c47b0942 0x194c13a81f90bfe 0x20260a7880891b3 0x1a3a46ec30b1085)))) (q (q (q (w 0x13f44f6c2f70b5a 0x284e1df84f7077e 0x296e005800703dd 0x1e40ce8807113d) (w 0x12540d4842508ea 0x293407d80e5150e 0x201e28e8bb515ce 0x1254422844708e9)) (q (w 0x161c2c488eb113e 0x1a4407684bd073a 0x23bc50982f70b5a 0x53c44249ed93da) (w 0x227a538c56b0a8e 0x3b4348485790ae 0x11443394a7f89ca 0x293436e83a51537))) (q (q (w 0x1c0440143a5894e 0x23f41d288e69007 0x200c47e89cb1006 0x30221d2ca1313da) (w 0x26fa401c3bd0ad2 0x13cc131822307ee 0x197c33086d10d9e 0x269c0bf818106a2)) (q (w 0x20ec3998725152e 0x18943768841107a 0x23e41b4814f0bb2 0x15ac2258b3d110a) (w 0x10ec45f88e911e6 0x200a131c8ff11ee 0x13ce17b8a130b5a 0x2aba401c6491631))))) (q (q (q (q (w 0x23bc41a89b3100e 0xbdc50985ad0d2a 0x20f604988e6900f 0x201c37689ed86d2) (w 0x23fc34b856b110a 0x284c1d284f30d5a 0x15ac5d986ec89e7 0x2e9c13188e4900f)) (q (w 0x1b0c0fd82d70bfe 0xbdc47783bd144a 0xe9447a88fd0d2e 0x98e5098a4d0352) (w 0xe7625e839d11dd 0x23bc1ce85891759 0x23ac2708856873b 0x29c42c38aaf0b12))) (q (q (w 0x23944038835141e 0x23bc223844b073a 0x198a1cec8ff097a 0xd2430640b7816e) (w 0x98c356839c900f 0xe9427986971426 0xe761c988e284c7 0x23fc47c864917d1)) (q (w 0x13ce47e87010e0e 0x3ec5e048579426 0x2aa637e8b591646 0xd442a486070de1) (w 0x2aae3b98a5f148a 0x76444f8aa910d5 0x1cdc5268c0b0352 0x22140a783691556)))) (q (q (q (w 0x1bf434b88f70ad6 0xe0c47288ff11ce 0xbdc42b86ad11ce 0x1c5c3af48579426) (w 0xb6c08080ff058a 0x5fc43585a7019a 0x302c0d481d9113e 0x53c45f88e9149a)) (q (w 0xd4437882410c0e 0x1ccc39288351012 0x1f0c507814f06d2 0x23bc2b58a71110a) (w 0x23fc25e869711ee 0x1ab4473838311ca 0x98c37e885709e6 0x284c17b8679074a))) (q (q (w 0x28ec28840cd91de 0x52c1a742638da6 0xb6e2108b76858b 0x33650985550199) (w 0xe962538bed11f1 0x1692279c76b0601 0x13dc57a46f1829a 0x1a4427c86948ebf)) (q (w 0x284e537819690af 0x1f3c2a44a3b88ce 0x29c620989d30f72 0x239c554c38511c5) (w 0x2e9439181ad0b4a 0x128c42c87cf13a6 0x2aae47b8a7111d6 0x1e4570c197113d)))))) (q (q (q (q (q (w 0x102c4728475071e 0x1ee43b985491012 0x1f3c4e98b890e46 0x11c402e843895eb) (w 0x2bd44754b2988ee 0x2aac2cf81a914e2 0xaec47b88ef11fe 0xf8c53888ea9557)) (q (w 0x23dc55588ed0a32 0x23aa555c69311de 0x2bd62c38aaf0f32 0x13f447788851556) (w 0x154c2b2856709ee 0x19d413a86529557 0x2b5c5a64b2f8cde 0x2cd647b88f91682))) (q (q (w 0xefc06682f71555 0x43c08487189557 0xf044da4b498332 0x2d5e3578be49697) (w 0x300a5b2c4d50f31 0x1f43ef4b9b897a 0x2d4c3e189d1032e 0x6a45ff889f029a)) (q (w 0x2aac2b58885149a 0x65a5d0c2f711ee 0x6843e7889f0e7e 0x15ac23a888500f2) (w 0x125452681a9088e 0x2d7e25e8b5e9747 0x2aac5d08ba311d5 0x2e8e02d82569743)))) (q (q (q (w 0x102c2098a2111d5 0x2ece38c87ac975b 0x2c0068007150d 0x2f2e25e86929783) (w 0x2fa62eb82010ba5 0x26da509ca1308c5 0x122c5094bf5863e 0x5345914a1380fa)) (q (w 0x74c435888517ef 0x20da5ffc1a903b2 0x20de47b88f90c4a 0x284a408c81106a1) (w 0x17ac59e4a138362 0x300e31288f89803 0x15de4ff83850aed 0x106a05bc625016d))) (q (q (w 0x176a20dc60b00a2 0x148a2edcaab1742 0x11dc422811f09c2 0x23ac44f849507c6) (w 0x23bc55785870b12 0x33455585db0aaa 0x23e45ab88fc8bb7 0x159447f87030e02)) (q (w 0x2aae06685db077e 0x23e43808c0111f9 0xbdc5128bed11fe 0x176c55583a5019a) (w 0xe66262839885ef 0x21643e781ad1731 0x147425180fb13fe 0x13dc1cc88ed15ce))))) (q (q (q (q (w 0x154c4778567110a 0xe9617b88fb077e 0x23bc1d2858913fd 0xe9647383bf0aa6) (w 0x11922edc1ad1015 0x26e203dc07b079a 0x151c2a48ba18996 0x208c2a24bed8b0e)) (q (w 0x104c2c384c51106 0x1182441c4a111d6 0x2e3c3764c0f8782 0x151c3da88469823) (w 0x2e623dac4c50a62 0x1ed4476851d01f6 0x76444f886b029a 0x159c44284f7038e))) (q (q (w 0x23ec34c855311de 0xefc2b288ff05ee 0x239c0d488f911ea 0x188c37447b58b3e) (w 0x16245fe889e9827 0x154c47787b517fb 0x298428847b5877e 0x131429881030a8e)) (q (w 0x65439a86e8982b 0x147407d8b190c46 0x21ac0a68c1511da 0x13dc0e381d9113e) (w 0x6a417b88fb0d32 0x23fc2b388850b3e 0x1ed42a988ef0aca 0x239c1d283bf11fa)))) (q (q (q (w 0x1ed65fd889e8e6b 0x23bc1d28bfd0e69 0x1bb21d2c3bf0aa6 0x26cc4728369106a) (w 0x23fc39ac8e70706 0x1a642b38bfd910a 0x23fc17b88fb11fa 0x23ba60ac3bf0aca)) (q (w 0x4141314af595ea 0xe9457a8c1484c7 0xe961df855309ee 0x295260ac3991109) (w 0x2ec45fe8b890cfa 0x3ec3e7830f11c6 0x221460a88ed0a3a 0x13dc2b286dd0632))) (q (q (w 0x154c477856709fa 0xe9417b88fb077e 0x295457a89ca94ab 0xefc27e84f70aa6) (w 0x220c47b4af5874a 0x220e573813b11da 0x13dc47d84a11716 0x16bc47a855311de)) (q (w 0xefc27e82f717ca 0x15143dc87e697fb 0x305620983c90b7e 0x305e19783351781) (w 0x5345918b270a8d 0x71c0ec889f10d6 0x2ff45134c198352 0x2abc2c4851d113e))))))) (q (q (q (q (q (q (w 0x13dc1d28af514aa 0xe961df855311de 0x17400183ef08ed 0x29565bb8439144f) (w 0x1bb4404867d0a8d 0x2abe3118bdc8cfb 0x2dc257ac6230c2d 0x2f9c4728101057e)) (q (w 0xe141c1886b11c6 0x2dc60d481d913fe 0x14625fec195113d 0x9c432a4c1b981e) (w 0x185c60fc621183b 0x1e6423485af1843 0x2ffc44f4c238a32 0x3ec2904bff838e))) (q (q (w 0x309e0828510984b 0x1a02131c31f04c5 0x1fba614c5a10d2e 0x1c643f84c2b8f8a) (w 0x30be31e813a985b 0x2dc2618c7c50ffd 0x71c442889f029a 0x1fac2f24b7183a6)) (q (w 0x1745434c338e82 0x2ed40718a86986b 0x2fd45544c378a3a 0x46c5434aa98d32) (w 0x1f8a5fac51b159e 0x2164442889f0296 0x6a40ed81d3038e 0x18cc31889be9873)))) (q (q (q (w 0x30ee312865e937f 0x30f638c879107a5 0x1472610c42d1841 0x1a5c36e4c3f897a) (w 0xc46188851c9883 0x2022621c69717b9 0x40415f8195142a 0x53c33e4809829a)) (q (w 0x28561e485be8cfb 0xe92622c14d0a8d 0x20ac42c4c47949a 0x302c0ed89d1113e) (w 0x22140d488e70dfe 0x23bc47583a50ad6 0x31260e988e69057 0x1512415c82b188d))) (q (q (w 0xa42914b6196c2 0x312e2eb866e988f 0x1ef44d38c4d8d9e 0x2ef44754c4f8a8a) (w 0x12f428c4c5191f2 0x151462ac3c118a7 0x19ba62cc99118af 0x280c324859508f6)) (q (w 0x16ec2f24c5b93a6 0x1d1c34787eb0b5a 0x15141fc847d097a 0xefc27586b30b2a) (w 0x1b3c2eb822718b6 0x26dc4d38a5f1406 0x104c5118b8913a6 0x23ac47488f311ee))))) (q (q (q (q (w 0x316e32b88fb11de 0x313e2058445189d 0x23d458c847b06bd 0xf447e85a10b56) (w 0x313e627861686bf 0x15425e835f0276 0x23ac47e8c5b007a 0x316e47688fb11de)) (q (w 0x183c30482650c75 0x1e142d087fd18bb 0x12fc240847d0d1e 0x280c2a28595097a) (w 0x2e244e98a5f0fea 0x195c47488f30826 0x20c409d4c5f8d2e 0x23dc01e835f18c3))) (q (q (w 0x23ac4768c5b18be 0xd7e47d88ff11de 0xefc2d086b30d1d 0x19bc31186490c12) (w 0x15142ca84bd08f6 0x1fd450186cf0bae 0x2e244e989a714be 0x239a62dc4131446)) (q (w 0x17bc1398bc106ea 0x1bec225866f0ce6 0x315c2304c5f8c92 0x16543e38a59141e) (w 0x17bc1398bc098af 0x315c23d866f0ce6 0x290c2674c578df6 0x35c240847d18c7)))) (q (q (q (w 0x280c2a285490b2a 0x188c30487f90f72 0x316e62d88fa8ff3 0xefc62785ab180d) (w 0xf402a84bd09aa 0x23ec47e8c5b11ee 0x316e2098544989f 0x301e3248c5f180d)) (q (w 0x1fe437d82e718ad 0x23dc2d085ad0826 0x135402a868f0d26 0x1a5c60383bf09d6) (w 0x31441af8501189e 0x23bc47588e911e6 0x2f021afc8fb11fe 0x104c59847f98d6a))) (q (q (w 0x151422c85949663 0x28cc52f8a030a1e 0x301e5118b8913a6 0x5c1ea4c4f898a) (w 0x121c231899107ab 0x315e040878098a3 0x26dc36782270bc9 0x269c2d1867b0bcb)) (q (w 0x1fac3fe8c5d1446 0x2cc426187470f0a 0x1fae5c487f50826 0x23dc31e8c0d0ce5) (w 0x11ec240847d0fd6 0x274c5968a030b2a 0x23e447f88e911e6 0x238a606c8fd177a)))))) (q (q (q (q (q (w 0x31761c988e5057e 0xd7c4758c0d11e1 0x1e421afc8ef11e2 0x134606c0170e32) (w 0x26442318c510996 0x104c598860d0a92 0x1e845c487f514be 0x3032632c48713a6)) (q (w 0x118c62884cb008e 0x121c2a285491322 0x314608c851c981b 0x204232801b0335) (w 0x150c4dc8c51113e 0xf4434084bd0996 0x303420687c50fb6 0x197c36385d918ca))) (q (q (w 0x14e445f88e911e6 0x14f443585330a56 0x288c1a086ff13a2 0x274c3d08b8914be) (w 0x319624389b3100a 0x319e2b78571077d 0x31ae0d78c69910a 0x11940a38079034d)) (q (w 0x148425e83c10a8e 0x31ac44f811918a2 0x21ac2438599034f 0x1e845c48a5f0a7a) (w 0x2212636c9d31406 0x227c5a98c6f8ade 0x23dc59884bd18a2 0x31c6324863d077e)))) (q (q (q (w 0x19ca639c2b111cd 0x31d623d848915be 0x164c0d34c778b32 0x23e46388c77034f) (w 0x14f443588eb18da 0x280c3d08b8914be 0x15c409d4c6d93a6 0x31a60a68c6898e3)) (q (w 0x23f454c8c6d11dd 0x31440c8889e98db 0x1524231859918f3 0x297c3d08a03097a) (w 0x104c5c489d31662 0x31f625e854498f7 0x21ac01e8c7b11ed 0x166263fc4870a7a))) (q (q (w 0x297c3d08a03034e 0x15120d3cb8913a6 0x12f4640c6170816 0x23fa641c0550b56) (w 0xd7e478835f18da 0x2002636c4bd0a45 0x31cc3394c858e36 0x280c63a8594990f)) (q (w 0x20b42cb4c8993a6 0x32366418b189917 0x1faa647c2a91781 0x1fae2ca848108fa) (w 0x2e42648ca450dd1 0x188c01e88fb0d32 0x199411186d09927 0x17641e845e38bc6))))) (q (q (q (q (w 0xb6416f86830da2 0x1f143ed85e303e6 0x1ba437686330c62 0x291454b85390a66) (w 0x2d345de8341134e 0x121c34c8a231712 0x35418d8300992b 0x81c4dc81f3019e)) (q (w 0x170431983cd043a 0xebc32f8665173a 0x23d43a687db0bb2 0x320c2a387470f8a) (w 0x2a5c29c8533081a 0x2ccc3b58afd14be 0x288c5c48b4d177a 0x12f464984870dfe))) (q (q (w 0x23e464a88fb00aa 0x23dc47988e9117e 0x18943744c9791fa 0x291434c8c951933) (w 0x115c1af4c9b9712 0x23f464d85410b22 0x327647988e9117e 0x1a0264fc1a90b31)) (q (w 0x23d41e883dd18a6 0x9a433285d90d8e 0x1f143fe87db131e 0xfc447488f30f0a) (w 0x32842068c589943 0x23f454c8533090e 0xd043dc87a118f6 0x23a445f8c9b1446)))) (q (q (q (w 0x280c64f8c9d11e6 0x14f4435848713a6 0x2a5c5de8a9918ca 0x13a2632c8fd169a) (w 0x326e290851901ce 0x4ec2d78c9d87ba 0xd7c31e83b90776 0x328654c859111fe)) (q (w 0x19c41d385d7172d 0x2e945cbcbaf11ce 0x1ba4376862306c6 0x269c33c8ca10d32) (w 0x23f45c48a451446 0x328e31e8c769943 0x1ba4376826b0c6d 0x328c47f86990c6f))) (q (q (w 0x166423e87850ffa 0x115c47488f31942 0x14e45c48a4511f2 0x328647b88fd0a66) (w 0x2e640cb801317d9 0x704442889f029a 0x166424488590392 0x70645f88f30352)) (q (w 0x2fb61ee85ed0b99 0x55c23380810e31 0x314428c889f0782 0x15243d088bf11d2) (w 0x12f44e987b90826 0x11f43c58b310996 0x21ac0e08ca118f6 0x2a6429c85330a7a)))))))) (q (q (q (q (q (q (q (w 0x31942a088e911e6 0x274c50187b90e46 0x18f464441c191fa 0x175c56e4c8991fe) (w 0x1a64650c6cf0dd2 0x291451189a71912 0x280c2ca847b1712 0x18b40f94c8993a6)) (q (w 0x1ba437682df044e 0x1a6459587c50d9e 0x23dc59887eb0986 0x1654240847d1912) (w 0x280c4d38a450382 0x23cc4e98a231712 0x23e447e88bf11d2 0xeec64e41c198ca))) (q (q (w 0x319615f80928fd7 0x1472644c5a10d05 0x47410a4c9d81f6 0x1472652c02b1947) (w 0xf742e64ca7833e 0x176447a85ab1953 0x2a5c47b865f0bae 0x32ae2438b4d18f6)) (q (w 0x31fa656c11d0a41 0x14f443586231956 0x1bec1b8889e98ff 0x12f434481190a8e) (w 0x2e741e085190a42 0x297c47f85a10b56 0x121c63d88f71712 0xd7c1dc813b11f2)))) (q (q (q (w 0x31ec5018c9f11ee 0x15042c8845713a6 0x31fc243853d10d6 0x70447d8a9911f2) (w 0xf74290435f91fa 0x327e18d86d098ff 0x87410381f30d4a 0x17641e685c10cca)) (q (w 0x22fc47988f5173a 0x2a5c51189a715fa 0x4ea657c8f9169a 0x1f6c1d78caf0b56) (w 0x18c43a387c50e9a 0xee465586230c66 0x23cc63d88f7192e 0x14e42a0845711d2))) (q (q (w 0x70447d8a990a66 0x121c47e853d10d6 0x4ea1afc35f11f2 0x1ea42674c978772) (w 0x15241db889f02a6 0x12f452f847d18a2 0x104c5988b8918f6 0x2fb263dc8e911e6)) (q (w 0xcb45e04cab8b56 0x2ebc47383a70666 0x133a657c1a9174a 0x2ccc46084cf81ae) (w 0x1f6c1d785bf08b2 0x11f41db87c50f52 0x1b1c1b18caf0b32 0x291450186e90dde))))) (q (q (q (q (w 0x2e244e98afd14be 0x188c47488f31446 0x23d431e88ff0c82 0x31ec47b803d1956) (w 0x14ac299853d10d6 0x19ba657c8fb0a72 0x2fca658c3ff07fa 0x323426a83bf0956)) (q (w 0x100c3384cb380aa 0x4642904cb58ce6 0x32d45d7889f196f 0x280c63b8cb31962) (w 0x23ec5c489d314be 0x14f44358c7b11ee 0x32bc29c852b0a66 0x23f40e08a9906be))) (q (q (w 0x31de655803c86bf 0x133e46084cf0a89 0xf5623183d508c1 0x15042d58c971905) (w 0x32be1af8bbc98f7 0x239c659c2b10ce9 0x16fc65dc5d71973 0x1f6c26783af08b2)) (q (w 0xedc3e288590f52 0x1a8c23d847d0912 0x291450186e90b2a 0x2e244e98afd14be) (w 0x23fc47a83f11446 0x180c31e8c77007a 0x140447d88e911e6 0x192447f44cf8c46)))) (q (q (q (w 0x13ac27783bf0dd2 0x31e42334c778c46 0x23d441685bd10d6 0x13bc63b86cf17da) (w 0x1684240847d18c6 0x1524304859501ae 0x1fd452287a11406 0x2cb425e89a714be)) (q (w 0x2cc45118b8913a6 0x188c26788f70826 0x133e28088e911e6 0x280c2ca847b1919) (w 0x133c5c489d314be 0x70447d88fd06be 0x32d22deccaf11f2 0x1654244885918e6))) (q (q (w 0x133c2de89d31406 0x7041af8caf11f2 0x13bc62645bd91fa 0x11ec240847d18c6) (w 0x280c2a4859501ae 0x2e244e989a714be 0x23dc2098b311446 0x23cc28084cf0b7a)) (q (w 0xd7c0e088fd11d2 0x3022267ccaf11f2 0x11c23345bd8b56 0x644dc870d0a92) (w 0x1f6c1d785130b8a 0x165423e87c5148e 0x2bf452f87a11406 0x288c5c489d31466)))))) (q (q (q (q (q (w 0xf2460384bf098e 0xfc42de88f5189b 0x180c31e803d0776 0x23ec45f88e911e6) (w 0x12f465788f90382 0xd7c26788ed180e 0x144c009846698ef 0x11f41d68c798796)) (q (w 0x18342ca804d0902 0x1fd43d08a030a92 0x2e244e98a3314be 0x31dc47b84131446) (w 0x301c45f88f30c46 0x31de1af84cf11da 0x4ec62685ab11e9 0x180c02a83b907e2))) (q (q (w 0x115c45f88e911e6 0x301c25e88fb0a82 0x183c1e481fe989b 0x1c34023804d08ce) (w 0x1f1452387db18f2 0x15242ca848108fa 0x297c3fa87a11406 0x288c5c489d31466)) (q (w 0x31dc62688f70826 0x23b460384c7097e 0x22fc47488f3099e 0x185a0e0c35f0382) (w 0xb84354435f8b56 0x135434744cf8daa 0x133c36746a98d66 0x301e35a8690899f)))) (q (q (q (w 0x118402580130e31 0x34c2684c4d88ca 0x2e9263bc50f0a26 0x31343d64c8d835e) (w 0x143c28980d309a2 0xf42f689aa995f 0x32f430488f6997b 0x7fc63b83c108b2)) (q (w 0x1f1452387db0f4e 0x23d447488f30902 0x179265fc8fb0c46 0x31da2f2ca23134e) (w 0xfc41db4cc19486 0x31dc25e87a900aa 0x23ec47488f30a1e 0xefc26c805498ef))) (q (q (w 0x33160b38a869987 0x1332663c4bd0d1d 0x3326341868101b2 0x332e26e8cab00a9) (w 0x333631f84270c2d 0x1194230804b083d 0x48c08d8b82999f 0x137c5434b8397de)) (q (w 0x3ec08c8bfc97df 0x33461e0852097fb 0x323a3c3c7870ff9 0xac41d347fd8bde) (w 0x1bb418c836311ce 0x2cae595869919a7 0x23fc2b18c8d1109 0x122442c8b2b19ab))))) (q (q (q (q (w 0x291450181a90b2a 0x23f45c489d3165a 0x2ef447c81c111de 0x335e38d87f09657) (w 0xb7c11383f11865 0x1b3c369835504d6 0x22fc47986e90dda 0x330a1aac8f511fa)) (q (w 0x17b41af8c33884e 0x31da65ec9ab197a 0x32f41aa83c10d46 0x23b447788fd0b56) (w 0xd5647c88f511f6 0x1fc431682df0e35 0x1ba437686cf044e 0x288c4d389b70bca))) (q (q (w 0x321a2f2cb89148a 0x23dc2f286a3197e 0x115c45f88f306aa 0x23e447681c111fa) (w 0x269c5198b2b177a 0x2e2452287f51446 0x216423e848108f6 0x274c50185950912)) (q (w 0x291466989b686ab 0x33022f2c1a91712 0xd541e485e50d46 0x70447e88e911e6) (w 0x2cac5de88f911da 0x12045118a33165a 0x1654244885908fa 0x2cb466a89d31406)))) (q (q (q (w 0x1b3a1aac1c111de 0xac10a4b2b9976 0x2cf42e38518990f 0x15ea65dc4dd1996) (w 0x10cc65ecaf902d6 0xee41dd851d1706 0x1a3c65d85ad00aa 0x1a5c34c88fb09ba)) (q (w 0x2cb42c886e50bca 0x274c501859508f6 0x32ee5f68a408bcb 0x1462414c1af1051) (w 0x179466a4cbf87ba 0x280c2ca848910b2 0x2ef447c89d3165a 0x704477835511fa))) (q (q (w 0x16f41dd805486ab 0x330665f80548bcb 0x23941b482bf1579 0x51c0b58173110a) (w 0x47421988e30aa2 0x265c28e8bb5150e 0x2af634c853d10d6 0xf4431b8a011991)) (q (w 0x291c3ed87ff0f4e 0x6d442c46378f8a 0x10242cc889f0962 0x205c01c8a030232) (w 0x174c340811d042a 0x17b42d089db0a42 0x11f41df8bed07ba 0x12f426986370876))))))) (q (q (q (q (w 0x23a44798603157a 0x23bc299852b0a72 0x1a6432b853d10d6 0x52444240398b76) (w 0x2041df870d0aba 0x51c2338043163a 0x2ff41e08a87113e 0x147428c8bb518a2)) (q (w 0x21ac45f88e9132e 0x31d41ea41498a7a 0x1e3c3d38cc90c0a 0x188c3158747148e) (w 0xd0452287a10dd2 0x23dc5118b8913a6 0x23a447985bb0072 0x1a64299852b0a72))) (q (q (w 0x153455e403991f6 0x1a6437486230c2e 0x18ac5218cc887ab 0x1ba41ea88f70b46) (w 0x288c5c48341148a 0x1a6401c88f50b5e 0x23bc47488f311f6 0xe6299852b0a72)) (q (w 0x10cc1dc83bb1979 0x5221eac4dd00aa 0x3ec2cc819908b6 0x21ac628889f0a3a) (w 0x6a45cb41498a7a 0x18ac1b18a470292 0x23cc37486ed0c46 0x227c299853911d2)))) (q (q (q (w 0x274429e886b18a2 0x291451189a70dfe 0x274c50187a11712 0x2ec20a4c51907ba) (w 0x1a5c36586930576 0x16b43af8c088c6f 0xf5447b86370292 0x3ec08e8a8711c6)) (q (w 0x13744cb851d176a 0x2a642c886e50072 0x14f443581c111de 0x328a01cc8fd06aa) (w 0x276c29085d30452 0x29041ee85ed196a 0x32c45fa41498c7a 0x185c219854d1482))) (q (w 0x52631e81490b5e 0x1a0c66480d91765 0x10c36382050d02 0x2a1c47185bf0b8a) (w 0x14645da811d0782 0x22fc47489970a3a 0x14f443585330a56 0xc6f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(28,614091103686223864886956113999),(30,1094505017351143598),(32,515043509127709532471063355532),(42,1094503916161794222),(61,100949106390483070995275783),(73,12953436218),(76,105563787747463),(77,864778549428609102),(91,38690238422652149052342320),(93,4722875449008146071632),(102,1094501168389357742),(111,13208990287230585815110),(157,8707921672962785788108),(164,626470808782878214015415599257),(188,981886983952629915),(189,123709286916303),(211,23112392242658551927306959123469792298658299510863),(224,74959820859558744682094671),(229,88521223381088),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,99515601338502),(255,194621209362531),(259,1324087979945549830),(260,1324114368224616454),(263,623993417178057513059625566343),(266,819750800968704134),(267,1035923583082487942),(268,1035927981128999046),(269,576512435457507354),(285,12323366345242449625158),(289,1342104577746755594),(290,1342130966025822218),(297,837765199746654346),(298,1053944579064430763),(299,1053937981860438154),(300,1053944578930204810),(301,1053944579064422538),(305,2596448045819238029366478682644505),(347,1080969475564880016),(348,1572959),(354,11584825526706189361181),(361,837769598330101906),(362,1089973376486105234),(365,69521315265630145689002184),(372,108207716328588271648784454),(377,12684796050),(379,133605763907758),(382,826976288808761382545797021775),(392,968389381022212263),(415,3514711),(416,3449203),(425,4722789854223926706202),(426,74959820859558744682070095),(427,11437373169657520209951),(431,1094504467595583690),(440,9334903777290224918555),(460,52592996037684879046664221),(462,11678244918),(466,1013422079767593088),(468,12027664488512367419398),(470,2028466291749516060052333485178886),(471,194621209395299),(475,14794739153262386675778),(488,194620672491619),(489,12027736546106405347334),(490,623995230714351888642495332491),(525,7343049349592778218679346689310795),(526,12175328513094859710474),(527,12175328519691929477130),(585,2028478670243140771177216585777168),(614,12470404365078758055954),(615,7627107077052457967525339046019156),(616,12470512453668838203410),(627,1103514963975757970),(633,1950089428668399638),(641,309521584070567438007627341874),(644,3039591),(645,9298275992726473170974),(655,118211594076231),(699,106114549735447),(717,871548476862227118711013711904),(722,10551929453568162258970),(723,3357640720225304567830),(724,118211795427475),(726,15705358563),(727,16242229475),(728,16242262243),(734,76171477315286115515269330),(741,133056142303399),(744,1044962122311188519),(749,24181431293125247895814161),(753,931042135440921994812029796393),(754,76171477315286115515252910),(755,13282196222757367775272),(756,7302553858654636807934968194465862),(795,4126125181804858188639876288527372633315688537),(796,2515288693821595292415957181939756),(797,13429788193594314162220),(803,8670987641972487217325),(830,517286693199637728055689100903967571271709),(851,13724918087124272185396),(852,1139544311555875029),(853,13724936103172250435636),(888,86441553801710807428620317),(895,28992077918),(902,14351864145614343323654),(903,8486466158039661658246),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,14942159955973048975366),(908,15089733908562725388294),(909,15089887040847405711394),(910,1661898639633449068),(911,3449143),(912,2941239),(913,3514655),(914,3547451),(915,14020647019878414262380),(917,3350799),(918,3547417),(919,3318043),(920,3514653),(921,3547421),(922,6420043467130489520157),(926,11548112178695171801122),(927,19261292638),(928,14499591230488700059682),(929,14647165183078376472610),(930,14794739135668052885538),(931,14499591248083033849922),(932,3187043),(933,139104933011640),(935,3252519),(937,34156139369260889318031440),(940,3350827),(942,3350833),(943,16309305557),(944,13651153631026661179442),(945,1085484072456282316),(946,986403780672577675),(947,4722762847470307696671),(948,129758143471691),(949,3547447),(952,3383611),(953,3416379),(956,4612122917624390877215),(958,711649014735487006),(959,3187015),(960,2028448957264014187361744988487686),(961,3252579),(962,14647165200672710262850),(963,2990441),(964,123709018218670),(965,15052993570294320398402),(966,3285347),(969,3187019),(972,127008023134415),(975,532352905987289403600656392209),(976,3514703),(978,316941969755170267668999782422),(981,3318099),(983,9187573055373639852232),(985,1711502557166149740),(986,123706736386078),(988,3514715),(989,1121528814205984976),(992,594280738511653838060591497304),(994,14942313105852063088706),(999,95663618760731),(1000,1035908187906162790),(1002,702641815480746012),(1003,1053922586415644778),(1004,563003285842886688),(1007,123706736386064),(1009,86441664446133808216096785),(1010,14161633480),(1013,1089998118048161993),(1014,284753715308032908034016755734),(1017,3383659),(1018,3416427),(1019,32342381659918175750930474),(1020,9335156016808080015528),(1022,72846377854950238275879057),(1025,76473708761179823231574216),(1027,109411771653769707727052827),(1028,20771520144003963081231980017037320217),(1029,24181431293125797785845777),(1030,1085497266327126161),(1031,7084382990303103352984),(1032,1715904447336759322),(1033,8634058125027579117706),(1041,2842959),(1044,64986182960357731689832477),(1045,68010121061590514520817758),(1046,95664021446681),(1048,129758144512205),(1049,62871780481830026556358790),(1051,72544183036800958848548924),(1052,12765930611110388129874),(1054,1425466),(1057,837771247731761298),(1058,113810124980367),(1059,13872496542763753201752),(1060,1085494517682479240),(1061,10551947470165694996502),(1062,23019389022),(1063,122408203798455938494070850),(1067,133605831123122),(1089,1477502318572165154248378282964861878432409217711563661403),(1102,114363102478407),(1120,1558298803491651610),(1122,819735405792378934),(1123,837749804301860922),(1125,1053968769527734371),(1126,927821796849270862),(1127,963850593868234838),(1128,981864992377716826),(1130,8264852994036614611039),(1132,5111781311226231937892173995409608),(1134,837771247530205330),(1184,117661569892447),(1194,123159664902239),(1200,1117010365936238687),(1208,1035951070201561183),(1222,133605361377478),(1223,13429788191944845393964),(1224,12322934001327489499206),(1225,196819561537571),(1226,113813011112078),(1227,64987511220504433540210777),(1228,3383655),(1229,3383583),(1230,9150666047626010296409),(1231,262466865186225991416331452422),(1232,6420237140058287759494),(1233,932357836364718222),(1234,932357836364963985),(1235,3449209),(1236,8264979067335235330075),(1237,1094503917638443206),(1238,316941969755201819257287737366),(1239,2892063),(1240,13023824671998182866958),(1241,27717009502),(1242,9150666051479267770566),(1243,4722911482202540408888),(1244,2028466290842674116885172300431366),(1245,23690477662),(1246,4722803383716452892704),(1247,20771479616325677961960456857401491490),(1248,3481959),(1249,1914086473058533414),(1250,4722911475605470642232),(1251,38690090862213657397018712),(1252,936862535235330183),(1253,1121530463741853896),(1254,1950088878576943126),(1255,116562259992721),(1256,3547423),(1257,28723642462),(1258,113813010628679),(1259,1058439931279917086),(1260,932355637073027214),(1261,118210788794503),(1262,86441664500191847218667534),(1263,123159933337695),(1264,8966176068551625236614),(1265,1013423728900579470),(1266,1135043461982617785),(1267,14020088512500382261301),(1268,118211527385238),(1269,72846340956976084891861126),(1270,95665900724253),(1271,139104596893867),(1272,105561438552154),(1273,1139543212648366288),(1274,1612413468148555846),(1275,1139547611231568050),(1276,1139543212648317130),(1277,4722789853673566847002),(1278,132506252337312),(1279,1581086),(1280,3121523),(1281,3514721),(1282,3481935),(1283,132506252288160),(1284,10589007612394208886816),(1285,119861130018911),(1286,529890930916863476570406436878),(1287,3383643),(1288,2892123),(1289,279802861550175732975517507601),(1290,13208337187768711700559),(1291,105562915291270),(1292,1008886590141939808),(1293,123709756678351),(1294,139103322120399),(1295,139103322103968),(1296,1040449725382910154),(1297,28186771550),(1298,16980385992),(1299,69521130771167260804972683),(1300,37782916841616125547069500),(1301,1085491219147604166),(1302,1135024764445753439),(1303,14430150806),(1304,12765570287404728147999),(1305,3449175),(1306,2810143),(1307,232759326963731751916523438102),(1308,3383639),(1309,232756606401022273084432007182),(1310,2547999),(1311,2810191),(1312,16980336840),(1314,3416445),(1315,14315123807345938333762),(1316,132506252378321),(1317,123155906289751),(1318,15101173920),(1319,1572894),(1320,1139547611231699122),(1321,1094504467595583658),(1322,579425459663930110651060027592),(1323,71032878368518053767520456),(1324,3383631),(1325,810746350761476242),(1326,139104395993297),(1327,3416411),(1328,2842967),(1329,1544786355342163994),(1330,136352327803005),(1331,1139547611097538785),(1332,1139547611097473208),(1333,139104933011688),(1334,136352327802993),(1335,2744607),(1336,52592996001656082027634717),(1337,1117015863494451230),(1338,1139543210836205744),(1339,136354475802753),(1340,7932928698149116207240),(1341,117659422408799),(1342,62871780463815627174445190),(1343,73753441132045579415355603),(1344,113261375897695),(1345,13208413754460270542886),(1346,1117005967889727583),(1347,95667310641286),(1348,8633787858466026315806),(1349,8929278060856559296542),(1350,73148646171804746002489439),(1351,118211795402899),(1352,132505111175335),(1353,9150670557827942449320),(1354,4722789838828884639758),(1355,3481969),(1356,1117010367009792089),(1357,132505111470256),(1358,129206173802669),(1359,1135039063399211180),(1360,1080987070167130256),(1361,6494024117452704669832),(1362,3383667),(1363,7084382987553988771984),(1364,3914935895328682162842828511313945),(1365,1094498418201002158),(1366,3039543),(1367,71633577741663380926431312),(1368,7674750867052342616200),(1369,968389380283645982),(1370,113812742193233),(1371,38690238458685894813351992),(1372,138551351058529),(1373,2028404384168011861222355525255174),(1375,3416435),(1376,1058466322848465038),(1377,129207784038539),(1378,1139543212648317098),(1379,123159128031327),(1380,1058469071358771295),(1381,1008906382693097526),(1382,123156980547679),(1383,968389381894381715),(1384,12507342870528068485154),(1385,8265073677015761117279),(1386,1053965468711075935),(1387,3481963),(1388,11585073225236054728730),(1389,1085497268072218825),(1390,132506722107501),(1391,132503030841360),(1392,86444616281004057234194446),(1393,1058466323049865370),(1394,14020102025498623565884),(1395,1035946125889749192),(1396,1116998264529805337),(1397,1573023),(1398,133605361377430),(1399,1040445877025054862),(1400,118211393167510),(1401,14161641672),(1402,129207784521837),(1403,118211393192086),(1404,1094495120404332698),(1405,111225898334040836727767088),(1406,3449191),(1407,1040449725315760270),(1408,114363102093451),(1409,968390482010407111),(1410,15101288648),(1411,864776898751209531),(1412,936862535503962271),(1413,133605831172309),(1414,968388282987135177),(1415,1058466322915647686),(1416,4929207434120662326116637918027847),(1417,118211594117267),(1418,16712106153),(1419,10589007612394208952352),(1420,9150670557827942711496),(1421,968389382498336903),(1422,120410617782426),(1423,986406529518846102),(1424,1135044011537268948),(1425,10551929440923711389721),(1426,12886204470),(1427,2842911),(1428,8634058125577939419334),(1429,7626782760942526372687358704123992),(1430,576514084926324768),(1431,9298244509318241714380),(1432,4722848419712927940687),(1433,563003285842837578),(1434,594281947437473454887581499466),(1435,127007620407462),(1436,1099011915513651410),(1437,232749654376493142173167042574),(1438,1135039612953886928),(1439,1085497268139204777),(1440,13356005721448725102666),(1441,109412682498185),(1442,109413823348873),(1443,1121528813870252208),(1444,67962582286409492337299852447543574538),(1445,9150666051479267770439),(1446,28455207006),(1447,968389382498762887),(1448,24093130846),(1449,104576031423285595509874717),(1450,23287824478),(1451,1121529914053157077),(1452,86441664356061815668711446),(1453,64987548258139110620332170),(1454,5756068777307792465944),(1455,1040449725315334227),(1456,35063091961365645899743306),(1457,900821639964467334),(1458,1094501717474189519),(1459,1139539913509281994),(1460,1139539913509298381),(1461,111225898279994892151955529),(1462,1094492921112412250),(1463,1292563883072307222),(1464,557131354769409613281387855963),(1465,1067482315981070457),(1466,932340790109265950),(1467,8486466158589753508040),(1468,111225898279994892219064399),(1469,232759326963731764560974307354),(1470,61057026490673648194666635),(1471,1499310),(1472,783712103579263007),(1473,7932883661052659376161),(1474,38690238400107759683215386),(1475,38689094625413994817773590),(1476,27918336094),(1477,1121530463809020113),(1478,62870636657579072731283472),(1479,25569525854),(1480,576529479565672542),(1481,123709018022033),(1482,15200693646216236204092),(1484,4722789838828884672534),(1485,134156726853715),(1486,594280738511653838059383537734),(1487,129758144053323),(1488,19109680905699008494701080303833989126),(1489,1053937981860438159),(1490,1425438),(1491,1532078),(1492,136904768413865),(1493,12987449150588899278880),(1494,69823399119540917132550219),(1495,8892127876326069903391),(1496,4722789852024635015190),(1497,12507189738243388162054),(1498,14430126215),(1499,113813011087441),(1500,113813010128967),(1501,114363102478471),(1502,4722875442960160981071),(1503,941322697374941272),(1504,98967724851368),(1505,15906537672),(1506,136905573720217),(1507,9187559539075924459720),(1508,783713203090890769),(1509,134156727500883),(1510,4722789869618968805446),(1511,13208413754460270772294),(1512,13023824702788267032598),(1513,136905573720243),(1514,136904701657257),(1515,1099011914909294775),(1516,1121523315976364201),(1517,119861130453138),(1518,38690238436166247409057872),(1519,70126220951341723301773511),(1520,8560329705974331457736),(1521,1040455772629418119),(1522,136905574195431),(1523,8301854583969796792377),(1524,127006881423399),(1525,52594102900876092815622158),(1526,1085494518957662409),(1527,8080642294214823067782),(1528,95664021446673),(1529,95667176087585),(1531,86441553801698162977775641),(1532,62870046267194771252543623),(1533,123706736386207),(1534,708166688654197874973787553818),(1535,86446498006569551689113687),(1536,9298280541963685781712),(1537,1080959576470036587),(1538,133604756594787),(1539,1139544311555596466),(1540,9298276039463033012434),(1541,123708817023135),(1542,258938448185570069859020344979492380704156157347381282),(1543,12323321309246243070026),(1544,576529479565557820),(1545,1711498159119638644),(1546,2170475350252355934763081817276495),(1547,1121502422503899308),(1548,4564020058271003430390744767676445),(1549,100953238983580835358826570),(1550,1135039063399170219),(1551,76171182140359338062610634),(1552,76171182131347190535807180),(1553,5111766455643455185869535104852172),(1554,14430027799),(1555,103366625961301253300871193),(1556,1666466567536140370),(1557,13318999627365622546498),(1558,13318846477486608433158),(1559,76473450479738995181469900),(1560,13466573579955298959426),(1561,8966176086145422131374),(1562,914326391666892934),(1563,968389380283785354),(1564,708169711669817767437420585019),(1565,111225898334040836727963728),(1566,2068998919981883390543564107759622),(1567,14429634643),(1568,16711614581),(1569,74051429380890989672857680),(1570,12765570287405264789533),(1571,968389378673074311),(1572,123706736386205),(1573,132506990542953),(1574,67963555842068352477073370509482319890),(1575,316947410253463009661259800655),(1576,118211594150041),(1577,14430027859),(1578,14429085767),(1579,136126905264829674339568550660943521112074),(1580,7018540731793652806057205068062794),(1581,12765628835850292445263),(1582,837765198873780275),(1583,9335151512112766492846),(1584,1062978719844090062),(1585,2312442308819152052944432278290450),(1586,869290393312092211),(1587,16980181149),(1588,9334953316886125994011),(1589,9334953316886528663583),(1590,118210788769875),(1591,139102516527132),(1592,76473266012298258085953693),(1593,132503030841489),(1595,465545327549641549699088304010208299548742),(1596,846851935645522180025751257095),(1597,7018315433057865028921890014216283),(1598,1558361475855900746),(1599,127008023060630),(1600,104580791318338378075430994),(1601,7018315433057865028918591479332955),(1602,13466573562360965169186),(1603,819750800968704151),(1604,1666456664482406450),(1605,106391892169539103224430617),(1606,95664021446685),(1607,8892141388779387945105),(1608,1878071421747232876),(1609,586854610392653935962315759710),(1610,1427417853996326543447779279023492129572274210),(1611,8707921672962785788105),(1612,14020102025498824941675),(1613,1089990971021230278),(1614,14430126103),(1615,113643749955257345633607733),(1616,7708246653142632420912230480904280),(1617,64986183027920525952475270),(1618,7932883670400454828183),(1619,118211594166431),(1620,1044962122311327945),(1621,8966203116541158547657),(1622,118210789040281),(1623,31243321877580584061201579937868077580969868541986),(1624,132506990485703),(1625,1085495067505336465),(1626,132506990485680),(1627,118210788843673),(1628,1085495067505180817),(1629,9335137995815990812887),(1631,127008023134409),(1632,8966176092743297286318),(1633,8966176086145489240238),(1634,8080457616942011859078),(1635,134156727894099),(1636,916177787583101432530488442964),(1638,1085496717980950733),(1639,6775141880085588885621298107613254),(1640,14429634631),(1643,13318999609771288756258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c54207862f0c11 0x10c38c870d0f16 0x238c54382c10406 0xf34290811d0236) (w 0x1a742df85c10782 0x137c34086870d8e 0x23a44798637097a 0x23bc2998539117e)) (q (w 0x23d42d1853d10d6 0xd043fa8cbb0c5f 0x16c45118b8915fa 0x2a6447d814911ee) (w 0x23f41aa853d10d6 0xe447f81c111de 0x1f456f86768293 0x6bc3478a950de6))) (q (q (w 0xf7444289f30b5a 0x3ec1fe83ff113e 0x14646288a410ac6 0x23fc0a484dd0a3a) (w 0x7044778a990072 0x23f41aa853d10d6 0x221441485208073 0x526520856307ba)) (q (w 0x2a6447e853d10d6 0x26445c18cd08f4f 0x188c30b840b0866 0x23d42d785d90cbe) (w 0x180c64a88ff0f4e 0x2a6445f88e911e6 0x23f41aa81c111de 0x16645a68a970f42)))) (q (q (q (w 0x23e424389d31406 0x32623d3c8fb0072 0x158c44248298d32 0x2af644f8a43835e) (w 0x70447781491531 0x16641aa853d10d6 0x23fc24389d31406 0x23ec3d388f71052)) (q (w 0xe447c8b89148a 0x1e9c47b862f11fa 0xd540e08a9911f6 0x288c1a08afd11fa) (w 0x2be20a4cb890fea 0x6bc205888502d6 0x2e0c1e0889f1322 0x137428e851918a2))) (q (q (w 0x1e8450185990292 0xe447c848713a6 0x21ac0e088ef1532 0xe647e83550a7a) (w 0xf413883b90ca9 0x5262d5835f0c42 0x7062ea83ff0b9d 0x16fa1aacbd10b2d)) (q (w 0x1fc3c0462f9896 0xd7c223813a8f4f 0xfa42904adf8b56 0x2f466588518972f) (w 0x20844c783b5099d 0x88c170871b1002 0x199442386d504d2 0x1f343e58a97134e))))) (q (q (q (q (w 0xed62ec85950ea6 0x2f423e6ca090329 0x1a2409d48018c7a 0x2f4634486fa9413) (w 0x2fd608d8117150d 0x30425e8cbd10275 0x1a642ac888506d2 0x23ec01c88f111fa)) (q (w 0x115c4154c1191fe 0x167a415c03911e2 0xd1c3764c4b9492 0x297c52286850a8e) (w 0x13145118b890682 0x1a644768c1111de 0x239447e88ff11f6 0x167c61c88e69823))) (q (q (w 0x1bfc4e883bb1492 0xe44788c1105ee 0x1fc1224c7591ca 0x15dc0a5819b06a2) (w 0xf245ce4c9593fe 0x32544734c9991ea 0x18c4351878b0eb2 0x291437786ed0c66)) (q (w 0x1bfc5c489d10e4a 0x31d447c88370c06 0x23cc2ac888506d2 0x23b447f88fd11d2) (w 0x304417b83f111ca 0x31f264ac03911e2 0x5242f28c7d8816 0x97410e871a9977)))) (q (q (q (w 0x188c32a89e70cc2 0xebc2e187dd0276 0x32641e485d90b42 0x23cc3018cbb11ea) (w 0x23fc47e8457117e 0xee433c88e511da 0xe44788c1105ee 0x288c57e8c9511de)) (q (w 0x2a5c5c48a4514be 0x97663a88f9169a 0x104c31288070a91 0x23fc12e88f7106e) (w 0x297c64a88ef11ca 0x31d447c8b890fea 0x10dc00484e484bb 0xe942aa882a900f))) (q (q (w 0x972415c03911e2 0x43c4dc425d974e 0x30461e4850e93cf 0xbda63ac4bd0a1d) (w 0x54c4f34c95940e 0x279e2a385150a8a 0x76443585311551 0x2aa647f859f11ce)) (q (w 0x23dc65dc9ab11e9 0x118c23284130792 0x100c1fe885900fa 0x16f265ec47b095e) (w 0x197a665c1490a9a 0x11fe23f8cd18c62 0x334e1dd83fd1935 0x33561dc85ed165d)))))) (q (q (q (q (q (w 0x1a1266cc0fb187d 0x269c6504cdb897a 0xda40494ca1948a 0x23c44738559110a) (w 0x2e2452286ed0072 0x23fc47d88fd0d32 0x337e669859e99bb 0xeec66e85791892)) (q (w 0x23c412e882b0772 0x5644ff482b8072 0x2e2452f85470126 0x12f426e809391de) (w 0x239c2cf83fd0a32 0x23c412e882b05ee 0x3ec54a4cdd8072 0x1f42bc84dd0a3a))) (q (q (w 0x71c0ed889f10b2 0xeec66e81a903a6 0x239c41582f70772 0x97601c88f104ba) (w 0x23bc1cc8cdf11d9 0x28942b68557110a 0x23ec01c88f104ba 0x20ae3cf889e8733)) (q (w 0x27cc09d85ed0b5d 0x3fc4dc4cdd8c7a 0x15240ca84c30996 0x227c435814d0a8e) (w 0x22fc47981c503ae 0x2dc44734cdf8352 0x9741cc855711de 0x23f447d803911e2)))) (q (q (q (w 0xe44788c950733 0x10343fd898e96e3 0xf241d784610e92 0x97437288fd1932) (w 0x1fee47a83990cf2 0x1fec4768c530125 0x239c32f866504d2 0x23dc4d588f50bb2)) (q (w 0x11ec20183fd14e2 0x15b444288fd0b3e 0xe6417b855711de 0x281412e803911e2) (w 0x2dc447c8b4d152e 0xe663fc86fa8127 0x3e23fcccbd05ed 0x36e0a1814501b6))) (q (q (w 0x1c8c3fdcbff11cd 0x9742ab88ef13a6 0x29c601c88f10126 0xe44788bfb0125) (w 0x325666c854696e3 0x2dc444f814d1732 0x22140d48b8914be 0x24c2ab88ef0ada)) (q (w 0x23b412e803911e2 0xeec590403994e2 0x15741df40938bea 0x17c4590425d8ac2) (w 0x22142ae825d14e3 0x18842288c1c96e3 0x32662058c1d8c2e 0x91265ec6970db5))))) (q (q (q (q (w 0x2e5a3aac7430eaa 0x26ec2cc41238246 0x338e11786e099c3 0x33966678793148d) (w 0x852615cc2b0bcd 0xe3c62e4ce7805e 0x173c67385cc98bb 0x121c60088f899cf)) (q (w 0x2f546734ce988f6 0x239c19b886a99d7 0x16640dc86e119db 0x121c01c89d31406) (w 0x1bcc639867699df 0x23e442c85f50db2 0x166423d84870912 0x31ce4e98a030072))) (q (q (w 0x2f54370830d19cd 0x323c25b4cf18b9e 0x33ce338866f045e 0x145267ac33711cd) (w 0xc5a67bc4c90212 0x17dc1758005042e 0x1b8427c86c109ce 0x21ac471832b0dba)) (q (w 0x145429680fb0222 0x23d447683c90a1e 0x18fc30b4217897a 0x33e62fa83be89cf) (w 0x1304240847d0f4d 0x33dc287846108ce 0x94a3d3c3c918f2 0x17c42e64c7980be)))) (q (q (q (w 0x32a62f88ca899f7 0x165267ec127172d 0x31944714cff8a4a 0x1fc62b4c65864e) (w 0x33dc3d384670a4a 0x1e9e23e84810792 0x2f9462bc4fd1641 0x340e01c8d018bd6)) (q (w 0x1544320835d18f1 0x1e9c20586170c42 0x23a447988ed042e 0x16bc47a88fb117e) (w 0x31e62fa8b20842f 0x85c0498af315cd 0xe42d78ccd08ae 0x2d345028a231466))) (q (q (w 0x6240a242179a06 0x97401b8337074e 0x221442c886b11ce 0x6bc0da81b3175e) (w 0xe410b85990352 0x19ba10bc9d31406 0x6bc5b84d038c7e 0x102c2a68c1a96e3)) (q (w 0x341636086dc9837 0xdc19b814501ea 0x21ac473855d04ba 0x6d40d9888510b2) (w 0x280c2cc81a9035e 0x85c47c848713a6 0x23bc5d288f10072 0x341e1178bc0842f))))))) (q (q (q (q (q (q (w 0xefa614cc290db1 0xcdc3704d098c86 0x2f0415388e69a17 0x343e65a8d0d845e) (w 0x158c44281af18e5 0x23bc10b8c739482 0xc4210bcba511e2 0x1b842e78ce709a6)) (q (w 0x24c5ea8b2117c2 0x175c68543118bd6 0x197c4358d1191ce 0x26cc67088050366) (w 0x2fbe5f785189a27 0xfec615c2251855 0x1c321fdc65f0cc6 0x2a545cc80d500fe))) (q (q (w 0x1a8415e86829a2b 0x23cc3ac871b0486 0x1a7c3744759917e 0x97c2ee87590f16) (w 0x2dac305865f0cc6 0x121c3128417081e 0x23a447988f9166a 0x26cc41a88050b46)) (q (w 0x2e243fa8a230682 0x17ac678475991ee 0x1e843d384609a2f 0x1d423d3c3c9067e) (w 0x88400c82070e2e 0x33dc3b38513082e 0xf243d385bf0b8a 0x168c45f88e911e6)))) (q (q (q (w 0x18946894d19867e 0x115c674831111f2 0x23fc47b85b10072 0x1f143f785e88623) (w 0x346420785290a4a 0x23a447983c90f4e 0x3452207c5a3117e 0xf041e6852101f6)) (q (w 0x10ec24085bf148e 0xefc2cc869f0bae 0x6bc34086871642 0x2b9c44284bd09ee) (w 0x103c476809304ba 0x195c3e38afd0682 0x1d644d989d31446 0x23cc18888f50b46))) (q (q (w 0x1b1422b88bf11d2 0x23fc47b88fb0072 0x23c4477821718e6 0x109c5b34217974a) (w 0x17d432f88f88623 0x1d45c6440f8bae 0x924128807900fa 0x3ec30f828f0332)) (q (w 0x23e429086230cca 0xffc2038403081e 0x1d6601c85d70bea 0x1e9e1dd84031641) (w 0x1f7a3f7c1db11cd 0x1c643cb47df8916 0x1194667807f0102 0x23925c6c3c919ee))))) (q (q (q (q (w 0x306c07d875916b2 0x1f7c5c688ed0a42 0xffc47c81a908fe 0x2c84049859f0bae) (w 0x23fc45f88e90f4e 0x20142d78559110a 0xcfc3d087231366 0x29c447a88fb13a6)) (q (w 0x23bc2a98555074a 0x2e943018039042e 0x2e362eb8b208eb3 0x23e43ef8625081d) (w 0x1e9c59080930b3e 0x26cc40288ff11ee 0x23bc2a98555074a 0x103e3ac8039042e))) (q (q (w 0x1d6651183410d01 0x23bc10b8557081d 0xf2c0a989b8842f 0xcfc3dc89e70a8e) (w 0x23cc4e98b33174a 0x149429484c5117e 0x23ec10b88ff189e 0x304c679440f91e2)) (q (w 0x1b8434b86bd077a 0x23fc2f58be51642 0x23043b486828fbf 0x1b740ac82bf0d2e) (w 0x238c1c1833711ca 0x2dfc311886b11ce 0x121c2cc8d130366 0x115c3f587df11f2)))) (q (q (q (w 0x26cc41a87c7174a 0x288c1a089d30f72 0x23ec478840f11da 0x1da601c82170a82) (w 0x151c3efc1591079 0x24c57384bd13cf 0x274c3dc803908ae 0x102c57a4c13842e)) (q (w 0x5642eb88c10cbe 0xe0c19b88e50dc2 0x16640d9886b11ce 0x16bc60988f9090e) (w 0x1f1c40287b90ed2 0x23b45d289b313a6 0xe410b88f1081e 0x1da664a8194881f))) (q (q (w 0xf2c2438c4d0a29 0x3545f289b911f2 0xf4434086870d2e 0x1e2c26288bf0b76) (w 0x23cc20687c50fb6 0x2f545e043d191d2 0x31ce1368b9e9827 0x8bc2d08bc116c2)) (q (w 0x1b8467886970d76 0x18f42f58be50ce2 0x14941e84c95898a 0x313c2a385450a52) (w 0x1e8419f87b90682 0xe426289d31446 0x23c430188fb042e 0x1b8435d8d0c87a3)))))) (q (q (q (q (q (w 0x18f42f58be50ce2 0x1ae436c4cf78072 0x20b40d3886a9a1b 0x6a45de85410fd6) (w 0x23b44d987c70b32 0x23e4243821707a2 0xf46478840f19ee 0x18f42fb8ce30ce1)) (q (w 0x23e42eb89f299c7 0x6423d84870b86 0x10343c589b9189a 0x14542948525019e) (w 0xf2462785470a8a 0x22fc47488f3098a 0x274c3dc833f0f42 0x23ec10b8a2315fa))) (q (q (w 0x313e35d8bc0989b 0x239a630c63d18c1 0x344e3708cf7982e 0x188c322865f0bae) (w 0x14d429d8c309a33 0x9a4435843b131e 0x199432f81a7077e 0x23a447985d70bf6)) (q (w 0x2ef401c88050dca 0x1f1c24385990352 0x2f0468982171366 0x69e01c86bb0d72) (w 0x14ee2d78c970bf9 0x14ec6778c711109 0x346430181a703f2 0x16bc63088f9090e)))) (q (q (q (w 0x313447684570a82 0x23d410b89b3100a 0xe4478840f07a2 0x1b6458a853a834f) (w 0x23e42438d19034e 0x16bc4d9880518c2 0x115c478840f07a2 0x69e10b85410072)) (q (w 0x32021e8c26d0565 0x17ac2d789d30f72 0xe941de863f1642 0x131401c81a70126) (w 0xe92207c21711f6 0x239a29dc3bb077a 0x1a1c34b86dd18ca 0x102c30b85a10d02))) (q (q (w 0xe9422884c50a8a 0x288c1a087b914e2 0x69c01c853b13a6 0x26e24c7c8fb042e) (w 0x1ba432f869f0906 0x170c067801915ea 0x23d42d783c90a2a 0x151c2a2840b131e)) (q (w 0x20d419f87b915fa 0x26cc4e98a23100a 0x103c59088f90bae 0x14ec01c88bf11e6) (w 0x23ec26288ff034e 0x16bc30b440f842e 0x17ac31f84470907 0x185a4c7c3ff074a))))) (q (q (q (q (w 0xe9422884470b8e 0x85c2a08c9b07fe 0x103c476853b1642 0x1b0257ac1a70072) (w 0x30c64e585fd03f6 0x326c1ff898f15ea 0x150420788ed1642 0x69c29d8039042e)) (q (w 0x13142b68838881f 0x23ec10b89d30f72 0x289241cc40f034e 0x326c207898f87fe) (w 0x69c29d82170a82 0x27ca57ac83911da 0x1e7c3da4c4d9492 0x221466f88590916))) (q (q (w 0x334c2cf856d0352 0x1c8c3dc8a2507e2 0x23ec10b854113a6 0x313447c883911da) (w 0x69c29d840f15ea 0x189433d8bdc834f 0x104c47c8b35090e 0x23dc47d82171662)) (q (w 0x1343158780881f 0x183c30483cd078a 0x17ac47a85a30b7e 0x2bf43fa88c1081e) (w 0x2e2426184cb0f72 0x23cc59889d31446 0x23ec01c88bf11d2 0x175c10b88f70826)))) (q (q (q (w 0x189467988f8881f 0x1a5c35e86e90c46 0x1b6437083bb077a 0x115c4d988351642) (w 0x23fc20788f70072 0x3032207c1a711e2 0x2cc45de84c507e6 0x16ec2f588f91322)) (q (w 0x104c01c88bf11d2 0x274c3dc87a111e2 0x23ec10b81a711ee 0x23b46298b308f3f) (w 0x168c2df83c10792 0x288c57e879f11ea 0x85c0d388f711f6 0x31a444f479f8bae))) (q (q (w 0x20e6635889e8f6b 0x30aa57ac64b1825 0x2644331865f07ea 0x188c57a88f9090e) (w 0x16ec36288e911e6 0x173423d8c0e87eb 0xfd462c88f90cde 0x23b43f583bf0876)) (q (w 0x1e843dc84c50986 0x26cc4e98b31100a 0x104c2d888fb0a82 0x23c410b81a711ee) (w 0x1e7c36c86bb0d72 0x57a1fac40f0072 0xd8439783710f9e 0xd2c47282430eae)))))))) (q (q (q (q (q (q (q (w 0x1b6434b86830576 0x51c11e8265009a 0x132c2a486090c1e 0x2cc43dc83410fea) (w 0x168c4e98a231712 0x103c3cf83f511ea 0x23dc20988fb0072 0x1ba20afc217034e)) (q (w 0x2cd441a8b310cf6 0x85c20988fb1366 0x69c47b88f90c4a 0x14ec01c8b210bd6) (w 0x23b2121c8ff02be 0xdc61e083c91936 0x292430486230c5e 0x2e2459a8afd0fea))) (q (q (w 0x90c47a85a31446 0x104c47d854111fe 0x14ec10b81a711ee 0x57c512824382be) (w 0x16c467880390be2 0x18ea1fac039034e 0x196c13285e90f0e 0x182430783f90882)) (q (w 0x2bf43fa84610b7e 0x274c5118b890f42 0xfd447a85a306e2 0x57c29d82430dca) (w 0x23cc0d388f70826 0x85c2a080390d8a 0x130c5d0415f91f6 0x85e2628c10834f)))) (q (q (q (w 0x85a121ca491a05 0x11ec33943f5909a 0x103e2cb8595175e 0x18be02a83ff0a31) (w 0x122433982a910b1 0xc9c473467b88f6 0x1cbe26e862e864f 0x1e1e2f88c330291)) (q (w 0x33c23cfc4e30d29 0xaa433b484d8b56 0x2e863268bc095eb 0x239a5eec6230df5) (w 0x30361768bc106f2 0xece35383b30bcd 0x3a4183835b05a5 0x4040ca435b85ca))) (q (q (w 0x1a3c3128c42981f 0x33a42f585c711f2 0x115c2eb83ff15ce 0x304628c88ff11ee) (w 0xefa609c1af113d 0xf746008c2b8896 0x30ce2438c3a9803 0x310e35882c90d25)) (q (w 0x1654374847b15b9 0x26cc56ec7c7106a 0x23e42f58be50d2e 0x314e4788039177a) (w 0x197c47b862318f5 0x20143dc84871866 0x17ac4d989d311f2 0x57c01c84570bae))))) (q (q (q (q (w 0xfcc2304c5991e2 0x13b406b8c630902 0x104c598862b1182 0x1ba43118c7b11ee) (w 0x1e843dc86d90d2e 0x23cc4d989d3106a 0x57c33c845711d2 0x316462988f10072)) (q (w 0x16b46638b3098a7 0x2ec44714c6191ee 0xeec2b94c658616 0x15042fe8c6b8772) (w 0xe458a88ff18a6 0x9b4225867298e3 0xefc205861d19ee 0xf425e84d50a8a))) (q (q (w 0x31c42fa8c6100aa 0x23b401c815f0dba 0x23fc62989d30f72 0x6a41d388e698c3) (w 0x121c3328599051e 0x1a246404c7186c6 0x320602a8c7b897a 0x2cc466fc4bd15cd)) (q (w 0x23e42fa8c8111ee 0x1ba4376862318e2 0x115c63086970dae 0x23b4478803902be) (w 0x26cc41a88050f8e 0x175c62989d30f72 0x1ee463d4c5391fe 0x189447b862313a6)))) (q (q (q (w 0x26cc41a86970dd2 0xee42b94c6182be 0x189447b8c6100aa 0x1a5c37486af0a82) (w 0xe40af8c530db2 0x318647f89b3106a 0xe43588d0f1901 0xfcc6314c7b82be)) (q (w 0x33a62ca846109da 0x19dc42c822f191d 0x33a4647c47b0912 0x2cc431588c101ae) (w 0x23e463d88f70826 0x1ac4374862318c2 0x314c36c86e10d2e 0x1f1c41a87a10f72))) (q (q (w 0x23a447989b313a6 0x23fc01c815f0cf2 0x10343e2462b91e2 0x143c2a285290a4a) (w 0xebc34787db097a 0x314e2d086790c06 0x11f402380150f01 0x119c25f84c70902)) (q (w 0x104c59882fd1182 0xf244e987b90f42 0x31862fa8c8085fb 0x188c6308c7111f1) (w 0x1a5c36b86e90dda 0x170c17e88f718a6 0x1ee457e83c90b7e 0x1f1c4028835067e)))))) (q (q (q (q (q (w 0x26cc4e98a2311ea 0x23a447985d718b2 0x23c401c815f117e 0x314e36c803885fb) (w 0x2ef462cc52d19d9 0xe43708c7b11f2 0x314c34b86e90c46 0x23c44d9883505fa)) (q (w 0x8ea630c9d30f72 0x188c56e866f0a0a 0x189447c88350dd2 0x318447b84131662) (w 0x1e8462986970dd2 0x23c44d989d3106a 0x8ee47f862b05fa 0xbf626e872f1821))) (q (q (w 0x14d41028d15148d 0xc04181847d113e 0x165c2cc811f10d6 0x2fd41f888f511c6) (w 0x33041938b83150e 0x23a447983d500aa 0x2ed4511871f117e 0xc6426e851d01f6)) (q (w 0x8ec47782fd0dc2 0x57c47889b30f8e 0xaec63243278072 0x23e460085ad0d2a) (w 0x1ba419388f70c4a 0x1b8434b86af0632 0x147407d82fd0db2 0x23c401c84dd0a32)))) (q (q (q (w 0x57c11d88ef11fe 0x333217ec9b3106a 0x23d466183c913ea 0xc9e2eb85eb0bea) (w 0x333c1e4878711e9 0x33fc29487850f2a 0x23e42438bbd08fe 0x23a44798603064e)) (q (w 0x23bc47f88f10072 0x20143e3815f0476 0x2bf44e987a11366 0x175c17e88ed1446) (w 0x12f462c850e864f 0x23c401c86dd0d1e 0x118229ac3c902be 0x2f0431186050cf6))) (q (q (w 0x14d434b86b10dd2 0x23d42d683c90b7e 0x30cc47c85eb0bee 0xe42eb832711ee) (w 0x201447f88f102be 0xcfc3d089b3106a 0x23b45118afd13a6 0xf2465d432785fa)) (q (w 0x18c467245358782 0x14a436c86970dd2 0x23cc2438bbd19fe 0x23fc478803911d2) (w 0x26cc41a87c70476 0x14d430189d30f42 0x57c17e88ed064e 0x11846398cf68477))))) (q (q (q (q (w 0x188c337867108f6 0x1b6437086970dd2 0xe429a823b11f2 0x26cc41a815f11fe) (w 0xbf447689d30f42 0x1894393423b864e 0x26cc41a88ff0072 0x8ee11d88f7064e)) (q (w 0x188c6478c590b29 0x1b8434b86b10dd2 0xc9c11d88f90db2 0x1f1c41a82fd11da) (w 0x23c401c815f1366 0x1b405e423b91fe 0x19d43208d0685fb 0x30345ee43278cde))) (q (q (w 0x26cc315c8050cbe 0x1b7458a88f1090e 0x57c35686d90bae 0x1bea33dc0390476) (w 0x33dc60687278c96 0x2c5433d88f90e5f 0x57c11d86ad0dba 0x31242bc423b8072)) (q (w 0x29fc347467b8b3e 0x14ec2a0867a8f0f 0x8ec17b84030772 0x924472467b82be) (w 0x30e460b88f70c3e 0x188c312840b0b42 0x197c23085bf11ce 0x201439187a115fa)))) (q (q (q (w 0xf244d989d31446 0x23bc2cf898d11da 0xffc2eb88ff0cf6 0x1b742f888f50806) (w 0xe40af823b05ee 0x167c0e885788c3f 0x21643f7859e94ff 0x100c30f87ef8916)) (q (w 0x187e0af823b05ee 0xee422b8a090a31 0x156439a88849413 0x187c34b867b11de) (w 0x32a230fc23b11fe 0x282417b467b8b56 0x26cc41a86e90c46 0x1cd611d815f0d2e))) (q (q (w 0x21640d481bf1055 0xff453f859f0af2 0x23dc1dc853b0e6a 0x26cc41a86e90c4a) (w 0xbdc30f86d90d2e 0x23fc01c823b02be 0x167c3fc8ba48e6b 0x1e8439a88ed0ff6)) (q (w 0x8ec47789d30e46 0xda4472473582be 0x156461b8173110a 0x1fe626e8c1b0aa2) (w 0x1c6416c810b1761 0x177400a8743040e 0x23d41d785bf0b8a 0x1e5c0a487830e9e))))))) (q (q (q (q (q (q (w 0x333c205804b0f2a 0x23b429a846108ca 0x18cc31288f70ff2 0x2bf437486ed0c62) (w 0x274c51188350f42 0x23cc39a85411366 0x23fc33c88bf11d2 0xc6436c86970cae)) (q (w 0x57c11d861f0dc2 0x11ec3f7410b8072 0x2cba085c23b0216 0x1b6437086b1064e) (w 0x42c47c8a490bea 0x57c17b83b90a76 0x239a085c0390476 0x100c2cf86dd073e))) (q (q (w 0x57c17b86ad0db2 0xe6085823b0072 0x19f2085c40b1139 0x171c60e415f86d2) (w 0x10b45bb84710bd6 0x51c0d18ae0840f 0x28e428784bd0aa2 0x165c3e987c713a2)) (q (w 0xf8c2e6423b80f2 0x151423d810a85b3 0xcfc3dc85950a1e 0x23ac4d989d30f8e) (w 0x211457045358072 0x131429a461f80f2 0x1cd621183be8cfb 0x267c3c883b107a5)))) (q (q (q (w 0x6c02780cf0e32 0x144428785450a8e 0x16543e38a39141e 0x211408f8a8e8763) (w 0x1e41df89dd113e 0x1d0e238847507ae 0x15140ac84bd1565 0x1d0c20584311182)) (q (w 0x1f4c3e389d1141e 0x1d0e01c88eb0b2e 0x16c3a7c27104a5 0x239c31086170706) (w 0x1e0e23a8a210b5e 0x10c45998b83187d 0x16fa3f7c7830816 0x1fe61e088f50b46))) (q (q (w 0x14623fdc4711442 0x1fe625e87990ff2 0x20ae3fd840b1666 0x1da23a1c7431079) (w 0x23dc3f78ba50fbe 0x175c01c88eb1056 0x2bf44e987b90e46 0x1b723efc8fb1446)) (q (w 0x305c5e0882b8d7a 0x1d043ad489d854e 0xf944e485208eb7 0x1f7e3ef88fe933f) (w 0x2ccc5d8867f0b7d 0x1de420588e30cb6 0x2e9430b87ef061e 0x19bc47c862511ee))))) (q (q (q (q (w 0x16bc47a86e10632 0xf0401c88eb0f32 0x13e428e80fb0a32 0x188c5118afd1642) (w 0x23ec4d988350dd2 0x23fc3ef86d90d2e 0x1de635c89ca89f3 0x185c321863d077e)) (q (w 0x11c451083d70b5e 0xf5c2b783be8fbf 0x12f43e78519110a 0x102c21185450a92) (w 0x1fe42a247df8fbe 0x20f23f7c7fb0816 0x147418788e3057e 0x168c3408683097a))) (q (q (w 0x1b8416c869711ea 0x16c43f785d70db2 0xe447587df11ee 0x2bf44e987b909f2) (w 0x13e647d8a230682 0x239a3bcc3bb0ef1 0x22423c47df9a16 0x2a845998bf50816)) (q (w 0x17ac25e8c9b0a42 0x1504478879907c6 0x12645e38c228ff3 0x2e940da8859094a) (w 0x1f1c2cc803911d6 0x1f7a41ec47b1366 0x21ac669883d0ff2 0x26cc3e38599105a)))) (q (q (q (w 0x23c42a084f908f6 0x20f647f803911d6 0x13ac3bf87b70a7d 0xf041f98c9b0752) (w 0x14fe2e085bf003a 0x175c3fc88f50b46 0x150436288fb11d6 0x20f447b886b0a02)) (q (w 0x1f7c2ca8a2315fa 0x1664416886b11fe 0x26cc27c847b0f8e 0x326a3bfc8f10072) (w 0x1ede3cc83e309ee 0x326c1df846916cd 0x2c5439747f999a6 0x1ae43bc872f8dba))) (q (q (w 0x1fe63db85af0ff2 0x17cc2908ca50ba9 0x14fa41ec3e305b2 0x23d42d18d110a02) (w 0x1fe447b85b1107a 0x20b443586c511f6 0x16542cc877f11d6 0x26cc51187c715fa)) (q (w 0xe42a084f908f6 0x22454344f991e2 0x21144d0453f811a 0x102c23c861b004a) (w 0x148425e84d70a8a 0x11a430b477f8a32 0x1f1c507877f8efe 0x11ec01c88eb0b32)))))) (q (q (q (q (q (w 0x1f243118c908ff3 0x1fe623d85990ff2 0x107652387930839 0xf0428a818f1749) (w 0x33d436e418f88e2 0x1ba4504c6971393 0x30a2550c8ff14ff 0x346432f86170bae)) (q (w 0x325431e84829567 0x10f45508ab311f2 0x23cc301841d087e 0x102c47d84c511d2) (w 0x44c1ce4aa1809e 0x2d24067889f0e1a 0x63c1e080790a2a 0x22fc474847108ea))) (q (q (w 0x23e2067c03911d6 0x33c42eb85eb1876 0x175c1e785be8227 0x1a5c06a86d90e1a) (w 0x3562d186810d0e 0x1a0434382dd0d55 0x127435c83be831f 0xfec47c849717ca)) (q (w 0x44c47f818f0c0a 0x33c23d80d511ea 0x291c3c583b7103a 0x2a8447b85b10822) (w 0x23ac45f88e911e6 0x149429486c50072 0x1c8c4d98835100a 0x288c1a08afd067e)))) (q (q (q (w 0x102c33e852d10d6 0x1ee42a28547009e 0x33e47d84c513a6 0x322a06aca090d01) (w 0x191437d41138a5a 0x23b20c7ccf7181a 0x33e47884f9019e 0x227c0da89b10b31)) (q (w 0x1e429f81a510b2 0x10b4238847908f6 0xb7607d803911d6 0x20b42108bab0ff5) (w 0xefc2eb87c715fa 0xb644d98a2310d6 0x23dc2d8883d1952 0x137c269852105ba))) (q (q (w 0x23ec476879907c6 0x1b621cec03911d6 0x290410383fb98ae 0x81e216847107b2) (w 0x15440a385a51749 0x14b461344f9885a 0x145403c89d4907b 0x12f45d281110332)) (q (w 0x10b45bf88e309f2 0x1f4c4e8803911d6 0x2e9227cc7c71472 0xe7427c89b196e2) (w 0x13e606788ef11e2 0x9c115830d0429 0x2cdc2f884790dc2 0x26c42cc430d87b2))))) (q (q (q (q (w 0x11ec1868a4109f2 0xe4475842d040e 0x33c477839d0a02 0xcac675420791e2) (w 0x189453f430d8dc2 0x21ac18685eb11f2 0x26cc41a852d061b 0x20b418644f991ee)) (q (w 0x26cc41a84f9165a 0x17c4520430d91ee 0x26c62d88cf109f3 0x16c44d8830d11fd) (w 0x23bc478839d040e 0xd742a84207819e 0x16c543825309be 0xefa186c99f08ea))) (q (q (w 0x1e9c5c5835d89fa 0x1b621cec44d153e 0x290437989b18806 0x9c4186839d873a) (w 0x275621686170c42 0xef43748b2f1805 0x23dc36c8b210d2e 0xf045f74a0991fe)) (q (w 0x168c3fd85bf085e 0xf5c5204a7f933e 0x12f4550c519153f 0x1b6450486970d02) (w 0x23dc2d18a7f0bae 0xb0438c4ab391f6 0x1e4434388e30086 0xea425e811d1706)))) (q (q (q (w 0xfcc00e85190a42 0x23a42df85c10782 0x3444160c8ed117e 0x16642ca882d10d6) (w 0x1e465c18b2c87e7 0xd041f9847b1565 0x288c3e3883515fa 0x275447b85a31366)) (q (w 0x23bc01c88eb11da 0x1bcc59043f391f6 0x11c41dd83ff0db2 0x16bc216861716ee) (w 0x185c3108271073a 0x239a1cec5af085a 0x22761df8673113a 0x182404985f70c46))) (q (q (w 0x11c42058421166a 0x28242eb85bf0782 0x168c01c88eb11fe 0x288c57e89b3106a) (w 0x23ec47b8b890fea 0x227c026819a93ab 0x143462e878b0e32 0x1a0434184c10992)) (q (w 0x23e431389c90d2e 0x18243078a410bea 0x11c423b840b00f2 0x16fc1e083cf078e) (w 0x22fc47488f30bae 0x1c8c2d1803911d6 0x288c1a08afd13a6 0x44c4358b890fea))))))))) (q (q (q (q (q (q (q (q (w 0x21ac3ef89b30f8e 0x26cc3e389d50226 0x14041ce88fb11ee 0x23bc47a85af07e6) (w 0x16fa026c03911d6 0x21ac06a85051a22 0x11ec2cc8595105a 0x1f1c57e8341009a)) (q (w 0x23dc2d189b31446 0x16bc1f98501073a 0x33c477820711ea 0x23ec478803911d6) (w 0x267c61a8476809b 0x1072067c3e31442 0x137c067404f809e 0x66444f40d58f32))) (q (q (w 0xe762168c1c840f 0xfbc01680230281 0x33c0738520879f 0x19f2067c79907c6) (w 0x33c1f9c8ed1532 0xe4475804d11e2 0x69410347df91f6 0xec20d2c07901f6)) (q (w 0x1edc4768a99098a 0x23a42dd87df08f6 0x23c401c88eb117e 0x23ec4778603009a) (w 0xe43c188ea840f 0x14744cb87908763 0x10c42a28a87097a 0x23ac4cf83b10816)))) (q (q (q (w 0xec64e987b90072 0x10c43c1cb830a41 0x197c311861708d2 0x23ac1d8847b0b32) (w 0x2a5c4e98a030072 0x16bc2ec83f3169a 0x23c447c820711ea 0x23bc47d804d11fa)) (q (w 0xe43db88ea840f 0x1f2465087ca8763 0xeec1eb8c9a8f23 0x1f7e02d84748f93) (w 0x1d0a4eac4310c42 0x135c28e89971706 0x18fc1df89d5150e 0x23ac47e899f1632))) (q (q (w 0x1fe226bc5af0072 0x18f43bf47438d32 0x1f1c507874311fe 0x21641df8bf10b32) (w 0x135c23d84a5092e 0x23f41d885af0f92 0x23ec477803911d6 0x23c4477820707e6)) (q (w 0x185a103c8fb009a 0x11c42d783d71926 0xe4475842d01aa 0x148426f82dc81ab) (w 0xe447583e30f32 0x176455786168763 0x11ec1d888f50b5e 0x23f447d869901aa))))) (q (q (q (q (w 0x23e401c88eb085a 0x10b454f847081ab 0x146407382dc87e7 0xfcc52083d713d2) (w 0xe447580d511fe 0xb761ec847081ab 0x239c4ff825d1701 0x11d41e083d90476)) (q (w 0x23b401c88eb08e2 0x1f0426bcbbf07e7 0x227a3a1c8fb0d32 0x14342a881990346) (w 0x239a0d1c079097a 0x68c3bfc5110aee 0x11e442c8bf10476 0x28e452083d9093e))) (q (q (w 0x16543e987c713a2 0x23fc47683f308f6 0x23ac2168a990e86 0x23c402688fd0072) (w 0x23c609823a8347 0x11c423a88590782 0x1d4c442847b0922 0x176430b86230ac6)) (q (w 0x23fc0d188f50b5e 0x3544768a990e86 0x13447e88f111f2 0xe44758207085a) (w 0x68e1d888f081ab 0x166211dc42d0619 0x8ec23d84a517e6 0x1a64374883f1406)))) (q (q (q (w 0x188c320863d11fe 0x68c2d786170c42 0x23ec02688fd11e2 0xe44758207085a) (w 0x10b426b41a381aa 0x216211dc03911d6 0x165c23d8bf11656 0x20ec50189a70b2a)) (q (w 0x23fc34c86e9107e 0x16bc30b86230c7a 0x3540d18a990476 0x23f44788207085a) (w 0xe447588fb009a 0xe406788ea81ab 0x14845fa886a8347 0x108c27342078a7a))) (q (q (w 0x2fc463487688477 0x1b3c34c88ff174a 0xe447582d90bae 0x1f2c4e88a0f134e) (w 0x23c42ca87d30f8e 0x11ec47788fb11fa 0xf8c4da84a510b2 0xb640d18403009a)) (q (w 0xe447580d50b62 0x21ac0018ca28347 0xc3629e82070a42 0x125c1df84d30f31) (w 0x68c0678403136a 0xb642ea822d061a 0x13447e88f107c6 0xe447580d50b62)))))) (q (q (q (q (q (w 0xc3633e88ee8347 0xec647d88ed07e6 0x8b40138b7f0429 0xfce2ea85cd08ee) (w 0xfcc26bc3d91481 0x26cc41a882911fe 0xe447588f711f2 0xfcc47544e7861a)) (q (w 0x103c5d2467d8072 0x1ba43b4c6230e87 0x1e443678827148a 0x23fc59786990bae) (w 0x139c33e83d91482 0xe447583b10842 0x23ec2d888ed061a 0xec634c86ec861b))) (q (q (w 0x68c54c8bbf0619 0x35402688fd11e2 0x743c783a88347 0x123434d85c10e8e) (w 0x2e743e085d9091e 0xe447488f311f2 0xc365118afd11ea 0x1742a28b8318d9)) (q (w 0x139e23884770816 0x227c23a808f17e5 0x19d43048baf0816 0x16fc58c85d70c46) (w 0x139c33ec3c107ae 0x1654186879191ea 0x168c01c88eb165a 0x274c3dc89b30f8e)))) (q (q (q (w 0x2e243fa8a2315fa 0x1fe628088fd11ea 0x23ac47c85d90fdd 0x2bf44e987b90072) (w 0x23bc47d88f51446 0x150c5fe851c907f 0x188c3408609097a 0x1e443f78b190d8e)) (q (w 0x14f43e4886b107e 0xe447588ef0ff2 0x274c3dc87230b46 0x1fd4511834115fa) (w 0x23ec47e88f51712 0x11c421787828a87 0x1654186867d0f07 0x168c01c88eb165a))) (q (q (w 0x288c57e89b30f8e 0x23f447a8b890fea 0x1b1c53f430d8a02 0xc3431b84bd0d02) (w 0xe447585430a82 0x288c1a08afd0b46 0xc3647d88fd11ea 0x12f442c8c511791)) (q (w 0x1b1c47c8681094a 0x14f443582c10bb2 0xc3423d85950b32 0x168c01c88eb0a02) (w 0xd0457e89b30f8e 0x23ec47e88f51446 0x198412f860a8583 0x1f1410f81f30c52))))) (q (q (q (q (w 0x1a6c34e86d50b82 0x1f042ec848f091a 0x22fc47488f311f2 0x26cc41288050b46) (w 0x2e243fa8a2315fa 0x1da4304425f91ea 0x11ec47b84710816 0x1443c0430d8b2a)) (q (w 0x188c304860b087a 0x642eb85df0cde 0x144c2df84c10992 0xc341e085c50a1e) (w 0x2a642ca847b04be 0x23a447982c111da 0x168c01c88eb117e 0x274c19f89b30f8e))) (q (q (w 0x2e243fa8a2315fa 0x23ec47b88fd11ea 0x13447880d50346 0xde41ba8bc0809b) (w 0x68e1dd857481ab 0x97e2f082030b81 0x320a160c1110331 0x102c23a430d807a)) (q (w 0x2ccc2efc53f0a87 0xf5c02a84bd09c2 0xf5c02a463789ce 0x23bc3c184dd0cfb) (w 0x1344e987b90c6e 0x165c01c88eb11fe 0x1654248885908f6 0x1b1e47c88f11376)))) (q (q (q (w 0x1da602a84db077d 0x1e461f383d9150e 0x11dc2f887690a7d 0x275421187911356) (w 0x11da3b4c5ab0292 0xffc44280ef0a7e 0xcdc68581af028a 0x239c01b81a913fe)) (q (w 0x44c3fcc86b0fdf 0x154248885908f6 0xe44758535097a 0x2dda089c5950b2e) (w 0x23bc216882d0ff2 0x165c36388ed0226 0x23e424888590ed2 0x23c44dd859508f6))) (q (q (w 0x44e01c88eb009a 0x1b1e5a08b9b0a89 0x1c6c3f888210765 0x197c331822504ce) (w 0x207c35343b385c6 0x150c36347698f8a 0x137427088ef0a7e 0x1fd437486970d1e)) (q (w 0x274c5c488350f72 0x23ac06785ad1366 0x23e447b86250072 0x4445ba84768a87) (w 0x13bc28785110782 0xcfc37482e30ed2 0x20dc4d989d3106a 0x23a44798b7f11c6))))))) (q (q (q (q (q (q (w 0x23dc312803911d6 0x21642a188ed11f2 0x11ec248848d091e 0x23fc08989bb0b2a) (w 0x23e4026867911e2 0x2c540c7411391fa 0x15120c7c6ad0dba 0x11dc5d681a516be)) (q (w 0x1f1c50787d313a2 0x27a43da454387c6 0x102c23c81a5108a 0x27442a185450a8e) (w 0xf8c3e38a0f0fa6 0x1e6425e84e116da 0x127c5b283be8a87 0x2fc406788590932))) (q (q (w 0x150e47885430fe3 0x1bec29f8279017d 0x33dc606840709c2 0x1b6458a89cb0d1e) (w 0x33c42c85ad0dba 0x16540d4847b0922 0xe447589bb0b2e 0x44c0c786ad11f2)) (q (w 0x1fe6478804d11fa 0x5640cd801707a5 0x274c39181110ece 0x207e2e386d887a7) (w 0xf4c44f808f08ee 0x12fc34787470f1e 0x23a44798535097a 0x123c246847b0d5a)))) (q (q (q (w 0x21645bf88e30b76 0x239447c85950922 0x26ec01c88eb174e 0x23c26b847687a7) (w 0x23bc26bca43113e 0x165c01c88eb07a6 0x1654248885908f6 0x2f321e9c8f91376)) (q (w 0xe447584770782 0x1a4425e80ed0a7e 0x21641e985ad0d1e 0x26ec2ca847b0922) (w 0x1ab40c787f911da 0xe447588fd0226 0x44e47c804d11e2 0x26ec2ca847b019d))) (q (q (w 0xf4e478803911d6 0x23b42f284bd0a69 0x144c087889e8bcb 0x1c643fcc3c1011e) (w 0x102c20c847108ea 0x1a5c42c878b0d8e 0x11ec248848d091e 0x1ee43fa85950dd2)) (q (w 0x131c3e38835067e 0x26cc4e98b89097e 0x179447b86250a6a 0x23e445f88e911e6) (w 0x23b401c88eb11fe 0x1b1e21681488bcb 0x1e4c0ff841b1669 0x123c3518a470e92))))) (q (q (q (q (w 0x1fd42ca86e9091a 0x26cc5c487c7106a 0x23bc36388f70c4a 0x23cc2dd83d30bca) (w 0x19e401c88eb11d2 0x44c47f86c511f2 0xa5220dc8f1009a 0x189433082670446)) (q (w 0x18dc3ae88f7106e 0x123424788590f16 0x165436a847b0922 0x1f1c40288250f72) (w 0x1f044d989d30d46 0x23ac47488f30fb2 0x23e447a85d90072 0xf54662857a8bcb))) (q (q (w 0x2d3c2a883b90776 0xf5626e842d00aa 0x16b434786970f81 0x179447784dd07aa) (w 0x44c47f803911d6 0x179620d88f1009a 0x7cc37782670cc1 0x17043e2821f137e)) (q (w 0x1b542d0848d091e 0x20d457e868f0b2a 0x1a943e38805104a 0x288c25e84bf0d2e) (w 0x23cc29a87c11366 0x23d42ec88bf11d2 0xf0463b475d91f2 0x165423d848d08e2)))) (q (q (q (w 0x274c35187c7067e 0x10b447c87c11366 0x1e4e01c88eb11de 0x1e4a3ecc4e30a7d) (w 0x88c38d47938cf2 0x1e2c33086d504ce 0x2014412848d091e 0x20dc3a986a50d46)) (q (w 0x23dc31287c11366 0x1794476875d0f26 0x23fc20d88f50bb2 0x23c445f88e911e6) (w 0x88e08988f9009a 0x12f41dd8b4b0a1d 0xc3220dc68f0f0e 0x1b3c2eb89ab07b2))) (q (q (w 0x283c4d3841b0d2e 0x23ac3e387cb1472 0x150436288ed0072 0x108c30b430d8b56) (w 0xfcc1ec8791007a 0xc342ca847b13aa 0xc3601c88eb0b56 0x11c423a87f90759)) (q (w 0x196c304840b0832 0x1d2440e81ff099e 0x123c42c8a47076e 0x165423d8491091a) (w 0x1f1c412833f0fea 0x26cc4e98b89097e 0x23cc18688f70a6a 0x23e433c88bf11d2)))))) (q (q (q (q (q (w 0xe447585bb0dca 0x23c55e430d91da 0x124426b885887e7 0x26ec2cb859508f6) (w 0x23ac1e9830d11de 0x44c47c88f10072 0x151a186c04d0446 0x2e740ac85a1198e)) (q (w 0x139c47383c113fe 0x1f044e986970f72 0x165423d8ba711ca 0xe447589bb0b2e) (w 0xf045db83b487a7 0x16b41748603085a 0x211c34b868f0b42 0x1f1c3e58999134e))) (q (q (w 0x23e433c88bf11e6 0x2a7c3c142e991ea 0xba42cb859508f6 0xf4c47784dd0dca) (w 0x1522174c03911d6 0x23940ac89d30f72 0x23c473889f0706 0x23ac23884770816)) (q (w 0x30145ce43b58072 0x14d425e83d38f82 0x124442c83b50782 0x23e44dd859508f6) (w 0x31d21dac2e911da 0xf044e983d3067e 0x124442c83f308ee 0x26ec2cb859508f6)))) (q (q (q (w 0x23b447c803911d6 0xc341da88ef05d2 0x13447881130446 0xb8c24687688227) (w 0x1662111c6e90766 0xba6067847b0fe2 0x17c402a84bd1665 0x10c447787911356)) (q (w 0x524363840b0846 0x20d4111414991fe 0x189441b89b3100a 0x23a4479814911ee) (w 0x16ec47c8679117e 0xba447685250a52 0x23ac47e88ff1376 0x30fc2a341498072))) (q (q (w 0xb8c27887688447 0xece1ff8470861b 0x2a1c1dac43108e9 0x267c42c83d38a7e) (w 0x1a3a20dc47b0922 0x139e26a84d78d5e 0xc36377830d0dd1 0x18da2f2c67d0a31)) (q (w 0x106c2cc8bf3139e 0x1ee42f284e109aa 0x23b41ea88ef13a6 0x134478803911d6) (w 0x23ba31bc8ff11f2 0x102c216867d9666 0x16fc1e0850508e2 0x1f1432d87db075e))))) (q (q (q (q (w 0x23cc23d848d061a 0x1494294860311d2 0x11dc1ed83d28cb7 0x13921e9c53f093e) (w 0x23ac1e980550f5e 0x4f2363c5410072 0x127c3f74753822a 0x2dda3aecbf110b2)) (q (w 0x2ccc1df840b0932 0x1d7402a84bd09b6 0x23ac5f888590d8e 0x126466146c78072) (w 0x10b429f83d308ea 0x138c3ae80548933 0x216436388ef0932 0x2bf432d859917e2))) (q (q (w 0x19e44d98a23106a 0x23ac47a88fd11f2 0x14b443585010072 0x138c0b885508933) (w 0x26ec24c86368cb7 0x13408988ff0292 0x99c3a2449991e2 0x197c331881d0bba)) (q (w 0x13c4171848d0d4e 0x20d45b586e9061a 0x18944d98837100a 0x52447a849911ee) (w 0x22fc47488f311fe 0x23e4026867911e2 0x1340c781498226 0x150c174418f91fa)))) (q (q (q (w 0x524478803911d6 0xba60c788f7009a 0xba44768c590db9 0x524356811311e2) (w 0x23ba174c8fd009a 0x11cc205854d0a8a 0x1ee424888590a7e 0x23ac4d989d30c56)) (q (w 0x12f435688f90072 0x100c347869101da 0xba44e585ad07fe 0x1b6458a85d7031e) (w 0x23f40a486ad0dba 0x279a0a4c04d11e2 0x46444f89d30f72 0x263429084bd11de))) (q (q (w 0x14f443583e30f32 0xe447586c51532 0x14ac4dd8636831f 0xba647881130292) (w 0x6c00b81991749 0x1e3c10e85c30752 0x1a943e2874703e6 0x1ba42c9848d04ce)) (q (w 0x1c8c57e865f0cc2 0x288c41b8805106a 0x23dc31289b313a6 0x23a447988ff05d2) (w 0x14cc2958539117e 0x63c47a85d90072 0x23e4478804d0226 0x10fc027401b8292)))))))) (q (q (w 0x1ee432f85470a8a 0x13e4d989d3100a 0xefc10ec4231345 0x13a174c3d30a7e) (w 0x137427088ef0836 0x23cc30185e5097a 0x176401c88eb11d2 0x31441eb8838809f)) (q (w 0x741d4441b8a32 0x15143028b9d0b82 0x1d1c3c7841b097a 0x23cc2cc865f0c4e) (w 0x23e447a85d911d2 0x1ee44d988050f8e 0x23ac5118afd13a6 0x1d8072)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,9298240000217163235422),(14,12706325280267946800019529812169865761047775014072314046840904),(28,95666102321231),(30,1094505017351143598),(32,515043509127709532471063355532),(38,1089994266803961950),(39,2709860442772908236792119049730121011164774472),(42,1094503916161794222),(61,100949106390483070995275783),(73,1135044011537342665),(76,105563787747463),(77,864778549428609102),(91,38690238422652149052342320),(93,4722875449008146071632),(102,1094501168389357742),(103,1040449725382910126),(106,1139516821281816744),(109,64079857652130375701569672),(111,13208990287230585815110),(133,114363101438023),(137,8855446057363218088024),(145,127008022716551),(157,8707921672962785788108),(164,8855446057363218301022),(175,63145348290971402350547985950191345693),(188,981886983952629915),(189,123709286916303),(199,601708680978821023366004850777),(209,1008926176990273692),(210,10552321319519751225376),(211,2332724719933924086383570313297926),(224,127008761258150),(229,88521223381088),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,99515601338502),(255,194621209362531),(259,64987068498641716708647001),(260,1324114368224616454),(263,623993417178057513059625566343),(266,819750800968704134),(267,846785747288966696202599587919),(268,1035927981128999046),(269,576512435457507354),(270,1058459725644046478),(273,12766115255396575436826),(285,1085496717980852429),(289,8892389116998885998797),(290,1342130966025822218),(297,837765199746654346),(298,1053944579064430763),(299,1053937981860438154),(300,1053944578930204810),(301,1053944579064422538),(302,14698479773),(303,13208413748962376736809),(305,2596448045819238029366478682644505),(347,1080969475564880016),(348,1572959),(352,86441664482175249685929998),(354,11584825526706189361181),(361,837769598330101906),(362,1089973376486105234),(364,1044962122311327951),(365,69521315265630145689002184),(366,1040445877025063113),(372,8670924591575623418001),(377,12684796050),(379,133605763907758),(382,53199119357155448965939336),(390,517250467903357363642553964614383215116354),(392,1139539913509396685),(403,72846451646445526441164974),(415,3514711),(416,3449203),(425,4722789854223926706202),(426,316941969976567255590525730838),(427,11437373169657520209951),(429,12416606363),(430,16443343048),(431,1094504467595583690),(440,73148055821959987861250119),(460,76473524271197995973050536),(462,9298240006267967594703),(466,1013422079767593088),(470,2028466291749516060052333485178886),(471,194621209395299),(472,14020102025499160502332),(473,1049453076279804105),(474,1058460275534053515),(475,14794739153262386675778),(487,69521130735134064464044180),(488,7084346957107501006992),(489,8670902070278951682193),(490,623995230714351888642495602862),(505,626463856204762072621379231777),(506,316947410474823938545774420047),(509,138555177189608),(519,7140004938917366943236790988505119),(526,2150183031385254387290908018622474),(527,12175328519691929477130),(575,111225898334040836526432333),(577,1090000867968205002),(585,2028478670243140771177216585777168),(614,12470404365078758055954),(615,7627107077052457967525339046019156),(616,12470512453668838203410),(619,1121529913046376658),(627,1121529913046393045),(633,1950089428668399638),(636,1139547610560651483),(641,309521584070567438007627341874),(644,3039591),(645,9298275992726473170974),(655,118211594076231),(666,430841822876631742496797024338),(669,123709353738368),(671,932340790176391311),(699,106114549735447),(717,871548476862227118711013711904),(722,10551929453568162258970),(723,3357640720225304567830),(724,118211795427475),(726,15705358563),(727,16242229475),(728,16242262243),(734,76171477315286115515269330),(741,133056142303399),(744,1044962122311188519),(749,24181431293125247895814161),(751,7674777875453349863499),(753,931042135440921994812029796393),(754,8966176083946868695214),(755,13282196222757367775272),(756,7302553858654636807934968194465862),(783,708164270802527116120000036890),(791,8966176093842808914094),(796,2515288693821595292415957181939756),(797,13429788193594314162220),(803,8670987641972487217325),(813,1094495119531794579),(829,9187573052624927908041),(830,8043564111198513938506),(852,1139544311555875029),(853,13724936103172250435636),(888,86441553801710807428620317),(895,28992077918),(902,14351864145614343323654),(903,8486466158039661658246),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,14942159955973048975366),(908,15089733908562725388294),(909,15089887040847405711394),(910,1661898639633449068),(911,3449143),(912,2941239),(913,3514655),(914,3547451),(915,1139544862318100653),(917,3350799),(918,3547417),(919,1139547611298930862),(920,3514653),(921,3547421),(922,1058462474557808840),(926,11548112178695171801122),(927,19261292638),(928,14499591230488700059682),(929,871582634145186394438084837464),(930,14794739135668052885538),(932,3187043),(933,139104933011640),(935,1067455377946534026),(937,5903674260050381267080),(938,262473513392650549699564290058),(940,4722888963654916227154),(941,11252964273515818975266),(943,16309305557),(944,13651153631026661179442),(945,1085484072456282316),(946,986403780672577675),(947,4722762847470307696671),(948,2434178864865468816033824912195636),(949,3547447),(952,3383611),(953,3416379),(956,1139547611030405333),(958,711649014735487006),(959,12618356624435448569938),(960,2028448957264014187361744988487686),(962,14647165200672710262850),(963,9003105606939157643476),(964,123709018218670),(965,15052993570294320398402),(966,3285347),(968,601709892007925292405209022602),(972,127008023134415),(975,1094498968963268755),(976,3514703),(978,316941969755170267668999782422),(979,1135044011537080521),(981,3318099),(985,1711502557166149740),(986,9334953316890622779419),(987,1089998118048161999),(988,3514715),(989,1121528814205984976),(994,14942313105852063088706),(996,1089990971021189321),(998,316941969976531196553514401814),(999,95663618760731),(1000,1035908187906162790),(1002,702641815480746012),(1003,1053922586415644778),(1004,73450324165866339653787791),(1007,936862535503929483),(1009,86441664446133808216096785),(1010,14161633480),(1013,1089998118048161993),(1014,284753715308032908034016755734),(1017,3383659),(1018,3416427),(1019,32342381659918175750930474),(1021,7261635015195971207121345381752936),(1022,72846377854950238275879057),(1024,9335137998014275797193),(1025,76473708761179823231574216),(1027,65894353330339971014951115),(1028,20771520144003963081231980017037320217),(1029,24181431293125797785845777),(1030,1085497266327126161),(1031,7084382990303103352984),(1032,1715904447336759322),(1033,8634058125027579117706),(1039,1121530463137849543),(1041,2842959),(1044,114852675792889122835538027),(1045,136903493353653),(1046,95664021446681),(1048,129758144512205),(1049,62871780481830026556358790),(1051,72544183036800958848548924),(1054,103366736668787293322403865),(1057,837771247731761298),(1058,113810124980367),(1060,1085494517682479240),(1061,10551947470165694996502),(1062,9187573052624995147950),(1063,122408203798455938494070850),(1067,133605831123122),(1089,1477502318572165154248378282964861878432409217711563661403),(1102,616566986052551221984550568104),(1120,1558298803491651610),(1122,819735405792378934),(1123,837749804301860922),(1125,1053968769527734371),(1126,927821796849270862),(1127,963850593868234838),(1128,981864992377716826),(1130,8264852994036614611039),(1132,5111781311226231937892173995409608),(1134,837771247530205330),(1184,117661569892447),(1194,123159664902239),(1200,1117010365936238687),(1208,1035951070201561183),(1222,133605361377478),(1223,139103859122375),(1224,12322934001327489499206),(1225,196819561537571),(1226,113813011112078),(1228,3383655),(1229,3383583),(1230,9150666047626010296409),(1231,118211460325511),(1232,6420237140058287759494),(1234,932357836364963985),(1235,3449209),(1236,8264979067335235330075),(1237,1094503917638443206),(1238,316941969755201819257287737366),(1239,2892063),(1240,136905573933257),(1241,27717009502),(1242,9150666051479267770566),(1243,4722911482202540408888),(1244,2028466290842674116885172300431366),(1246,4722803383716452892704),(1247,20771479616325677961960456857401491490),(1248,3481959),(1249,1914086473058533414),(1250,4722911475605470642232),(1251,38690090862213657397018712),(1252,136905573646489),(1253,1121530463741853896),(1254,1950088878576943126),(1255,116562259992721),(1256,3547423),(1257,28723642462),(1258,1058470171206344843),(1259,1058439931279917086),(1260,932355637073027214),(1261,118210788794503),(1262,86441664500191847218667534),(1263,123159933337695),(1264,8966176068551625236614),(1265,1013423728900579470),(1266,1135043461982617785),(1268,118211527385238),(1269,72846340956976084891861126),(1270,95665900724253),(1271,139104596893867),(1272,105561438552154),(1273,1139543212648366288),(1274,1612413468148555846),(1275,1139547611231568050),(1276,1139543212648317130),(1277,4722789853673566847002),(1278,132506252337312),(1279,1581086),(1280,3121523),(1281,3514721),(1282,3481935),(1283,132506252288160),(1285,119861130018911),(1286,529890930916863476570406436878),(1287,3383643),(1288,2892123),(1289,279802861550175732975517507601),(1290,13208337187768711700559),(1291,105562915291270),(1292,1008886590141939808),(1293,123709756678351),(1294,139103322120399),(1295,139103322103968),(1296,1040449725382910154),(1297,28186771550),(1298,16980385992),(1299,69521130771167260804972683),(1300,37782916841616125547069500),(1301,1085491219147604166),(1302,1135024764445753439),(1303,14430150806),(1304,12765570287404728147999),(1305,3449175),(1306,2810143),(1307,232759326963731751916523438102),(1308,3383639),(1309,232756606401022273084432007182),(1310,2547999),(1311,2810191),(1312,16980336840),(1314,3416445),(1315,14315123807345938333762),(1316,132506252378321),(1317,123155906289751),(1318,15101173920),(1319,1572894),(1320,1139547611231699122),(1321,1094504467595583658),(1322,579425459663930110651060027592),(1323,71032878368518053767520456),(1324,3383631),(1325,810746350761476242),(1326,139104395993297),(1327,3416411),(1328,2842967),(1329,1544786355342163994),(1330,136352327803005),(1331,1139547611097538785),(1332,1139547611097473208),(1333,139104933011688),(1334,136352327802993),(1335,2744607),(1336,9298280542513240113353),(1337,1117015863494451230),(1338,1139543210836205744),(1339,136354475802753),(1340,7932928698149116207240),(1341,117659422408799),(1342,62871780463815627174445190),(1344,113261375897695),(1345,13208413754460270542886),(1346,1117005967889727583),(1347,95667310641286),(1348,8633787858466026315806),(1349,8929278060856559296542),(1350,73148646171804746002489439),(1351,118211795402899),(1352,132505111175335),(1353,9150670557827942449320),(1354,4722789838828884639758),(1355,3481969),(1356,1117010367009792089),(1357,132505111470256),(1358,129206173802669),(1359,1139531116678078663),(1360,1139531116678103247),(1361,6494024117452704669832),(1362,3383667),(1363,7084382987553988771984),(1364,5111724356008462031384060413853783),(1365,1094498418201002158),(1366,3039543),(1368,7674750867052342616200),(1370,113812742193233),(1371,38690238458685894813351992),(1372,138551351058529),(1373,2028404384168011861222355525255174),(1375,3416435),(1376,1058466322848465038),(1377,129207784038539),(1378,1139543212648317098),(1379,123159128031327),(1380,1058469071358771295),(1381,1008906382693097526),(1382,123156980547679),(1383,968389381894381715),(1384,12507342870528068485154),(1385,8265073677015761117279),(1386,1053965468711075935),(1387,3481963),(1388,11585073225236054728730),(1389,1085497268072218825),(1391,8966180598543021719758),(1392,86444616281004057234194446),(1393,1058466323049865370),(1394,14020102025498623565884),(1395,1035946125889749192),(1396,1116998264529805337),(1397,1573023),(1398,133605361377430),(1399,1040445877025054862),(1400,118211393167510),(1401,14161641672),(1402,8892393620597372199057),(1403,118211393192086),(1404,1094495120404332698),(1405,111225898334040836727767088),(1406,3449191),(1407,1040449725315760270),(1408,114363102093451),(1409,968390482010407111),(1410,15101288648),(1411,864776898751209531),(1412,936862535503962271),(1413,133605831172309),(1414,968388282987135177),(1415,1058466322915647686),(1416,4929207434120662326116637918027847),(1417,118211594117267),(1418,16712106153),(1419,10589007612394208952352),(1420,9150670557827942711496),(1421,968389382498336903),(1422,120410617782426),(1423,986406529518846102),(1424,1135044011537268948),(1425,10551929440923711389721),(1426,12886204470),(1427,2842911),(1428,8634058125577939419334),(1430,576514084926324768),(1431,9298244509318241714380),(1432,4722848419712927940687),(1433,563003285842837578),(1436,1099011915513651410),(1437,232749654376493142173167042574),(1438,1135039612953886928),(1439,1085497268139204777),(1440,13356005721448725102666),(1441,109412682498185),(1442,109413823348873),(1443,1121528813870252208),(1446,28455207006),(1448,24093130846),(1449,104576031423285595509874717),(1450,23287824478),(1451,1121529914053157077),(1452,86441664356061815668711446),(1453,64987548258139110620332170),(1454,5756068777307792465944),(1456,35063091961365645899743306),(1457,900821639964467334),(1460,1139539913509298381),(1463,1292563883072307222),(1465,1067482315981070457),(1467,8486466158589753508040),(1468,111225898279994892219064399),(1469,232759326963731764560974307354),(1470,61057026490673648194666635),(1471,1499310),(1473,7932883661052659376161),(1474,38690238400107759683215386),(1475,38689094625413994817773590),(1476,27918336094),(1477,1121530463809020113),(1478,1135044011537105001),(1479,25569525854),(1480,576529479565672542),(1481,123709018022033),(1482,15200693646216236204092),(1483,127008022642823),(1484,4722789838828884672534),(1486,594280738511653838059383537734),(1487,129758144053323),(1488,8892398109351713554600),(1489,1053937981860438159),(1490,1425438),(1492,136904768413865),(1495,8892127876326069903391),(1496,4722789852024635015190),(1497,12507189738243388162054),(1498,14430126215),(1500,113813010128967),(1501,114363102478471),(1502,4722875442960160981071),(1503,941322697374941272),(1504,98967724851368),(1505,15906537672),(1506,136905573720217),(1509,134156727500883),(1511,13208413754460270772294),(1512,5132051339918259620950751416254652),(1513,136905573720243),(1514,136904701657257),(1515,1099011914909294775),(1516,1121523315976364201),(1517,119861130453138),(1519,70126220951341723301773511),(1520,8560329705974331457736),(1521,1040455772629418119),(1522,136905574195431),(1523,8301854583969796792377),(1524,127006881423399),(1525,52594102900876092815622158),(1526,1085494518957662409),(1528,95664021446673),(1530,968369587665166474),(1531,86441553801698162977775641),(1532,62870046267194771252543623),(1533,123706736386207),(1535,86446498006569551689113687),(1539,1139544311555596466),(1540,9298276039463033012434),(1541,123708817023135),(1543,86441664338047417159204889),(1546,2170475350252355934763081817276495),(1547,1121502422503899308),(1548,4564020058271003430390744767676445),(1550,1135039063265132746),(1551,76171182140359338062610634),(1552,76171182131347190535807180),(1554,14430027799),(1557,14228791496),(1558,13318846477486608433158),(1559,76473450479738995181469900),(1560,623997044361407792909817381064),(1561,911162559152462534475478999119),(1562,914326391666892934),(1566,2068998919981883390543564107759622),(1567,14429634643),(1568,16711614581),(1569,1121529911972421813),(1570,12765570287405264789533),(1571,968389378673074311),(1572,123706736386205),(1573,132506252378272),(1574,9335137998015416770772),(1575,9335174032306101125288),(1576,118211594150041),(1578,14429085767),(1581,12765628835850292445263),(1583,9335151512112766492846),(1585,2312442308819152052944432278290450),(1587,16980181149),(1589,138553499271369),(1591,139102516527132),(1596,9298280542513911201993),(1598,1558361483170791515),(1599,127008023060630),(1602,13466573562360965169186),(1603,819750800968704151),(1604,1666456664482406450),(1606,95664021446685),(1608,1878071421747232876),(1611,8707921672962785788105),(1612,1135039063265132619),(1613,1089990971021230278),(1614,14430126103),(1615,113643749955257345633607733),(1619,118211594166431),(1620,1121523315976626377),(1621,8966203116541158547657),(1622,118210789040281),(1623,31243321877580584061201579937868077580969868541986),(1624,132506990485703),(1625,1085495067505336465),(1626,132506990485680),(1627,118210788843673),(1628,1085495067505180817),(1630,136904768422005),(1631,127008023134409),(1633,8966176086145489240238),(1636,916177787583101432530488442964),(1637,5111781311830805532668080961519790),(1638,1085496717980950733),(1639,6775141880085588885621298107613254),(1640,111225898334040836526440525),(1641,1089990971021205705),(1642,9298244509318174605513),(1643,13318999609771288756258),(1644,14429085719),(1645,1666447868389384242),(1646,5132048865549338324706838818947273),(1647,1035946125621264467),(1648,576514084926259232),(1649,1139547611097555113),(1650,3724368744495445259213762556098501381221564482),(1651,8560329705972183711912),(1653,9187523510829667762350),(1660,1121528814004502732),(1661,1121523315976511686),(1662,127008022913159),(1663,106390194929471083759968336),(1664,1135044011537342695),(1666,9298280542511964815540),(1668,1139541013624946888),(1669,136904768495769),(1670,139104932921557),(1675,1121528813870399662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170c0cc82050105 0xf0444f88e30086 0x314407d811d17ea 0x15121d4c51d0a32) (w 0xea425e84e10bbe 0x123442c878b0e56 0x7423d85930922 0x176429588e911e6)) (q (w 0x14cc47a804f11ee 0x1ee439188f90a72 0x21ac5118afd13a6 0x23ac3628a990a7a) (w 0x263200ec18f0072 0x74477404f953e 0x1b1454c801b009e 0xe447581130292))) (q (q (w 0x1d8a00dc04d11e2 0x1a2416c401d892e 0x13e2f58be50f32 0xefc24e85f5165d) (w 0x125c4cf88328227 0x135401e83bf0c3a 0x2c320a4c5e509c2 0x102c0a4818f893a)) (q (w 0x165c3e38a0f0a8a 0x1384174885917e2 0x179447784bd09aa 0x1472174c8f107aa) (w 0x14fc5c183a989c2 0xea454343d58112 0xf5423a84251706 0x139c42c81130837)))) (q (q (q (w 0x165423d899f17e2 0x16b459689b30f8e 0x134478804f05d2 0xba601c88eb0036) (w 0x295a24cc5eb1099 0x1ac419345438772 0x2272193c6d90dc2 0xc9c2fa85f7007a)) (q (w 0x1dfa24cc4990a86 0x1543e384bd1472 0x126423d849d0b2a 0x177e476803911d6) (w 0x2cbc358822f1741 0x2f94370866f0cea 0x11243a1462b8bd6 0x1a3a31bc3b916ee))) (q (q (w 0x2ddc513843909b2 0x198e08983bb0d5e 0x16b44d987c70c6e 0xe447585df0c56) (w 0x13447882e9177e 0x10c40a442e98036 0x267c1938a870bea 0x135400e85e509c2)) (q (w 0x137433e45df8bca 0x16fc28e8605097a 0x11c423a83c1034a 0x3242768c628c0b) (w 0x10944778a870a8a 0x175c302840b0842 0xfdc18686230cde 0x19e447488f30b32))))) (q (q (q (q (w 0x20d43e3899f0a02 0x274c3dc87231366 0x13c47a8a2315fa 0x23ac47e85df11ee) (w 0x2162302c43b0072 0x267c3028bf10836 0x44a20dc03911d6 0x23fc20d84e789ce)) (q (w 0x23f402785df0b5a 0x139a20dc03911d6 0x177c2d6841b092e 0x23f401c88eb009e) (w 0xe424c88ea809f 0x55c10287188837 0x170c5bf8ba511c6 0x19bc26385050bae))) (q (q (w 0x102c22485450a92 0xb6c5bb878b11de 0x23a447983b90876 0x23b42928529117e) (w 0x1ee457e866311ea 0x18ac2d689d31446 0x23ac47e804f0836 0x1abc4e4441b8072)) (q (w 0x106c24b849d077e 0x13c476852d10d6 0x23ac02688f105d2 0x13e00d88fd0072) (w 0x150c16d85ad0f0d 0xb6e1dc83bd18be 0x1d7a174c22f0ce9 0x1ab4397441b8b5a)))) (q (q (q (w 0x6c02688fd009e 0x2a1c01385d4809f 0xefc26a80548933 0x177e088884a89cf) (w 0x1e6406784d50039 0x52421184e6819f 0x11dc61a84708293 0x52424e83d7133e)) (q (w 0x1e020a4c5e509c2 0x6408380430876 0xbfc1808a87077e 0x238c15d80ed09aa) (w 0x1b2c5bf86910d1e 0x188c5d286e90d2e 0x22fc47488f31632 0x2914511871f0d8a))) (q (q (w 0x14cc23d899f1712 0x16b42cb85990a72 0x33c0a489b30f8e 0x23622f2c03911d6) (w 0x2c6423a86058892 0x2fc442c84a507aa 0x52406786c50bca 0x33e47f803911d6)) (q (w 0x12741eb898d1651 0x23ac0a480cf0772 0x126423b40cf8072 0x27541df879109b6) (w 0x2c6402a85ab0476 0x23ba1eac03d0293 0xf5424b8cc30a6a 0xe44758055097a)))))) (q (q (q (q (q (w 0x1563628a9911da 0x2214224825d1651 0x227c15881af0ce6 0x11dc238808f11ce) (w 0x144c0888ba487ab 0x12661e087c71472 0x1ec43478a450f65 0x103c28985c70c46)) (q (w 0xf044ff85771966 0x216447f849911ce 0x12665bf88e317e2 0x1bbc18c8363074d) (w 0x103c2eb86230daa 0x239c4ff8cb30562 0x28e452287cb104a 0x12f428787b11466))) (q (q (w 0x21641ea83c10932 0x23ac59681a917e2 0x1b1454c88ed0072 0x2c621eac8ff00aa) (w 0x23ac1ea8b770c0a 0x2efc02a86c50072 0x2cb202ac6c51532 0x103e36283d59532)) (q (w 0x2c9c0cd4499819e 0x15dc47281590a92 0x239c44f88ef0706 0x1e4047840b085a) (w 0x2fc442c847708e2 0x227c07887528a6b 0x19045d782af1782 0x14d41ff8cb113d6)))) (q (q (q (w 0x12741dd83d3000a 0x21ac01b88490352 0x3c65f88859105a 0x302423b87d91651) (w 0x3c459785ad07fe 0x216443580371092 0xeec1dc8bf1105a 0x23b402a8499093a)) (q (w 0x6c02688f1019e 0x13c362803911d6 0x21143da861e80ab 0x148c26e84e111de) (w 0x165c3e989d1034a 0x11dc238805d040e 0xefa067c03911d6 0x3c632485ad0d52))) (q (q (w 0x33c1f18b19007a 0x33e362803911d6 0x135435487990b59 0x33c24b83bf09ce) (w 0x522067c03911d6 0x33c1ea41498c7a 0x138456740cf8d8a 0x2c621e9c4770a7e)) (q (w 0x5241e983e301e2 0x1ad43fe40f1894a 0xb6c33786731632 0x31ba0a4c4a50c92) (w 0x3c40a483bf191a 0x20b45f8886b10b2 0xe447586c5019e 0x27440d28520819f))))) (q (q (q (q (w 0x17410385970fa6 0x12741eb847708e2 0x103c01c88eb019e 0x52631e8cb481e3) (w 0xfcc4738b290562 0x69624e83b908ee 0x21640d283ff1971 0x33c24e80f117e2)) (q (w 0x23ac00d804f00aa 0x6e02688f10072 0x16fc026c5d7165d 0x11dc23a83c10842) (w 0x1561f38478809f 0x205a067c2410c1d 0xce437040f1867e 0xf6467d41a58be6))) (q (q (w 0x65c0b6889e840f 0x5b603c81470c3e 0xefa16dc32b072d 0x131428843d3889a) (w 0xfce262850e87ab 0x23ac29d817b0b3d 0x138428c440f8072 0x103c00d449987ae)) (q (w 0x15145308514881f 0xf5c4cf8a7c89cf 0x6c624840e8a47 0x1fec5c688fc8a6b) (w 0x291430b88f71052 0x23e45118b8915fa 0x19e42d7845111fe 0x14d42bc84471442)))) (q (q (q (w 0x23ac00d853b02f6 0x19e424145778072 0x6c29d817b1442 0x1fea241c03911d6) (w 0x175c24188f716a2 0x111c22885770cde 0x14ec0bd85350af2 0x120e00d803911d6)) (q (w 0x23b42628c1911cd 0x6c477840f0906 0x23f2207c535110a 0x153428c44839552) (w 0x17961eb84710aef 0xe4475853b02f6 0x181600d8555074a 0xe7430fc9ed106d))) (q (q (w 0x19e429a88850b5e 0x23fc207803911d6 0x18ac53884828c57 0xe9433c860511da) (w 0x23ac29d817b0aaa 0x120e00d840f0072 0x1e407d819d17d5 0xf5c23b8471163e)) (q (w 0xe4475853b02f6 0x6c2aa83a50352 0x18ae33c8092833b 0x188405c8bfb1341) (w 0xf641ff85af0cea 0x10b45dd847108ea 0x18de33c853b02f6 0x16fc34085050d9d))))))) (q (q (q (q (q (q (w 0x288c57e8341134e 0x2cf447a85d70b46 0x1a6431b88f719aa 0x674476862b11fa) (w 0x167c2aa83a50906 0x6c29d817b081e 0x67647f803911d6 0xee429a853b0af1)) (q (w 0x6c0ce88fb05ee 0x1542207c605074b 0x1b644e8868902da 0x11c423a83ff0dfe) (w 0x6a41dc842d1842 0xe9429d817b0b3e 0xe4475801b05ee 0x23fc30f819d11f6))) (q (q (w 0x2e720b6c535110a 0x332c61085a11622 0x23ec1d282f70772 0xe4475853b033a) (w 0x23f420788ed0036 0x5f4099448382da 0x2f9c29881031646 0x71c1c5886b113e)) (q (w 0x1cb447388e503b2 0x20dc37f836913a2 0x23fc0b688fd0906 0x167c0d48535110a) (w 0x103c476853b02f6 0x4ce01c88eb0036 0xee42fa83270225 0x14c40818a0c82db)))) (q (q (q (w 0x7640e3886b113e 0x1e447388ed0352 0x5ec23884750782 0x16b4604417d8a76) (w 0x5f4216854d19aa 0x103c099816d11fa 0x67447d83a505ee 0x23ac29d817b0b3e)) (q (w 0x1462099c01b0072 0x1b620bec4dd07ae 0xc9e337819d8de6 0x103e51283a58bea) (w 0x11d403c81a115c1 0x6a43e785490816 0x5ec2b688850b3e 0x6c01c88eb0a76))) (q (q (w 0x274c4e887b90266 0x4cc2ab88ef0dfe 0x1aec36e401b8036 0x2f0435d86e28073) (w 0x19d432582ad182e 0xa9c62741338cde 0x120e06a86730df6 0x1bcc3258c170db9)) (q (w 0x4ce09985f70906 0x23e438488fd11ce 0x120e38288ff0e16 0x14d6225835d0df5) (w 0x100c33385f701aa 0x2f0435d86fa8c0b 0x19c459f82a701aa 0x192c60b86e081ab))))) (q (q (q (q (w 0x239c241860501aa 0x1c2c47c870911fa 0x187e478870511fe 0x23b231bc4c51831) (w 0x297c2a384c515ce 0x13dc0a687e30e6e 0xefc44f888510b2 0x6a40e381d303b6)) (q (w 0x1e24339859f08a2 0x17ac2fa80cd11f6 0x23f438188f911d6 0x33600d88e70e02) (w 0x11440e986bd0af1 0x305c5e0859f0dc6 0x19bc33a82a7055a 0x23e430f88ef019a))) (q (q (w 0x239c38088fd0e06 0x220a066c01b11fe 0x17ac47a85af09ee 0x23f452488ef0cce) (w 0x129c55588fb0e02 0x23e430f80cd095a 0x198e00d88ff0e06 0x1c0447e84fd0db1)) (q (w 0x33452486630036 0x187c47f870311f2 0x53450940cd8036 0x21ac44f888510b2) (w 0x7640e381d303b6 0x18bc476466391ce 0x12f447a83c906e2 0x159451285470be2)))) (q (q (q (w 0xdc630f88eb11de 0xdc4317c39f0dc1 0x1f8c405873714be 0x104c0a6848b11ee) (w 0x198c44f888510b2 0x6a40e381d303b6 0x187c47588ef0b3e 0x239c38388fd019a)) (q (w 0x40459d43718036 0x1ab447188fb057e 0x6b4472831910d6 0x342c36c838500fa) (w 0x198e4ff83830dc2 0x12bc42c856d110a 0x239c1b88a250806 0x23ac47c870711fa))) (q (q (w 0xdc6066801b0c3e 0xe62207c40f0c3d 0x19cc2fc826d0746 0x2dcc626861d19ba) (w 0x15245a9840b11ee 0x5343f1873714be 0x15a444f888510b2 0x74c0ed8565144a)) (q (w 0x239c2cf81a9038e 0x23ac477840f11fa 0xdc4066801b0c3e 0x187c066837114ba) (w 0x1c941a840cd8036 0xe6639085be86e3 0x354371864b182d 0x12741df86b90c0a)))))) (q (q (q (q (q (w 0x23e447f8133092e 0x1c2c38288e711fa 0x356066801b0e12 0x4ce0e986371109) (w 0xe14472880911c5 0x21ac0d488ef0706 0x22140e3889f03b2 0x23e4250859f03a6)) (q (w 0x23fc47380cd0e06 0xe8e06a88f10036 0x23ec17b83bb02d9 0x23e447e84a10746) (w 0x6c47f87030e02 0xbde06a88f1019a 0x1f24099c13311d9 0x33450f88ef11f6))) (q (q (w 0x35447882f7144a 0x1ab41cf86dc8747 0x23c40668a1f0746 0xe8e47382f701aa) (w 0x28cc2a4810b0a25 0x40c39b873914be 0x148c476853117fe 0x76c435889f029a)) (q (w 0x23f447381d9038e 0x28942b688850746 0x33417b8a1f11de 0x1de2085c0d511e2) (w 0x2aac47d81330f6e 0x1c1c47e849b092a 0x23e447388ef02f6 0x287c00d810b0942)))) (q (q (q (w 0x35447880cd05ee 0x239c2fa862e819b 0x1c0c38088f911fa 0x154c2aa88ff077e) (w 0x120c478859f0aae 0x292206ac0cd0036 0x23c447c810b8aa6 0x6c47f87050e06)) (q (w 0x23aa099c0d5019a 0x158c44286050cc6 0x239c52084b110b2 0x23e406a80cd0266) (w 0x356478801b0e16 0x35406685570265 0x23c42ab88fe81ab 0x4ce47e87090e02))) (q (q (w 0x356066801b01aa 0x23e447f849d1481 0xbde38587050906 0x1c0c47c816d18f1) (w 0x154c2aa88ff077e 0x286c17b88f10aae 0x35409982f711e2 0x1bea00dc01b019a)) (q (w 0x1a8c4df40cd84ea 0x53c2a340d58d4a 0x5b62d589b48267 0xbde01580e703d5) (w 0x1bba1d1c5ab0c41 0xf94290440f86d2 0x5440aa87188907 0x15ac2b383be8a47))))) (q (q (q (q (w 0x187e220863a8c0b 0x269231bc4ab14e9 0x8e437046638846 0x1a4a33ecb43168a) (w 0x25c23c46a581d2 0xfcc2628a628d4f 0x172e33c85ca87e7 0x10da363c20b0b9d)) (q (w 0x1b5631086190892 0x31c11c84070081 0x1c8611682188083 0x1cae1af85ab183d) (w 0x1cb616486b10d21 0x65a397c2730ce5 0xefa3a1c14d0b12 0x2b4c46a474787b2))) (q (q (w 0x277c26f8b128ea7 0x8f4408475d92aa 0x16b434b861d0dda 0x1dfe4ff82b88ec7) (w 0xf4a3c1c38d1599 0xf4e587861713d2 0x23523c4c1bb1101 0x8042ea478f81c6)) (q (w 0x48409388d48f23 0x14644aa479392aa 0x1ece15f86828f5f 0x1d4a3dacc311641) (w 0x1a023dbc4751776 0x11344ea45098a12 0xf941eb88d5077e 0x2b24563861712aa)))) (q (q (q (w 0x9402d88d48f83 0x18843e083d308f2 0x137c26e84d30b5e 0x2b1c4aa8ac91542) (w 0x2ab4181405b93be 0x1e644aa43d38d02 0xda43b147c1958e 0x3a448e86950d26)) (q (w 0x2c0444988d502e2 0x51c4bd844b04ba 0x108458e84511482 0x1f043bf85830dfa) (w 0x2b1c3d783d707ca 0x2e123b1c9df12aa 0x5cc30e891d0c46 0x38c15d88d500be))) (q (q (w 0x147434981471126 0x13f457c897b0aba 0x1f0437e8ac900b6 0x1d8c1df89df07ca) (w 0x255456387af07ae 0xefc20d877f0b06 0x1ebc1eb87c10ec6 0x25d202dc955158e)) (q (w 0x1dd431289c1009e 0xafc1b4834f1452 0x277c563891d0296 0x25c45468ad512ee) (w 0x2b2c3bf858312f6 0x102c23784690f06 0x224c07187930aa2 0xf5c520855d0a3a)))))))) (q (q (q (q (q (q (q (w 0x1f0402d877f0b06 0x2b1c3d783e511aa 0x2a4a027c95513be 0x224a237c1f90536) (w 0x1d8e2ae86ed06d2 0xf5c520897b0dfa 0x160c4ef8955158e 0x16fc3f08a450efe)) (q (w 0xf0402d8a8d0bae 0x31043e089710f5e 0xe4410c47758dc2 0x1e0e11e8acd051a) (w 0x1e4e0a5855d1125 0x1c9430586e706a1 0x1f3e3f087f50fd2 0x25c23a866d0f05))) (q (q (w 0x16fc4e587cf159a 0x10bc4b885d7046e 0x1e0e34b8ac713be 0xf5c520805b07f5) (w 0x277c4aa8ac70f5e 0x1f8452287628f9f 0x1f3c2eb87830b7e 0xf0437e87750f26)) (q (w 0x16c5468ad507ca 0x29044bd87c112e2 0x2b1c3d783d7009e 0x25543bf858313be) (w 0xaf42f08ad08eeb 0xd3c2df8cc9047e 0x1c944cc8aa506a2 0x224c420883506d2)))) (q (q (q (w 0x292c37e855d0ec6 0x234c4b789df0a82 0x1a64275877f0b06 0x24743c9877512f2) (w 0x10bc520897b0eca 0x277c56a8a8d009e 0xf5c1e087c112e2 0x25dc4aa8ac70f5e)) (q (w 0x13e3bf858300b6 0x154428e805f0f1d 0x277c0278ac90c42 0x2b1c4aa87af07ca) (w 0x13e3e0805b0b5e 0x112c580875d11a9 0xefc210855107ca 0x2b1c3d783d7009e))) (q (q (w 0x1d4a027c95513be 0xf5c2908479004a 0x2b1c26f87b680b7 0x25544ef804f0a9a) (w 0x112c02d83be8bc3 0x137c269854d0bc2 0x255456389df009e 0x16e22284b6809f)) (q (w 0x30aa25bc0e503dd 0xb4a2f0c55109ee 0x1a54347875385d6 0x1d8e26e86948ebb) (w 0x137434782eb0d29 0x1d9416986948ecb 0x8b410a476589ba 0x4fa3bac5cd0baa))))) (q (q (q (q (w 0xf743ba477f81de 0x18843a786168f07 0x1e3e15f88c68e9f 0x4f23c9c3e30ba9) (w 0xe2415c47af8802 0x1782027c04f0f6f 0x1f0623c847507fa 0x1a1a3e7c3dd077d)) (q (w 0x11442ba47d9897a 0x168c34047ef8df6 0x1fe615f86848fe3 0x1a123fdc44b0975) (w 0xafc17f47fd957e 0x20261f1852085ff 0x1752405c3ff0a41 0x140a408c0270052))) (q (q (w 0x17ac2e74503857e 0x167c2b3817a9043 0x20ce1ec8a24905b 0x19ba41bc3ff07dd) (w 0xdbc37d48398bea 0x210c1728a5b0c8a 0x1a3c07686dd162a 0x188241fc6ad0d22)) (q (w 0x6a422c6190892 0x44428848479502 0x22940da885c909b 0x52c4464859925e) (w 0x1862441c9171152 0xe3401e48858c82 0x296c42182490c32 0x3b458a86dd05ca)))) (q (q (q (w 0x216201ec6910d1e 0x2cea44ec1a9018e 0xe3442348bf8222 0x210c3c38c21071e) (w 0x234e348868f01da 0x4d42cf804f0035 0xe341c1880b0676 0xf41dd88d30806)) (q (w 0x924442883f108a 0x1b741728a5b1086 0x1a3c07686d9162a 0x1c0c32f403d8d22) (w 0x23563858b7891a7 0x34003800b0ef9 0x23963a483ae91b3 0x1c005800d142d))) (q (q (w 0x19d4226865291cf 0xfc09e46538ce2 0xb94184833c91d3 0x7041f5433d8456) (w 0x23ce2d585d491e3 0x23d649983c91255 0x175247bc5ab0b9d 0x13f435f48f98782)) (q (w 0xce019813c8d7f 0x186247ec64b08dd 0x19d247fc2470c8a 0x18f433849559492) (w 0x25c6209846092df 0x15e24bbcb150675 0x1ab437d4997949a 0x31422780749343)))))) (q (q (q (q (q (w 0x10341d649a3817a 0x114432849a5882a 0x93612686d48ca3 0x15e236ac6971795) (w 0x1bea4ddc3b90776 0x2ed409446518ca2 0x21c3be49c98a3a 0x12bc1df49d58116)) (q (w 0x9c446c44a98952 0x279e320861c93bf 0x19c24f6c2471109 0x2343be4a09845e) (w 0x121c2cc408d8112 0x283e2ec8660941b 0x4f2345c68b0b5d 0x292466a4a13806e))) (q (q (w 0xa6c44f4a438776 0x19c2525c64b196a 0x192c3974a578bd6 0x14d41bc88a48e5f) (w 0x1bea525c64b1496 0x22921b6c6bb06da 0x1a1a52ec6dd065e 0x1aec52e4a638682)) (q (w 0x1b843798a0894bb 0xba2504c5f7162a 0x282446c4a718bee 0x18f437d4a0994ba) (w 0x29d6209854894bb 0x16fa53fc4b1077d 0x91c44f45098a12 0x326c00283ec950f)))) (q (q (q (w 0x189405d4a8d89d2 0x2f4c34840bb8e06 0xf2308c611007a 0x1d3a549c5ab17ae) (w 0x83410582d30012 0x1ac44f088d91533 0x2a7e2d5868f0d2a 0x2364554c20b113d)) (q (w 0x17cc55485ce9557 0x17cc2e74aa991b2 0x108c228835e955b 0x2ace127889e955f) (w 0x2a642e74abd8c42 0x9c44f088d90bde 0x16ac1af86210e56 0x2b1e3af83be9533))) (q (q (w 0x2abe2d583d9155e 0x704564c51d07d5 0x16ac46c82530416 0x2b22565c063155e) (w 0x7e41238ce707fe 0xb2c16780e51596 0x2abc2d5800501da 0x7e41c882529593)) (q (w 0x2abc3098ade9597 0x2a1e54388d8959b 0x1a3c35b82d31596 0x2b3421383bf09b2) (w 0x16ac564877d07c2 0xd0c4eb4ac980c6 0x1427249d79592 0x13843be4ac987d6))))) (q (q (q (q (w 0x109c5644acb87d2 0x138c3be4acd877e 0x2b341dc83e10276 0x275c34a88571596) (w 0x2abc2d5861300c6 0x138c219877c93af 0x2aaa403c807159f 0x1a5460482eb0c8a)) (q (w 0xf840e088070d1e 0x186455783bb07ba 0x2aae2d589d7108a 0x2aac2d58845158d) (w 0x1adc54c49d793ae 0x215c26a86a90d1e 0x2af254cc5ab077a 0x3022555c5ab13ae))) (q (q (w 0xfa45658a991a12 0x2a664eb835f0b56 0xefc56486431811 0x16ac3af4abd8b56) (w 0x2abc5558a99157a 0x83a55ec9d706be 0x136434786b70d66 0x14bc3c2420f877a)) (q (w 0x333c28787950a4e 0x197c4028a591472 0x12f406088550916 0x180460487070466) (w 0x11542268643116e 0x83c1df843b199a 0xfac2eb88110046 0x229c455894117c2)))) (q (q (q (w 0x22a41e086031162 0x9c431188bb155e 0x16ac4eb862106be 0x2a62107cabd0a82) (w 0x2af41078af900be 0x83e2d589d70c42 0x138c34786f31811 0x10ee298826287d7)) (q (w 0xbdc070814110d2 0x1d3c1688695097a 0x8ac106820b1142 0x1ad445b88d90e0e) (w 0x18841af82710c7a 0x1d3a115c6970b56 0x98c45082110716 0x3840a088690a62))) (q (q (w 0x279438084bd05ee 0x1a5c11588bd1812 0x2aac3be83eb0f0e 0x10040e088ab1282) (w 0x83c1dd83dd07c2 0x16ac45d89d706be 0x9c4554420f955e 0xf84403835f0c42)) (q (w 0x1abc55785ab0772 0x277a115c20f0d62 0x2f84422835f0be6 0x2b2c11583bf159a) (w 0x1ac43578aaf0b56 0xbc54f422b841e 0x9c446c85f30b9e 0x98e10785ab06be))))))) (q (q (q (q (q (q (w 0x339c01782cf0ef9 0x111c13143eb8b9e 0x1ac435783bf108a 0x1ba2131c5ab041e) (w 0x1c0c4d98623106a 0x27b412388b70c32 0x2aa42d581f907d6 0x98c2f883dd1282)) (q (w 0x1a5c358822b0d2a 0x22f41078aaf0b56 0x1a44163803c8457 0xb4a1f5c5ab04c7) (w 0x1a3c34880ed17a6 0xb3401e45f38b56 0x8ac34883eb0be6 0x294a115c20f0b56))) (q (q (w 0x2f6446c864513de 0x1ab441f8691058e 0x184431043eb8b56 0xfac115824b0c32) (w 0x227a2f9c5ab041e 0x1abc1df81c10422 0x236412588450be6 0xfac11582c717b2)) (q (w 0x33aa2f9c5ab041e 0xefc2f88611871a 0x1ac416989e1108a 0x2400185ab0d5e) (w 0x17cc10783eb0456 0x83c2d585f3007a 0xefc1ee88068be7 0xc5578621108a)))) (q (q (q (w 0x1a5410783eb0456 0x2acc2d585f310ae 0x83e10783eb0456 0x8ae31f85ed077d) (w 0x8ac30083b90e55 0x215c35885f38d6a 0x1dd446c82c70d22 0x18c127824b06be)) (q (w 0x16ac2ea822d0006 0x1df2125c20f1356 0x1a4412980ed0426 0xb1e358872d0d1e) (w 0xb243be821304a5 0xb26347869101da 0xb1c16486b70be5 0x8b4138861311b2))) (q (q (w 0x83c4d585ab0baa 0xe2c12945f38496 0x764452472d8422 0x1b3c295813f115e) (w 0x21a42a287bd134e 0x22b44558a0b0876 0x84c3be8acf09c2 0x1c0439688a1113e)) (q (w 0x302445e84bd05ee 0x1adc17882f50d6a 0xb1c16488bb0d2e 0x175c2d585d503fa) (w 0x102c125820f1356 0x19ca125c5f306be 0x92c54342c79496 0x26ac2d585d5045a))))) (q (q (q (q (w 0x30442a424b841e 0x198432f828f0916 0x22a42c389b3100a 0x2b0c2188057115a) (w 0x227c109877d159e 0x100c20386b50d1e 0x22dc30088d90e0e 0xfac31e86451176)) (q (w 0x26ac2ea822d0bae 0x18643118621041e 0xb4a164c5ab0496 0x227c0fe8211071a) (w 0xeec36186910423 0x26ac2ea822d0c02 0x211432a81fd041e 0x16ac12586190592))) (q (q (w 0xefc108885687d7 0x26ac32a83eb0be2 0x211430c820f0baa 0x84616485ab0496) (w 0x26ac108875f0455 0x16ac1258619041e 0x236416588568423 0x175411688850456)) (q (w 0x92c30c820f1356 0x5b2164c2110b56 0xefa1f5c3bb0d5e 0xfac604843b8be2) (w 0xb2c34788d90c8a 0x26ac2ea822d01da 0x92c4228619041e 0x84616482110b56)))) (q (q (q (w 0xfae46c86450d85 0xfac0fe86b50ca9 0x1a4442b83bf0be2 0x186442282c90422) (w 0x26ac2ea822d0496 0x1482107c5ab041e 0x10b423a4211862a 0x128c04884748497)) (q (w 0xc5655c892e8593 0xfae2d189c31699 0x21ba273c4c509cd 0x4ca2f9c9230a62) (w 0x100c300472d898a 0x14ac29888788f0b 0x21fc29689788f2b 0x3b416a452d8f2a))) (q (q (w 0x12e216ac2eb0d1a 0x2b9a25cc3bb077a 0x1d4a346c51907fe 0x147434780e50626) (w 0x194a189c85709aa 0x6ac60747538bee 0x14641ff86e08f2b 0x292425482b4900f)) (q (w 0x204607a8144856b 0x204243fc38711c5 0x101c0a248d98662 0x24429f48e38bfe) (w 0x236047808c8a7f 0x2bea491c5891461 0x3452d49c38e06 0x277e24e883893af)))))) (q (q (q (q (q (w 0x2b921d8c7010761 0x163442649e18e06 0xf562c283d4909b 0x2d4a4f2c24713cd) (w 0x162462249e78b0e 0x1f8e2c787e29417 0x2772518c57f19fd 0x161c10b49dd8b12)) (q (w 0x292e0d58bf6842f 0x2832160c58d0581 0x16e43b44a0d8e16 0x296e3858c328ed3) (w 0xfd21d5c3ab0839 0x63444e43f58b0e 0x1d4e0fc8752883b 0x2ef244ec707138d))) (q (q (w 0x1c1c2f149c78e16 0x26fe2db89be8bc7 0x305206ac5b701a9 0xc0534a878b16) (w 0x1c1451840a5814a 0x11fe381847e814f 0x28322bfc57f1079 0x1c1c414483d8b02)) (q (w 0x271e2c089c69053 0x3372506c5871661 0x16141f94a318772 0x139e2c284e687e7) (w 0x2a6638987290105 0x2a7e42b86c30d21 0x5d2554c025188d 0x25520bac003000a)))) (q (q (q (w 0x16ac5ef4aab8546 0x10b43e04aaf9356 0xbc2e487209567 0x1c863ee83ae805f) (w 0x1c3a55cc3ed0a41 0x7043004abd80c6 0x1db419046018b9e 0x18c12943218e82)) (q (w 0x179a3a0c6190c2e 0x25c3be45e799ae 0x1c74330476d813a 0x186442286548e3b) (w 0x1cb639689f0958f 0x1c3a478c8f10ba9 0x152a564c0030862 0x1a644b14acb8826))) (q (q (w 0x104c307495f92be 0xb1e32582c6959b 0x1d2567c0e302ed 0x244060445588aa) (w 0x2b4e262868095a3 0x9ea56ac6bf0e4d 0x340f8407180e2 0x7aa56ec0070016)) (q (w 0x13f43da4ae1801a 0x17f420183b28f6b 0x2b962ec86d08767 0xa5202ac09d00a9) (w 0x137434742958eb6 0x1afe35f86fa8eb7 0x1b8257dc6b90db9 0x3c43424b0d8806))))) (q (q (q (q (w 0x1a162628a8681e3 0x2c463808b8f0761 0x20d42a386d50dd9 0x1b564e989b30f72) (w 0x2dda589c3c9195d 0x83c45a4b1d885a 0xafc1804b1f9172 0x21a41ca886a9657)) (q (w 0x167c0e3887090d7 0x21d42c68869009e 0x15542a983bf0bca 0x162443541c7809e) (w 0x71e0e3887790ee 0x13c0e38a1b10ed 0x21cc2c7886a838f 0x1c3eb41c7838e))) (q (q (w 0x2772435c00d0016 0x7b239fc07d0e7e 0x233243bc00d000e 0x2336006800b000e) (w 0x1bd636d86f50ce1 0x19ca598c5f70dc1 0x1ae41df86490a6a 0x2cd637085f50dba)) (q (w 0x2cde37d86690db5 0x277459dc14b1121 0x168c3424b3f832e 0x2cde59b8b348d0b) (w 0x2cda5a1c5eb19cd 0xa9c5988387189e 0xe1c5e04b35966a 0x2cd41ba8379166f)))) (q (q (q (w 0x251420989649693 0x2cee0ac8b3a928b 0x2d2415685f70de9 0x104c2d342ad966a) (w 0xcbc3258b368deb 0x2cda59ac2ad066a 0xcbe1568335065e 0xab433886d70e4d)) (q (w 0x2cd41978379054e 0x1c612d8070855b 0x96e088810110e9 0x2862197c70919c1) (w 0xcd6005800d000e 0x2cd60a781591101 0x241a59bc14d1111 0x96e12d886d0206))) (q (q (w 0x21b60d881b310c1 0x26325a4c4a50ce9 0x163c51d4b4b87fa 0x2d3e3818b4c9477) (w 0x7ca5a8c14b0f29 0x2d4e2dc821f05c2 0x2d7e08b811b03d9 0xc19883250251)) (q (w 0x1aec53b4b658012 0x13143fc4b67862a 0xf2420989808ff3 0xb4a4c0c46508c6) (w 0xb343494b6b8012 0x2db61e48464859b 0x33425b8c1c30b3d 0x10cc3104b73891a))))))))) (q (q (q (q (q (q (q (q (w 0x166e29c859a96eb 0x1c6a5bcc21317c5 0x11da5bfc31d0636 0x2b5c3054b8180f2) (w 0x2e1621782f69707 0x2e36044842f08e9 0x1b6a5c7c1550e19 0x82c55646db8bd6)) (q (w 0xcc436e420b8b56 0x18945c18b4e955b 0xdc61b886fe9737 0x2e7631f84230c39) (w 0x2e8631f84270c39 0x167a5d2c5eb0dc1 0x159c2544ba78946 0x1a5c5f24bab8b3e))) (q (q (w 0x2ebe0d4859e975b 0x13925b8c4a116e1 0x15225dbc69510ae 0x29225dec6ef0c0e) (w 0x4343864bbf96ae 0x2f1e11e828c9783 0x32c00983f70f01 0x1bb4221804509ea)) (q (w 0x65c0ca85970b32 0x280c41a818102fe 0x1ddc3b887310e46 0x160c1b4814b069e) (w 0x5643e640458e0a 0x25ba065c7050b06 0x32d463341818bde 0x2c9c4f344438c96)))) (q (q (q (w 0x1cc665a8a4089eb 0x2c523b8c3471761 0x13bc35547cd8d5a 0x2cc619c8b308d57) (w 0x25525e4c69719b5 0x1fec23a4bcb8bea 0x1c1c57247fb932a 0x2f361c3892a95cb)) (q (w 0x2e3a5e9c5f10dc1 0x41c5e04b8f82a2 0x2f5e0ed8ba69783 0x23b25ecc5390b29) (w 0x19241df48ed979a 0x1a0c3558686979b 0x2f762d5883e8d57 0x19ca076c0ed05a5))) (q (q (w 0x96c4554bdf8c7a 0x2b0c02f87c09157 0x9d430e4be38c42 0x193467c4be784da) (w 0x29fa326c6730cea 0x193632684ab8956 0x1bea53fc06d0185 0x1a1a5f5c2f105da)) (q (w 0x12c456d4bef8b46 0x18ee642863a97e3 0x2fce2f684b10ce9 0x319a5fac40b08e5) (w 0xcac5e94bf797e2 0x1e7e167879e97f7 0x16925fec4050279 0x1b825b7c11116de))))) (q (q (q (q (w 0x30061df8bff8bf6 0x9de13b827314ad 0x12942fb82af0ce9 0x2ba657488709807) (w 0x140412d810510d1 0x21de0058876980b 0x1e1a556c6bb1559 0x2c5c3784c0d8d5a)) (q (w 0x1ee42838546962f 0x303e59689d31732 0x303a27ac4f50e85 0xaec1a94c0f82b2) (w 0x250c0a7888c9823 0x254c0888908911b 0x304e1988adc92a7 0x152253fc2a914fd))) (q (q (w 0x2e246708a5f087a 0xc0028176982b 0xbae17589d682ef 0x240253fc4a514fd) (w 0x17bc33a4c1782b2 0x19141bf89a09833 0xabc2fc8b489837 0x308e03380be983f)) (q (w 0x2f62613c2bf06a5 0x69c2a344818902 0x1ac436e4bd98a92 0x13fc09e4c298662) (w 0x30ce1e485c49863 0x30d615f84c50d0d 0x1f5a13dc06d04f5 0x1de46004c3782c6)))) (q (q (q (w 0x1cf639e83229803 0x222a61cc33911cd 0x10040a14c3b835e 0x311613688768803) (w 0xde456a42338466 0x275c0068bb6988f 0x6bc0da88529893 0x314e4eb8bb6989f)) (q (w 0x1e26627878910a9 0x224a627c1af16b1 0x52c4294c57835a 0x6bc58b485b90b6) (w 0x31660d98870962f 0x314a62ec37d11cd 0x219a629c00d15ba 0x2202433c1b3035e))) (q (q (w 0x6e643388690372 0x219e439853d129d 0x166443384871339 0x21a2433c5910b2e) (w 0x21424a7c1b5037a 0x21464a788550366 0x73e0e782a5074d 0x29424a7c42d0e9d)) (q (w 0x7f4623499d93ae 0x1d0631e8740988f 0x317e1ea8a351095 0x3020e7c377039d) (w 0x2e14510406980d2 0x26d43c287990fd6 0x180630083e305b2 0x2b82128c2510c41)))))) (q (q (q (q (q (w 0x1942510c00b000e 0x17644e240cd819a 0x2d64425889095c3 0x2e163128b9096b3) (w 0x1152630c4271839 0x27c3b6427984f2 0x1db60f18b5288ab 0x2db25a9c2f91809)) (q (w 0x161c4b84b6d8b16 0x30162be813292e3 0x311a2c1c583189d 0x1c0c5b94c47855a) (w 0x166e2c0859a96e7 0x1202383c707141d 0x16d42f344818e12 0x179e0fe8ad48b6b))) (q (q (w 0x2f2a45fc58d117d 0x16345bd4a0f8776 0x15f62be8b1695ab 0x260231dc5b70c75) (w 0x6bc02245858b0a 0x26065eb804e808b 0x166a396c2b90e59 0x1604240459b8e12)) (q (w 0x16062c38a748903 0x193205bc703016d 0x3334630464d8552 0x2c5e2c38bd894eb) (w 0x2c4a2c3c5870e7d 0x9c443b458b8b16 0x214e0d888528e7f 0x214a589cb5d10d1)))) (q (q (q (w 0x2db2429cb130356 0x14ac48e4b5d8916 0x315c4574b7b9232 0x258a3c4c78910c2) (w 0x224a430c97b0a56 0xf0461249638356 0x1874140847492f7 0x202411686009797)) (q (w 0xb1216cc2d90f26 0x31fc1df42c586d2 0x2f5e65f83be8c03 0x29362908a4d0f9d) (w 0x2c4c44081b710a9 0x14ac4ba41b790a6 0x1602429c98912ba 0x25d60a7883d1422))) (q (q (w 0x284659a8b3b1159 0x2b1a29fc53f08ed 0x121c5b64b1383da 0x309662c88a497b3) (w 0x2b220dec1bd10b9 0x2e1c4a14ac98112 0x12f41aa4c4f922e 0x2241da43558aa2)) (q (w 0x6f60de8870876b 0x229262bc03718cd 0xd40054c3b9876 0x2dd61278b7498c3) (w 0x62a631c4d50d25 0xe4400d4c658392 0x24b4565892898d3 0xdc05f4acb926a))))) (q (q (q (q (w 0x274c3dc822298db 0x31be5cc822381f6 0x2ae2411c82312e1 0x1a1a55cc4e90776) (w 0x1f7a0f3c1e703d2 0x13145f7406380c6 0x24545c388a48fbf 0x2ae655c851c97df)) (q (w 0x179a401c803077d 0x1d063a08ac504de 0x7dc0f78ac5153d 0x2c620fbc1f103da) (w 0x2ca423883b90892 0x11be320846e8893 0x24a2398c6f90e61 0xe5400d4a9f91ea))) (q (q (w 0x18402c870e98e3 0x3a4075869480c3 0x31d63af857298e7 0x6ee44581bb10b9) (w 0x1c3a5c6c4a51719 0x31de217809715f2 0x31e645a858d12b5 0x251e459858f128d)) (q (w 0x31ee45b858f1295 0x21ce434858f10e5 0x31fe027817b1775 0x2542030c06118ed) (w 0x227a4a8c8bd0b1e 0x318a2c4c8ef0b12 0x135428e489f8d66 0x1a52631c17b11df)))) (q (q (q (w 0x1df2167c2cf09c2 0x22ca467c8cf0b1a 0x22da4acc9590b1a 0x1fc263bc95d0b1a) (w 0x26645528bcf18aa 0xae262ac5a3106a 0x31544144c81870a 0x25362c7894c98ab)) (q (w 0x320e45a858f1291 0x2b9a4a6c94d1171 0x1a6462a4c8589a6 0x1ba450087f098ab) (w 0x1bf438e4a018dfa 0x13ee27d813c8e3b 0x1a2645c43103ed 0x1a6044800b0552))) (q (q (w 0x228a646c3ff07d9 0x5ea647c9170b1e 0x16344514c9389a6 0x163c48249199232) (w 0x2a022c7cc811142 0x1742482cc8f071a 0xe1c42345d18bae 0xfa401585d49503)) (q (w 0xe0c15c402b972e 0x32560ec82b8991f 0x163c027831f10e6 0xc7c64a886890e7) (w 0x1634450804f0a06 0x163448345039902 0x22e2483cc811142 0x140c45c4c958b1a))))))) (q (q (q (q (q (q (w 0x140e47689190b1a 0x28b44af86991929 0x257e1c68a7a9173 0x764434858d10e9) (w 0x241c027831f0572 0x21d61428a7a83b3 0x251a455cb531155 0x1a5c2f886251402)) (q (w 0x1b743708c7b097a 0x21cc5428093100e 0x25444a6804f0b3e 0x174436849078632) (w 0x20ec3b589a70606 0x148441480fb1082 0x1bf452183dd18f6 0x1a64641858f009e))) (q (q (w 0x1a3459745d192a2 0x20a602785550aae 0x2a94412804d0da1 0x31ec41484bd0fe2) (w 0x1a642aa86fd18aa 0x251c027855712a2 0xefc2ab85d11906 0x13602785550aa6)) (q (w 0x1a5c36e839f0571 0x18944a384bd1402 0x2c8463d85f10d1a 0x167c0268a850126) (w 0x241c2d88951129a 0x15542a983bf1906 0x3072026c04f0aae 0x1b842a685f10b5e)))) (q (q (q (w 0x21cc5428093100e 0x15541df85570b3e 0xc64026804f0aa6 0xa0c0108214873f) (w 0x19d42e984091522 0x2fa436840218bda 0x2a943b588250606 0x30742d086811032)) (q (w 0x12f42a680fb0042 0x1bf41ee85190a42 0x1fc602785571902 0x1a344f583a10571) (w 0x241240cc519176a 0x20d45528761057e 0x153430b86230dd2 0x167c37e8819097a))) (q (q (w 0x155c4a886990fe2 0x13c2aa8553077e 0x2cac48247618b1e 0x30742a6851d01f6) (w 0x1dac027858f0aae 0x31ec2ec86d1105e 0x1fc44a385af0ec2 0x15541df858f0dfa)) (q (w 0x1a641cf804d0aa6 0x2534027855712a2 0x16bc2a68c1c873f 0x24c59085f10d1a) (w 0xefc2ab839f150a 0x13402785530aaa 0x15542f283be809b 0x136027804d0aa6))))) (q (q (q (q (w 0x211c1cfc3870571 0x17940be83be8bcb 0x13c2a98555009a 0xbcc15a83a6809b) (w 0x5141c381fb03fa 0xc7c0e382b901b6 0x10142ce85590632 0x13c2a98555077e)) (q (w 0x25342d885d081b7 0x8042d083d282fb 0x163c0be85d3183a 0x254434c8519097a) (w 0x3074641417d929a 0x5f44a385af18aa 0x2a1426f854d01b6 0x27a43d3851901f6))) (q (q (w 0x155c4a8858f129a 0xff42018a4918f6 0x13c2a98555077e 0x286c02740db809a) (w 0xefa06dc04d01b6 0x155402680db1696 0x2202026c04f0aa6 0x13c2ac888f0b1a)) (q (w 0x323c28140db809a 0x155c516894113fa 0x167a0bec04d009e 0x1344a08a1b03b2) (w 0x189464841c7809e 0xe743688c79104e 0x1bf44ac85af0bb2 0x155c45c8a2d1282)))) (q (q (q (w 0x7660268c77009e 0x173431285d7156d 0xf6458785b118f2 0x5f463b81c703b2) (w 0x155c51686fd1172 0x15541df89411436 0x5f6026804f0aa6 0x2d04545858d11d9)) (q (w 0x17ec51683b30816 0x17c44ac809318ee 0x2c841ff8b0f18f2 0xefc0be89610aae) (w 0x250450d85530aaa 0x24620ecc04d009e 0x1fcc4af8835081e 0x189406d86fd03b2))) (q (q (w 0x2c841ff8b0f18f2 0x24c63b89411436 0x15541df817d12c2 0x155c0268a2d0aa6) (w 0x1534515417d809e 0x2cbc2d683ff1812 0x154c2aa85571486 0xffc43a89ea83b3)) (q (w 0x2c3c1258c7f07b2 0x250450d81d9085a 0x13c2a98555077e 0x24620ecc04d02fa) (w 0x16845148369191e 0x11c4205854d1812 0xefc4a08a1b07b2 0x5f406d85530aaa)))))) (q (q (q (q (q (w 0x28b40ec8c770c4a 0xad60278557009a 0xf6c467806114f5 0x154c2aa83bf1282) (w 0x186026817d009e 0x30242a684e308e2 0x154c63c82b50b5a 0x13c4a08a1b0aae)) (q (w 0x246215ac04d02fa 0x1bf4030840f0cb6 0x13c2ab804d145a 0x1542030c17d01b6) (w 0x18c46784e30d4a 0x1a5c03086230c3a 0x266452288250da2 0x25645e785d90fc2))) (q (q (w 0x31fc39585a10782 0xad42168c21161e 0x155c37e81d918ee 0x250450d85530aaa) (w 0x25840e3817d009e 0x8d419d4061809a 0x1b8436c82f10272 0xf642f8862f0812)) (q (w 0x36e027859f1902 0x167c09cc62f0571 0x25040278a1b00c2 0xe6c03841c7809a) (w 0xae44c083870706 0x1ac44eb871d051e 0x10bc34786950d2e 0x167c2ac84710a9a)))) (q (q (q (w 0x5f406d85ad0c9e 0x17ec1ff85d71436 0x44c63b8625038e 0x155c5168c791282) (w 0x154c2aa83bf00c2 0x4e2038c04d009e 0x167c0388b0f07fe 0x250450d83bf00c2)) (q (w 0x13c2aa8553009a 0x13e1eb8a24809b 0x1d7c60487e51839 0x1341cf858880c3) (w 0x1c63da89ca809b 0x73409a874b1375 0x13f43cc89ca81b7 0x47c1d4413989ee))) (q (q (w 0x5f60fa8b12823f 0x5f20e3c3df0a35 0x8c401d417d83e2 0x263201dc6750812) (w 0x203c34841d98f9e 0x2b9a15ac6dd162a 0xe6e5ab82b989aa 0x3e2026c7b70099)) (q (w 0xe7e09e814305de 0x240a1e9c8230b01 0x111c21a43db95d2 0x140e5aa8580886b) (w 0x24a449e8701029e 0x2454496888b126a 0x148228dc04d1276 0x16360148589804a))))) (q (q (q (q (w 0x163e38087031311 0x2e1c54a807d10bd 0x283445a45d1809a 0x313a2f2c8ad1152) (w 0x151a2e8c04d0ba2 0x2c9c317c04d02b2 0x17442f2464f9096 0x146407d8a65097a)) (q (w 0x18141ff880b0bea 0x16740e981d1167a 0x12f4327465b8352 0x25b428c86a581f6) (w 0x18141ff880b117a 0x167c59e81a90cb6 0x31ba32dc5671492 0x21b445746fd82b2))) (q (q (w 0xf4a38ec85110f2 0xa8c42e43d382b2 0x2cd445287e30036 0x6ac4524761809a) (w 0x27820d5c88b10e2 0x20d430685810692 0x274c4d98ad70f72 0x1343128703169e)) (q (w 0x1ed60268b2c8c1b 0x1b560268c110da9 0x16ac228875f0af1 0x13463847b795be) (w 0x1f8654089288f9f 0x6a422887610ce5 0xe6c52489970af2 0x16043e189d10a36)))) (q (q (q (w 0x1f841a18b35126a 0x2a0449687cf1376 0xc941cb451b8f9e 0xe8413f86dd15ba) (w 0x19cc2fb868904da 0x90c58c86170c3a 0x15e42ce8451088e 0x1edc57384f7132e)) (q (w 0x1f3c1a189bb0a36 0x277459389228487 0x146e1a1865a8743 0x1b6411786b10675) (w 0x29943468807141e 0x1f43278a95097a 0x21c442e89030202 0x7340d48cab114a))) (q (q (w 0xe443028a0703a2 0x24f4423892d009a 0x90c3e7851b1252 0x90c3028a0703a6) (w 0x146e3588be48487 0x13432dc3870035 0x1f8659385808ec3 0x140a3f8c04d18d1)) (q (w 0x24a4452893502b2 0x90c18a87cf125a 0x19343294503809a 0x31d23f9c5eb16ae) (w 0x201e56f85ab08a2 0x18ba40cc4f715cd 0x31ac5c48a5f19be 0x22940268243100e)))))))) (q (q (q (q (q (q (q (w 0x90c28183150f9e 0x140e2258a9a8487 0x2c62121c2431259 0x2a02411c44b08a2) (w 0x140a121c2430f9e 0x2ea2413c44717ce 0x160449a48298bee 0x1836209860c905f)) (q (w 0x90c4948937126a 0x1b52420c92d1077 0x1792423c369029e 0x196c42045e58c5e) (w 0x90c49b4841809a 0x163c423888a90a3 0x239412f486d8486 0xfc406a8a4710e7))) (q (q (w 0x249c48189330c0a 0x18c43518adf1192 0x1bbc37686230b6e 0x2e2452286030cf2) (w 0x18c60268a2315fa 0x1342de8c7d0e55 0x4642008cb690eb 0x1c6a200c31907b6)) (q (w 0x13c43c58a4710e6 0x11fc2008ae10da2 0xfc443a89330bb2 0x232449389030c0a) (w 0x18c41b283671262 0x210449486030cf2 0x20944028b8914be 0x163c5118afd1366)))) (q (q (q (w 0x15ac2b388510486 0xe4c026886d037e 0x13c60ac88a48803 0x30241e085a1179d) (w 0x18bc49984bd0a32 0x15ac20088a510ea 0x2104428886d0ace 0x288c57e8b8914be)) (q (w 0x100602682430b1e 0x24ea318c4af0b3d 0x81454144018802 0x56463888a48da3) (w 0x178a36ac04d0daa 0x235429989bf0dce 0x176424389c70902 0x249c49b8933125e))) (q (q (w 0x1b541b288c91252 0x26cc5018805104a 0x24ec2c7804d13a6 0x21041218401100e) (w 0x302c31788808803 0x2e24423857914be 0x1edc57384bd09ee 0x2104121858f1376)) (q (w 0x321a2f1c04d0802 0x7041c38a4d03f2 0x2b7c2d5865500c2 0x1860e9856b0ace) (w 0x1a8c18f8537136d 0x56c08c89b910fa 0x18bc2a38545116e 0x219428c807b097a))))) (q (q (q (q (w 0x12a41f889e907fa 0x25f44c18911077e 0x297c23d894b11be 0x1344e987a11712) (w 0x1a8c64f81f2863f 0x1c5c4dc86330526 0x176403d865f0cca 0x228442a815d02b6)) (q (w 0x22cc45488a71136 0x18bc2a385451162 0x12bc1fe8519097a 0xc7c1c4860507e2) (w 0x297c3d08805104a 0x1845c489d31366 0x15ac0e9859f08f6 0xe1442085e30ace))) (q (q (w 0x134121858f0802 0x18bc1c488ba80c3 0xff428c807b897a 0x297c0e986050b3e) (w 0x163c5c485e300c2 0x18602684010486 0x14cc4dc83cd0da1 0x226c45089c70902)) (q (w 0x22dc45888b31152 0x15140ad8389115e 0x2b9c25e862f0a8e 0x297c6358401070a) (w 0x2bf44e98a031712 0x210403088071446 0x56e02682430b1e 0x297c0ad807b15cd)))) (q (q (q (w 0x31ac200858f1712 0x90c4208061100e 0x1d844964061809a 0x2143eb406180c2) (w 0x1edc302880680f7 0x216030883b0cf6 0x272c0df89b10b3d 0x240c3b8854682b7)) (q (w 0x146407d8125097a 0xff44f486ed0632 0x56c2cf8697161a 0x2e245228a5f037e) (w 0x2ebc5f74125809a 0x147428c80fb07fa 0x494452862f097a 0x297c423888b0c0a))) (q (q (w 0x49602683431712 0x102c4e586891839 0x297c57384bd0a8a 0x494635883b1712) (w 0x1341218061010a 0x21607288dc80c3 0x24da052c0a500c9 0x90c03081258e06)) (q (w 0x102030c04d0cb6 0x1a3a020c44b08a6 0x14640adc6d90b8e 0x24b20dfc4fd02bb) (w 0x16345fc406180c2 0x13432d80608487 0x2d540994061927a 0x1863b080608527)))))) (q (q (q (q (q (w 0x6a18fcc5b1169 0x104c5a0401b809a 0x28340998894879b 0x1345c48a5f009a) (w 0x8229bc92d0803 0x17b41ee85d30422 0x22a411185d08acf 0x1341a18943111a)) (q (w 0x250c32788a88447 0x147407d8b588ad7 0x10042c084bd116a 0x1c8c5c48a5f166a) (w 0x24b4200c04d13a6 0x18c40db458f9252 0x1f8a2c7c58f0352 0x1c8c456885f1676))) (q (q (w 0x88c02689d30802 0x17462578b928447 0x146425e85371251 0x88c0d4859f07fa) (w 0x28943e7858f0ba2 0x24da111c0610ada 0x1a94346453794da 0xf7c4ed458f9016)) (q (w 0x19427081ef0bc7 0x9fc142868f0d22 0x255403b81dd0de6 0x6c47e8aab0cde) (w 0x5e445285ad0b1e 0x281c3e785670352 0x88c49685371492 0x15a42b2856d144a)))) (q (q (q (w 0x1de21a834300c2 0x25cc44989e7115d 0x10045c48c3b14be 0x24b44948a77009a) (w 0x24ba111c7cf00ee 0x248c45744019876 0x319a352c973128a 0x39434a45678ace)) (q (w 0x31a4368c51d0eba 0x159c2d685e5097a 0x297c3528ce108f6 0x1dc53b83431712) (w 0x13403082230f9e 0x147408e86d08dab 0x16b42f286e7897a 0x309463384b10ace))) (q (q (w 0x29dc03083430d4a 0x1f3c03b88590446 0x1dc53b86d516aa 0x1b422b3c92d009a) (w 0x14745eb811d0b5a 0x1a9443385e5097a 0x2e244e98a5f1406 0xc7a36ac04d0686)) (q (w 0x1b5218fc04d0c5e 0x1b56030856f0ae2 0x2f5c25e8b55063d 0x1342b7857114ee) (w 0x17943738c24863f 0xd0c5c48a5f0d4a 0x24a418f85ad009a 0x1dc53b80610daa))))) (q (q (q (q (w 0x24b42b382230f9e 0x88e1518bf280ef 0xc7e07781170279 0xe541df83930f05) (w 0x16ac09184510d52 0x3ec327412395be 0x2f5c1ee84bd0a42 0x3ec5f7420f841e)) (q (w 0x297c2a384bd0a3a 0x13459a83431712 0x17b42c745678f9e 0x22942b28c4d144a) (w 0x1f3c2b38a770a6e 0xefa2b3c07700c2 0x16ac22886a9041e 0x24ba107c06115be))) (q (q (w 0x159c03085e58ada 0x114435485748acf 0x24b2352cadf0b56 0x200c44b45678ace) (w 0x280c4948133107a 0x112c5c489d314be 0x2b9c25e84f70aea 0x1b56026859114ee)) (q (w 0x24b20d1c3b90345 0x1dc35281a30daa 0x1b562b3859100c2 0x1f4c07d89cd1211) (w 0xaec29082010422 0x1a441ee81c1107a 0x1bcc4a18c6712d6 0x2b7c2d5820f0c7a)))) (q (q (q (w 0x163c452420f80c2 0x13437e421193e6 0x22a424388b68b1f 0x338423d82110b1e) (w 0x319c4968211809a 0x83c030859114ee 0x1dc2b386d50f9e 0x208c27b8574841f)) (q (w 0x68a2b3ca2515ce 0x18f456f8567140e 0x100c1fe89aa8acf 0x163e352859f144a) (w 0x289402682931125 0x86a149cae7097a 0x146425e87cf166a 0xa4c0d1859f07fa))) (q (q (w 0x6a403b80610b1e 0x1842f2804d041e 0x14dc2b685668527 0xa4c496456794ee) (w 0x1dc10781a90ace 0x1f3c61d429380c2 0x6f22c7c293041e 0x8bc11882af028a)) (q (w 0xdf40c4837f15ba 0xefc400814917a2 0x15c40d4863d0276 0xdc40841898ade) (w 0x26ac116833d13ae 0x1bcc3488859184a 0x48c1ee85d50c8a 0x16440d48adf0b56))))))) (q (q (w 0x9a420686388247 0x14cc46a86651246 0x271c2ec88050f72 0x24dc4d989d3090e) (w 0x24c449388a51276 0x1f3c4948933009a 0x6a42b386030dca 0x624633812307e2)) (q (w 0x1dc10782930b1e 0xad203bc92d00c2 0x167c06d86910616 0x17c4201880b0b5a) (w 0x1ab436c874b144a 0x1b7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,174),(14,132505379938511),(16,8892371089404626256054),(21,127008761372807),(23,128106460790951),(25,7416311777694326096007),(28,139104932528309),(29,596757224307841808043638653062),(30,9187577560622870315190),(32,8597106073040023912593),(34,2535548817783202240660741470543901),(38,95),(39,1139534415212961991),(42,1040445326933483655),(45,8265082710607321956496),(48,9298253507720262565947),(49,114363102224523),(52,596749970715936040035852312712),(56,9298280542513844240584),(59,74962366915629761766621243),(61,70728027169676516144496746),(66,102266997989527),(70,932325396946477086),(73,1135044011537342665),(76,105563787747463),(77,864778549428609102),(82,4178676558722661158839036543074443),(83,12987070831177098764368),(91,4612194984015461744688),(93,4612194984016132948048),(101,309514329630138465305336471574),(102,9335151511563211866289),(103,13355924648406880313355),(106,2535600817311215543840439949131810),(109,626472924476845015610418716864),(111,13208990287230585815110),(118,950361788171845811),(120,1544798451580682290),(133,132506252435665),(137,76171514199766512648708300),(143,133605092483219),(146,131954281291901),(153,12765570287405265018909),(156,9187559530829721493704),(157,8707921672962785788108),(164,1139543212648112304),(173,9187577560622601748679),(174,9187577560622601789650),(175,63145348290971402350547985950191345693),(182,74962367014719950362837190),(186,837756402579759239),(187,981871590655615111),(188,981886983952629915),(189,123709286916303),(190,9298240006262598221958),(192,9335137998015349260457),(199,1085485721589465289),(206,139104932962536),(209,123159933690012),(210,136904701190297),(211,2332724719933924086383570313297926),(213,864778000343957537),(219,711654513233231905),(220,711654513232846881),(221,864776900026572833),(223,9187573050424830894290),(224,127008761258150),(227,968389382095683719),(229,88521223381088),(231,869295894763380881),(236,8966158071747718054092),(243,203417369329699),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,74962367019223544285446278),(255,194621209362531),(259,1121523315976560841),(260,1324114368224616454),(261,9187573052624927580329),(264,23112615290951234490639091146918109429978716659744),(266,819750800968704134),(267,103367400792108542938767439),(268,1035927981128999046),(269,576512435457507354),(270,1058459725644046478),(273,1085494517279613073),(277,8892398125847945208020),(281,128105185681579),(285,1085496717980852429),(289,64987437370481044064665735),(290,1342130966025822218),(293,1058466322915647630),(294,71032730812578761746538634),(296,1058470170803527819),(297,837765199746654346),(298,1053944579064430763),(299,1053937981860438154),(300,1053944578930204810),(301,963870386016215063),(302,14698479773),(303,13208413748962376736809),(305,9187577560622870315189),(315,1121528813870096557),(316,130302598029450),(317,71333560125763489681875089),(330,30225064172449968842620944),(342,139104932995265),(347,1080969475564880016),(348,8966153565948933161160),(352,10551929453568162258958),(354,11585118260681968443421),(355,9335137965575863779358),(356,1013423729169260689),(358,1099011913835569335),(359,1094498968694874259),(361,837769598330101906),(362,134704335896755),(364,74962330121229603585056975),(365,75262716658506217787998361),(366,1040445877025063113),(372,1085495067505270953),(373,134702188298408),(377,12684796050),(379,116009685147786),(382,53199119357155448965939336),(383,11437499272096421175334),(390,517250467903357363642553964614383215116354),(392,1139539913509396685),(393,1094498968695120058),(394,138553499058305),(399,7932820613957418115208),(400,247605237042488134778759692312),(403,1139547611097530576),(407,544988887534665760),(410,1008905284121591904),(415,3514711),(416,3449203),(425,4722789854223926706202),(426,36391713812676230963383885471431262230),(427,11437373169657520209951),(429,12416606363),(430,16443343048),(431,1094504467595583690),(438,1139547610761617589),(440,4722789854223926640666),(460,1400676665629884486),(461,75264598474116210959696072),(462,9298240006267967594703),(463,64078972100324597892792456),(464,3357640720225304567822),(465,1094503917571096746),(466,1139547611097333961),(468,133605092409491),(469,262473514573395310948597170186),(470,2028466291749516060052333485178886),(471,194621209395299),(472,1711436585998639164),(473,8855486620551492485288),(474,1058460275534078091),(475,14794739153262386675778),(486,109412398870107956041179215),(487,69521130735134064464044180),(488,7084346957107501006992),(489,32342123342444151158824991),(490,12618090910408166268950),(493,1116998272919207993),(501,38689869460746878073749542),(505,4243161012903638253594),(506,38689869442725882091987023),(509,138555177189608),(512,1008911880251736097),(519,14020102025498287628317),(525,133606368133333),(526,554660008826812758685718421535),(527,12175328519691929477130),(538,128657491869899),(541,1121524415823773900),(545,1139543208688459933),(548,614091105900292572028834799814),(554,932341339932188702),(567,9150670557278186627245),(575,13577366650333038239821),(576,1585333595798102089),(577,118211392749703),(585,2028478670243140771177216585777168),(588,1094492920844198035),(596,123709286916241),(597,132505379938449),(603,98416425255046),(604,1080981022584717456),(614,12470404365078758055954),(615,7627107077052457967525339046019156),(616,12470512453668838203410),(619,1121529913046376658),(627,4243161012353010024470),(632,864777995981119515),(633,1950089428668399638),(634,32342123337914710390710286),(636,1139547610560651483),(637,7859263322892843270280),(641,16174915760),(644,35063091988392191936053318),(645,9298275992726473170974),(653,1121529914053157045),(655,118211594076231),(657,123615100291544634567647238),(662,1117015863091470423),(666,1139540462124204220),(667,136355549544577),(669,123709353738368),(671,936862535235289233),(673,8671005660219488985293),(693,539804122637676418605091389462),(699,120410953310406),(702,316941969865886791146456473629),(703,12618009843415447429145),(704,1558304301049831450),(705,10551974491763392094230),(706,827014676888993628745944915982),(707,38688983890906357032017937),(708,118210788712583),(709,3813882065134531181969828853543102339344777250),(710,14429577351),(717,12987052816778052313120),(722,10551929453568162258970),(723,3357640720225304567830),(724,118211795427475),(726,15705358563),(727,16242229475),(728,16242262243),(730,297137347494716228791800496162),(734,76171477315286115515269330),(741,124807925784691),(744,123708548259985),(749,24181431293125247895814161),(751,86441553801713007995387935),(752,986403230916870298),(753,118210990121095),(755,9335169527061702738093),(756,7302553858654636807934968194465862),(761,9150422813659485626426),(768,1040449725651320982),(770,15101132957),(774,4612194984015260409915),(776,9187523510829667803318),(783,13429788193594314203180),(789,1135044011469906035),(791,1558295504352665631),(792,123708548317329),(795,1139543210634641553),(797,307042983687456028022492430370),(803,8670987641972487217325),(806,1121528812594897041),(807,3357676749022323531798),(808,9335151511563211866284),(809,9298244509318241452204),(813,1581150),(817,1058459725644292241),(829,9187573052624927908041),(830,136902553567369),(834,34760565385583354819829839),(837,134705611301043),(838,1049465171444646094),(851,932356186829086859),(852,1139544311555875029),(853,921139219441970303187357696050),(863,9335169527061367193780),(867,1044962122311000233),(872,8966135551550222188726),(877,1121530463808970936),(888,86441553801710807428620317),(890,32342123337929553864810518),(895,28992077918),(899,13577348635934797389872),(902,14351864145614343323654),(903,8486466158039661658246),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,14942159955973048975366),(908,15089733908562725388294),(909,15089887040847405711394),(910,1008893188151312417),(911,3449143),(912,224308023345251),(913,3514655),(914,3547451),(915,1139544862318100653),(917,76171292834334579537576138),(918,856712540200135149450093355037),(919,1139543210836074669),(920,1139543211574272176),(921,3547421),(922,1058462474557808840),(926,297135834677144667480610062360),(927,130304208887976),(928,626472622208528154501192302766),(929,10551947455322220896270),(930,14794739135668052885538),(931,1040448076048335047),(932,3187043),(933,139104933011640),(935,8670987639222433071242),(937,9298280541963685331113),(938,262473513392650549699564290058),(940,4722888963654916227154),(941,1099011914909573335),(942,8966135548799832473746),(943,16309305557),(944,193),(945,1094498968963571890),(946,73450582456316567458594962),(947,4722762847470307696671),(948,297140974714950986839901093940),(949,3547447),(950,1819518574713471015),(953,3416379),(954,8523413684433464967302),(956,1139547611030405333),(958,711649014735487006),(959,6789122481387425939603),(960,2028448957264014187361744988487686),(962,1117024664621293736),(963,9003105606939157643476),(964,1008893188419747873),(965,15052993570294320398402),(966,3285347),(967,56220437682920203387068467),(968,127008761233447),(969,1040455773166624934),(970,86441664338046867269173273),(972,127008023134415),(975,1094498968963309715),(976,3514703),(978,316941969755170267668999782422),(979,1135044011537080521),(981,3318099),(983,7416487421928285585556),(985,13651113095330338922551),(986,70375254458400),(988,3514715),(989,1121528814205984976),(992,986402131404865678),(994,14942313105852063088706),(996,1089990971021189321),(998,139104933011625),(999,159),(1000,1035908187906162790),(1002,702641815480746012),(1003,1053922586415644778),(1004,1666447868322136114),(1007,111829881547431942942285874),(1008,1292591923034972186),(1009,10551893412126692425745),(1010,14161633480),(1013,1089998118048161993),(1014,284753715308032908034016755734),(1015,76473561110659443088392348),(1016,183),(1017,623997044398305785206686482577),(1018,3416427),(1019,32342381659918175750930474),(1020,111829918476942290041921591),(1021,8855446075510126411918),(1022,1878064824006098994),(1028,127008023109782),(1029,128107534688406),(1030,1085497266327126161),(1031,7084382990303103352984),(1032,6789217058629136621704),(1033,8634058125027579117706),(1036,1035946126091075784),(1039,1121530463137849543),(1040,1121528813870399654),(1043,132506923409581),(1044,136905372393641),(1045,136903493353653),(1046,123708950970525),(1047,12766200846879038234650),(1048,129758144512205),(1049,1139537714418933959),(1051,1049465171377447046),(1052,1121528814205796553),(1054,1585329197751590944),(1055,9335174031210683580598),(1057,837771247731761298),(1058,129207784546474),(1059,8965694149300729634845),(1060,1085494517682479240),(1061,10551947470165694996502),(1062,12617969311018801094687),(1063,122408203798455938494070850),(1065,9150666047630171045977),(1067,133605831123122),(1068,1008911880251637793),(1069,6862891436128740794384),(1072,9298167937122211668057),(1077,1053941280395296874),(1083,98967590625448),(1087,12953501750),(1089,7600896314770914394139),(1090,1085496717980573866),(1102,4464634545523806421080),(1103,1139544310817661106),(1109,7896026205551489114135),(1119,26296202859679909463449614),(1120,1558298803491651610),(1122,819735405792378934),(1123,837749804301860922),(1125,1053968769527734371),(1126,927840490828922958),(1128,981864992377716826),(1129,13577366650333306880080),(1130,13577312604388730871887),(1132,9187293788211378331784),(1134,837771247530205330),(1137,614088687900872197106937569428),(1139,105565197271208),(1140,495226796502223161188336926854),(1142,1753174),(1143,133605092925590),(1144,8523413693231168536710),(1145,1094503917571063974),(1146,1035945574924935239),(1147,1094503917638443174),(1148,127008760971335),(1150,9335169526511208620205),(1151,1139539913509036205),(1169,1558295503815794719),(1191,71032730817082911062605962),(1193,8043744286519219970071),(1194,1085495068646342832),(1201,8264843959342521901081),(1207,1139543212648366256),(1208,12322906976431257542726),(1210,279806791223248854758038175773),(1211,75264635146911481882640536),(1213,14428987415),(1222,133605361377478),(1223,139103859122375),(1224,12322934001327489499206),(1225,196819561537571),(1226,113813011112078),(1229,3383583),(1230,76473745663672969002844328),(1231,118211460325511),(1232,1139547611231781052),(1233,435806883542358030672054009992),(1234,2028466291749516073564784185065478),(1235,3449209),(1236,8264979067335235330075),(1237,1094503917638443206),(1238,316941969755201819257287737366),(1239,2892063),(1241,27717009502),(1242,9150666051479267770566),(1243,4722911482202540408888),(1244,2028466290842674116885172300431366),(1245,138553096478876),(1246,4722803383716452892704),(1248,3481959),(1249,13577366650333239574576),(1250,4722911475605470642232),(1251,62128917250127),(1252,7933045807683017572498),(1253,1121530463741853896),(1255,116562259992721),(1256,3547423),(1257,28723642462),(1258,6457072074813548388382),(1259,98968060395688),(1260,932355637073027214),(1262,10551947470165694996494),(1263,1121528814205788361),(1264,1711436585461702716),(1265,1013423728900579470),(1266,1085496716369977517),(1268,118211527385238),(1270,1085496717980590253),(1271,139104596893867),(1272,105561438552154),(1273,1139543212648366288),(1274,1612413468148555846),(1275,1139547611231568050),(1276,1139543212648317130),(1277,4722789853673566847002),(1278,132506252337312),(1279,1581086),(1281,3514721),(1282,3481935),(1283,132506252288160),(1284,9335174030106943537182),(1285,1558295504352436253),(1286,576519582283087951),(1287,1121528813467541680),(1288,981871590654828571),(1289,7416311777694326096017),(1290,13208337187768711700559),(1291,105562915291270),(1292,1008886590141939808),(1293,123709756678351),(1294,139103322120399),(1295,139103322103968),(1296,98967590600871),(1297,28186771550),(1298,16980385992),(1299,69521130771167260804972683),(1301,1085491219147604166),(1303,14430150806),(1304,626470808782878213465190285513),(1305,3449175),(1306,2810143),(1307,232759326963731751916523438102),(1308,3383639),(1309,23879015370781403396653070),(1310,2547999),(1311,2810191),(1312,16980336840),(1313,9298244509318174744777),(1314,3416445),(1315,14315123807345938333762),(1316,132506252378321),(1317,10551947485558790660121),(1319,1572894),(1320,1139547611231699122),(1321,1094504467595583658),(1322,579425459663930110651060027592),(1323,1121528814205984944),(1324,3383631),(1325,111225787599529900205940815),(1326,1139544862318485692),(1327,3416411),(1328,2842967),(1329,1896078671618916402),(1330,136352327803005),(1331,1139547611097538785),(1332,1139547611097473208),(1333,139104933011688),(1335,2744607),(1336,1121528812326559913),(1337,1117015863494451230),(1338,1135036313882026189),(1339,136354475802753),(1340,7932928698149116207240),(1342,62871780463815627174445190),(1343,72845418363038630533013646),(1345,13208413754460270542886),(1347,264950604278852041168223092815),(1348,8633787858466026315806),(1350,599232500292500700848365093064),(1351,118211795402899),(1353,9187577560622870356153),(1354,4722789838828884639758),(1355,3481969),(1356,193138594659002634868287946758),(1358,129206173802669),(1359,1035945575865385031),(1360,1139531116678103247),(1361,6494024117452704669832),(1363,7084382987553988771984),(1364,118211594018951),(1365,8892375602350840471697),(1366,139104932503705),(1367,73450914556265487358607560),(1368,7674750867052342616200),(1369,1058466322848104590),(1370,113812742193233),(1372,599232500292500697545736077446),(1373,2028404384168011861222355525255174),(1374,69521130766643865874161798),(1375,3416435),(1376,1058466322848465038),(1377,129207784038539),(1378,1139543212648317098),(1379,9298240006267967209642),(1380,8671005660219421368459),(1381,856725237389638869256942272538),(1382,13355924648408021327914),(1383,8043492070650799120522),(1384,62871780364736984255660168),(1385,13651113095330339184727),(1386,26599578080272879938953242),(1387,3481963),(1388,11585073225236054728730),(1389,1085497268072218825),(1390,124806650757288),(1391,8966180598543021719758),(1393,1058466323049865370),(1394,13872496542763753201720),(1395,1035946125889749192),(1397,1573023),(1398,133605361377430),(1399,1040445877025054862),(1400,118211393167510),(1401,14161641672),(1402,8892393620597372199057),(1403,118211393192086),(1404,1094495120404332698),(1405,139104932765880),(1406,3449191),(1407,1040449725315760270),(1408,114363102093451),(1409,968390482010407111),(1410,15101288648),(1411,864776898751209531),(1412,936862535503962271),(1413,133605831172309),(1415,1058466322915647686),(1416,563016481593081916),(1418,16712106153),(1419,7017998479299016757760075512365062),(1420,9150670557827942711496),(1421,968389382498336903),(1422,71032878391039350506381512),(1423,1040418382992457758),(1424,1135044011537268948),(1425,10551929440923711389721),(1426,12886204470),(1427,2842911),(1428,8634058125577939419334),(1429,11437499272096421175318),(1431,9298244509318241714380),(1432,136905372278937),(1433,563003285842837578),(1434,711654509138894875),(1435,6862891406993494630427),(1436,1099011915513651410),(1437,981870484633411611),(1438,1135039612953886928),(1439,708167594684214036332414230542),(1440,13356005721448725102666),(1441,75264524642109965081100456),(1442,109413823348873),(1443,1121528813870252208),(1444,1085495067438088337),(1446,28455207006),(1447,233104854622302),(1448,86441664356074460052430873),(1451,1121529914053157077),(1452,708167594684214036332414230550),(1453,64987548258139110620332170),(1454,100949475365900790123339790),(1455,968367938397724810),(1456,35063091961365645899743306),(1457,900821639964467334),(1458,9187311814154826997899),(1459,1103505066894467201),(1460,1139539913509298381),(1461,837769598330101899),(1462,12322888959833724805134),(1463,26296202859679909463449626),(1464,1085491219147251865),(1465,13577366650333038387277),(1466,1058470171944280203),(1467,8486466158589753508040),(1468,1040455772629491847),(1469,8265105217604838694970),(1470,61057026490673648194666635),(1471,123617129618052973334986786),(1472,114363102445583),(1473,1914089222441812010),(1474,4722929496602325114974),(1475,38689094625413994817773590),(1476,27918336094),(1477,1121530463809020113),(1478,1085487920612253835),(1479,117570471193471488694116358),(1480,576529479565672542),(1482,15200693646216236204092),(1483,127008022642823),(1484,4722789838828884672534),(1485,4612194984015730294826),(1486,1085496716705767594),(1487,129758144053323),(1488,1085496717511073962),(1489,1053937981860438159),(1490,136905372786872),(1491,123708950970513),(1493,123705796829329),(1494,136905372786805),(1495,15101198369),(1496,4722789852024635015190),(1497,12507189738243388162054),(1498,14430126215),(1499,8966135553199758000274),(1500,113813010128967),(1501,114363102478471),(1502,63145347830456800377844448818769518618),(1503,9187573055923462873297),(1504,117570471175457090184601610),(1505,15906537672),(1506,136905573720217),(1507,792729752825872427),(1508,1666466566462398514),(1509,71335294263840300300902575),(1510,1139543212782420168),(1511,13208413754460270772294),(1513,136904701452472),(1514,136904701657257),(1516,100949475365906288218857486),(1517,119861130453138),(1518,9335174031210683621558),(1519,1139543212648169648),(1520,8560329705974331457736),(1521,8670987648569691422859),(1522,136905574195431),(1523,129206173704365),(1525,139104060121269),(1526,1085494518957662409),(1528,1085497268072161425),(1529,1085494517279621265),(1530,936862535235256395),(1531,9335137998565104918673),(1533,1121523314298642585),(1534,7711644334306893152404),(1535,136902688047273),(1536,76473745650164370754699433),(1537,1121528812259319953),(1538,12765583798204147130397),(1539,1139544311555596466),(1540,9298276039463033012434),(1542,76473745663672971553325268),(1543,316941969976580766387864338463),(1545,9187500967539139477657),(1546,38689205319406831163146266),(1547,6863008500583537827867),(1548,1085494517749383337),(1549,9335174031210683146397),(1550,1135039063265132746),(1551,1085481323140030609),(1552,76171182131347190535807180),(1553,62870046285209169762017416),(1554,864778000075071521),(1555,38689869402176441069002778),(1556,136905506594969),(1557,14228791496),(1558,13318846477486608433158),(1559,76473450479738995181469900),(1560,959354691829022856),(1561,13208332681419566997542),(1562,111829881506892948957519927),(1563,70728027219221609805037674),(1564,9187343341552718413977),(1566,2068998919981883390543564107759622),(1567,14429634643),(1568,16711614581),(1569,1121529911972421813),(1570,98967926169768),(1571,1139543762806513837),(1572,73450582451812417672675496),(1573,132506252378272),(1574,9335137998015416770772),(1576,118211594150041),(1577,8966099522201434030248),(1579,1139497027656360073),(1580,864774697848676383),(1582,9334917296340881178781),(1583,284753715345052498618726211606),(1584,6641602569793717756041),(1585,8966131047950527881366),(1586,56825306493165181198278796),(1587,16980181149),(1588,1499230),(1590,62871558931738411075223692),(1593,133605830647955),(1602,8486488680436583743688),(1604,1666456664482406450),(1605,614091710621479308325842731142),(1606,1049465170840576134),(1609,8302021239699354034383),(1611,8707921672962785788105),(1612,1135039063265132619),(1613,1089990971021230278),(1614,14430126103),(1619,118211594166431),(1620,1121523315976626377),(1621,8966203116541158547657),(1622,118210789040281),(1624,132506990485703),(1625,1085495067505336465),(1626,132506990485680),(1630,136904768422005),(1638,1085496717980950733),(1641,1089990971021205705),(1644,14429085719),(1648,576514084926259232),(1649,1139547611097555113),(1650,3724368744495445259213762556098501381221564482),(1651,8560329705972183711912),(1662,127008022913159),(1664,1135044011537342695),(1666,9298280542511964815540),(1670,139104932921557),(1675,1121528813870399662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148417681190675 0x294444f85c70fde 0x1b643a583931086 0x46608f86ad162a) (w 0x16b41c988430d21 0x1d2c356811f0232 0x10405281f48233 0x77c19d8cfd0722)) (q (w 0x25d445b404188a6 0x24b43278881116a 0x171c29080fb0ad6 0x104195884314a2) (w 0xbb41c0827313de 0x138427b85750fde 0x2c542f5815d097a 0x1b643a5892f086a))) (q (q (w 0x36c08c81790d5a 0x1061a1806100ee 0x1a442708c691085 0x1d2c02085ad15ce) (w 0x1dc06d81a30d5a 0x1004026834300c2 0x1dc06d83430232 0x138446e404180c2)) (q (w 0x202c2d6868d0d22 0xd0c0208c670be2 0x1dc35686d90e96 0x1ab4549404180c2) (w 0x24b432788a4814b 0x167c07d81a9033e 0x1b6451284031016 0x2a741c040db8d5a)))) (q (q (q (w 0x68c3f787e505da 0x1d2c356834301b6 0x24da06dc4f7097a 0x193c45741198e16) (w 0x464108412392ca 0x48e07d8123125a 0xcac41f8c1b15b9 0x48c4978c250662)) (q (w 0x319c2fa880b0f9e 0x1a3425e80db0ada 0x2c543a58041014a 0x18403b86ad0db2) (w 0x18c2020c04d0cb6 0x299449e406183b6 0x36e1c6891480ef 0x6c1c680411229))) (q (q (w 0x1343f081968083 0x57625e851e8247 0x106026865b0081 0x24f20bcc38d0035) (w 0x16843a74125824a 0x6f63b089148313 0x76e44584f51269 0x77e25781c50b3d)) (q (w 0x2c62107c04d0435 0x2672108c63d0a6a 0x2064546421b95ba 0x652118c04115ce) (w 0x1340cc4195809a 0x9a6026850e8333 0x65a149c04d0b2d 0x1340cd4197809a))))) (q (q (q (q (w 0xad602685488337 0x1512185c04d0a8d 0x1342cc433d809a 0xdf602685948687) (w 0x14521c0c04d0a25 0x1342884403809a 0x114e026854a886b 0x1192231c04d08c5)) (q (w 0x1342304465809a 0x119e026846688c3 0x2ec2257c04d1529 0x1344d944f5809a) (w 0x144602689b68a1f 0x288a289c04d0dfd 0x1345c44515809a 0x151602689d28a3f))) (q (q (w 0x2d822a3c04d1699 0x1344fd4549809a 0x159e0268b988a97 0x33920afc04d02bd) (w 0x1343fb456b809a 0x165602689bc8b1f 0x2ea099c04d0265 0x1341f540bb809a)) (q (w 0x165e026875887d7 0x22722ccc04d19c1 0x1343ca45e5809a 0x18e60268b908c63) (w 0x2c4232dc04d167d 0x1341a94665809a 0x1a460268b5086a7 0x2d3a197c04d065d)))) (q (q (q (w 0x1345cd46a5809a 0x1b9e0268bbc8dab 0x303a05bc04d016d 0x13460a46fd809a) (w 0xdc602683708dff 0x2e123a7c04d184d 0x1345ac4759809a 0x1e0e02689c48ee3)) (q (w 0x28da3cac04d1595 0x1345c347b7809a 0x13602683548fc3 0x3ec3e189d10329) (w 0x102c2238af7056a 0x6762fa819c86ab 0x8c23f7c1030f6d 0xe1c47d47f7960a))) (q (q (w 0xcfc1c048019272 0x96c45588a09007 0x201e1c781dc84b7 0x2292411c3071085) (w 0x1ac4624483b93fe 0x8bc629483f8f0e 0x9d436c86e10d62 0x210650788390bea)) (q (w 0x19ca428c29b0035 0x21c242ac64117ce 0x44408189030656 0x16b4428883e90bf) (w 0x19bc3578bc290cb 0x13cc48148678db2 0x217c15d83070fd2 0x1b7434985bf0632)))))) (q (q (q (q (q (w 0x1d7c35784f70b42 0x1fa613f801a89e7 0x111c28188650c3a 0xf2427983bf08a2) (w 0x24cc400892b1252 0x1e445f4865914a 0xaec18384771206 0x1b7434983c10632)) (q (w 0x1f942bc86af09e6 0x22944328b77088e 0x18142cf81a91256 0x17ac49985f70bae) (w 0x1a4a432c80110ce 0x1abc27b86dd101e 0x21043e78864901f 0xf5c01d48419002))) (q (q (w 0x18140e881cd0bea 0x28ac3f285188077 0x22940a6835490cb 0x77408b8a1686ab) (w 0x147400d82c9012e 0x1cdc52f830b097a 0x6a4452814d0e86 0x26a164c0791116)) (q (w 0x167c23a82c9023e 0xd5204dc99f08ae 0x26c2238af7033e 0x267c0d4803b1116) (w 0x200442080410b3e 0x2bf44fa403b925a 0x102c230879d0ebe 0x1408a88e88137)))) (q (q (q (w 0xd64452880f1086 0x187434984f3060e 0x1b7458a84ff09ee 0x1abc36c85d71266) (w 0x175c1e4809b0836 0x24ac36c8b8b1266 0xe6c49486af16ae 0x12cc250859d1492)) (q (w 0x200401d847b095a 0x45651a84028077 0x20e4117827511cd 0x102208fc4ad141e) (w 0x47a0cfc029003e 0x17d436c86e10d62 0xee400803b160a 0x47e3568a670db1))) (q (q (w 0x2722164c28d0035 0x199c09d43558012 0x297c1854359894e 0x256a20dc7370737) (w 0x10e2279c4130b0a 0x11dc23a83ef06aa 0x6544258b3686ab 0x15e628185788b0b)) (q (w 0x11923cec07d0331 0xbc419d480f92f6 0x4860908a8e9073 0x1b7418b838b05a9) (w 0xc5e23e834285ab 0x17f2420ca6f08c9 0x52c0cb45fd9016 0x219e35c8be49017))))) (q (q (q (q (w 0x9d63dd8275168d 0xdf2436c64114ad 0x1c2429585451406 0x21ce4e885128e13) (w 0x22461148758336 0x223629e829290fb 0x119a449c1b110e1 0x1a6449e4897947e)) (q (w 0x2db451f82169137 0x2276262820e842f 0x289244fc1150335 0xa7c00d48a18292) (w 0x26e04d85ae914f 0x2dba454c4b11481 0x2dba455c2bf0296 0x131422948b1857e))) (q (q (w 0x22e65f586dc916f 0x22ea2edc48b0bb5 0x2c9c22948bd9412 0x233e2d18a86917f) (w 0x188405c828107a1 0xfea46ec42d0496 0x49401d88e58cf2 0x139a474c31500ee)) (q (w 0x11dc43883c10206 0x71405c81d7114a 0x24b425089fd0076 0x1dc47485f5160a) (w 0xf3a0e2c125062a 0x27f445281dd10be 0x111c1df84ff0c0a 0x2c1449683c109ce)))) (q (q (q (w 0x23a42fa8b770816 0x19e468084a11256 0x49403b83150076 0x21c40828b24879f) (w 0xf0427383cf16e2 0x2ddc582840b125a 0x128401d86791a02 0x24ac47485f5062a)) (q (w 0x22121e7c12500ee 0x16bc04f82b307a2 0x49401d86791a02 0x222242fc31500ee) (w 0x196c3a189030716 0x217c452865b8582 0x7141e7847700f2 0x18142fb89fd0352))) (q (q (w 0x27442238a270872 0x2ddc205833d0f86 0x131433c8d010942 0x17d4582892d0076) (w 0xc5403b892b11d2 0x196c49641c5824a 0x229404f801a8cb7 0x27f40d480790cb6)) (q (w 0x23a42fa8b050c0a 0x196e092831500ee 0x20dc1e780230181 0x19cc13c865b08ee) (w 0xcf43e189d1038a 0x24b42058a27098a 0x17d43028b0516ee 0x19e42508d0111d2))))))) (q (q (q (q (q (q (w 0xc5403b81250076 0x111c21b40239256 0x21c40e188a4838b 0xf3e18a81050222) (w 0x34042d784510c2d 0x1dc092803b0cf2 0x2f14438465b862a 0x2b64201812f1206)) (q (w 0x1ccc3928a3302fe 0xda41f987c30f7a 0x24f4445814f0266 0x1dc092803b098a) (w 0x6a097c92d062a 0x13f40978915049a 0x6a40e2865b077e 0x24cc1e485af0b3e))) (q (q (w 0x8c49486791a02 0x49401d892b1376 0x1fe20bfc31500ee 0x94448a812f0d2e) (w 0x100c20587b1157e 0x13140d483cf09ce 0x1dc092803b125a 0x1144418424d862a)) (q (w 0x245409784fd077e 0x5fc12689030716 0x16bc2cf81a91376 0x19e468089330792) (w 0x1dc09283150076 0x4be49580231252 0x19e409780931609 0x1dc09283150076)))) (q (q (q (w 0x4bc0498604825f 0x49418a803b0cf2 0x233c49a412f80ee 0x17d4582892d098a) (w 0x24a44958b3d0bae 0x19e468089330046 0x1dc09283150076 0x2e2c09d412f825e)) (q (w 0x340458284fd0b5e 0x8c03b803b0cf2 0x4bc52484ad094e 0x24b20bfc315024a) (w 0x1f9c3d08971160a 0x24cc1e485a30b7e 0x1dc01d85d70bd6 0x11ec01189291256))) (q (q (w 0xc54092812f095a 0x4ba126c17f126a 0x42e18a81250216 0x9463cd8a5f0679) (w 0x24b4262841312e2 0x1dc092803b0216 0x8c494892b062a 0x5fc49a812f08f6)) (q (w 0xf245f089328217 0x5fc2d8824d0216 0xec33c812f095a 0x24ac18a8077024a) (w 0x1e72011c0231252 0x2062085c07d1082 0x24c2508a491a02 0xc5401d86790046))))) (q (q (q (q (w 0x329a097c12500ee 0xc54097859f09ee 0x15c13c417f8046 0x285a060c4750182) (w 0x24c68087f7133e 0xc54092803b0cf2 0x936097802300ee 0x17dc090832500d2)) (q (w 0x1fdc4328b4507f6 0x4d40bf81dd1a02 0x1b742cf84f70a3a 0x24c097860509fa) (w 0x1dc01d86790046 0x2b42034c315024a 0x2d9400d80750546 0x774034833b03fa))) (q (q (w 0x1b7409a8b4502fe 0xef427b84fd0a3a 0xfec2fb86050b3e 0x24c68087f710ca) (w 0x1dc01d86790046 0x1a618a812f024a 0xcc4553809f03b9 0x282090c0b903fa)) (q (w 0xcec0068b710536 0x772090c0b90242 0x7f4159809f14f2 0x2e436e86c105ea) (w 0xcac1c981dc813f 0x93404f812102ff 0x111c23a80b9007e 0x2c140348579077e)))) (q (q (q (w 0x1fdc4cf859f0c0a 0x4bc1fd85f71a02 0xec33c80230126 0xfe0928077062a) (w 0x14740fe81351a09 0x25c27481dd0566 0x2e401f8009012a 0xefc2bc844708ea)) (q (w 0xfec3fb85f700d2 0x167c3028d01160a 0x19e40118093025e 0xc5409280770076) (w 0xee42888e68047 0x1b8436e85f716ce 0x2ca201fc02314d2 0x12640c783d71916))) (q (q (w 0x155c2b48a250f92 0x8c53b84a1133e 0x47c3e48a2480d3 0x2d9c47340778aae) (w 0x17d4049c64b0db2 0x239a04ac02313be 0x2541df864917d6 0xfc0118077045e)) (q (w 0x2f3201fc85100d2 0xfc33a86730bea 0xfe0118069003a 0x11dc238805d142d) (w 0x146429080e7133e 0x27e08c892e80ef 0x13c04f817b00ed 0x8c01f809f009f)))))) (q (q (q (q (q (w 0xeec09c8536807f 0x1cbc2348a9c80ef 0x13dc37d88e70a32 0x1b7458a863d17d6) (w 0x1dc03480230d72 0xa3462883968243 0xc3c236802f0676 0x1b6427b851d0a32)) (q (w 0x9bc139836f0e5e 0x2c5436e82ed11ce 0x8c03b80690d72 0xe645954125807e) (w 0x24d449c89030b46 0x2841aa412f9266 0x29044738b65155a 0x1c9c1c68667071e))) (q (q (w 0x8c09789150df6 0xc6436c85d7162a 0xf0418780fb0dba 0x13dc28e8519176a) (w 0x4842d686a9024a 0x1a435c88670dba 0xfc1dd83bd00ee 0xdbc473403f8046)) (q (w 0x1a6011836d0df6 0x1a2c1b083a11229 0x5dc562872f0df6 0x229405083d10566) (w 0x1e402e81a1050a 0x11dc22485f90816 0x2b6c65a866f1456 0x1284512856d1962)))) (q (q (q (w 0x155c49689fd0352 0x1de0118a770a6e 0x168c090c7871271 0x28cc13486cd0b7e) (w 0x4cc3df87bd1382 0x24d449d89331116 0xf0449685650ada 0x155c59483d90b5a)) (q (w 0x12840118a250ad2 0x496476853714ee 0x16b447684c50241 0xf642b28125125a) (w 0x28942b485571652 0x14dc53b84a10046 0x4960bc89148243 0x18f4379803f0242))) (q (q (w 0x1de29b802300ee 0x4863368d0d0039 0x18c12c838d04ad 0x484011412f84da) (w 0x48413f82b68243 0x27a090c077025e 0x27ba097c023143a 0x2af209ac0230d72)) (q (w 0x95412c8003012e 0x19c42fb80688273 0x4d409c8b8b02ef 0x7443386b9007e) (w 0x1dc09780230242 0x17d421c8b76825f 0x19cc33a80630c92 0xce40ee4135968e))))) (q (q (q (q (w 0x63e36c80768273 0x93649584c513e1 0x95608c80230dca 0x17a420180191859) (w 0x10644e0833f0b8a 0x1a042c78815102e 0x25ac4c289830b46 0x257446f893f12fa)) (q (w 0x205432c8b828033 0x24cc2d186810a12 0x1a5c12a8019126a 0x3245358939031e) (w 0x2ddc41b81ed07e2 0x2ca421c83c11776 0x15a411e86c500c6 0x4840978135013e))) (q (q (w 0x66011803f00ee 0x32636e82ed10ed 0x640c7c8331651 0x4bc09a809f0ad2) (w 0x1dc01f80230242 0x50436b89ee8033 0x2ab407c85fb10ee 0x140cf8025003e)) (q (w 0xa240d08a7d03ba 0x3e603b802308ee 0xcea090c2db03b9 0x92409081c30726) (w 0xce4403412183f2 0x486090887704a6 0x91c1ca813910ed 0x1b6437086bb0242)))) (q (q (q (w 0x1dc51280f907fe 0x15942b6859f00c6 0xcc443b40f98046 0x3e400c41218672) (w 0x2c5406440f9813e 0x27c50e80f88193 0x32437d40f98046 0x150a09ac9ef025f)) (q (w 0x277c00e83bf0f76 0x4e435c81348273 0x3e431e803f00ee 0x1b6200cc0190046) (w 0x22c448140f98cda 0xb1c45e41359272 0xe4442c8b35026a 0x1d7c18c801b072a))) (q (q (w 0x24ac3628c6715f6 0x24542d6892d007e 0x219c01186b902ee 0x125c1df86b901f2) (w 0x128403b849d0046 0x125c1df86b91716 0x3e60118077093a 0x208c00282190591)) (q (w 0x11ac034866d060e 0x2bec67186d90d26 0x18f42d7861d09ee 0x1ae443380f9158a) (w 0x8c24e8497077e 0x2952034c01900ee 0x2d1c33a86490bea 0x239a07ccbdf0ce6)))))))) (q (q (q (q (q (q (q (w 0x4d6011872f05da 0x3e433486d70df5 0x4e4049866e8273 0x29c4011803f026a) (w 0x277a049c07700d2 0x24c5128135833a 0x1b8a049c02300ee 0x50601186690de6)) (q (w 0x289c56284470871 0x277c3dd8b770b5e 0x3e4049874b0282 0x1dc01f802300d2) (w 0x263c59440698032 0x27c2b480770dc2 0x16ba049c02300d2 0x191430c8a2517a6))) (q (q (w 0x1a404f80190126 0x6601180770e96 0x644738bff1449 0x1a404f802300ee) (w 0x6601180770072 0x139c2058b090035 0x29ac08283c11272 0x8dc0ee88710812)) (q (w 0x167c03b8339046a 0xfc49580190ada 0x27c0118a25125a 0x1f3c0ee409380d2) (w 0x240c04988e70662 0x642b6859f00ee 0x24e034809f0046 0x24c192832911cd)))) (q (q (q (w 0x62049c01900ee 0x27c2b6859f02fe 0x50603b802300d2 0x12f412689f71271) (w 0x2dbc52f82bb0616 0x2294378814d0e6e 0x504481833b0386 0x1b94495892d1116)) (q (w 0x15b408c8077007e 0x27c2cf81a90046 0x7f400c831900d2 0x8a00cc09303f2) (w 0x126c24a83bf0aca 0x66034809f0032 0x8c01fc1351481 0x1a42ab809e80d3))) (q (q (w 0xcc437140938046 0x24c00c413596ce 0xa1400d401980ee 0x24e04b801a80ef) (w 0x6425284a3013d 0x5de151801a8283 0x1a604f806914ed 0x504034817701f1)) (q (w 0x29dc04f80190046 0x239c5b388b880d3 0x50401186730552 0x29dc00c809f1806) (w 0x2b3c1b0839682ff 0x244044808f1746 0xc9417280c10a3a 0x2ab433e84f70cd2))))) (q (q (q (q (w 0x2ca41df86d90dba 0x18f437c86f311ce 0x319c0bf864b0c92 0x8c0348095007e) (w 0x6404f8c030282 0x2e423b406994ee 0x6a047c6731962 0xffc2b280959556)) (q (w 0x23c2b4863d1652 0x1a45128557140e 0x23e01180190282 0x1d2c62182cd12ed) (w 0x12f412a89390d5a 0x2c8c39b8a5f0616 0x24b429b80231256 0x159402740b990e2))) (q (q (w 0x13e047802300d2 0x29ac58a85f10765 0x95420589390d5a 0x40c48a864f0b4e) (w 0x534027892b0172 0x77c0d48871114a 0x222c496859f0ba2 0x15b40478537077e)) (q (w 0x1a42ab85650ad2 0x660a080190046 0xaa4473404f9252 0x9ac132835080d3) (w 0x3061ca88a4811f 0x13141ea839b0f61 0x2a7c3f74141829a 0x17442f888710356)))) (q (q (q (w 0x14040c685370032 0x2894011809f0ada 0x5340a0893914d6 0x14dc011856d1116) (w 0x26942314141813e 0xf0c5198a05086a 0x42c39c873b0796 0x222a085c07d0332)) (q (w 0x122c08581ad0ada 0x27c011814110ba 0x42e49b88c91262 0x85c4998bfb1449) (w 0x24dc04f848b00fa 0x21c4195874b1272 0x42c08889030206 0x28920a0c5370046))) (q (q (w 0x50442e817f8ba2 0x8c085810310e2 0x16fc499410b813e 0x303432e80a50b42) (w 0x24e404084650e96 0x1cb44d28505126a 0x2814491862f0dea 0x1cec48a8a5f15fa)) (q (w 0x292c05c87370e72 0x174443881ab0206 0x1b94512856507e2 0x232449885370232) (w 0x14042a0818d126e 0x15b4445814d0216 0x106a052c023013e 0x5342ed87430a0a)))))) (q (q (q (q (q (w 0x1f42b6888b035a 0x8c08580a510ba 0x240a052c937013e 0x274431880b98fe2) (w 0x42e0a6830b0f86 0x297c2c0813b1269 0x147407d81950e6e 0x1744438810b097a)) (q (w 0x176c36c885d0de6 0xf041ff814d0352 0x326c44585af0b3e 0x15b40208cd30fd6) (w 0x8c51285650ad2 0x150449b809f0032 0x27e29b80a51256 0x27c372811913e1))) (q (q (w 0x27e00d80c10046 0xf24262825108c1 0x30634686d8814b 0x1b8a085ca071449) (w 0x4660118b6717d6 0x46401d88a7013d 0x32d201dc63d0292 0x32c429a414190a2)) (q (w 0x17d4579419d8cde 0x19ba0cfca77013e 0x167451841a19492 0x76a0e1c557144a) (w 0x16744f880411462 0x643728557144a 0x6a42c887cf114a 0x8c04f8a770216)))) (q (q (q (w 0x1f3c452885d00fa 0x27c08581d7039a 0x2520efca770046 0x1040ee8c9b07fe) (w 0x155c2b2856d144a 0x29dc08587cf0032 0x2560ef8023013e 0x21c40efc1cd1115)) (q (w 0x29dc0cc87430206 0x285449942178352 0x30bc56f85d70b42 0x6431e81c3189a) (w 0x1ce457e85690aca 0x24ac2ab892d042e 0x27c53b810b012a 0x76c3e788a50046))) (q (q (w 0x22942ab856d125a 0x29dc08581a90f9e 0x36a0e1c023013e 0x40c49a892d0dea) (w 0xa8c4388bdf0aae 0x6c42e84b303ae 0x25449581c300fa 0x29dc452810b0352)) (q (w 0x2563e7809f0046 0x18f430e89e5025d 0x30bc2eb809a825f 0x219c35c896f025e) (w 0x1a3c05289388137 0x26c49a85ad0826 0x219c27b89330792 0x11ec22584ab0d72))))) (q (q (q (q (w 0x24b404a80190046 0x24e204dc09f0546 0xefc27b868f0d0a 0x17d437989350b5a) (w 0x19cc5ef89330bae 0x26c5a386750a06 0xa8c49680950046 0x1f400d885d013e)) (q (w 0x67a04dc7cf114a 0x19d4339868d0c92 0x27c00c8023168e 0x219c40c40a5812a) (w 0xa8c05284b10956 0x24ac03e801b10ba 0x27c00c8023114a 0x26e04d80950f9e))) (q (q (w 0x17d436c86f30341 0x26c052c565144a 0x26e04a809f0046 0x12ac097c5f50ce9) (w 0x2174151855b1482 0x26c452807d0036 0x2543e7809f0046 0x156c1d283be8137)) (q (w 0x8c04a809f0abe 0xa6c08c88e6833f 0x25404f866b053e 0x27c2fa86708233) (w 0x46400d41a1812a 0x67c36c86f30342 0x157c2ad83bf0bea 0x8c04a809f0aae)))) (q (q (q (w 0x67e612892e8233 0x29ac5ea8ce30b61 0x334c17441a18bee 0x17dc53582310dc2) (w 0x13cc49641c38342 0x66439d8a0508c6 0xce433b825b08f6 0x2c5437086f3045e)) (q (w 0x20a42fb809b19c6 0x6843e781f91412 0x27c04a81190386 0x67a00cc0230032) (w 0x2543e7809f1662 0x640d4810b0032 0x8a00cc09f0046 0x70e0d4809f0216))) (q (q (w 0x12c409a80690ce9 0x27c0118c670bea 0x100442c8019012a 0x1a63e781c3033e) (w 0x4d6496814d1115 0x3220e1c6d90129 0x1bec205861d153a 0x24d452f863d056a)) (q (w 0x4d40cb81230e6e 0x8c0e185f518ce 0x1a404d8095013e 0x46449687cf114a) (w 0x209c09189348193 0x27c63383bf026a 0x1f3c45280690136 0x239c35c8119125a))))))) (q (q (q (q (q (q (w 0x8c04a80c90d76 0xec01140198032 0x27c04a80190bea 0x24ac0ce8c9a8077) (w 0x24cc2d18549098a 0x1ae434b838d1a2e 0x17d449c86f70de6 0x1ab42d8809f0032)) (q (w 0x104c04a80230192 0x24d40918159122a 0x229404d80690076 0x6608c892d0f9e) (w 0xee0ac88bf13b9 0x27c04a80a50031 0x23aa00cc04f0046 0x23343258a570536))) (q (q (w 0x8e5f286bb0342 0x2b743248207077d 0x8c00e82750f76 0x2f9443381a10d76) (w 0x17dc32588e68047 0x17dc473404f864e 0x13c3398851064e 0x1a64288672809f)) (q (w 0x6ac1aa8079095d 0x3ec3e780191412 0x319c27b80f90a3a 0x1b7419281fd007e) (w 0x19241df86690d76 0x13c556863d0bea 0x4e44cf8beb064e 0x1aec36e82ed1482)))) (q (q (q (w 0xfe19385f5009e 0xfa027c4c50805 0x166449740238046 0x128423d88590032) (w 0x246a011c023094a 0x14d201fc7710b0a 0x1f3c01140958c7a 0x185c222813a8137)) (q (w 0x1a0c1a08514813f 0x26e04d8928814b 0x3265f083fd0b99 0x100a07cc3c70b7d) (w 0x14342334119867e 0x147a091c7a10336 0x117c20141358ffa 0x19ca09cc4530336))) (q (q (w 0x281c302419d894a 0x76e012813c8387 0xc406380c50306 0x1b6441c86e08307) (w 0x8d656b8546842f 0x1894381850f1729 0x11dc2108746846f 0xd0a124c9cf08ea)) (q (w 0x19fc229424d8922 0x7f435d865084a3 0x15942f6895484ab 0x7340e14257944a) (w 0x9b63d0854484cb 0x13dc2a780eb09c9 0x2cac36587f881d7 0x1f0c3b58111109a))))) (q (q (q (q (w 0x13143de83411466 0x13b4025878084df 0x1bfc099892301a6 0x1c8c0cb80130f72) (w 0xfdc0a585670a8a 0x24ca13cc5990f6a 0x8fc55d4285979e 0x65c1a880490026)) (q (w 0x1dcc2a287230ace 0x14a43c542b38a3e 0x1c142cc42b78a4a 0xb364018544858f) (w 0x1a6431c42db8792 0xbb61d785be85d3 0x183a17ac0190a3d 0x31644974235846a))) (q (q (w 0xc2e15f854a860f 0x962187c7030a89 0xa3403182710c26 0x100c27684d084b3) (w 0xbc12c43158702 0x2d240ce847508ee 0x12941c882a30122 0x10c41278620805f)) (q (w 0x14e029807484b3 0x912192c42d17c5 0x4043f042458eae 0xca60e48a12864f) (w 0x62a19cc42d1329 0x273c577416582ca 0xd560ea80c68677 0x45608881150581)))) (q (q (q (w 0x2921b0c29b13ad 0x121c05b40a58b46 0x3c6078843486db 0x2772027c3c9009d) (w 0x91c00d438f90e6 0xe4e5df8274848f 0xe021cac48b08c9 0x111423b4105820a)) (q (w 0x28cc28a439988f2 0xe86150801a8737 0x24b21d2c09108ed 0x24cc49589390fbe) (w 0x29449c43b3926a 0x29600c89351266 0xa4a1e3c2130381 0x17dc33a43cf8a56))) (q (q (w 0xfce045801a87a3 0x10021fdc09d0035 0xccc1d344198ac6 0x6b442e441b8556) (w 0x1a3a210c88b114a 0xab404d44358d5a 0x111e3b080188137 0x106a22fc12d060d)) (q (w 0x1c2c12641d583aa 0x106e0eb8ba6849b 0x2062188c31114e9 0x7943aa44638776) (w 0x60e0e4818288cb 0x1d620e4c3bb0675 0x1c04174433b8e06 0xd66250835885d3)))))) (q (q (q (q (q (w 0x1a234c5a511d9 0x1462236c333065a 0x131432744998d12 0x2160428692894f) (w 0x21e20adc6af02b5 0x22ea273c1b912c6 0x13ce4578a73111a 0x19ba281c5ef0d8d)) (q (w 0x18fc04f86730466 0xc9c48e409f908a 0x22bc4b2890b10f2 0x14265b582528467) (w 0xb4627082d10d29 0x24a442e85871229 0x14364528019125a 0x9a21b0c29f06c1))) (q (q (w 0x286c58742698792 0x185c39f86208a6f 0x152647f801a8a87 0x24ba2a7c7cf033d) (w 0x44447641bb8376 0x24dc24389288abf 0x191454e89a08af3 0xf4614f83d08b0b)) (q (w 0x150c131c6b104c5 0x59607781648b0f 0x148428e85c905a9 0x6aa16ac11d0656) (w 0xcae2b6838702fe 0x15b419583870841 0x2814233432b8036 0x1894469458f8a8e)))) (q (q (q (w 0x50c177813c8b3b 0x169e043801a85df 0x246c0a68b351111 0x14c062414d9676) (w 0x17262f88a2480a7 0x2422091c7230245 0x1f3410d45cd982e 0x60614f81808437)) (q (w 0x5b61e0816d153d 0x104c2a38ad70c11 0x176e00c892d126a 0x13141ea8a610265) (w 0x17a657c80408267 0x110621e84410c11 0x89e113821f0b81 0x17be52b844d168d))) (q (q (w 0x4be1df801d025d 0x1364349835b0db9 0x127400e85e10d5e 0x16ac639435b885a) (w 0x27e666809e893b 0x36a2f0c52b0b29 0x36e080876b1656 0x6406d87d30525)) (q (w 0xf6c481893b0a7a 0x6c438859108be 0x45c08d8a1681b7 0xa26144801a87b7) (w 0x163a22fc7a108cd 0x100a29ec01911ea 0x119c24289a50736 0x240c088826d16da))))) (q (q (q (q (w 0x21744948a9f0722 0x24ac00d808b013a 0x2324498801900f2 0xa447989330022) (w 0x24b404c88a5004e 0x24aa045c0290b12 0x1cec5028b6d131a 0x1374554409d832e)) (q (w 0x12241f9885c890b 0x2644528079013a 0x23cc04589291266 0x2761fd80270052) (w 0xadc20f889704d1 0x9b45b645898f2e 0x148c0aa858908fa 0x454481838b122a))) (q (q (w 0x232449389310032 0x66428382928b13 0x1e8c52c89d10f8e 0x12f42a8840b08ce) (w 0x1e404e81470b12 0x229400880190c06 0x24cc49585410132 0x22c2428a9f1252)) (q (w 0xfec013802911e6 0x119e205853c813b 0x162624280790aa2 0xe6e00c839b04d1) (w 0x240c1c5855902e9 0x12f42c4814715aa 0x24ac45289330736 0xbb21cdc92f090a)))) (q (q (q (w 0x102452385d70e92 0x11ec21e83f7160a 0x28ec57e8a0516da 0x6640a387390e76) (w 0x12f428384ed0b12 0x24c4301867900f2 0x24ac452801f124e 0x2741cd892f1266)) (q (w 0xfec4948485153e 0xa447980990116 0x274440542ed804e 0x1564445839b8a26) (w 0x454481838b122a 0x2a7c04e892f05da 0x229400c807907f6 0x22c242892b0132))) (q (q (w 0x9e013802911e6 0x154c2ac839f0355 0xfcc42c40298352 0x26404580270052) (w 0x7e0028025003e 0x9e02c8167142d 0x2b8c49480790a79 0x7c01385510816)) (q (w 0x4542d38858804f 0x229454f80b900f2 0x156404985bb0a02 0x9c25e84e3142e) (w 0x16ec2808aeb003e 0x281421e8b6c804f 0x202c51d873b083e 0xdc582408b8296))))))))) (q (q (q (q (q (q (q (q (w 0x108420080290133 0x21c438c87970116 0x3ec0818109021e 0x2324493814b113e) (w 0xa644588a50a82 0x6ac045c5d11609 0x45404ec4210802 0xa448a838b1206)) (q (w 0x12f40498929153e 0x24021805d0aa2 0x2bac452860300f2 0xa601385bb0a02) (w 0x2b8c2a884671251 0x1e40148a1709c6 0xa62dd8501003e 0xbb648a80190735))) (q (q (w 0x10040d580990279 0x1e405182ed0352 0x2c1204cc88b114a 0x10040d585370f5e) (w 0x245404c839b0352 0x285c0b880dd01c6 0x9c445802900b2 0x229400f801900f2)) (q (w 0x1dac289402795d6 0xaec0888201060a 0x2b8c34a890311e2 0x285c271849d0f3e) (w 0x9c49985ab1586 0x229400f80190a02 0x15640d5402795d6 0x1741ed84af033e)))) (q (q (q (w 0x1e45768af901f6 0x24ac57588a50032 0x38c5764019804e 0x7c00c8059142e) (w 0x6a00cc0271256 0x994449401f8122 0x9bc317402790ba 0x10c43534029898a)) (q (w 0x51c559892c8133 0x65442580a380f2 0x27ca06ec1110582 0x37448a4171812a) (w 0x2acc12e817481bb 0x56422941758776 0x2b4c4ab426f898a 0x16e42d9896712fe))) (q (q (w 0xe6e00e844885db 0x6a093c1271635 0x96400d43f38d4e 0x10c4031861c87f7) (w 0x39c0718ae28813 0x1ac0318064883f 0x1960448b01084a 0x1ae1e080790229)) (q (w 0x6a42108ba70801 0xff424c8bec822b 0xefc33d8b2f077e 0x17bc5ab8be514d6) (w 0x2b7441044498bd6 0x21436e44679442 0x21626a86af0a3a 0x2f2c1294485877e))))) (q (q (q (q (w 0x108c31f88550ce6 0x6a24cc497173a 0xeec15c43d187a2 0x1276080884a8573) (w 0xefa280c81f0a31 0x171c36841bf837e 0x171c16845378a32 0x2eaa29bc5190a6e)) (q (w 0xc944a741d183a2 0xb1e24382c68a7b 0x252082c5310209 0x42409c40958292) (w 0x2545ef4139898e 0xc563d68314812b 0x1a4a298c3690cc9 0x25c22c4c4fd09ee))) (q (q (w 0x1724535426d84da 0x1f4407879c8b1f 0x17de3b088708ba3 0x20022fdc2a31691) (w 0x2694230460f91e6 0xb6c20185290b26 0x151419f87a10792 0x11f623e837c8c63)) (q (w 0x13ca31cc7631001 0x2b5451c88690f8e 0x155c0c743818702 0x13ce08085f6831f) (w 0x20022fbc4a108e9 0xffc1cd46498d2a 0x14d21cdc5ff0776 0x200229ac673196a)))) (q (q (q (w 0x1f45ae45ff95be 0xea61d488008c9f 0x10820c7c569031d 0x24b2328c1ab0116) (w 0x5fc49e809d108e 0x222c20081ab0842 0x12cc2cf409d888e 0x57c045892c8cb3)) (q (w 0x147c41a877314be 0x5fc49e88010a1e 0x222c20081ab0842 0x119a04ec09d088e) (w 0x49228dc2750a36 0xa74473465b813a 0xcc4415465d8532 0x27604e89148ccf))) (q (q (w 0x24da09cc1530271 0x1adc59c4285850a 0x21c5be46698b7a 0x19b65298800810f) (w 0x2002131c5ab04c5 0xb2c40044dd89ba 0x19de35a88008597 0x200233dc6931001)) (q (w 0x19e42d845ab8b56 0x13a633c84e88b63 0x2002149c4470525 0x111c369467d8d66) (w 0x1a0622386ce8cff 0x200226ac4d51001 0x136c40044d989b2 0x138e271880089b7)))))) (q (q (q (q (q (w 0x197a270c4e11001 0x111c374465f888e 0x1a2622386ee8d0b 0x1baa330c4470cc1) (w 0x111c1a1468b888e 0xdf6223837c8687 0x2002347c4470dd9 0x111c25746938d5e)) (q (w 0x16be33c85ae895f 0x2c8234ac4471359 0x111c3da46a98cf2 0x1abe58588008d5b) (w 0x13d2358cc091001 0x111c3d244f5888e 0x1ad622387668d67 0x326a2dec5bd1001))) (q (q (w 0x32ac40046b78cf2 0x1b364d588008d83 0x1442287c4470a1d 0x111c2894511888e) (w 0x145622385148a27 0x151228fc4470a3d 0x111c2a34545888e 0x1b3e2238a0c8a8f)) (q (w 0x152a267c447099d 0x1d7c400454b888e 0x1b5e42b88008da7 0x57a2b3c4470acd) (w 0x111c29d415f888e 0x1b8e33c8d008a77 0x1faa1afc35f1001 0x111c18646e98cf2)))) (q (q (q (w 0x1bae33c87a6861b 0x2002376c67919a5 0x19e43e446ef8f0e 0xfd622383f48de3) (w 0x200237ac7651001 0x111c2ca403d807a 0x1bde39588008b2b 0x165a1f5c44707d5)) (q (w 0x29444004597888e 0x1c0e55788008e03 0x1662382c75b1001 0x19e42f34599888e) (w 0xc4e18988008bcf 0x1afa385cc071001 0x1d7440046bf8cf2 0xd4e22383528e4f))) (q (q (w 0x1b9a395caed1001 0x1d2c40046e7888e 0x1cce5db88008e5b 0x200239ccbdd1001) (w 0x82c40043a38746 0x1bf622386fc8417 0x1bfa2bec4470af9 0x111c1b846ff888e)) (q (w 0x1cee223874e86e3 0x200216cc67905b1 0x19e4623473f9672 0x1d1e22387828e87) (w 0x2002207c447081d 0x1e7c40042cf859e 0x1d0633c87408e93 0x1323a5c4470fc1))))) (q (q (q (q (w 0x7dc400404d888e 0x1d3e631880083ef 0x20023aac6791571 0x1b4440040418082) (w 0x1d5e60d88008da3 0x83a0ecc1d91001 0x111c423420f888e 0x19e403847599002)) (q (w 0xc5e223831680e3 0x20023adc4471139 0x20fc400475d98a6 0x10d621a88008ebf) (w 0x20023b1ca6b1001 0x111c185411f823e 0xace22382b28617 0x2002193c447064d))) (q (q (w 0x111c16d476591ee 0x8d6223823485b7 0xf3a13cc44704f1 0x111c43a43cf888e) (w 0xb3622382cc8ecf 0xeca3b8c7f31001 0x19e405243b38cf2 0xe4e1c98800814b)) (q (w 0x200209ac4470269 0x135c400415b82b6 0x16162c2880089af 0x200210dc21b1001) (w 0x111c1c745e98bd2 0x1e063e68800871f 0x2002119c4470465 0xb44400435b86b6)))) (q (q (q (w 0x5b60b6880085a3 0x20022c3c5871001 0x6fc40040198032 0xbb633c82ec837f) (w 0x2002042c0851001 0x1124400467991de 0xae615c88008893 0x178229bc5371001)) (q (w 0x162440045e1888e 0x9b6223826c8b13 0x18c22c7c58f1001 0x111c23e4631888e) (w 0x11f62428800888f 0x2002242c51b1001 0x19a4400451b9852 0x98e13188008cd3))) (q (q (w 0x24b449485a31599 0x1b9c1a847839266 0x2a1a8c14f06d2 0x2e0a14ec29d0532) (w 0x2ad21b4c5470b46 0xafc052454780f2 0xafc27a46e79206 0x22540d788b48f0f)) (q (w 0x1e6e040819a8f2f 0x1ee45018481162d 0x21fc48144818a8a 0xf5451985148f3f) (w 0x1e8e02588b687ab 0x18123d2c0e90cf5 0xaec33d47a7806e 0x74e0e9882c8f5b))))))) (q (q (q (q (q (q (w 0x20b23d7c5590081 0x192c0a047b1839a 0x23f400d41419482 0x12c62588af48f6b) (w 0x5042f3837f0345 0x1efe3e784008f7b 0x42c3a187bd18ce 0xdbc35f47438352)) (q (w 0xa9c29a436f83fa 0x1f3c42c42a78c96 0x15d235fc2a70a6b 0x2fdc3da4575901a) (w 0x50435f82a90aea 0x1d0c32586fb0cfa 0x192c37d867d1896 0x196a2bac7430352))) (q (q (w 0xdfc1bc86bf8f9e 0x6a408545758aea 0x15d415687be8217 0x319c2fa84b08e87) (w 0xab43a185350c96 0x2d0a085c10b0aea 0x12c60fc8a570536 0xa9a221c8510885)) (q (w 0x15f445142a786f2 0x222448d891d16f6 0xa9c092437991da 0x1bec34b86e6824b) (w 0x1cec11e8363158a 0xbe4496814f0616 0x16bc0a082a70c96 0xa9c221888b024a)))) (q (q (q (w 0x1a5c64484b0824b 0x53e32586fb0bce 0x11ec2cc8a25125d 0x53c139872f196a) (w 0x42c32582f9057e 0xa9c28a8341024a 0x5c425681a2829f 0x17ac3dd82770b62)) (q (w 0x24520b8c64b0962 0x192c153836f029e 0x504221812502e2 0x11ec2cc412585f2) (w 0x11ec08585988283 0xa9c497864b0ce6 0x1f1c1a1410b90a2 0x47c12b87b4829f))) (q (q (w 0x42e42881250216 0x13fc09f8b631861 0x5c631a8688824b 0xdc0d48beb1021) (w 0x24a436789348347 0x1314165867a84af 0x18f43798257097a 0x23b42b1892d0346)) (q (w 0x21646338037063e 0x19d20d1c19f0352 0x62c387839b016a 0x2364177884901c6) (w 0x192c37c8439001a 0x158c00480050c7a 0xc7c077856f0956 0x319c60f8571006e))))) (q (q (q (q (w 0x238c5f5800c816b 0x67433789df0552 0x6a460f80b517e2 0x15bc42c84ab18ce) (w 0x2d60d1819f01de 0x676154806d018d 0x3415785f90ce9 0x12ac01b80b5033a)) (q (w 0x6a442c819f18ce 0x2a406240b58ade 0x32cc2fc84070736 0x25463384ab17e6) (w 0x2400282b1070e 0x320cec37b055a 0x68e09f832d0666 0x1cc077818b01c6))) (q (q (w 0xdec2ba819d0e3a 0x158c2b880b5055a 0x1ce00481a90ade 0x12ac1df803706a9) (w 0xa433d40b58562 0x223c1c188890053 0x1425b811701ce 0x62e15688990012)) (q (w 0x22440c580f30345 0x1d405a84fd0ab6 0xac431b418b8012 0xe0c0148378833b) (w 0x68c25b811711da 0x13f42ad896512f2 0x2d40d780f309ee 0x1d400284e70316)))) (q (q (q (w 0x240d48789033a 0xe143cf82ad0aea 0x19ea014c0730802 0xe0c1bc852b0266) (w 0x3ec25b811711da 0x13f42ad81a3115a 0x6e405a80f309ee 0xa445e88af1102)) (q (w 0x1e7c2ba819d00ea 0x10043c48385055a 0x6a4002800900e6 0x11b401881448053) (w 0xcb4199800a80e7 0x5141ba8c6081e7 0x1cc3be80f3074e 0xdc029413389fe))) (q (q (w 0x4cc25583bf016a 0xac401488af0372 0x15d40d48789033a 0x512029c401055a) (w 0xdd4338800b0472 0x3cc1d386f905e6 0x28640d787d481e7 0x30c401289a28267)) (q (w 0x1d40998031016a 0x15d402984e701e6 0x1e2415682b1033a 0x14e01481a90802) (w 0x1d650c81b5001d 0x19c50b80250651 0x6a420e80c5030e 0x67c01b80530052)))))) (q (q (q (q (q (w 0x12ac42c817710b2 0x15bc2b883bf10b2 0x2a205ac76100a6 0x19c04689d503b6) (w 0x5dc06380c5030e 0x21640cf84ab006e 0x2d41df80290352 0x1d84029856f0ae2)) (q (w 0x139c03081b68053 0x139c512818d0356 0x1d840cf4053831a 0x27fc0c680530ada) (w 0x1862b6854f00a7 0x14c03087cf0355 0x6ec1c4878880a7 0x2363e7832a80c3))) (q (q (w 0x5fc029406180c2 0x1d84200405380c2 0x155c20c405380a6 0x18e4072872a80c3) (w 0x1a5c3d640a98dea 0x37e2d080de816b 0x1452072c3f901f1 0x297c28f40f38682)) (q (w 0x2f94178846681f3 0x4ce14f829b174a 0x24f20c5c1a1042d 0x291428f419d960e) (w 0x273c23941a193c2 0x56445f41a38112 0x6de4b2891d1096 0x262a08cc1190a89)))) (q (q (q (w 0x178449d41b990c2 0x67448a41bb925e 0xb42a68478833b 0x1fc4073812b004a) (w 0x14fa016c0e717b6 0x135428b80e7139e 0x1d2c4634239805a 0x25c4688075071a)) (q (w 0x6c07380fb08aa 0x95e016811b0472 0x1d43a58179118d 0x11e4218877d11a2) (w 0x39c07d811b04ae 0x95e11c802d0a2e 0x8e438e85990465 0xe34016899f08f6))) (q (q (w 0x1fc412b81290036 0x26400d423381ce 0x8e627b86b68133 0x8ce01685170466) (w 0x188206dc0db1149 0x9404c81ed03e2 0x39c1198ac1085a 0x1e3a04cc02d0a2e)) (q (w 0x168c50b86870706 0x943eb88c50fa2 0xd0423c80e7097a 0x1fc417b87930a2a) (w 0x145c04c84dd0b62 0xb428b83f3005a 0x9440942338a9a 0x8cc28b80e70efa))))) (q (q (q (q (w 0x11e212bc099005a 0x12f419e82738816 0x15143dc88ad0a2e 0x95c049802d0466) (w 0xb428b82388127 0xafc53142398466 0x1f4446385a30a2a 0xd0c0db42578fae)) (q (w 0x1a9c23b840b08f6 0x12bc3e380790036 0x3ec0bc84bd0a1e 0xb428b80930466) (w 0x9de3b08858836f 0xb411c84d5139e 0x31b41df429b836e 0x2240d1842500ae))) (q (q (w 0x8e426a829b04ee 0xc094802d0a2e 0x1fc40db81a901ce 0x1d408d871c80af) (w 0x12bc03c881280eb 0x145c07380fb00ea 0x15c04980990466 0x2444094075805a)) (q (w 0x8cc02b80750036 0x15e01685170132 0x6b450b81d30fa9 0x24422a800f095e) (w 0x39c07d8079004a 0x324c23b400f80ae 0xb428b800f1026 0x231a007c01b00ae)))) (q (q (q (w 0x75c01d80a1071a 0x2344205859f0352 0x145c25e8b0f08e2 0x1fc40948079005a) (w 0x15c00780250efa 0x11ac310403b81ce 0x940f681f10076 0x1f92007c00f01ce)) (q (w 0x11dc23c803b8936 0xb428b800f00ae 0x1a9c01d8476801f 0x15c007801b012e) (w 0x3e3e7802d0a2e 0x27a016c4e90081 0x112c59e403b8476 0x35c5d984d080af))) (q (q (w 0xf2416d811909da 0x12bc2b380470102 0x1e64007880880eb 0x2661a383568127) (w 0x1c1204fc761124d 0x16ac3608ccd06ba 0x16ac1c680a88143 0x39e26c84d681af)) (q (w 0x6a094c5ab0da5 0x1020d1c60f0426 0x136c26b41ad8126 0x5ec1ac8785036f) (w 0x8b40f5843708ee 0x1c9c09484e483a7 0xe8c42281d30012 0x183c1c682870516)))))))) (q (q (q (q (q (q (q (w 0x68c2d587750d9a 0x16f20d1c7f1035a 0xc2417586e10c8a 0xefc0e0866d041a) (w 0x16f20d6c5ab108a 0x6b439386f30c22 0x1bbc004873309ca 0xf641ff83dd086e)) (q (w 0x21141d1866d077e 0x16ac36981a30b56 0x1bcc02086ee835b 0x93c29d41d38da6) (w 0x19f439f84db03da 0x74c1f383d9077e 0x68c32181ad0b56 0x17fc1ec873483a7))) (q (q (w 0x74c2b2835f03d7 0x7ac0d141d38346 0x7ae2d586d306be 0x94a0f8c1291786) (w 0x339c399838b0012 0x1bbc114827d05d6 0xffc1ee86f712aa 0x68c2d583b90382)) (q (w 0x7ac138861303a6 0x4a60f88129035a 0x55e03f8157032d 0x68e30188cb0469) (w 0x5762df815d0d0d 0xbdc5ad85ed0ba5 0x6b65da83e9172e 0x22920e9ca2f0ae5)))) (q (q (q (w 0x6c6438885d0362 0x24f449a86990675 0x1ad447641eb9276 0xaa0f8c3c107c6) (w 0x19e4300402b8b56 0x2114127801a841b 0x1422109c5ab041a 0xb2c143821503f2)) (q (w 0xb3c29b86490eca 0x84c0f684e105a2 0x16ac10688450056 0xad423d8bf48057) (w 0x54c00b8c3c83db 0x159c08c8529008e 0x27c26283d5095e 0x19a433b873e802f))) (q (q (w 0x149c4dc833c82a7 0x9ea0fcc4c50a5e 0x30cc46b420d86fe 0x652109c1e303d2) (w 0x24da0cac301147a 0x1d8449b42158542 0x8b61d083a68453 0x1652119c9af079d)) (q (w 0x1c5a11cc2cd08ba 0xd5c182876d040a 0x2c3a129c09f0222 0xea2035cab300d6) (w 0x2afc3fc4271822e 0x13f463386c284ef 0x9f604f884e84f7 0x214dc09f0e25))))) (q (q (q (q (w 0x27c38b4001813e 0xa9e04f87188543 0x1f12156c09f076d 0x27c52342af813e) (w 0xb3604f878a8563 0x1c42167c09f0e19 0x27c18642d1813e 0xbce04f876885d7)) (q (w 0x352180c09f0ad5 0x27c29140d5813e 0xc3604f858a8613 0x2f02022c09f0089) (w 0x27c5c7432b813e 0xace04f82b2867b 0xada1aac09f0925 0x27c13c42b7813e))) (q (q (w 0xd6604f8a9884f3 0x13d203ac09f00e9 0xba04fc511016a 0x6340a6402f871a) (w 0xb60168bda816b 0x10820a6c1af04f1 0x2902013c859004e 0x6be04b842f132a)) (q (w 0x9e648a873b1205 0x6bc1aec19d028e 0x5ac3f88387071a 0x1954335828c86df) (w 0xb4c0fd81fd0432 0x16b42bd861d0b12 0xdbc0548b050896 0xc02f816b035e)))) (q (q (q (w 0xe3423a89950012 0x1fc404b842f15fe 0x7ee04b842f0f82 0x10bc04b89951609) (w 0x5cc0b5835c83fb 0x86426c815a8433 0x11d435389951856 0x25c0fd870f0fe2)) (q (w 0x29041c3842f0006 0x56e2178097132a 0x242a10cc7b7115d 0x96c29686950702) (w 0x2e3400e81e1024a 0x11ec35383c1132a 0x51c217809708ea 0x45400180090256))) (q (q (w 0x23b40ad81fd02de 0xe1c0b587f103f6 0x49634a82188013 0x214c0dc81a11269) (w 0x244a092c8ed024a 0x24dc088890f0342 0x244768125114a 0x7f40ad81af033a)) (q (w 0x11d423d86a70782 0x1fc40fd842f012e 0xe1c08a8173028e 0x1952004c16b02de) (w 0xa343358be71482 0x18741d185cb089a 0x1a9c4ca8009064a 0x10bc04b870f08ea)))))) (q (q (q (q (q (w 0x1f040fd800300be 0x53a001c42f012e 0x1ac160847b1336 0xe001801a8013) (w 0x126202fc2cf0561 0x1ae24b863f0812 0x217204bc239095d 0x24cc49b88a50c9e)) (q (w 0x33e20b80ce822b 0x49614e80f518c9 0x53e1b3808f0d11 0x56e3b187810bf9) (w 0x8520b7c2cf0e29 0xf6401041738546 0x6be3f8879e8043 0x2f9459886bd08cd))) (q (q (w 0x78656e85428373 0x7ee1e4845f0a89 0x12c261853900bd 0x30141498343087a) (w 0x1ee450181971246 0x3f4150405f8e46 0x4ce099801a81fb 0x7f649681591229)) (q (w 0xcac35685330561 0x55e2a2872302ae 0x85614c829710b1 0x86608d803105dd) (w 0x8e617882e50cf5 0x96e30286ed0f5d 0xa5e1cf84fb0a39 0x6a019c11b0065)))) (q (q (q (w 0x13843d24215842a 0x31422780bc8533 0x1c1ef8ab0818b 0xa76037806d077e) (w 0x2162121c1a90485 0x6a412182cf8b3e 0x67a121c7cf0ec2 0x6a412182ef8b3e)) (q (w 0xbba121c7cf0ec2 0xbbe3e787610352 0xce30281870065 0x50c09e80f70539) (w 0xcc42c80310432 0x6a412182ef0236 0x1002019c7cf0ec2 0x1d840d480330b3e))) (q (q (w 0x7440d840338f9e 0x90e0cf81878356 0x1d8442c86050841 0xa7601984050f9e) (w 0x6ae0cf81d10355 0x1f3c3b0829d0062 0x1f3c3b08186853b 0x181401681c6830f)) (q (w 0x1407b817b0ab2 0x61c08d813d0066 0x46c14b829d0352 0xa7400281a9030e) (w 0x8bc10a8006800b 0xefc06282190286 0x4f407b858d0bc6 0x10040cf829d0236))))) (q (q (q (q (w 0x140d4876110b2 0xd8c09240058f9e 0x21c11e8aa3069a 0xafc28987250036) (w 0x285c03389150352 0x67c01b8401000a 0x2fa003c76110b2 0x1e7c08e89e90b4e)) (q (w 0xdc03381a9000e 0x17a442c819f04ba 0x1450b816b0006 0x972003c7610802) (w 0x1c08b80ef0652 0x1d8442c8401033e 0xb62b1893c800f 0xff42bb40338802))) (q (q (w 0x15741df8037017e 0x6a4033805d0852 0x1d8442c8401033e 0x97401b831e80bb) (w 0x140d4805d142e 0x1d8442c8401033e 0x1762ac8007800e 0x1c02e87610ca1)) (q (w 0x20b412d40078f9e 0x1d840e8865a80bb 0x6a402e40678f9e 0x1f3c0338421000e) (w 0x315c18f40678ec2 0x2fe1368934810f 0x3bc08b83291855 0x46e3f88278818b)))) (q (q (q (w 0x216420080c5033d 0x3163e7876100ce 0xc1205fc35f017d 0xb7c3b58465043e) (w 0x1e1c130851304da 0x1e7c13c82bf0616 0x13a428e80fb023a 0x229400381fd1262)) (q (w 0x113405f87610f9e 0xff41f683bf088a 0x24540cf847b0782 0x10c0038929125a) (w 0x1f3c03380c5142e 0x10205fc761000a 0x1c05f86b7000e 0xeec0038230817f))) (q (q (w 0x14e43cd89b8818b 0xdf449d80fb0996 0x1b8c0e9862f056a 0x1c8c3b0892d0052) (w 0x24bc48a85451406 0x1c0fe89311192 0x3e43e78761114a 0x13ac1de8929018a)) (q (w 0xef425a80410ec2 0x1c03380bf0776 0x2dcc1d5406788f6 0x2fe2ec85390176) (w 0xb5c062c21f0e79 0xaec16984f5060a 0x2fc49d86930cf6 0x1dac460837d029e))))))) (q (q (q (q (w 0x280c3b98a45100a 0xbd428785130f72 0x474021879f0a8a 0x16a449e80fb07b6) (w 0x11ec2b784d50cf2 0x24b448a840108ae 0x24cc4e784eb025a 0x7f449888c9125e)) (q (w 0x24c49b88a5000e 0x1f3c42c84a5033e 0x1c2021c76100ce 0x2e7c46040bf8ef2) (w 0x319c497892d03d6 0x197c1858623047a 0x24ec3f885d90f3e 0x151440287b9017e))) (q (q (w 0x7f449b80430a1e 0x245423d8007114a 0x10044e7849f094a 0x19c42c80931266) (w 0x1082021c7610f9e 0x10c25181b10f62 0x10e3e7876100ce 0xb3a033c00f0a31)) (q (w 0x2eba05fc7610352 0xbc00d40f98086 0x16a403783be824b 0x18c13f8a170186) (w 0x1d8420080050352 0x285a031c0bf0122 0x1b441df84e100ca 0x186449a85a30626)))) (q (w 0xa3414786610c46 0x8042d0839100c6 0x24dc2ec8a83179e 0x24423b83c1005e) (w 0x2bf42878805000a 0x24ec02180bf0a2a 0x1d843e780f91266 0x2f8036))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,14429511713),(3,120410953170977),(4,319901816720906870535249776034878350155790),(5,98967590600843),(6,98967590600851),(7,14161666199),(11,19109721485375612037220243545558081558),(12,1058466321841381490),(13,174),(14,132505379938511),(15,13892722831),(16,8892371089405028933814),(17,76473745654655325192831054),(19,8892195421527541555231),(20,1139543211909562401),(21,1058472920454709362),(22,120409409429628),(23,614087780653208764309130387489),(25,8265127738903993745441),(28,139104932528309),(29,1085496717980836020),(30,9187577556224219463794),(31,86446239720617418101612566),(32,119861197521010),(33,118211527262241),(34,309515236545769524621889232925),(38,542278793642921171429886263318),(39,103367400792108542871592982),(41,139098825392161),(42,1040445326933483655),(43,1135039612953886925),(45,8265082710607321956496),(46,8302016736099592044701),(47,321026965525019457111936381779941646952060755439140870),(48,1139531115134173217),(50,936862535705043083),(51,118211393142935),(52,132506990543021),(53,1085496716705767610),(56,9298280541413661278323),(57,58337017197027276717432967),(58,2312449737668424247267662166745110),(59,1450127),(61,70728027169676516144496746),(66,1121514519010951282),(67,76472490911239252718280849),(69,123709756219537),(70,16980385825),(71,1414190210337841178),(73,15503909071),(74,1139543212648005808),(75,29319698144468330805977110),(76,767549120744280908782603853851),(77,139104932995150),(78,864793393640996897),(79,63473070155292609173970966),(80,8892389116448727556210),(81,8670902065325511237647),(82,8634112159971267207218),(83,12987070831177098764368),(84,8338914727845095194738),(90,981886983817388059),(91,563012083009585200),(92,1572918),(93,563012083009781840),(95,114359813668897),(96,9187577553474702426318),(98,297135834677144667480542953496),(100,8560329705974331482318),(101,309514329630138465305336471574),(102,9335151511563211866289),(103,13355924648407215857675),(106,309521584144435491191459741730),(107,71032915284528045936205938),(109,74960485185573317101117537),(110,5801351041031837422476843853021215),(111,13208990287238907355206),(114,13208332681419567013961),(115,1121520566727778418),(117,14363025563),(118,950361788171845811),(120,35063091916325800731099158),(121,371),(124,123709488054305),(126,122404993754203550075928582),(130,12618117929805699014681),(133,139104395567159),(137,76171514199766512648708300),(138,827016490278177953289029214287),(140,47834259308566),(141,864793390754529306),(143,1139547611097473138),(144,1121498023584948377),(145,1062178850905948235338357096462),(146,16174932113),(147,968389382498607239),(148,1058472921126355058),(151,9187564032779678744752),(153,136905372786865),(154,63779392602162),(156,856757880895007686586643243027),(157,8707921672962785788108),(160,14026547232),(164,1139543212648112304),(166,30226724568576032986357789),(169,9150643533480057020530),(171,1349331213576606419231832020547063060069867543),(173,76473745650164371492618354),(174,7505377983404543734616880419979314),(175,940939013525403965817992208413),(178,56826413324833400894414988),(182,5030631863956759284345368887574599),(183,247603725516224686323537100806),(184,1711436583045398573),(185,97318524297328),(186,581898015011997952938223976583),(187,16174686353),(188,187),(190,9298240006262598221958),(191,139103321661585),(192,9335137998015349252265),(193,62870636581025026764054663),(196,8670879544034477555811),(197,626472924403049035413115551896),(199,9335106470618532020431),(202,16926990841650492131721238),(203,1288047087694594062),(204,1288047087694561294),(205,1288046537603203086),(206,1135012671697158205),(207,1008911880251703329),(208,68727060914236),(209,8486367028263948730410),(210,136904701190297),(211,2332724719933924086383570313297926),(213,864778000075464737),(214,596756922334663842718372937863),(215,54),(216,864778000075456545),(219,1121520566324584562),(220,9187564043225441599641),(221,9150593972435423985696),(222,1523770),(223,75264155635162102235725938),(224,127008761258150),(225,132506251952285),(226,119860593516682),(228,1040445326866129038),(229,88521223381088),(231,869295894763380881),(232,15100780689),(234,869298093518168209),(236,8523382168583935721586),(237,5903647235703502340231),(239,1013415480080408604),(240,1058456975187476648),(243,203417369329699),(246,104579721240502737018953754),(247,98416089710726),(248,8523328116583991533599),(249,14905419600110310195234),(250,95117554827398),(251,74962293205176722878677106),(252,470970902724739800220033610110802264735750),(253,463918595677175822),(254,981890284365537307),(255,194621209362531),(259,1121523315976560841),(260,1324114368224616454),(261,9187537021625127215218),(262,76473265746556739791331473),(263,6107578394),(264,76473708761182573486997692),(265,1612415116274950179),(266,1008903634921177121),(267,9187523489386238115992),(269,1139547607003398258),(270,1058459725644046478),(273,1085494517279613073),(275,1612345298024603689),(276,1966192),(277,8892398125847945208020),(278,869298094524858513),(280,1035947775492735176),(281,1292599620019085344),(282,58830449360938),(283,563013732679901244),(284,115461137539186),(285,1085496717980852429),(289,105563720712225),(290,1819512526527094794),(291,15772000427),(292,8523382166934332252302),(293,1058466322915647630),(294,1585329197751205905),(296,104576326593708772664172570),(297,421969577030705656456758333513648002187274),(298,9335174029561348718773),(299,4746653355892999837050313785360439),(300,1058470171138973835),(302,14698479773),(303,13208413748962376736809),(305,1121525515335147634),(306,132506251927705),(308,12618036865563303231567),(311,104576326557677776622018591),(312,118207768846450),(313,113812742193227),(314,1121528813870252205),(315,126034796857414182844719159),(316,7084387493898434871322),(317,1117027411185533085),(318,14942407690241203429452),(322,108207716328598167253434438),(324,1400975),(329,193520556769312),(330,30225064172449968842620944),(332,1098996516981465202),(333,1787947744971800582),(336,1823976541990764550),(339,1841990940500246534),(342,1805998431794724936),(343,1824012830304206920),(344,1747451636638908488),(345,145657469609199642671983077534381105168402),(346,190221619118106),(347,15052993577442018517068),(348,1035946126091075698),(352,10551929453568162258958),(354,11585118260681968443421),(355,563012082338488352),(356,96768433111182),(357,99517816004722),(358,1837523629186318408),(360,1769933346462318598),(362,9187528014428556943513),(364,74962256293718162583183475),(365,463919145969901590),(366,1040445877025063113),(372,68727597850732),(373,7707625170669437038700102599409736),(374,1666451723256750181),(377,36272091640008665385730100),(378,3408064),(379,116009685147786),(382,53199119357155448965939336),(383,11437499272096421175334),(384,55497419007053436558229603100800909382),(387,1008911879848075295),(388,15089702383366206349318),(389,517946396431958042),(390,465561775529117575924051373723523234783266),(391,28723617905),(392,129207784661197),(394,1010262439420710375717817466898),(395,1585320400450592800),(399,7932820613957418115208),(400,247605237042488134778759692312),(403,3357573164031870754841),(404,7416298266895443984529),(405,14351814606019314769930),(407,66526963695648),(410,1008905284121591904),(412,1058466322848489614),(413,68727262290027),(414,14351832620417824284678),(415,3514711),(416,3449203),(424,940939013525403961419945697309),(425,32989308665882),(426,247617025176164644919093821456),(427,11437373169657520209951),(428,23575307942155871548686342),(429,75264524660120517112094834),(431,1062978720179503218),(432,1085466478256726191),(436,517973337956999210),(438,4612194984015663063088),(440,32989308600346),(446,193520556769360),(455,409860003831472142),(457,9187564043226246914162),(458,12322933991431280402446),(460,113813212414094),(462,9298240006267967594703),(466,936862535235526801),(469,262473514573395310948597170186),(470,2028466291749516060052333485178886),(471,194621209395299),(472,1711436585998639164),(473,916146359718113035517862764594),(474,1058460275534078091),(483,1040455772226838663),(486,109412398870107956041179215),(487,1585333595798167584),(488,136905372598441),(489,32342123342444151158824991),(493,968379483269816458),(501,517972787932479526),(506,4243215057748501389391),(509,129207784562827),(512,1008911880251736097),(513,1540278906820018198),(519,1711436585125765149),(525,123708950913169),(527,1058466322848080019),(538,1139547610090717298),(541,1121524415823773900),(544,1630361895557537869),(547,1585320401054589005),(548,9187564043225575850098),(553,1558295504352788506),(560,1504246261309063238),(561,126458267345102),(563,9187564043223227007144),(564,10552501410720838311962),(567,9150670557278186627245),(574,9187446934790850691186),(575,13577366650333038239821),(576,2454456318477612327347872306774022),(577,118211392749703),(578,9187564043225106022514),(590,86441553675610017862246425),(595,34759975013187609233186838),(596,123709286916241),(597,132505379938449),(599,17594266599438),(603,98416425255046),(604,1080981022584717456),(614,12470404365078758055954),(615,931043344219167655751412547668),(619,1121520566325100658),(621,117112149532786),(622,120410953375858),(625,120410684416114),(632,864777995981119515),(633,83566574952471),(634,30790016974870),(636,1139547610560651483),(640,9187577554025263587538),(641,1085494518957334697),(645,9298275992726473170974),(646,65894058092349051997650976),(647,413),(649,432),(650,420),(653,136901345615986),(655,416),(664,563016481592795165),(666,123158188392481),(670,8670987648569691291822),(674,428),(675,113812741693455),(676,139103993348269),(677,32438948806682),(687,117651435413527),(691,17594266632214),(700,1080977173152276561),(703,12618009843415447429145),(704,1558304301049831450),(705,10551974491763392094230),(706,9335174026810422042738),(707,9187537018878160076914),(711,1139547610426384498),(714,53332220182560),(715,63779392733266),(716,6510215200),(717,12987052816778052313120),(718,13577366650333239771216),(722,10551929453568162258970),(724,118211795427475),(725,129208120270962),(726,15705358563),(727,15436898419),(728,15705333875),(730,297137347494716228791800496162),(734,76171477279255118197964914),(740,1139547610560651489),(742,8043618185727237677083),(744,827030392371196752716760342545),(749,8634058116775201751119),(751,86441553801713007995387935),(754,544999334170386520),(759,1121528813870227632),(761,9150422813659485626426),(763,1085491219147604110),(765,1085495067438080145),(770,15101132957),(774,4612194984015260409915),(775,1058472919313989746),(783,13429788193594314203180),(789,1135044011469906035),(791,1558295504352665631),(792,17115838926879030924528188660329398278),(796,1017933926738837618),(797,307042983687456028022492430370),(803,8670987641972487217325),(804,124258908258418),(806,1121528812594897041),(808,8302021227051413110817),(809,9298244509318241452204),(812,132506251952273),(813,105563720744993),(814,864790096381337745),(815,1657386792527921232),(816,1657386792527921200),(817,1058459725644292241),(818,68727597850684),(819,136903493329049),(829,134154512908402),(831,1693419988130136120),(832,1693419988130267224),(834,208915598835820),(836,208915598770236),(837,1711436585663037500),(838,1049465171444646094),(839,208915598835772),(840,10551803352778528759833),(841,136905641074802),(850,28455182449),(852,1135044010866016371),(853,921139219441970303187357696050),(854,6510280736),(855,124259512524914),(856,9298276030116244635762),(857,29319698112917294823981078),(858,396364600662482975),(859,981902930495455347),(863,12886179873),(867,1044962122311000233),(870,1058473471284658290),(874,563012083009732650),(875,124259109585010),(877,1121530463808970936),(881,1135044011470151795),(883,70730646814520904912887867),(884,1040451375120064627),(885,1135044009322422387),(888,981902930159935603),(894,3579078225698459222047),(895,436899196801646618),(896,1139547610090455154),(897,71032952232058840738758770),(899,13577348635934797389872),(900,66526963753040),(901,1139534962686836850),(903,8486466158039661658246),(906,14315123789751604543522),(909,15089887040847405711394),(910,1008893188151312417),(911,3449143),(912,224308023345251),(913,3514655),(914,3547451),(917,120410952876146),(918,139104932528242),(920,1139543211574272176),(924,9335174026812368273522),(925,517946946456313882),(926,297135834677144667480610062360),(928,626472622171607639805522198643),(930,14794739135668052885538),(931,66527433523256),(932,1017933924591100018),(933,409860003831472150),(935,8302003222002040750194),(937,9298280541963685331113),(938,569518312461471699435135221875),(939,9335174026808475754610),(940,563012631691485213),(941,63228026216474),(942,8043744285425212391538),(943,616562451916671906465533198450),(944,193),(945,139104932921458),(947,17044175241230),(949,3547447),(952,623997044324487282061497999474),(953,3416379),(956,1139547611030405333),(959,6789122481387425939603),(960,139104932405362),(961,896338109720951423425949032490),(963,517946396499173398),(966,3285347),(968,127008761233447),(970,104580717454789901032243226),(971,8633787881006215995425),(973,10551893411576601034759),(974,10551893412126692392977),(975,1490998),(976,3514703),(977,104576326557677773400432651),(979,1013396238089986185),(981,3318099),(984,123708950945945),(985,13651113095330338922551),(988,3514715),(999,159),(1003,1053922586415644778),(1004,1666447868322136114),(1007,111829881547431942942285874),(1009,10551893412126692425745),(1012,1450155),(1014,284753715308032908034016755734),(1016,183),(1018,3416427),(1021,8855446075510126411918),(1040,1121528813870399654),(1046,123708950970525),(1047,12766200846879038234650),(1053,1294366),(1054,1585329197751590944),(1057,837771247731761298),(1061,10551947470165694996502),(1062,12617969311018801094687),(1064,16174686381),(1068,1008911880251637793),(1069,6862891436128740794384),(1077,1053941280395296874),(1078,9187564045425672847533),(1086,62871780292669494613074056),(1089,7600896314770914394139),(1101,1135012667334762611),(1104,1139543212648308912),(1107,16174686377),(1108,1139543211574435985),(1109,284752505349182113926925770781),(1120,1558298803491651610),(1125,1053968769527734371),(1130,13577312604388730871887),(1134,4766925871952262943298156806602913),(1138,138555177107571),(1139,105565197271208),(1142,1753174),(1148,127008760971335),(1169,1558295503815794719),(1193,8043744286519219970071),(1194,1085495068646342832),(1224,12322934001327489499206),(1225,196819561537571),(1234,2028466291749516073564784185065478),(1235,3449209),(1236,8264979067335235330075),(1242,9150666051479267770566),(1249,13577366650333239574576),(1251,62128917250127),(1253,1121530463741853896),(1255,116562259992721),(1256,3547423),(1260,932355637073027214),(1265,1013423728900579470),(1270,1085496717980590253),(1272,105561438552154),(1276,1139543212648317130),(1282,3481935),(1284,9335174030106943537182),(1285,1558295504352436253),(1287,1121528813467541680),(1288,981871590654828571),(1291,105562915291270),(1293,123709756678351),(1295,139103322103968),(1296,98967590600871),(1298,16980385992),(1312,16980336840),(1313,9298244509318174744777),(1314,3416445),(1319,1572894),(1323,1121528814205984944),(1325,111225787599529900205940815),(1326,1139544862318485692),(1327,3416411),(1332,1139547611097473208),(1343,72845418363038630533013646),(1345,13208413754460270542886),(1348,8633787858466026315806),(1355,3481969),(1359,1035945575865385031),(1360,1139531116678103247),(1366,139104932503705),(1369,1058466322848104590),(1375,3416435),(1376,1058466322848465038),(1378,1139543212648317098),(1379,9298240006267967209642),(1380,8671005660219421368459),(1386,26599578080272879938953242),(1388,11585073225236054728730),(1390,124806650757288),(1393,1058466323049865370),(1394,13872496542763753201720),(1397,1573023),(1400,118211393167510),(1403,118211393192086),(1406,3449191),(1409,968390482010407111),(1410,15101288648),(1415,1058466322915647686),(1420,9150670557827942711496),(1422,71032878391039350506381512),(1423,1040418382992457758),(1425,10551929440923711389721),(1429,11437499272096421175318),(1432,136905372278937),(1433,563003285842837578),(1438,1135039612953886928),(1440,13356005721448725102666),(1443,1121528813870252208),(1455,968367938397724810),(1460,1139539913509298381),(1462,12322888959833724805134),(1463,26296202859679909463449626),(1465,13577366650333038387277),(1466,1058470171944280203),(1468,1040455772629491847),(1471,123617129618052973334986786),(1472,114363102445583),(1488,1085496717511073962),(1490,136905372786872),(1493,123705796829329),(1494,136905372786805),(1500,113813010128967),(1507,792729752825872427),(1508,1666466566462398514),(1509,71335294263840300300902575),(1511,13208413754460270772294),(1514,136904701657257),(1516,100949475365906288218857486),(1519,1139543212648169648),(1522,136905574195431),(1523,129206173704365),(1526,1085494518957662409),(1534,7711644334306893152404),(1536,76473745650164370754699433),(1537,1121528812259319953),(1545,9187500967539139477657),(1548,1085494517749383337),(1550,1135039063265132746),(1552,76171182131347190535807180),(1562,111829881506892948957519927),(1563,70728027219221609805037674),(1564,9187343341552718413977),(1567,14429634643),(1568,16711614581),(1570,98967926169768),(1582,9334917296340881178781),(1583,284753715345052498618726211606),(1586,56825306493165181198278796),(1587,16980181149),(1602,8486488680436583743688),(1606,1049465170840576134),(1611,8707921672962785788105),(1612,1135039063265132619),(1614,14430126103),(1620,1121523315976626377),(1622,118210789040281),(1624,132506990485703),(1626,132506990485680),(1630,136904768422005),(1638,1085496717980950733),(1644,14429085719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc43e831f142d 0x6a407c8401005e 0x10c05f80050ec2 0x1d8405f81ab0f9e) (w 0x90a017c0430f9e 0x1dfa031c7cf0ec2 0x18642158a1716be 0xba431186170276)) (q (w 0x140d48ae50632 0x209420085af00c6 0xbc49980070a1e 0x1d8407c893b0d32) (w 0x325c58c406f8f9e 0x16bc021806f126e 0xbc49e82e90c46 0x1be3b080071276))) (q (q (w 0x168c34182bf035d 0x1a6417a8abf126a 0x24f403787611276 0x1be3b089151266) (w 0x1a6c05fc71b0599 0xafc12f86830d3a 0xf041e28cad0f3e 0x168c3138629179e)) (q (w 0x145457e85d91326 0x21c50b413d8b6e 0x6a430b813b0856 0x1d8442c8401000a) (w 0x104c09e8608810f 0x2354497413b8b46 0x4ec49a80870c46 0x24ec49685af0bb2)))) (q (q (q (w 0x2afc3fa850f100a 0x1bc494893305ea 0x18c07c8761122a 0x24dc00387cf005e) (w 0x3e403780290ec2 0x1c01780410f9e 0x24dc34b833a805f 0x319c53f893d1396)) (q (w 0x24d401a80370016 0x6a404483b510fa 0x2e42c8401033e 0x146c0058271142d) (w 0x167c0cf80050082 0x32031c7610352 0x16a409f864d0662 0x44a006c11701de))) (q (q (w 0xed400580650cce 0x1c4601800d142e 0x100400286f118ce 0x6a42cf819f10b2) (w 0x1e7a005c0630ec2 0x3ec08e83190f0e 0xc7c64687550dc2 0x8c423180370d6e)) (q (w 0x100400280630016 0x6a42cf819f10b2 0x10c48a80070ec2 0x1601787610f9e) (w 0x1c8c25e8c9d0335 0x12042a2820f0102 0x232449788a51276 0x186a005c7611262))))) (q (q (q (q (w 0x146420586230b8e 0x12f449a82b50cbe 0x183411e87b9100a 0xc2c2a2850f041e) (w 0x23942eb82d50f3e 0x2c37189370af2 0x24f4452892f03fa 0x100402086e918ce)) (q (w 0x24a4003892d122a 0x14049876101f2 0x197400d40058f9e 0x1f3c0028242800f) (w 0x167a002c1790ec2 0x99c344400b80ba 0x354157866103e6 0x1c22006c6a316e6))) (q (q (w 0xc6c340800d091e 0x29144028825063a 0x14ac28f850f0e8e 0xbe0778144801b) (w 0x50c012807b0255 0x141c280bd005e 0x21ac19982ab006a 0x6a449a837706e6)) (q (w 0x940c28144804b 0xddc4358333006a 0x9649a81a906e6 0x1b4435832d0459) (w 0x24d401281d50352 0x4fc61b812a805f 0x31940e7838500e6 0x6a40e7886b01ea)))) (q (q (q (w 0x24d401281d5000a 0x1643eb4035805e 0x19ea021c0c30306 0x247c42181111656) (w 0x243c0b18169116a 0x76c17e40598632 0x1a5c02c87d70062 0x1f2c3b589a70cfe)) (q (w 0x10c23d837d0fa6 0xe140d48c6501d6 0x261c2958319005e 0xa9400288ed066e) (w 0x75401a832d10d6 0x2612018c935004a 0x273c2558949138e 0xc407b8137018e))) (q (q (w 0x261c435852b054a 0x6a401a8337065a 0x940ea800511da 0x9ea018c02f126a) (w 0xcb43f6867b0652 0xe144878319066e 0x4fc632814701d6 0x38c45a89690222)) (q (w 0x247c0b0816701d2 0xc4077816518ca 0x23b40d48025005e 0x24d41c2890f000a) (w 0xbe1c488b4804b 0x24d4012887b0366 0x218c0da802e804b 0x24d2012c935004a)))))) (q (q (q (q (q (w 0x9601287970712 0xbe2b38cd9041d 0x55a018c2a10489 0x143c3e3874b062e) (w 0xd9c0b882ac806b 0x10e191873d0ede 0x10c16f82e10d1d 0x1a7c29280f08087)) (q (w 0x5418240598982 0x18e040830880bb 0x6fc032c3bb03b1 0x1be15f830480db) (w 0x24b2038c4f90ec5 0x24ba039c1fd0eb6 0x1c84072407b81b6 0x2d1a043c9a5054e))) (q (q (w 0x1d42044c93702e6 0x246a05ec2090542 0x2592061c2bf098a 0x5543b340c79352) (w 0x8243a682d100fe 0xafc5958305063a 0x17ea06ac5130ed6 0x44403740db8bd6)) (q (w 0x38e0888c5e80df 0xadc084810f054d 0x39635680170dfe 0x173407287a3071d) (w 0x15143dc890b1202 0x131428f8abf03ce 0x169400b80c681cb 0xbb40f380e50222)))) (q (q (q (w 0x151428f8723157e 0x221a00bc8ed098a 0x230c4858901029a 0x159c0888953121a) (w 0x1ab2063c0b511da 0x8cc2ef40e58a56 0x24c42ec800c81d3 0x1e7a075c9371192)) (q (w 0x17d430240ef8222 0x166422d82b481e3 0x1514391819701eb 0xbd452f81fd125e) (w 0x230422d870881ef 0x1e7c0888767125e 0x24ec17a8a5f02b2 0x6c1c8800511da))) (q (q (w 0x3de49680f7122a 0x13ca07cc19d0761 0xe44481850d02fe 0x115c0c6874b0036) (w 0x167a084c91501ee 0x13cc259819d0396 0xe44481850d04f2 0x564084874b0036)) (q (w 0x164422b818d122a 0x1964013410981ee 0x63408481178352 0x564417410981ee) (w 0x4a417a8a5f122a 0x3de49680f70212 0x3ec088802b11d9 0x47604988ec8213))))) (q (q (q (q (w 0x177c44487b10be5 0x13143cf8a0b109a 0x24a404988ed002e 0x151452f8723067e) (w 0x3dc2dd87f105ea 0x4ae07b8928802f 0x15bc633801d0041 0x7dc165870a8043)) (q (w 0x27b412c8b790eba 0x4de04985ab0302 0x24c010818f018d 0x1fc40c68397026e) (w 0x31a09bc0170256 0x24c09b84a10042 0x4aa010c12b0fe2 0xa2c23b40c78126))) (q (q (w 0xd8460c41378c1e 0x136c36b81530eba 0x27b409b83d9077e 0x2de412c81f70476) (w 0x140c3ae41378b56 0x4dc00e84db02a6 0x27b412c8b7903ee 0x3a449741378b56)) (q (w 0x222a074c9031276 0x297c52283510c0a 0x24d42ef87370ee6 0x3a45218903127a) (w 0x24543f888ed0042 0x5c09580c7026e 0x24a200bc92d0036 0x63401380f7024a)))) (q (q (q (w 0xcac38a4017802e 0xd429c86ac8043 0xd62438598804f 0x672063c7b10361) (w 0x24bc0bf86e90c0a 0x444013887111da 0x27444818279093a 0x144c3a587f10a1a)) (q (w 0x24c4464818d1252 0x9e48a81fd125a 0x3a63a581110239 0x2dbc39b86cb04ed) (w 0x24c47680e30bbe 0x9c3f88903057e 0x9e48a81fd125a 0x9c002875b11d9))) (q (q (w 0x9e49681fd1276 0x1d2c3dc8109105d 0x24a43f889030a8a 0x24540fe892d004e) (w 0x1fc4074890281c7 0x38e496891501c6 0x1f1c243852b06f9 0x3a600288ed0a1e)) (q (w 0x1f7449e81ff0799 0x20403f82a70ada 0x24d43ca84130246 0x4e4074892f0252) (w 0x274419f87b90fea 0x24a4289854505ea 0x9c0c6865b0b76 0x24dc0fe892d1192))))))) (q (q (q (q (q (q (w 0x14476893b002e 0x27644da40e981c6 0x4443b381f100f2 0x24bc29587f10f3e) (w 0x63409485ab10b2 0x24ec00b81fd004e 0x3a4071800511da 0x11dc23d837c804f)) (q (w 0x4443b381f100f2 0x24bc29587f10f3e 0x14476850f0f8e 0x2b405b893c81ef) (w 0x6a442e8a1f015e 0xf040828870815b 0x1e405689e30836 0x1fc43cf81110ece))) (q (q (w 0x24d42a2833f01ee 0x24ec49b80e9004e 0x38c00288ed03fa 0x1cc404a4017802e) (w 0x27443d085d0804f 0xada056c5130a8a 0x2043e38309062e 0x12bc04b850f0ace)) (q (w 0x1e425e8008815f 0x38e07288ec8013 0x15400d40e98126 0x187413f8cb480ab) (w 0x4d207bc63d1482 0x9741ee8519097a 0x24f434c80451116 0xafc49888c901ee)))) (q (q (q (w 0x24ec00b89151206 0x24ec00d87f101c6 0x137c50b40f7925e 0x38c1ed81ad0a3a) (w 0x109c21987f100f6 0x24ec00b818d01ee 0x3bc04b407b925e 0x284476852b0fe2)) (q (w 0x24bc49d801700f6 0xcbc49d407b9252 0x1ee03d892f0af2 0x51c3598bb915a9) (w 0x23b42958111009a 0x24ec3f889030126 0x5c03d842d125e 0x7041418954809b))) (q (q (w 0x1ee58285530bda 0xe5a050c5ab0d5d 0xb7203dc5ab00f6 0x3de2168b051436) (w 0x15642ab80f913e1 0x20d407cc5910a82 0x24ec00b804d0a1e 0x2dd41e38a16820b)) (q (w 0x138c08c801b02da 0x23b42ab85bd097a 0x2a4050807b0212 0x4142d587f11206) (w 0x3dc0c68017009a 0x11c2026c017009a 0x97403dc3d9093e 0x2dd450b4105885a))))) (q (q (q (q (w 0x8ac36683e10036 0x138c2a6835f183a 0x9742ae85630b7a 0x63400b85ab0802) (w 0x15643284119809a 0xf2c26480d4823b 0x35608886b5109a 0x151419f87f10f3e)) (q (w 0x245446485bb1252 0x14476892f0a56 0x5c082804d1276 0x6340268859013a) (w 0x156404e41058232 0x41400b804d031a 0x41608880ae809b 0x24f2056c4890159))) (q (q (w 0x974520888b0a62 0x24541e788ed17da 0xb3429982928233 0x5a095c3170b36) (w 0x143c3e385b10232 0x24da08cc04d1276 0x24a44978119107a 0x35208cc50f0f8e)) (q (w 0x144768545067e 0x14476852b035e 0x24ec49789290232 0x3562dd88c9122a) (w 0xb0423d81f11701 0x24c47681bb0a56 0x24ec06a851313a2 0x4663f88903125e)))) (q (q (q (w 0x63408c812510b1 0x1e44037411981aa 0x1dac3f8890303e2 0xb6447685130a56) (w 0x245449d892f0232 0x35602685b101aa 0x23b208cc2231481 0x4340cc41378e56)) (q (w 0x46608c83968277 0x18e25780630acd 0x18c0868107054d 0x33c09ec12b00c7) (w 0x24c446480a90b42 0x1fd44818935122a 0x143c3e3892905ea 0x14ac0888096827f))) (q (q (w 0x24a4481813f11da 0x8041a58304812f 0x174c2d08123046a 0x17b4358845908ba) (w 0x1f1c12e855d06fa 0x44428a871f0a1e 0x151419f884d097a 0x245408c86b50782)) (q (w 0x21642008929126a 0x14476852b1206 0x3540c687f1012e 0x24ec4978017009a) (w 0x4644e389368233 0x25c00288ed0a56 0x24ec00b80d51252 0x25e3f8892f009a)))))) (q (q (q (q (q (w 0x25c49780e91275 0x3a4030801681d3 0x1b243424061831a 0x18449e8625001a) (w 0x12f404f8125126e 0x151441a833f109a 0x24c446480d50a1e 0x216404b804d126a)) (q (w 0x24ec497852b031a 0x3a400288ed0222 0x2c12006c7f11206 0x3400b85571486) (w 0x75c42e4061809a 0x52c34887e310e2 0x103c445409783be 0x27e49e8625122a))) (q (q (w 0x18449b85570ab2 0x5c49a850f106a 0x922006c00d009a 0xf2c19e40178122) (w 0x1f41ca87150ece 0x270c42e82250522 0x44423d84a90176 0x281454b89311192)) (q (w 0x11ec19740618d4a 0x3565e3801a80fb 0x1c52074c3a50035 0x18b43054119867a) (w 0x11dc0e24123847e 0xa042ab84ad1962 0x93c31e88a10422 0x5162798b2a827f)))) (q (q (q (w 0x2520a6c42315ed 0x317204acac504fe 0x52c013888b053e 0x2541b1837103fa) (w 0x1d04562846f047a 0x9e00689150b5e 0x9842b380210641 0x18241b480510692)) (q (w 0xb7c28a8afd044e 0x2563f886e68043 0x9c48a86ad0d96 0x53e006893d1276) (w 0xdc40a9c55703f9 0x27e411e813f06c6 0x342d78741158a 0x3fc07e413f922a))) (q (q (w 0xd24130856703e6 0x18241b4802100a2 0xb7c28a8afd044e 0x10fc49189f08043) (w 0xb7c010826b0c76 0x15143dc89311192 0x2bf411382f50fea 0xaf415940218a2a)) (q (w 0x54c2b3835301a2 0x232c49a82270042 0x23240a7892f027e 0x24f449989151262) (w 0x3428a8afd0cae 0x3462b1888a8043 0x245407ec1fd0296 0x14cc15787fe81ff))))) (q (q (q (q (w 0x1ab422083f70c3e 0xcac595413f8b32 0x14cc15887f11206 0x1664356844107ee) (w 0x145438f89311192 0x1fd43048051122a 0x232c499836905ea 0x3f40474051926a)) (q (w 0x24c4028813f122a 0x144c39286571276 0x232c01082f50fea 0x24f40138935001a) (w 0x155c2ed89288043 0xd240cb80790bee 0x24cc30483690816 0xbd43fa85450e46))) (q (q (w 0x1e0a028c9351196 0x248c20586070bee 0x65c03c89f10a82 0x1c8c48a805101fe) (w 0xbd43fa85450f72 0x24f40138935001a 0x46a013c021125e 0x84497802702a6)) (q (w 0xe3c4964021927a 0x1f423b8b0f00f2 0x2bf449d82850782 0x9e494892f0a2a) (w 0x7f455980910a79 0x248c4964051828e 0x1e423a824b0816 0x124442e8051032e)))) (q (q (q (w 0x176448a865f08f6 0x7f4128854a80a3 0x102c216823d125a 0x1ee448a86170c32) (w 0x188c028407d8a8a 0x20f4494802700fa 0x24dc48a85af125e 0x20143e389331276)) (q (w 0x15143dc87230a1e 0x240a013c00d0042 0x21740bf839109e6 0x159c0cb80b10036) (w 0x222a028c5450e46 0x54c028408f8ab2 0x24dc2ec87070cbe 0x143c40289331276))) (q (q (w 0x24f4013800d0042 0x10fc0d383aa80a3 0x248c1f884c30096 0x23244f88a25041e) (w 0x15143dc893d1262 0x159c0cb80130b22 0x180c013805102a6 0x1514391893d122a)) (q (w 0x14641e8928804f 0x29414686970199 0x245411e83450036 0x9cc0d140cd86c6) (w 0x33408d40fd80f2 0x143c3e3805101fa 0x170410082850782 0x2bf449989370bb2)))))))) (q (q (q (q (q (q (q (w 0x3fc0cb80790a2a 0x1c8c49e88cb126a 0xa3c06a40cd8a8a 0x24a206ac70706d2) (w 0x15143dc811b8b02 0x4fe496893501fe 0x9bc1cc8af711d9 0x24b409f80fd0c0e)) (q (w 0x159c07d83c10f72 0x3fc0cb807901aa 0x170410085450e46 0x232c28a8afd0bb2) (w 0x2454499850f100a 0x3344978557126a 0x2bf401388cb050a 0x24f401089370a2a))) (q (q (w 0x1992010c00d1276 0xd0434c8683068e 0x18c05c40278a2a 0x1f449480638256) (w 0x55401382e90c46 0x245449888c90b5e 0x143c3e380211276 0xafc05c4027801a)) (q (w 0xd0434c89150d06 0xb0c15340cd8a2a 0x24a42a5812b00fe 0x188c30c807d047a) (w 0x65c00980cd05d2 0x23242d780270ace 0x24ec01089151262 0x1514391850f0f8e)))) (q (q (q (w 0x3e40fe4027801a 0x143c41a893b00fb 0x14345788604819b 0x21c459188ed03a2) (w 0x24b40af888b04ca 0x143c41a8915031a 0x3ec28987250f72 0x3e42a287230ace)) (q (w 0x84013892f019a 0x9e28788351276 0x18cc1668b7f0171 0xba45b985330a72) (w 0x176440289311192 0x1794287882515ca 0x1a640068933126e 0x1f2066c93b0042))) (q (q (w 0x1f6497850f106a 0x50c3d3882d0a19 0x24b40af888b0396 0x143c41a8915031a) (w 0x24bc28987250f72 0x3562b380fb0a8a 0x3e63f1808b10b9 0x125412540fd9252)) (q (w 0x21c406a80fd1842 0x159c0cb813100f2 0xc64066892f00fa 0x9c49b85e515ca) (w 0x1a6437289330b5e 0x143c412893b0042 0x25400685450e46 0x245449d80210d32))))) (q (q (q (q (w 0x2c0c2904021801a 0x49c0f78638804f 0x1f63a4800309ba 0x2563a7814d08e9) (w 0x240a04cc0990b49 0x1ee407a40cd8abe 0x356494838f0a8a 0x240c2cf809709e5)) (q (w 0x12cc00d87230722 0x24a4286874b0a8a 0x25e4968915031a 0x17dc07ac40b0569) (w 0x49e01788ec81fb 0x7f4496893b01ca 0x23b2098c92f0257 0xe4448181110082))) (q (q (w 0x2454496874b0036 0x25447640418042 0x1043f889030222 0xe3c07d80790262) (w 0x24b448a80210e96 0x2563f880cc8083 0x24b449a81fd0235 0x2892066c5450f72)) (q (w 0x25604a80fb15e2 0x1c1c05881d110b9 0xd4431280bb1116 0x24dc2ec8095127a) (w 0x4ac49780cd01fa 0x201441a87b90e4a 0x143c2a2851300f2 0x10449a874b071e)))) (q (q (q (w 0x24ec48a892d03fa 0x18a020c00d1266 0x245449888c902aa 0x240a031c50f0f8e) (w 0x6c03f8391027a 0x1f1c3918063032e 0x24c4464850f0a8a 0x24bc031c93b122a)) (q (w 0xd449440959252 0xa6450b4035926e 0xc0ba84fd0e1e 0x2c600c8ab3085a) (w 0x2c400e89cf0ff5 0x640c6842d0496 0x3401080950033 0x52c047401d8082))) (q (q (w 0x13ca058c915012b 0xe4442e89030116 0x2c42b3801b0fc6 0x3f62a287231252) (w 0x1cac47687f101dd 0x84058856701f6 0x2a200ec01d0082 0x24a4071807d80fa)) (q (w 0x84020893b00c6 0x18e00e800d0b5a 0x3e2071c7f10151 0x1d40818871012a) (w 0x232449480e311da 0x1c8c2a08933122a 0x25449740e38a8a 0x3e42d280b881f3)))))) (q (q (q (q (q (w 0x24bc071807d11da 0x16b42a2872300c6 0x8448a8041003a 0x43c0fc401d801a) (w 0x1c8c1fa8139009e 0x862a287b9067e 0x1fc16d852f0759 0x114c0fd81930102)) (q (w 0x133a020c00511da 0xad425f840d04fa 0x1ee42878825041e 0x1e3440e87db0a8a) (w 0x622027c00511da 0x11d41e08bcf0122 0x54541406388e2 0x14bc282819b075a))) (q (q (w 0x21c5b6407d8a0e 0xb6c20a8193021e 0x1ee43d082130b02 0x131c28a8afd0a8a) (w 0x45a043c00511da 0x13c1d74091831a 0x13e2a287b90b02 0x11fc20a807d010d)) (q (w 0x143c402800511da 0x2bf42ec89930e46 0x1ee415a820f0a2a 0xa9c18a407d8a8a) (w 0x1e6c201807f01b2 0x1fe19f87230336 0x111c13480870081 0x14476852b0042)))) (q (q (q (w 0x1ee419f850f0f8e 0x7b438440418a8a 0x1d9c35a80790782 0x24a43f889030222) (w 0x7f42a287b90082 0x24cc49888c9125a 0x24ec497852b001a 0x10600e800511da)) (q (w 0x24bc29586b5035d 0x1454f88ed1276 0x3a203cc01d001a 0x3ac0164087894a) (w 0x27435a83c1010e 0x14ac0c688591266 0x14476893b125e 0x1e43f889030082))) (q (q (w 0x13a016c00d003a 0x24dc14285d900fa 0x8428a809115fa 0x2324476892d03fa) (w 0xb4499893b1262 0x740028a9f1252 0x7404e8559001a 0x272010c02d031a)) (q (w 0xb4010818d018e 0x3d40314041803a 0x8402084a31592 0x145457e85450f72) (w 0x24ec0488937000a 0x24b4016893303fa 0x1982020c00d003a 0x24f42ce86250166))))) (q (q (q (q (w 0x13e0d4885d143e 0xfc425f841106a9 0x1644302820f056a 0x24f42ce85450f72) (w 0x24d402780ab0ada 0x24449b85d90082 0x24b40fe850f100a 0x24ec498800511da)) (q (w 0x24cc0c6801d013a 0x8422b802d001a 0x7404e802d0ab2 0x17ac3b1401d831a) (w 0xb61e884848043 0x11f2020c0810275 0x19cc33a863f0bea 0x2e92027c2a30956))) (q (q (w 0xee403240638632 0x1e64548bde80cb 0x140203ecca91481 0x1a0c3438697097a) (w 0x13f428040878b42 0x10ec354409189a6 0x1b5447040918122 0x2ce0f281e911b6)) (q (w 0x13742f58057037d 0x2a42d5806500e2 0x88c381877080af 0x2f2032c5eb0546) (w 0x1b2038c21f03c6 0xc12036c4dd0aaa 0xafc595815100e2 0x2e6023801500e3)))) (q (q (q (w 0x7c425785470b29 0x3c25b8648817b 0x1c60aa8070801f 0x14a063c76b00dd) (w 0x3845fe40538ac6 0x1ec5718b0f0e3a 0x6a412e816707b2 0x25ca03dc41f085a)) (q (w 0xbdc0a14025804a 0xc0c15d83190c92 0x70401b8201060a 0x16ac2198427077e) (w 0xb8c2ee816e806f 0x1a1c341815d01a6 0x14541a08afd069e 0x34e07d85130e4a))) (q (q (w 0x1a1c34184ef0999 0x166424682ea81b3 0x143c41a86d50b66 0x94c11b40e18c4a) (w 0x3841a58349047e 0x5440aa85150e3e 0x38e356852901ca 0x90434185b901a5)) (q (w 0xafc18585a304c2 0x43428a83410e76 0x93404140d38ace 0x20e14d8729107a) (w 0x1aac1b5805f01b1 0xb8c3bd881b0f52 0x1a0c19580010b72 0x168c13081e50482))))))) (q (q (q (q (q (q (w 0xd0439d82bf0616 0x151439185a50a2a 0x62b3810d020e 0x79402482610061) (w 0x4c39d830b020e 0xefc0ba83ee8027 0x9a018c3391582 0x9e1df83d700ce)) (q (w 0x12607d80ef026d 0x17e054807511d9 0x159c441879d10b5 0x1d62a28723031a) (w 0x103a06cc4c51665 0x3b421a40e58c4a 0x142c3d940e98e02 0x3ae45188b31512))) (q (q (w 0x128458285f51679 0x3be143801a81db 0x6a07ac6470035 0x82c00d40f98cc6) (w 0x41e5e5801a8207 0x6a086c6c70035 0x35c00d410f96f2 0x36e06d801a81af)) (q (w 0x6a044c0890035 0x5c00d406580ca 0x6e027801a802f 0xc2027c00511d9) (w 0x744524117843a 0x9a08dc7cf0ec2 0x2da41ab892b0ef2 0x24aa095c5af057e)))) (q (q (q (w 0x212c2ef80fb02b6 0x24540958019125a 0x1d84289876b13a2 0x1d8449780350236) (w 0x3763b080dc8257 0x2da401c8c0111cd 0x16bc39641318a92 0x4c608d87610262)) (q (w 0x1b8436e8bc90d19 0xc6409880348273 0x1d8449788a50256 0x1d5c28d821a8257) (w 0x4c402980728263 0x4ac02783070802 0x4ae08d8761114a 0x10b419c82890c41))) (q (q (w 0x2da43bc83bf0de2 0x1f3c09541318b5e 0x1d8406e88a48257 0x16e42d9868281bb) (w 0x27443e780dc8277 0x4c4476813d8a26 0x2ab461c41318236 0x4e44528319028a)) (q (w 0xafc2d785490f9e 0x169404a81fc8273 0x1d8448a851313a2 0x245409c88ed149e) (w 0x144c3b5812b0ec2 0x4c408d85150682 0x4c624585d0812b 0x169400a81e30231))))) (q (q (q (q (w 0x25200ac2c100de 0x78204ac12b011a 0x12f420582390b0a 0x6f4508820f056a) (w 0x155c2a287b9125a 0x1f3c39687810ada 0x4ac08d8761012a 0x4d42eb8cbc812b)) (q (w 0x14741e084bd0b86 0x1dac18280fb0a42 0x46628a8afd0a26 0x1a5c29083d71395) (w 0x23b428e84bd026a 0x1dac59580fb06ae 0x4ae15f811b0a26 0x159a09ac761006a))) (q (q (w 0x28e257874b0146 0x23b405182fb0231 0x144c4e882bf01ba 0x1d8445289330236) (w 0x4d402880a38632 0x1d844978937114a 0x1f3c0de850f0f8e 0x24b4278875a8233)) (q (w 0x32644c84135809e 0x15143d0892f126e 0xe7449483c90273 0x24cc48a804f026a) (w 0x4642d780950ec2 0x28c09541198f9e 0x28e3b088a5122a 0x4ae0e8813110b9)))) (q (q (q (w 0x4ac47681d10229 0xb1444580a31252 0x245415f8119114a 0x24dc18787a10e46) (w 0x144c3928095127a 0x1ec449440a38ec2 0x2745d581b1022a 0x1f3c05181a9009e)) (q (w 0x24dc49e830f0f42 0x28e08c80950ec2 0x47208cc1a91059 0x7f409341318ec2) (w 0x229400c80dd125a 0x6628989d10ec2 0x24dc28787c700a2 0x49e0518761125e))) (q (q (w 0x4de07d8111026d 0x26559800915c5 0x1242b387610161 0x229409380a305f2) (w 0x72c00540498ec2 0x177c438888b11da 0x24f449683270eb2 0x254005c5910ec2)) (q (w 0x144c4e881270146 0x1d844528049037a 0x7c08b40498f9e 0x1f3c002876110b2) (w 0xd64008870e8163 0x1d9c263840b0096 0x4440fe862f1246 0x13c00288c9114a)))))) (q (q (q (q (q (w 0x245422b85450f72 0x216400f80ab125a 0x1f3c02480b10ec2 0x80c02184f48097) (w 0x64429485c500fe 0x29c18681110b42 0x15e4452813917b2 0x1f1c498892f126e)) (q (w 0xcfc3d0850f106a 0x24f428a8afd0a8a 0x24a41e4819f025a 0xf203fc541009e) (w 0x1b1403f40ab81be 0x2bf449482131266 0x18c203fc04f0a2a 0x22945ec81110102))) (q (q (w 0x13c498892f126e 0x1fc49685450f42 0x24cc48a89290426 0x13c05180950ec2) (w 0x46c28a8afd0092 0x196a025c7cf0096 0x1243e7807f8232 0x196a040c7610096)) (q (w 0x24a43e781151756 0x12402781a90ec2 0x2042a287a10096 0x24b40fe802e8093) (w 0x114445825d005f 0x23b4011862b127a 0x115c02480dd114a 0x232408d851313a2)))) (q (q (q (w 0x1d8448a82bf1262 0x643b0892f0f9e 0x8e04280268033 0x19ca00cc7cf0031) (w 0x18fc24b8423020e 0x12e3208068804f 0x229408884a71259 0x1dc1dd812e80d3)) (q (w 0x1ac1ad8031163a 0x49429a40318f9e 0x6602487610032 0xf4458288dd141d) (w 0xfa035c4a10b3e 0x20ec3bb81110e46 0x23b201fca1115b2 0xfc0ca8077993a))) (q (q (w 0x1b7418c81bd057e 0x67405a84fd09ee 0x18ac41d8605077e 0x9c2cf81a90136) (w 0x16bc03584a108ae 0x1d8408d80490032 0x3c410b403f8f9e 0x12c3ae406b83ba)) (q (w 0x494018806b0a36 0x167c01f87cf0046 0xbe43b0802707a2 0x12400c84a10236) (w 0xd8c35d8a5c8033 0x5241a688a7188a 0x8e5628a41047a 0x9e3158c85077d))))) (q (q (q (q (w 0x24bc49481051149 0x9c47680319192 0x1c941a0813b0046 0x16bc66685130a2a) (w 0x46c3b081bd057e 0x10a011c0490032 0x1642948027843e 0x44435a806f06ae)) (q (w 0x4b4027892f114a 0x1dac2878835033e 0x14541a0813b0a26 0x2bf4109803f857e) (w 0x5dc03c8515127a 0x245442c89290792 0x1d84011804f1266 0x64024811b0d8a))) (q (q (w 0x24b40fe80d48047 0x6f43b0892f114a 0x2452021c0190046 0x1d840118043026a) (w 0x6c42e40238f9e 0xc447682b9015a 0x24c44978929114a 0x1f3c00c8761122a)) (q (w 0x6e08d80490046 0xc0434b843f0d09 0x149429480ab08c2 0x24bc45286b50b26) (w 0xf2430182f91262 0x1e842878835009e 0x10e28a8afd0a8a 0x2cc4349864d0669)))) (q (q (q (w 0x2bf417c80ab0a36 0x5643cd404b8a2a 0x24f408880430c62 0x12c0148931114a) (w 0x14544e88afd0426 0x67c49483c90a26 0x13c499891510b2 0x1d8401187cf0036)) (q (w 0x6e00c811b0092 0x1d8445280fd012d 0x1243e7801b0032 0x8e0e186be8033) (w 0x12400d80190352 0x13452740198ec2 0x34200dc7610032 0x1f4014c8ed1156))) (q (q (w 0x6c3b089150032 0x40455688708087 0x6c02181fd032a 0x10e3b08915057e) (w 0x239c02183190071 0x6c3b08bd50a92 0x21c01440398032 0xafc00c801b01e6)) (q (w 0xe3a014c761122a 0x24b40fe81950026 0x245415f86030052 0x310434140138ec2) (w 0x245415f801b01e6 0x4c18c85a10ec2 0x4e3b088a50072 0xefc35c84f70a01))))))))) (q (q (q (q (q (q (q (w 0x1f3c00940298dd2 0x67c55688e68027 0x1d843e78bd50a92 0xe600980190036) (w 0x2b7432282470419 0x10045568007034a 0x1d843e78859033e 0x1e00980190036)) (q (w 0xd0434180c30b2d 0x1c01c40438a2a 0x4c3e78052800f 0x28840e08a248027) (w 0x1aec2e486d88073 0xe62a48bd50072 0x17c436c86970085 0x168401488ed144a))) (q (q (w 0x6400d80070072 0x1e00385690026 0x6f415f813b0061 0x4e28a83410ec2) (w 0x8a449789911251 0xf04003839d0ec2 0x102c2ea85450f42 0x2b1c32a861701de)) (q (w 0x6c3718019000e 0xa61888019000e 0x1a1c0a384bd0aa1 0x14541a082bf0616) (w 0x187411e81bd0073 0x185401c4049885a 0x100201cc5a1047a 0x304c36e404b80f6)))) (q (q (q (w 0x67c3418697034a 0x1f3c0de8013057e 0x19542d087610092 0x1c014809111da) (w 0x6c28a83410032 0x64003801b0dc6 0x3e414487fa8093 0x13602484270c3a)) (q (w 0x247449282c7122d 0x1400380391242 0x1f3c20080128073 0x13401c88ed0ac2) (w 0x109c01487610c3a 0x4e02484510092 0x4c5d087e90bdd 0x4e00c801b0092))) (q (q (w 0x247449280d91235 0x144c4e880dc8053 0x1263e781348073 0x12ea026c761027a) (w 0x171c2388479003e 0x10c34b86df0be2 0x187443785a10242 0x1314205857f0c2e)) (q (w 0x13448e891b0052 0x19540098545067e 0x6404988ed000e 0xd449740298036) (w 0xa4026c7610087 0x1263b080488053 0xa601481bd0026 0x4f4476802f1149))))) (q (q (q (q (w 0x62029c0130ec2 0x1f3c02940598126 0xa43b080f90a6a 0x13402481bc8053) (w 0x23b2014c0130052 0x1f3c00c80930072 0x643b080db0a6a 0x22201cc01b0052)) (q (w 0x1d84497850d0282 0x195c009801b0032 0x1aa2009c0390052 0x4a01cc5eb0372) (w 0xe40cf40138f9e 0x1c3b080130f9e 0x4e00d80190052 0x2e940d2833108cd))) (q (q (w 0x1140b3888a8053 0x24f452782bf0012 0x24544648931125e 0x1540fa80070ec2) (w 0xc00c8013085a 0x2600c809311da 0x16447687cf00d1 0x10c0048761122a)) (q (w 0x214443640098ec2 0x4c00c801b0012 0x1f3c02581f48013 0x1d84216800300aa) (w 0xe600480130032 0x1bc1ab83c3004d 0x67c452803f025a 0x24c4464804f0f9e)))) (q (q (q (w 0x143c41a82bf127a 0x1f1c05385130ed6 0x24f449485790a1e 0x1b143b08915125e) (w 0x2402780070036 0x2f9a021c039004f 0x21b437582a900b6 0xe4021804984ea)) (q (w 0x4c00380190036 0x1f0c10080c68073 0x229400f862f0592 0x1f3c2628859042a) (w 0x13c3b08915125a 0x4c12380390012 0x2402480270013 0x1c00c801b0026))) (q (q (w 0x23b43b080688013 0x6400480f70126 0x1fa009c7cf037a 0x4c013c7cf0ec2) (w 0x1c42d240138012 0x222c09588ed0222 0x1c943d08041058a 0x144c2a289d10ed6)) (q (w 0x24dc49488a5057e 0x16ec3b08915127a 0x4c00480070032 0x1c47240138f9e) (w 0x6400d80130bd6 0x1d8403988a4800f 0x1c02780090262 0x3d41df40078f9e)))))) (q (q (q (q (q (w 0x3c01581b70ebe 0x40c08783fb02fa 0x1ce42d58207073a 0x1c17c801b0013) (w 0x2bc476400f8032 0x15e4065892d01ae 0x24c4497893d1252 0x42400781bd1192)) (q (w 0x6c39c8603163e 0x1d8417c8019000e 0x42403a400f8f9e 0x167c0458b1f039a) (w 0x17c406482170f9e 0x2f542c38427077e 0x4a4050806d073a 0x1ce43018761001e))) (q (q (w 0xbe400c801b0b56 0xdc60e400f800e 0x6a42d587390142 0x2c7c084819f10b2) (w 0x1c289876b0c06 0x3c3b082f90032 0x14a44d240138036 0x18bc3cd88c1138e)) (q (w 0x1ee4009892d03fa 0x24dc289854513a2 0x13c4648931125e 0x3c0048929037a) (w 0x4243b082f90036 0x1c00c8603163e 0x1f3c08e40098f9e 0x3c3b080090252)))) (q (q (q (w 0xb2004c019000e 0xec34983bf07fa 0x17ac131803d0d9a 0x6c00385ab0012) (w 0x1692003c2f90032 0x27443b088a501fe 0xf9403340098a26 0x137c12b400f8906)) (q (w 0x1542009c007097a 0x2d04445840b02ce 0x293c49a88cb008a 0x2cc00cc92f127a) (w 0x4c5508a170452 0x3c0de82bf0276 0x1fd428a83410ec2 0x3e00180070a3e))) (q (q (w 0x4e007800911d9 0x4ec46587d90031 0x1fd450b82290166 0xd0415f80030a3e) (w 0x87c38a40038a2a 0x1bc1ab833d0d42 0x232c37381230b4a 0x232449e8a4f126a)) (q (w 0x144c3b589d105f2 0xafc09d851f0fea 0xa00cc5150682 0x6f400980190022) (w 0x1c3b0800f11da 0x24d407f80008007 0x1c3b08933125e 0xc02640018dca))))) (q (q (q (q (w 0x24d406983b28007 0x2324499893703fa 0x1c28a83410ec2 0x22940de8003057e) (w 0x78c06240038ec2 0x144c3b5806f06ae 0xd0415f813b009e 0x48c35088a50a2a)) (q (w 0x1a0c28f87f50d32 0xafc28a83410b46 0x4b461a892d0066 0x24cc0de819f0b46) (w 0x1d84001804f126a 0x1f3c00385150682 0x23a007c5570007 0x1d8449e8a4f058a))) (q (q (w 0xafc00185130e4a 0x272a001c00f037a 0x1f7c34b88ed0de2 0x24d4465801d0d06) (w 0x1d8449988a5125a 0x1f3c00385150682 0x3e0de82bf0006 0x97c34e83c5017d)) (q (w 0x13bc060893b179e 0x1a5c3148627097a 0x1b9c2ed83b30d0e 0x24dc49489351196) (w 0x2bf417c88c91266 0x14541a082bf0276 0x6f400180070ec2 0x8140b74003801e)))) (q (q (q (w 0xfac2df84c90442 0x48c06786870d42 0x24d446586e7153e 0x2324499893d1252) (w 0x147c3fa8afd05f2 0x14541a082bf0276 0x743e780ea801f 0xc0068a4e8023)) (q (w 0x2e42d2400d8ec2 0x4e03781110582 0x24c00cc8ed149e 0x144c3b589d10b76) (w 0x143c3e3892f00a2 0x32a4512401b926e 0x16c400680190036 0x274448a80030b76))) (q (q (w 0x1c3b085130ed6 0x8040e08c66801b 0x16c4452840100de 0x1f3c02785130ed6) (w 0x1d8448a800d011a 0x142006c003000e 0x143c3e3892f0126 0x4ac4944019926e)) (q (w 0x222c47680190126 0x24dc45282c50026 0xc2dd8761127a 0x1c943b589d1001a) (w 0xafc2a287a10a26 0xfa009c7cf037a 0x1bc362820111f2 0x1d8446488a5003a))))))) (q (q (q (q (q (q (w 0x144c3b5804f0b62 0x1d8449e8019800e 0x4c0de800d0006 0x3242eb80ba8037) (w 0x27408c859f08f6 0x1d8449e8937126a 0x16c400d80050352 0x1c009800d0006)) (q (w 0xb9c12a40038f9e 0x1c17c870101d2 0x163c2d6400d8006 0x17c43b14013801a) (w 0x724633401b98ce 0x93442e402b803e 0x24c234402d925e 0xd4015888b0296))) (q (q (w 0x144c3e389d1005a 0x6f43b0892f0a1e 0x46c003800d0b5a 0xae1148761149e) (w 0x1f3c015801b0801 0x342d680030ec2 0xba006c0070236 0x169200dc7610152)) (q (w 0xbe400d88ed01c6 0x24dc4648003037a 0x16b4497893d126a 0x3428989d11266) (w 0x293a015c761000e 0x172015c02b0ec2 0x14a407080830696 0xb0405e8151008e)))) (q (q (q (w 0x24c47681110b4a 0x46c36281bd0006 0x24f449a89371192 0x143c3e3802b125e) (w 0x34289876b13a2 0x24dc0288761000e 0x1d8428787c7125e 0xa52015c761149e)) (q (w 0x6842ee836506ce 0xb62c980bb016e 0x7c23b84d7139d 0x1d8442c80070b5a) (w 0x21341e084bd153e 0x6340da802d0d6a 0x232408d81bd0006 0x24f449a89371262))) (q (q (w 0x151419f804f125e 0x1c006802b000a 0x1d8452787611266 0x5e2ae8016805b) (w 0x11e4179852903e1 0x12fc205841106ca 0x18bc46081a10676 0x7c00b892d03fa)) (q (w 0x13c08d86c50006 0x39444585450f72 0x24d40de850f106a 0x24dc006893d000e) (w 0x63442c892f005a 0x16d200bc02b0ec2 0x14a40d0836506ce 0x296c112837d009e))))) (q (q (q (q (w 0x5c494857906da 0x232408d86c5037a 0x24bc49e8935126e 0xac28788050f8e) (w 0x16ec3b08007001a 0x363b08a4f005a 0xc00380130235 0x27c49b4003801a)) (q (w 0x1c2878835126a 0x156428640138ec2 0x1f3c00981d10f62 0x5e3b0800d0006) (w 0x4c19385591259 0x21c400681bd114a 0xc00b8aeb0ec2 0xd9434440138ec2))) (q (q (w 0x2eac31284b900c2 0x24f445289290b3e 0x24dc02781a9126a 0x196c17a8a4500fe) (w 0x4c00681bd0ec2 0xe3e780070006 0x1c0407482e50e59 0x4e3e78a08801b)) (q (w 0x6f408d810b0002 0xbe42d6800d0006 0x1b6a000c11b000e 0x80435d82ff0632) (w 0x16c45ea85cf08ce 0x401085eb0216 0x6f4289876b000e 0x2f92000c11b0006)))) (q (q (q (w 0x16c408684670d76 0x46c2f5810b000e 0x5e2f587630006 0x243438c3f11d9) (w 0x1c3b088cb0f9e 0x3ec15f85150682 0x6f4289876b1656 0xda4135834c8013)) (q (w 0x89c40e8745047e 0x24cc46582e10d56 0x1c944648935014a 0xd0409d8afd0a26) (w 0x29a4001401f8a2a 0x46c00483190002 0x408d8003023e 0x17ac014818a8003))) (q (q (w 0x42c17c87610002 0x4a000c11b0006 0x1dac0de82bf06ae 0x42c000804f0a26) (w 0xafc00f80030236 0x1b143728761037a 0x16b400680070236 0x5c08d800705f2)) (q (w 0x292000c0030236 0x42004c93b1136 0x428a83410ec2 0xd5c03b400d800e) (w 0x1332008c2bf1656 0xc9c3d5856702a2 0x1cf400a81f30202 0x1a1c25e8011044e)))))) (q (q (q (q (q (w 0x229434f86a10246 0x29449988cb127a 0x1dac4e888c9126a 0x147c3fa8afd0a26) (w 0xd0415f813b0d8a 0x6f4008c7cf0a2a 0x3400380010ec2 0x2164092800e801b)) (q (w 0x1400187610f9e 0x1c000800d009e 0x3c476400d837a 0xbe437386970182) (w 0x3c0138010801f 0xafc3438009097a 0x343b089151196 0x1c00085150682))) (q (q (w 0x222c2b081128013 0x44449685830d5e 0x6c47680310dfa 0x24c449788a5003a) (w 0x16b400182f90ec2 0x428989d10012 0x2a006c1bd000e 0x6f428989d101da)) (q (w 0x7400080070006 0x17a005c0090ec2 0x24a40668541026e 0x232449988a50016) (w 0x1c2d682f90ec2 0x2e3e7800d0012 0x239c49680e70c99 0xb6c2c9851b07a6)))) (q (q (q (w 0x4443a98929153e 0x67c4528177024a 0x13c00285ad10b2 0x1f3c4978933004a) (w 0x245400580070002 0x2408d80030ec2 0xc3b080228013 0x26004800b0352)) (q (w 0x2084100806305fd 0x144c3b5800b8b62 0x188c5d6868a801b 0x4cc287883514ae) (w 0x5dc286400f927a 0x24c22487cf00ae 0x46c48a800d05f2 0x1d8400380030012))) (q (q (w 0x22940318098801b 0x3c00688ed0f9e 0x1dac4e880090236 0x400189150a26) (w 0x1f3c00c400d8ec2 0x1d8449e89150012 0x192007c00d0002 0x14007853501b6)) (q (w 0x40018761001a 0x194a002c11b0012 0x1400583930266 0x1dac004811b0bd6) (w 0xc3b089150a26 0x5e40d780070002 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h55 h59 h61 h95 h97 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3817,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u98 Z1829 98),(R Z2699 u114 114)⟩,⟨⟨Z318,Z3940,Z318,Z318⟩,Z1158,Z2016,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z518,Z4034,Z518,Z518⟩,(R (R Z1364 u31 31) u59 59),Z2170,(R u63 Z3265 63)⟩,⟨⟨(R Z695 u46 46),Z4153,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1547,(R u63 Z2390 63),Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z974 18),Z1880,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z347,Z3964,Z347,Z347⟩,Z1216,Z2045,Z2972⟩,⟨⟨Z554,Z4061,Z554,Z554⟩,(R Z1415 u32 32),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3335⟩,⟨(R u95 Z758 95),(R u95 Z1640 95),Z2488,Z3686⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3879,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,(R u34 Z1917 34),Z2783⟩,⟨⟨Z402,(R Z3982 u23 23),Z402,Z402⟩,Z1251,Z2067,(R Z3016 u114 114)⟩,⟨⟨(R Z615 u108 108),Z4103,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1445,Z2276,Z3488⟩,⟨Z808,Z1746,(R (R Z2616 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3909,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),(R Z1979 u55 55),(R Z2881 u55 55)⟩,⟨⟨(R u65 Z441 65),Z4015,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),Z2106,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z645,Z4122,Z645,Z645⟩,(R Z1498 u125 125),(R u110 Z2364 110),Z3572⟩,⟨Z827,Z1782,Z2656,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z940 u23 23),(R Z1850 u108 108),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z330,Z3945,Z330,Z330⟩,(R u95 Z1169 95),Z2020,Z2946⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,Z1369,Z2177,(R u63 Z3270 63)⟩,⟨⟨(R u110 Z716 110),Z4163,(R u110 Z716 110),(R u110 Z716 110)⟩,(R u127 (R u95 Z1589 95) 127),(R u63 Z2398 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),Z1887,Z2757⟩,⟨⟨Z352,Z3969,Z352,Z352⟩,Z1224,Z2052,Z2990⟩,⟨⟨Z559,(R Z4067 u32 32),Z559,Z559⟩,Z1429,Z2228,Z3385⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2513,Z3703⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,(R u98 Z1937 98),Z2793⟩,⟨⟨Z406,(R Z3987 u32 32),Z406,Z406⟩,Z1268,Z2080,Z3086⟩,⟨⟨Z619,Z4109,Z619,Z619⟩,Z1455,(R (R Z2300 u46 46) u61 61),Z3495⟩,⟨Z814,Z1763,Z2630,Z3759⟩⟩,⟨⟨⟨Z276,Z3919,Z276,Z276⟩,(R u18 Z1089 18),Z1985,Z2898⟩,⟨⟨(R u65 Z449 65),(R Z4020 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),(R Z2115 u97 97),(R (R Z3198 u46 46) u61 61)⟩,⟨⟨Z652,Z4128,Z652,Z652⟩,Z1510,(R u110 Z2369 110),Z3578⟩,⟨(R u18 (R u1 Z840 1) 18),Z1792,Z2673,Z3792⟩⟩⟩,⟨⟨⟨⟨Z88,Z3835,Z88,Z88⟩,Z961,Z1860,Z2732⟩,⟨⟨Z336,Z3951,Z336,Z336⟩,Z1198,Z2031,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z531,Z4046,Z531,Z531⟩,Z1375,(R Z2193 u59 59),Z3319⟩,⟨Z726,(R u127 (R u95 Z1597 95) 127),Z2435,Z3651⟩⟩,⟨⟨⟨Z172,Z3866,Z172,Z172⟩,(R u82 Z1008 82),Z1894,Z2767⟩,⟨⟨Z363,Z3973,Z363,Z363⟩,Z1228,Z2056,Z2995⟩,⟨⟨Z575,(R Z4071 u32 32),Z575,Z575⟩,Z1436,Z2233,Z3456⟩,⟨Z782,(R u34 Z1719 34),(R (R Z2539 u97 97) u114 114),Z3718⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3895,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1069,(R u110 (R u98 Z1948 98) 110),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z420 1),Z3998,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,Z2089,(R Z3093 u59 59)⟩,⟨⟨Z630,Z4113,Z630,Z630⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3505⟩,⟨Z818,Z1768,(R Z2643 u119 119),Z3763⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z3925 u32 32),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1109 82),(R (R Z2005 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z488,(R Z4025 u23 23),Z488,Z488⟩,(R u82 Z1329 82),(R u34 Z2131 34),(R (R Z3202 u46 46) u61 61)⟩,⟨⟨Z663,Z4135,Z663,Z663⟩,Z1536,(R u110 Z2375 110),Z3589⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,Z2681,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3841,(R u1 Z102 1),(R u1 Z102 1)⟩,Z967,Z1872,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z343,Z3959,Z343,Z343⟩,Z1211,Z2041,Z2966⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,Z1394,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3327⟩,⟨(R Z749 u31 31),(R u95 Z1634 95),(R Z2459 u46 46),Z3680⟩⟩,⟨⟨⟨Z187,Z3875,Z187,Z187⟩,(R u82 Z1012 82),(R Z1903 u97 97),Z2778⟩,⟨⟨Z387,Z3978,Z387,Z387⟩,Z1233,Z2060,Z3003⟩,⟨⟨Z608,(R Z4076 u32 32),Z608,Z608⟩,Z1440,Z2240,Z3463⟩,⟨Z790,(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3733⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3900 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,Z1959,Z2870⟩,⟨⟨(R u1 Z426 1),Z4006,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),Z2096,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z634,Z4118,Z634,Z634⟩,(R u95 Z1484 95),(R u110 Z2359 110),Z3525⟩,⟨Z822,Z1778,Z2652,Z3771⟩⟩,⟨⟨⟨Z300,Z3931,Z300,Z300⟩,(R u82 Z1121 82),(R (R Z2010 u111 111) u119 119),Z2912⟩,⟨⟨(R Z510 u66 66),(R Z4030 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1341,(R u98 Z2151 98),(R u110 Z3223 110)⟩,⟨⟨Z667,Z4139,Z667,Z667⟩,Z1541,(R u110 Z2380 110),Z3596⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2692,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,(R u98 Z1837 98),Z2700⟩,⟨⟨(R Z323 u23 23),Z3942,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u95 Z1160 95),Z2017,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z519,(R Z4035 u32 32),Z519,Z519⟩,(R (R Z1366 u31 31) u59 59),Z2171,(R u63 Z3266 63)⟩,⟨⟨Z702,Z4154,Z702,Z702⟩,(R u127 (R u95 Z1583 95) 127),(R u63 Z2392 63),Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),Z1881,Z2753⟩,⟨⟨Z348,Z3965,Z348,Z348⟩,Z1218,Z2046,Z2977⟩,⟨⟨Z556,Z4063,Z556,Z556⟩,(R Z1420 u32 32),(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨(R u95 Z764 95),Z1646,Z2499,Z3688⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,(R Z1044 u23 23),(R u34 Z1918 34),Z2787⟩,⟨⟨Z403,Z3983,Z403,Z403⟩,Z1254,Z2070,(R Z3017 u114 114)⟩,⟨⟨(R Z616 u108 108),Z4104,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1447,Z2294,Z3489⟩,⟨Z810,Z1751,(R (R Z2619 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3913,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1082 18),(R Z1982 u55 55),(R Z2883 u55 55)⟩,⟨⟨(R u65 Z443 65),(R Z4017 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),Z2109,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z646,Z4123,Z646,Z646⟩,Z1500,(R u110 Z2365 110),Z3574⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,Z2665,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,Z1852,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z332,(R Z3946 u32 32),Z332,Z332⟩,(R u95 Z1172 95),Z2021,Z2947⟩,⟨⟨Z528,Z4041,Z528,Z528⟩,Z1370,Z2183,(R u63 Z3272 63)⟩,⟨⟨Z718,Z4167,Z718,Z718⟩,(R u127 (R u95 Z1592 95) 127),(R u63 Z2399 63),Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),Z1888,Z2761⟩,⟨⟨Z353,Z3970,Z353,Z353⟩,Z1225,Z2053,Z2991⟩,⟨⟨Z564,(R Z4068 u32 32),Z564,Z564⟩,Z1430,Z2229,Z3390⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),Z2525,Z3704⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3884,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1059,(R u110 (R u98 Z1942 98) 110),Z2794⟩,⟨⟨(R u1 Z408 1),(R Z3988 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1271,Z2083,Z3087⟩,⟨⟨Z621,Z4110,Z621,Z621⟩,Z1464,(R Z2302 u61 61),Z3496⟩,⟨Z815,Z1764,Z2636,Z3760⟩⟩,⟨⟨⟨Z277,(R Z3922 u23 23),Z277,Z277⟩,(R u18 Z1094 18),Z1988,Z2901⟩,⟨⟨(R u65 Z450 65),(R Z4022 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),Z2117,(R Z3199 u61 61)⟩,⟨⟨Z653,Z4129,Z653,Z653⟩,(R Z1526 u32 32),(R u110 Z2370 110),Z3579⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1794 u97 97),Z2678,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3837,(R u1 Z99 1),(R u1 Z99 1)⟩,Z962,Z1866,Z2736⟩,⟨⟨Z340,Z3952,Z340,Z340⟩,Z1201,Z2033,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z532,Z4049,Z532,Z532⟩,(R u95 Z1379 95),(R Z2195 u59 59),Z3321⟩,⟨Z729,(R u127 (R u95 Z1598 95) 127),Z2453,Z3661⟩⟩,⟨⟨⟨Z176,Z3868,Z176,Z176⟩,(R u82 Z1009 82),Z1898,Z2768⟩,⟨⟨Z373,Z3975,Z373,Z373⟩,Z1229,Z2057,Z2997⟩,⟨⟨Z588,(R Z4073 u32 32),Z588,Z588⟩,Z1437,Z2235,Z3458⟩,⟨Z784,(R u34 Z1720 34),(R u34 (R u18 Z2551 18) 34),Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3896,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1070,(R u110 (R u98 Z1949 98) 110),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z421 1),Z3999,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,Z2091,(R Z3094 u59 59)⟩,⟨⟨Z631,Z4114,Z631,Z631⟩,(R (R Z1473 u31 31) u61 61),(R u110 Z2356 110),Z3506⟩,⟨Z819,Z1769,(R (R Z2645 u119 119) u123 123),Z3764⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3928,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),(R Z2006 u111 111),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z489,(R Z4026 u23 23),Z489,Z489⟩,(R u82 Z1331 82),(R u34 Z2132 34),(R u110 Z3220 110)⟩,⟨⟨Z664,Z4136,Z664,Z664⟩,Z1538,(R u110 Z2376 110),Z3591⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),Z2682,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3842,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,Z1874,(R Z2749 u119 119)⟩,⟨⟨Z344,Z3961,Z344,Z344⟩,Z1212,Z2042,Z2968⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,Z1398,(R (R Z2218 u108 108) u111 111),Z3328⟩,⟨(R Z750 u31 31),(R u95 Z1635 95),Z2460,Z3682⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3876,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1021,Z1905,Z2779⟩,⟨⟨Z388,Z3979,Z388,Z388⟩,Z1235,Z2063,Z3004⟩,⟨⟨Z612,(R Z4077 u32 32),Z612,Z612⟩,Z1441,Z2241,Z3464⟩,⟨Z792,(R u98 Z1736 98),Z2594,Z3735⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3902,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1075,Z1962,Z2871⟩,⟨⟨(R u65 Z434 65),Z4007,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1296 18),Z2100,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z637,Z4119,Z637,Z637⟩,(R u95 Z1485 95),(R u110 Z2361 110),Z3546⟩,⟨Z823,Z1779,Z2653,Z3773⟩⟩,⟨⟨⟨Z307,Z3935,Z307,Z307⟩,Z1126,Z2011,Z2920⟩,⟨⟨Z512,(R Z4031 u23 23),Z512,Z512⟩,Z1349,(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z668,Z4140,Z668,Z668⟩,Z1542,(R u110 Z2381 110),Z3598⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2693,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,(R u98 Z1838 98),Z2706⟩,⟨⟨Z328,(R Z3943 u23 23),Z328,Z328⟩,(R u95 Z1163 95),Z2018,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,(R (R Z1367 u31 31) u59 59),Z2172,(R u63 Z3267 63)⟩,⟨⟨Z714,Z4158,Z714,Z714⟩,(R u127 (R u95 Z1586 95) 127),(R u63 Z2394 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),Z1882,Z2755⟩,⟨⟨Z350,(R Z3966 u32 32),Z350,Z350⟩,Z1222,Z2047,Z2978⟩,⟨⟨Z557,Z4064,Z557,Z557⟩,Z1424,Z2224,Z3339⟩,⟨(R u95 Z767 95),Z1649,Z2511,Z3691⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1046 u23 23),(R u98 Z1932 98),Z2788⟩,⟨⟨Z404,Z3984,Z404,Z404⟩,Z1259,Z2076,Z3071⟩,⟨⟨(R Z617 u108 108),Z4105,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1452,(R (R Z2297 u46 46) u61 61),Z3491⟩,⟨Z812,Z1752,(R (R Z2620 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨Z244,Z3914,Z244,Z244⟩,(R u18 Z1083 18),(R Z1983 u55 55),(R Z2884 u55 55)⟩,⟨⟨(R u65 Z446 65),(R Z4018 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),(R Z2112 u97 97),Z3177⟩,⟨⟨Z650,Z4124,Z650,Z650⟩,Z1507,(R u110 Z2367 110),Z3575⟩,⟨(R u18 (R u1 Z836 1) 18),Z1790,Z2670,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1854,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z333,Z3949,Z333,Z333⟩,(R Z1178 u119 119),Z2025,Z2948⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,(R u95 Z1372 95),Z2185,Z3317⟩,⟨Z724,(R u127 (R u95 Z1594 95) 127),(R u63 Z2401 63),Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),Z1892,Z2762⟩,⟨⟨Z361,Z3971,Z361,Z361⟩,Z1226,Z2054,Z2992⟩,⟨⟨Z565,(R Z4069 u32 32),Z565,Z565⟩,Z1432,Z2230,Z3439⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),(R (R Z2537 u97 97) u114 114),Z3706⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3885,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1064,(R u98 Z1943 98),Z2795⟩,⟨⟨(R u1 Z414 1),Z3994,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1274,Z2086,Z3088⟩,⟨⟨Z622,Z4111,Z622,Z622⟩,(R (R Z1469 u31 31) u61 61),(R u110 Z2307 110),Z3500⟩,⟨Z816,Z1765,(R (R Z2641 u119 119) u123 123),Z3761⟩⟩,⟨⟨⟨Z287,Z3923,Z287,Z287⟩,(R u82 Z1103 82),Z1991,Z2904⟩,⟨⟨(R u65 Z452 65),(R Z4023 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1325 82),(R u34 Z2119 34),(R (R Z3200 u46 46) u61 61)⟩,⟨⟨Z657,Z4132,Z657,Z657⟩,Z1533,(R u110 Z2371 110),Z3582⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),Z2679,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3839,(R u1 Z100 1),(R u1 Z100 1)⟩,Z964,Z1867,Z2745⟩,⟨⟨Z341,Z3956,Z341,Z341⟩,(R (R Z1203 u23 23) u32 32),Z2039,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z539,(R Z4050 u32 32),Z539,Z539⟩,(R u95 Z1384 95),(R Z2196 u59 59),Z3323⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1599 95) 127),(R Z2456 u46 46),Z3665⟩⟩,⟨⟨⟨Z184,Z3873,Z184,Z184⟩,(R u82 Z1010 82),(R Z1899 u97 97),Z2773⟩,⟨⟨Z382,Z3976,Z382,Z382⟩,Z1231,Z2058,Z2998⟩,⟨⟨Z597,(R Z4074 u32 32),Z597,Z597⟩,Z1438,Z2236,Z3460⟩,⟨Z786,(R u34 Z1723 34),(R u34 (R u18 Z2557 18) 34),Z3722⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3897,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1071,(R u98 Z1950 98),(R Z2805 u114 114)⟩,⟨⟨(R u1 Z423 1),Z4000,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1286,Z2093,(R Z3096 u59 59)⟩,⟨⟨Z632,Z4115,Z632,Z632⟩,(R u95 Z1474 95),(R u110 Z2357 110),Z3521⟩,⟨Z820,Z1770,(R (R Z2646 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3929,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),(R (R Z2008 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z497,(R Z4028 u23 23),Z497,Z497⟩,(R u82 Z1334 82),(R u34 Z2137 34),Z3221⟩,⟨⟨Z665,Z4137,Z665,Z665⟩,Z1539,(R u110 Z2377 110),Z3594⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2690,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),Z1875,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z345,Z3962,Z345,Z345⟩,Z1214,Z2043,Z2969⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,Z1403,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3331⟩,⟨Z755,(R u95 Z1637 95),(R u110 Z2476 110),Z3683⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3877,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1023,(R u34 Z1906 34),Z2781⟩,⟨⟨Z400,Z3980,Z400,Z400⟩,Z1242,Z2064,Z3007⟩,⟨⟨(R Z613 u108 108),(R Z4078 u32 32),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1442,Z2242,Z3465⟩,⟨Z795,(R u98 Z1739 98),Z2597,Z3737⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3903 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z1965,Z2876⟩,⟨⟨(R u65 Z437 65),Z4008,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),Z2102,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z638,Z4120,Z638,Z638⟩,(R u95 Z1487 95),(R u110 Z2362 110),Z3551⟩,⟨Z824,Z1780,Z2654,Z3774⟩⟩,⟨⟨⟨Z309,Z3936,Z309,Z309⟩,Z1156,Z2013,Z2922⟩,⟨⟨Z513,(R Z4032 u23 23),Z513,Z513⟩,Z1355,(R u110 (R u98 Z2160 98) 110),(R u63 Z3235 63)⟩,⟨⟨Z677,Z4145,Z677,Z677⟩,Z1545,(R u63 Z2385 63),Z3613⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R Z2696 u114 114),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z938 u23 23),(R u98 Z1841 98),Z2710⟩,⟨⟨Z329,Z3944,Z329,Z329⟩,(R u95 Z1166 95),Z2019,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z524,Z4039,Z524,Z524⟩,(R u95 Z1368 95),Z2174,(R u63 Z3269 63)⟩,⟨⟨(R u110 Z715 110),Z4160,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u127 (R u95 Z1588 95) 127),(R u63 Z2396 63),Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),Z1886,Z2756⟩,⟨⟨Z351,Z3967,Z351,Z351⟩,Z1223,Z2051,Z2989⟩,⟨⟨Z558,(R Z4065 u32 32),Z558,Z558⟩,Z1427,Z2226,Z3341⟩,⟨(R Z772 u111 111),(R Z1658 u128 128),Z2512,Z3697⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3882,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,(R u110 (R u98 Z1936 98) 110),Z2789⟩,⟨⟨Z405,Z3986,Z405,Z405⟩,Z1265,Z2077,Z3085⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,Z1453,(R (R Z2299 u46 46) u61 61),Z3493⟩,⟨Z813,Z1754,Z2623,Z3758⟩⟩,⟨⟨⟨Z275,Z3918,Z275,Z275⟩,(R u18 Z1087 18),(R Z1984 u55 55),Z2897⟩,⟨⟨(R u65 Z447 65),(R (R Z4019 u23 23) u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1319 82),(R Z2114 u97 97),Z3195⟩,⟨⟨Z651,Z4125,Z651,Z651⟩,Z1509,(R u110 Z2368 110),Z3577⟩,⟨(R u18 (R u1 Z838 1) 18),Z1791,Z2671,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3833,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z953,Z1855,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z335,Z3950,Z335,Z335⟩,Z1182,Z2028,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z530,Z4045,Z530,Z530⟩,(R u95 Z1373 95),(R Z2191 u59 59),Z3318⟩,⟨Z725,(R u127 (R u95 Z1595 95) 127),(R u63 Z2402 63),Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),Z1893,Z2763⟩,⟨⟨Z362,Z3972,Z362,Z362⟩,Z1227,Z2055,Z2994⟩,⟨⟨Z569,(R Z4070 u32 32),Z569,Z569⟩,Z1433,Z2231,Z3447⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),(R (R Z2538 u97 97) u114 114),Z3716⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3886,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1065,(R u98 Z1944 98),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z417 1),Z3996,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,Z2088,(R Z3092 u59 59)⟩,⟨⟨Z628,Z4112,Z628,Z628⟩,(R (R Z1470 u31 31) u61 61),(R u110 Z2309 110),Z3501⟩,⟨Z817,Z1766,(R (R Z2642 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨Z288,Z3924,Z288,Z288⟩,(R u82 Z1107 82),Z1997,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z486,(R Z4024 u23 23),Z486,Z486⟩,(R u82 Z1328 82),(R u34 Z2125 34),(R (R Z3201 u46 46) u61 61)⟩,⟨⟨Z659,Z4133,Z659,Z659⟩,Z1535,(R u110 Z2374 110),Z3585⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1796 u97 97),Z2680,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,Z966,Z1868,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z342,Z3957,Z342,Z342⟩,Z1210,Z2040,Z2965⟩,⟨⟨Z542,Z4053,Z542,Z542⟩,(R Z1391 u123 123),Z2211,Z3325⟩,⟨(R Z748 u31 31),(R u95 Z1600 95),(R Z2458 u46 46),Z3670⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,(R u82 Z1011 82),(R Z1900 u97 97),Z2776⟩,⟨⟨Z386,Z3977,Z386,Z386⟩,Z1232,Z2059,Z3001⟩,⟨⟨Z605,(R Z4075 u32 32),Z605,Z605⟩,Z1439,Z2239,Z3462⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3725⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3899,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1072,Z1958,Z2859⟩,⟨⟨(R u1 Z424 1),Z4005,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2094,Z3112⟩,⟨⟨Z633,Z4116,Z633,Z633⟩,(R u95 Z1475 95),(R u110 Z2358 110),Z3524⟩,⟨Z821,Z1777,Z2647,Z3769⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3930,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1120 82),(R (R Z2009 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨Z498,(R Z4029 u23 23),Z498,Z498⟩,Z1337,(R u110 (R u98 Z2148 98) 110),(R u110 Z3222 110)⟩,⟨⟨Z666,Z4138,Z666,Z666⟩,Z1540,(R u110 Z2379 110),Z3595⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2691,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),Z1877,(R Z2751 u125 125)⟩,⟨⟨Z346,(R Z3963 u23 23),Z346,Z346⟩,Z1215,Z2044,Z2971⟩,⟨⟨Z551,Z4060,Z551,Z551⟩,Z1404,(R (R Z2220 u108 108) u123 123),Z3333⟩,⟨(R u95 Z756 95),(R u95 Z1638 95),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3684⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3878,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1032,(R u34 Z1911 34),Z2782⟩,⟨⟨Z401,(R Z3981 u23 23),Z401,Z401⟩,Z1248,Z2065,(R Z3015 u114 114)⟩,⟨⟨(R Z614 u108 108),Z4095,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1443,Z2247,Z3467⟩,⟨Z807,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3908,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z1971,(R Z2880 u55 55)⟩,⟨⟨(R u65 Z440 65),Z4009,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),Z2103,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z639,Z4121,Z639,Z639⟩,Z1490,(R u110 Z2363 110),Z3560⟩,⟨Z826,Z1781,Z2655,Z3784⟩⟩,⟨⟨⟨Z315,Z3938,Z315,Z315⟩,(R u95 Z1157 95),Z2014,Z2932⟩,⟨⟨Z517,(R Z4033 u23 23),Z517,Z517⟩,(R (R Z1363 u31 31) u59 59),(R u110 (R u98 Z2161 98) 110),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z694 u46 46),Z4147,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1546,(R u63 Z2388 63),Z3620⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1828 98),(R Z2697 u114 114),Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
