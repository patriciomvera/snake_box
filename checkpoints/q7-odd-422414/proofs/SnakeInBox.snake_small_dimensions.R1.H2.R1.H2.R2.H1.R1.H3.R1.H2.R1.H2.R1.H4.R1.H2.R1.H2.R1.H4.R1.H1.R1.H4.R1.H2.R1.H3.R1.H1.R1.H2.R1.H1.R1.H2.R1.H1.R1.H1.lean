import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2332797 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1024061) (lf 68726792478765) (lf 1753174)) (node (lf 7674638256168252850312) (lf 129207314784459) (lf 139104664330421) (lf 7674638256168252850312)) (node (lf 1288081172622131214) (lf 120410953392339) (lf 3162411) (lf 1288081172622131214)) (node (lf 96768433111182) (lf 995415378645057692) (lf 3244397) (lf 96768433111182))) (node (node (lf 13355835527) (lf 630857) (lf 1080994218401956012) (lf 131957099724906)) (node (lf 86321931657363) (lf 7315628109) (lf 14020102025498824900668) (lf 86321931657363)) (node (lf 6912548903) (lf 14832804051) (lf 3408193) (lf 6912548903)) (node (lf 7717953587) (lf 16242262243) (lf 3252619) (lf 7717953587))) (node (node (lf 13624254603) (lf 127007083520135) (lf 1085497268139327664) (lf 13624254603)) (node (lf 84122774184073) (lf 12322848423038629232654) (lf 8658034801) (lf 84122774184073)) (node (lf 15637815465) (lf 14430052505) (lf 3424599) (lf 15637815465)) (node (lf 16443154581) (lf 62129454243913) (lf 3506559) (lf 16443154581))) (node (node (lf 1140973575) (lf 15638077641) (lf 68727597867123) (lf 1140973575)) (node (lf 85772310036618) (lf 114912858284177) (lf 3375389) (lf 85772310036618)) (node (lf 7315365933) (lf 990912328639266970) (lf 3309923) (lf 7315365933)) (node (lf 8120639513) (lf 1925227) (lf 113260167282716) (lf 8120639513)))) (node (node (node (lf 9799024774) (lf 8389107765) (lf 13429788191944845393964) (lf 131956025983066)) (node (lf 5570224147) (lf 120410416439435) (lf 1135043461982617780) (lf 5570224147)) (node (lf 270361) (lf 133605361377491) (lf 3211569) (lf 270361)) (node (lf 7583703081) (lf 778331) (lf 3457393) (lf 7583703081))) (node (node (lf 84122371432583) (lf 1745101) (lf 62129722695729) (lf 138554572243056)) (node (lf 47830433718291) (lf 14832771277) (lf 139104127525053) (lf 47830433718291)) (node (lf 127004935774343) (lf 16443482325) (lf 3178821) (lf 127004935774343)) (node (lf 133602810945683) (lf 1612345848116068390) (lf 3539321) (lf 133602810945683))) (node (node (lf 11476885643) (lf 127008023044231) (lf 64329148424243) (lf 11476885643)) (node (lf 1269787) (lf 114363102478478) (lf 3187075) (lf 1269787)) (node (lf 7181017131) (lf 136353804878024) (lf 3359067) (lf 7181017131)) (node (lf 170428060811302) (lf 66528037642281) (lf 119856431841296) (lf 170428060811302))) (node (node (lf 9961593089371192508422) (lf 50033081294923) (lf 68727597867093) (lf 9961593089371192508422)) (node (lf 103914386186381) (lf 1080978823360118984) (lf 3473695) (lf 103914386186381)) (node (lf 12685025453) (lf 1810525) (lf 3424615) (lf 12685025453)) (node (lf 4094058539) (lf 1630361895557480490) (lf 128653330300956) (lf 4094058539)))) (node (node (node (lf 4764852231) (lf 138551150149804) (lf 132507057873069) (lf 1917034)) (node (lf 10403111059) (lf 1053955576194228362) (lf 13872528070710125199416) (lf 10403111059)) (node (lf 88521223381137) (lf 981902380739747986) (lf 3506487) (lf 88521223381137)) (node (lf 16174686381) (lf 1859683) (lf 3424627) (lf 16174686381))) (node (node (lf 1138699) (lf 56630687899719) (lf 13577380161131920359472) (lf 1138699)) (node (lf 188435) (lf 15906480269) (lf 139104060407996) (lf 188435)) (node (lf 3825541159) (lf 1540282755446259734) (lf 3375433) (lf 3825541159)) (node (lf 7852204085) (lf 127008828350631) (lf 3391869) (lf 7852204085))) (node (node (lf 86321394720907) (lf 1646665) (lf 1666395090623021106) (lf 86321394720907)) (node (lf 6107127827) (lf 62127843434573) (lf 3326211) (lf 6107127827)) (node (lf 15771984011) (lf 51133398278219) (lf 3490139) (lf 15771984011)) (node (lf 1515577) (lf 132506789404841) (lf 113259898847256) (lf 1515577))) (node (node (lf 113809185431687) (lf 58829174300683) (lf 13724936103172250435636) (lf 113809185431687)) (node (lf 8117414155484147122316) (lf 63227757764691) (lf 3195173) (lf 8117414155484147122316)) (node (lf 15906218125) (lf 139103053766869) (lf 3342697) (lf 15906218125)) (node (lf 172627352502314) (lf 129758144512202) (lf 119860592590926) (lf 172627352502314)))) (node (node (node (lf 11208302727) (lf 1441222253529727024) (lf 139104396091597) (lf 2064508)) (node (lf 14161436819) (lf 5436448843) (lf 136905574121656) (lf 14161436819)) (node (lf 1482921) (lf 6241820755) (lf 3506491) (lf 1482921)) (node (lf 132503030833297) (lf 194621209395299) (lf 3228021) (lf 132503030833297))) (node (node (lf 2885902347) (lf 118211393167559) (lf 132506990739664) (lf 2885902347)) (node (lf 712727) (lf 43435743043599) (lf 25636634718) (lf 712727)) (node (lf 11879653543) (lf 118211594469526) (lf 3490127) (lf 11879653543)) (node (lf 16443154611) (lf 127558852591782) (lf 3383707) (lf 16443154611))) (node (node (lf 918828891648401546) (lf 14027399367) (lf 134156727763122) (lf 918828891648401546)) (node (lf 6107127827) (lf 12396716465226405969936) (lf 3514795) (lf 6107127827)) (node (lf 4094009387) (lf 12765570287955624935450) (lf 3514795) (lf 4094009387)) (node (lf 991289) (lf 136905372803241) (lf 126454038577176) (lf 991289))) (node (node (lf 6493974569610265067656) (lf 12175328519691929477130) (lf 139104664576213) (lf 6493974569610265067656)) (node (lf 2214780943) (lf 63227757748243) (lf 3326245) (lf 2214780943)) (node (lf 11879637135) (lf 139103053766813) (lf 3457387) (lf 11879637135)) (node (lf 1548349) (lf 129207784521898) (lf 131955220676686) (lf 1548349))))) (node (node (node (node (lf 1138823) (lf 8389107765) (lf 68727060930637) (lf 1785946)) (node (lf 7674638256168252833928) (lf 120410282221707) (lf 1135043461982863540) (lf 7674638256168252833928)) (node (lf 1288081172219478030) (lf 133605092925651) (lf 3244331) (lf 1288081172219478030)) (node (lf 1450033) (lf 1135028616360984732) (lf 3342701) (lf 1450033))) (node (node (lf 11208417415) (lf 178126521466952) (lf 1135037413930401964) (lf 136355146301546)) (node (lf 99516339658901) (lf 14027432139) (lf 14020102025498824769596) (lf 99516339658901)) (node (lf 6912532487) (lf 16443416787) (lf 3440961) (lf 6912532487)) (node (lf 417811) (lf 1892455) (lf 3375481) (lf 417811))) (node (node (lf 10403045515) (lf 127008023109831) (lf 1990771) (lf 10403045515)) (node (lf 10268893321) (lf 114912858300559) (lf 1056889) (lf 10268893321)) (node (lf 15637881001) (lf 16711868569) (lf 3473751) (lf 15637881001)) (node (lf 3825623079) (lf 66527500755017) (lf 3539327) (lf 3825623079))) (node (node (lf 5301739535) (lf 1908937) (lf 66528306159701) (lf 5301739535)) (node (lf 119857170497674) (lf 132505178595473) (lf 3359007) (lf 119857170497674)) (node (lf 11879686315) (lf 120960977617050) (lf 3342691) (lf 11879686315)) (node (lf 136901614280857) (lf 58830516477995) (lf 119857237147676) (lf 136901614280857)))) (node (node (node (lf 1105927) (lf 139100905971869) (lf 13429788193594314162220) (lf 136354072559706)) (node (lf 5570453523) (lf 129206509461643) (lf 2039929) (lf 5570453523)) (node (lf 270353) (lf 120410953375891) (lf 3359031) (lf 270353)) (node (lf 7583703057) (lf 6376054863) (lf 3482023) (lf 7583703057))) (node (node (lf 92919001391241) (lf 14228750536) (lf 13577380161132188991568) (lf 92919001391241)) (node (lf 204823) (lf 15906513101) (lf 139104597410012) (lf 204823)) (node (lf 15503515783) (lf 1761367) (lf 3227973) (lf 15503515783)) (node (lf 12081062034) (lf 1612345298024710182) (lf 3187075) (lf 12081062034))) (node (node (lf 13624369291) (lf 963883583378350214) (lf 1666395641519816786) (lf 13624369291)) (node (lf 237595) (lf 114363102445710) (lf 3195139) (lf 237595)) (node (lf 7181000715) (lf 117661972889752) (lf 3391835) (lf 7181000715)) (node (lf 170428060811286) (lf 13282196226605859799080) (lf 1179664) (lf 170428060811286))) (node (node (lf 9731956875) (lf 58829174317131) (lf 68727597867061) (lf 9731956875)) (node (lf 8117288054694580748428) (lf 941365585509941392) (lf 3490079) (lf 8117288054694580748428)) (node (lf 15906250925) (lf 68725718605853) (lf 3457383) (lf 15906250925)) (node (lf 4094058523) (lf 130307900334283) (lf 136349911810076) (lf 4094058523)))) (node (node (node (lf 2617434119) (lf 4094107697) (lf 139104127639757) (lf 1966192)) (node (lf 12013723795) (lf 1053962173263995018) (lf 1693423836756607032) (lf 12013723795)) (node (lf 10805772432) (lf 1089988771796639890) (lf 3522871) (lf 10805772432)) (node (lf 11879653521) (lf 63229100089443) (lf 3506547) (lf 11879653521))) (node (node (lf 1812062219) (lf 56630687948871) (lf 132507057856721) (lf 1812062219)) (node (lf 5838659603) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 5838659603)) (node (lf 7046766631) (lf 12617996332616565440534) (lf 3244363) (lf 7046766631)) (node (lf 12416622771) (lf 127558852821190) (lf 3416479) (lf 12416622771))) (node (node (lf 112709673787531) (lf 7047028807) (lf 134706483716307) (lf 112709673787531)) (node (lf 221195) (lf 62127843434569) (lf 3350935) (lf 221195)) (node (lf 128654404575370) (lf 51133398278171) (lf 3244381) (lf 128654404575370)) (node (lf 466997) (lf 136904835915977) (lf 117657945423896) (lf 466997))) (node (node (lf 13892722831) (lf 58829979607051) (lf 139104933028083) (lf 13892722831)) (node (lf 8117414157133615890572) (lf 63228026200147) (lf 3227941) (lf 8117414157133615890572)) (node (lf 1450155) (lf 121510733455517) (lf 3359083) (lf 1450155)) (node (lf 172627352502298) (lf 129758144512170) (lf 1687630) (lf 172627352502298)))) (node (node (node (lf 13355786375) (lf 1441222253529727008) (lf 139104396091565) (lf 131956831289446)) (node (lf 7748434236364146507923) (lf 6241755211) (lf 2072701) (lf 7748434236364146507923)) (node (lf 1482925) (lf 7852433491) (lf 3522875) (lf 1482925)) (node (lf 132503030800529) (lf 133606435250403) (lf 3277173) (lf 132503030800529))) (node (node (lf 5033517067) (lf 127007486189767) (lf 132506990739632) (lf 5033517067)) (node (lf 118207768879251) (lf 12322848423588720623686) (lf 8658067577) (lf 118207768879251)) (node (lf 12416524455) (lf 16711868629) (lf 3342673) (lf 12416524455)) (node (lf 12685090997) (lf 127008761233574) (lf 3408255) (lf 12685090997))) (node (node (lf 918828892453707914) (lf 1646791) (lf 1099011914909499570) (lf 918828892453707914)) (node (lf 6107127819) (lf 132505178595533) (lf 3547567) (lf 6107127819)) (node (lf 7315234859) (lf 12765570287405265141786) (lf 3162467) (lf 7315234859)) (node (lf 8120639513) (lf 1080992019110232232) (lf 128653061865496) (lf 8120639513))) (node (node (lf 7674566190327676371080) (lf 120410416455883) (lf 139104664576181) (lf 7674566190327676371080)) (node (lf 1812127759) (lf 63228026183699) (lf 3162407) (lf 1812127759)) (node (lf 1450127) (lf 139103053717661) (lf 3506539) (lf 1450127)) (node (lf 499765) (lf 1941613) (lf 136353267253326) (lf 499765))))) (node (node (node (node (lf 1204359) (lf 8389107757) (lf 68727060930605) (lf 126458467762266)) (node (lf 1204243) (lf 129206375243915) (lf 1117027414004367540) (lf 1204243)) (node (lf 1318945) (lf 133605361361107) (lf 3309867) (lf 1318945)) (node (lf 7583703085) (lf 6376087639) (lf 3285391) (lf 7583703085))) (node (node (lf 13355901063) (lf 1679561) (lf 1135039063399170220) (lf 138554169589866)) (node (lf 117108525703317) (lf 14832738507) (lf 14020102025498287898684) (lf 117108525703317)) (node (lf 1324114368224616454) (lf 1810645) (lf 3522881) (lf 1324114368224616454)) (node (lf 942131) (lf 1612345848116297798) (lf 3424633) (lf 942131))) (node (node (lf 11476787339) (lf 118211393151111) (lf 64329148555347) (lf 11476787339)) (node (lf 10268876937) (lf 114912858267791) (lf 1056881) (lf 10268876937)) (node (lf 15637749897) (lf 16711852185) (lf 3490135) (lf 15637749897)) (node (lf 3825623063) (lf 66527500754985) (lf 113259361976336) (lf 3825623063))) (node (node (lf 5301723147) (lf 1646729) (lf 66528306159669) (lf 5301723147)) (node (lf 1286173) (lf 132505178579089) (lf 3408159) (lf 1286173)) (node (lf 12684992683) (lf 120960977551514) (lf 3359079) (lf 12684992683)) (node (lf 136901614182553) (lf 1630362445917470794) (lf 1277980) (lf 136901614182553)))) (node (node (node (lf 1543626759) (lf 139100905906333) (lf 139104396091627) (lf 138553095848026)) (node (lf 10403094675) (lf 129207314768011) (lf 66528306077753) (lf 10403094675)) (node (lf 2214830105) (lf 133605092909203) (lf 3424567) (lf 2214830105)) (node (lf 11216124826914660876304) (lf 778327) (lf 3359091) (lf 11216124826914660876304))) (node (node (lf 110511187435657) (lf 1630279) (lf 13577380161132188991536) (lf 110511187435657)) (node (lf 5838675991) (lf 14027432077) (lf 139104597409980) (lf 5838675991)) (node (lf 126455112851590) (lf 1540282755446358086) (lf 3293509) (lf 126455112851590)) (node (lf 1482805) (lf 128108608643271) (lf 3219847) (lf 1482805))) (node (node (lf 13624500363) (lf 1035941177416278150) (lf 1666395641519816754) (lf 13624500363)) (node (lf 6107144219) (lf 113813011087502) (lf 3227907) (lf 6107144219)) (node (lf 1342130966025822218) (lf 136353670561944) (lf 3440987) (lf 1342130966025822218)) (node (lf 170428060712982) (lf 136905372803303) (lf 131951059927056) (lf 170428060712982))) (node (node (lf 113809185431691) (lf 58829979623499) (lf 13724918087124272185396) (lf 113809185431691)) (node (lf 8117414157133615939732) (lf 1728595) (lf 3522847) (lf 8117414157133615939732)) (node (lf 12684992653) (lf 12839352759550854397980) (lf 3506535) (lf 12684992653)) (node (lf 3422904347) (lf 130307900137643) (lf 138548935098396) (lf 3422904347)))) (node (node (node (lf 4764917767) (lf 4094107681) (lf 139104127639725) (lf 1982578)) (node (lf 12013756563) (lf 1053962173398212746) (lf 1693423836756508728) (lf 12013756563)) (node (lf 160532187676712) (lf 1089990970819895442) (lf 3359035) (lf 160532187676712)) (node (lf 16174686377) (lf 194620672491619) (lf 3539315) (lf 16174686377))) (node (node (lf 2885804043) (lf 47834057990151) (lf 132507057660081) (lf 2885804043)) (node (lf 188423) (lf 1695823) (lf 1139544861982818492) (lf 188423)) (node (lf 3825606697) (lf 14430134471) (lf 3342667) (lf 3825606697)) (node (lf 12685058227) (lf 127558852821158) (lf 3539325) (lf 12685058227))) (node (node (lf 95118293082253) (lf 7047094345) (lf 134156727894226) (lf 95118293082253)) (node (lf 6107127819) (lf 44535523123217) (lf 3449251) (lf 6107127819)) (node (lf 1417261) (lf 12765570287955625001034) (lf 3342685) (lf 1417261)) (node (lf 466985) (lf 136904835915945) (lf 119856968712216) (lf 466985))) (node (node (lf 13892706443) (lf 12175256455500821782538) (lf 136905641320661) (lf 13892706443)) (node (lf 2214813719) (lf 63228026216531) (lf 3260709) (lf 2214813719)) (node (lf 11879669903) (lf 139103053766861) (lf 3391851) (lf 11879669903)) (node (lf 172627352436762) (lf 1062978719843958954) (lf 126457662455886) (lf 172627352436762)))) (node (node (node (lf 10134610055) (lf 1441222253529661472) (lf 132507057627309) (lf 136354877866086)) (node (lf 29139004497941) (lf 7315497035) (lf 68727329366109) (lf 29139004497941)) (node (lf 12081004712) (lf 7852499029) (lf 3350935) (lf 12081004712)) (node (lf 1466419) (lf 15705358563) (lf 3309941) (lf 1466419))) (node (node (lf 10403029131) (lf 113812943986823) (lf 132506990543024) (lf 10403029131)) (node (lf 118207768879239) (lf 12322848423588720623630) (lf 8658067569) (lf 118207768879239)) (node (lf 15637749927) (lf 14430150809) (lf 3162451) (lf 15637749927)) (node (lf 12416622741) (lf 1908841) (lf 3441023) (lf 12416622741))) (node (node (lf 1171471) (lf 15638012103) (lf 133605831098546) (lf 1171471)) (node (lf 120407060603027) (lf 114912858316945) (lf 3383707) (lf 120407060603027)) (node (lf 4094042157) (lf 121510733439179) (lf 3228003) (lf 4094042157)) (node (lf 8120639541) (lf 1117020816129196200) (lf 136349643374616) (lf 8120639541))) (node (node (lf 7674638247921714299016) (lf 129206509478091) (lf 139104933028053) (lf 7674638247921714299016)) (node (lf 1288081172622163990) (lf 12470404365078758055954) (lf 3211559) (lf 1288081172622163990)) (node (lf 1400999) (lf 139103053652125) (lf 3539307) (lf 1400999)) (node (lf 499757) (lf 68727060930667) (lf 138552290541646) (lf 499757))))) (node (node (node (node (lf 1204363) (lf 8389107741) (lf 13429734148749316948012) (lf 128657491050586)) (node (lf 3422740499) (lf 129207314800843) (lf 1135041812513849524) (lf 3422740499)) (node (lf 270365) (lf 133604958691475) (lf 3326251) (lf 270365)) (node (lf 3288670225) (lf 6376087631) (lf 3375473) (lf 3288670225))) (node (node (lf 13356032135) (lf 1745097) (lf 1974385) (lf 136355548954736)) (node (lf 1237015) (lf 15906480331) (lf 139104664527069) (lf 1237015)) (node (lf 15503532199) (lf 2007253) (lf 3547567) (lf 15503532199)) (node (lf 7717937171) (lf 1612345848116297766) (lf 3449251) (lf 7717937171))) (node (node (lf 13624270987) (lf 127007486173319) (lf 64329148555315) (lf 13624270987)) (node (lf 6789122479188201341064) (lf 114363102478534) (lf 3162371) (lf 6789122479188201341064)) (node (lf 1400875) (lf 16711753881) (lf 3539287) (lf 1400875)) (node (lf 3422871575) (lf 66528037642313) (lf 117657408552976) (lf 3422871575))) (node (node (lf 5301723143) (lf 1663051) (lf 68727329415221) (lf 5301723143)) (node (lf 85837127663781805736280084) (lf 132505178546321) (lf 3440927) (lf 85837127663781805736280084)) (node (lf 15906218155) (lf 120410617757850) (lf 3408231) (lf 15906218155)) (node (lf 101716906541208) (lf 1630362445917470762) (lf 126454307012636) (lf 101716906541208)))) (node (node (node (lf 2617368583) (lf 103915929829532) (lf 132507057873101) (lf 1884262)) (node (lf 12013707411) (lf 981897982156300426) (lf 1693423836756607080) (lf 12013707411)) (node (lf 2214830097) (lf 133605361344659) (lf 3473719) (lf 2214830097)) (node (lf 11879686289) (lf 778319) (lf 3391859) (lf 11879686289))) (node (node (lf 900812294652502150) (lf 56630151028807) (lf 13577380161132188794928) (lf 900812294652502150)) (node (lf 5838675991) (lf 15906611405) (lf 139104597278908) (lf 5838675991)) (node (lf 3288670247) (lf 1540282755446358038) (lf 3342661) (lf 3288670247)) (node (lf 7852171315) (lf 128108608413863) (lf 3375485) (lf 7852171315))) (node (node (lf 7453250302387237781643) (lf 1035945575462789254) (lf 1666395641519685682) (lf 7453250302387237781643)) (node (lf 221203) (lf 1712209) (lf 3293443) (lf 221203)) (node (lf 15772000427) (lf 1794139) (lf 3473755) (lf 15772000427)) (node (lf 170427658059798) (lf 132506789404873) (lf 138548129792016) (lf 170427658059798))) (node (node (lf 9731956871) (lf 58829979639883) (lf 13724936101522781667380) (lf 9731956871)) (node (lf 8117414157133615939724) (lf 50033618231379) (lf 3178789) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 12839492372788570325020) (lf 3178857) (lf 15906349229)) (node (lf 1414163271698956314) (lf 129207851638955) (lf 117661569302606) (lf 1414163271698956314)))) (node (node (node (lf 4765048839) (lf 3825606689) (lf 130307900154029) (lf 2031736)) (node (lf 14161240211) (lf 1679437) (lf 16712114409) (lf 14161240211)) (node (lf 1417385) (lf 1744981) (lf 3391803) (lf 1417385)) (node (lf 16174686353) (lf 194621209362531) (lf 3178869) (lf 16174686353))) (node (node (lf 5033287691) (lf 56630151012359) (lf 132506789224625) (lf 5033287691)) (node (lf 5838659591) (lf 44535523106831) (lf 1056863) (lf 5838659591)) (node (lf 7046832169) (lf 14430134423) (lf 3457359) (lf 7046832169)) (node (lf 12148170901) (lf 1044962122311188646) (lf 3359103) (lf 12148170901))) (node (node (lf 112710479126669) (lf 12101532530700077023240) (lf 134156727894194) (lf 112710479126669)) (node (lf 745499) (lf 62127843434513) (lf 3482023) (lf 745499)) (node (lf 3288703019) (lf 12765570287955625000986) (lf 3318163) (lf 3288703019)) (node (lf 466969) (lf 136905372803273) (lf 1245208) (lf 466969))) (node (node (lf 13892706439) (lf 12175328513094859710474) (lf 136905641320629) (lf 13892706439)) (node (lf 2214813711) (lf 50033618214931) (lf 3309861) (lf 2214813711)) (node (lf 1450151) (lf 121510733389981) (lf 3441003) (lf 1450151)) (node (lf 172626681348122) (lf 129758144315562) (lf 128656685744206) (lf 172626681348122)))) (node (node (node (lf 11208351879) (lf 1441222253261226016) (lf 1135039063399415980) (lf 138553901154406)) (node (lf 46731190542357) (lf 6241787981) (lf 68727329235005) (lf 46731190542357)) (node (lf 1368103) (lf 1745107) (lf 3375425) (lf 1368103)) (node (lf 434227) (lf 16242229475) (lf 3342709) (lf 434227))) (node (node (lf 11476770955) (lf 127008023060679) (lf 132506722107568) (lf 11476770955)) (node (lf 31337759285257) (lf 12322848423588720590862) (lf 1056893) (lf 31337759285257)) (node (lf 12416589993) (lf 16711868617) (lf 3293523) (lf 12416589993)) (node (lf 16443220149) (lf 66528037642343) (lf 3473791) (lf 16443220149))) (node (node (lf 1140973579) (lf 1712329) (lf 2007157) (lf 1140973579)) (node (lf 120407060603019) (lf 132505178595529) (lf 3244303) (lf 120407060603019)) (node (lf 7315267629) (lf 120960977617098) (lf 3260771) (lf 7315267629)) (node (lf 8120639529) (lf 1117024664621220008) (lf 138548666662936) (lf 8120639529))) (node (node (lf 7674638256168252850316) (lf 113813212455051) (lf 139104933028021) (lf 7674638256168252850316)) (node (lf 1288081172622163982) (lf 12470512451469814947858) (lf 3309863) (lf 1288081172622163982)) (node (lf 1368207) (lf 1135028616763703500) (lf 3178861) (lf 1368207)) (node (lf 499741) (lf 62129722712141) (lf 119861129461846) (lf 499741))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb22315c25f0455 0x1592316c2cd04b2 0x16e427145658b72 0xefc30b44e38a3e) (w 0x16e428f462f8c1e 0x18ce06b80fc8c63 0x1cc31ac2dd0591 0x149626d85248c6f)) (q (w 0x148c2d2c5a70b49 0x18e61cd83b28a47 0x123a31dc3410455 0x35c302463d877e) (w 0x13742db84b88c7f 0x19062dc85a289bb 0x1452321c5b90b6d 0x155c27b45158b72))) (q (q (w 0x191611181150a5a 0xeac2b5c4d70ad5 0x190e32185a28c8f 0x192e31e86498972) (w 0xd7a320c6410a15 0x4f41ef464d850e 0x18ae151862a8c9f 0xb8411546518596)) (q (w 0x136c27642e185ba 0x14ac2d085808ca7 0x12e2204c2230812 0x136c2e146558b82) (w 0x3fa276c4ed0972 0x1944166465781ae 0x19661c486028ca3 0x72232dc10b0b95)))) (q (q (q (w 0x80410c465d83b2 0x19860d981aa8cbf 0x10e2331c5150a3d 0xc7c3154665881a) (w 0x154c2d0852a8ccf 0x19ae1b686698446 0x14da336c47308b1 0x156429c45378b16)) (q (w 0x135626a850c8a73 0x145a286c5b90a91 0x152627285178b66 0x1862337c4bf0c31) (w 0x90c163467186f2 0x16f62de84b88ce7 0x17ba31dc33d0c75 0x142a2f7c38f071a))) (q (q (w 0x19040e6450b8b72 0x19de29184928ceb 0x144233cc50b0a3d 0x169c2a0467b89b2) (w 0x19f619884e70a83 0x8aa273c4d509cd 0x16cc2d8467f86ea 0x136626c84ea8d03)) (q (w 0x88a275c1d90c2d 0x134c27c46838a52 0x11cc22b44d3822a 0x1a162d9854a89f3) (w 0xafc274c53709d1 0x1a1e26086168a6f 0xee2344c4c30c2d 0xd7a345c12707a2))))) (q (q (q (q (w 0x7fc2f6468d8512 0x18c42db468f8402 0xea22dbc4b9043a 0xe343004631877e) (w 0x1a4e1c986108d23 0x105c1fa46958c2a 0xf721fac27d029e 0x105e21e843b04c2)) (q (w 0x4022e0c5590b81 0x1a1c309469789da 0x97c131843e8d0f 0x135e26b85888d33) (w 0x179430c836b0c05 0x5940b783f686d7 0x168c2dc857282cb 0x1a6e12382ca8ae7))) (q (q (w 0xa4a34ec5a70b21 0x1a7e16582cd0546 0x8aa2c6c5b90b19 0x168c24a45b98602) (w 0x86c33181f28d43 0x1a962d584c68d47 0x1a9e08a800109de 0x188a2c7c5b30b1d)) (q (w 0x131c00046a983b2 0x96412744c78992 0x73432084948993 0xb3426482c88d57) (w 0x75c0ec85dc8993 0x1abe33181f48d5b 0x146a358c2df0455 0x14542d744db89b6)))) (q (q (q (w 0x12402583f88a37 0x1a861df86a08d67 0xfca35ac3bf0929 0xe3c2f946b7881a) (w 0x1aee32c82870d73 0x1a8a35ec45f0955 0x12ba351c4b703fe 0x12aa35fc45f03f2)) (q (w 0x69435146c1881a 0x19fe1b8867e8d47 0xc9c24246c386be 0x14f42d584ee8d8b) (w 0x162c2bc453d822a 0x12c40df84aa8d8f 0x1b2e0d281f28d93 0xb2a2bac5b30ae9))) (q (q (w 0x10d421046cd85be 0x1b461c983e88d9f 0xf942c885a70aed 0x136c0f845918896) (w 0x1b561e784388da7 0xd9a36bc3290961 0xef424a46d9850e 0x1ad625b86b48db7)) (q (w 0xb2a36ec3fd0949 0x96c12646df8476 0xc7c115424d8672 0x1b8e18483668dc3) (w 0xb322b4c5a70ad1 0x10c16445a78486 0x8c01383388dcb 0x1b9e192822a8047)))))) (q (q (q (q (q (w 0xb1a374c2a904be 0xa941b146eb8472 0x10f40a083dc8ddb 0xc9c11543dd8872) (w 0x1bc612283388ddf 0x1bce115832506c5 0x14a237ac25b0455 0x14a611180010d4a)) (q (w 0x1a960cf81a30d4d 0x12c237bc1bf0911 0xc9c25546f983f2 0x1bf618f835e8df7) (w 0xb1a37fc25b0495 0x96c19c4701850e 0x1bb637683668e07 0x3fa382c5b309c9))) (q (q (w 0x80408581f30a92 0x12e432184928a93 0x1c1e34285ba8c87 0xa42384c16f0955) (w 0x1c2e1b1835f0096 0x19de26186770435 0x1142386c2af0845 0xf92387c3e903da)) (q (w 0xf3421f471187fa 0x152e382854a8e27 0x1c1606b83590c66 0x162c2dfc5bf0971) (w 0x10e40b5870c8e2b 0x156432a470d887e 0x162c2a747178aa2 0x9bc1f483550af2)))) (q (q (q (w 0x15e612183388a9f 0xfc22c5c04b0dc9 0x1c6613e86e58826 0x151238dc19d08b1) (w 0x1c6a33dc1cb0cf6 0x139c0e5471b88be 0x19f633e80fc8e3b 0xcc425c85c10a89)) (q (w 0x1c7e27686328b83 0x16ea390c5bb0971 0x16c625c85b10b66 0x1282297c52f0445) (w 0x13b407e45b38b5e 0x162638a858889db 0x17022a2c5590a89 0x136c2e145bb8172))) (q (q (w 0x1c5625c81f70b83 0x170c289c5270a25 0xb1a293c4b90396 0xb32391c2c90042) (w 0x1bc63788245003a 0x1c961638723049d 0xe92393c0b901f9 0x14ac1114729877e)) (q (w 0xed4013824a8a57 0xeea396c3b30e57 0x193c1dd472f848e 0x11cc255464f8766) (w 0x1cce13e87248e63 0x88a39ac0d706b1 0x6e424442238a5a 0x1252244c45508ba))))) (q (q (q (q (w 0x57c204452d8c92 0x1926172843c8813 0xe941d581330795 0x15462ac85508267) (w 0xe922acc5c10971 0x2e40e545c1877a 0x1ce61b884aa8e6f 0xfcc1f8804d051d)) (q (w 0x15662ac81f28e77 0x1c1e25c870706ad 0x10e239ec2330575 0x18c07f473f879a) (w 0x18c29b80fe8e83 0x1d0e26286128a6f 0x18ca31ec4c10c79 0xe3c29b46338712))) (q (q (w 0x133e26780008a6f 0x2268c4d10001 0x133400044cb8996 0x133627781148003) (w 0x452277c4f10229 0x13d408a44f189e6 0x45627b811489e7 0x12e212bc53104ad)) (q (w 0x16ac2ad44b98b86 0x13de2d584fa89eb 0x132a27dc5ab0a01 0x16b427744cb8b5a) (w 0x14062d0855c89df 0x2298c5a10b31 0x168427840018b42 0x14ae2d0852a89e3)))) (q (q (q (w 0x13ca2adc5850abd 0x155c29f44f38b0a 0x133e2ab84ce8a7f 0x141a111c5570445) (w 0x147426845078a3a 0x147615586ce89a3 0x1c9a2abc4bf0cbd 0xe24382455d871a)) (q (w 0x16161c685ba8abf 0x26400482490621 0x1686137873c8b33 0x86a2d5c39d08a9) (w 0x26422b45ad83fe 0x10641ee45bb8622 0x197e26e851e8b87 0x7ca217c589085d))) (q (q (w 0x32c0f945898402 0x9ec39246cf83fe 0x115c191845c8e0b 0x1c9e02382928647) (w 0x108a39ec2cb058e 0x1d1621c843f02d6 0x1d1e257816f0841 0x87a3a4c39107c9)) (q (w 0x148c24a465f8cbe 0x10e40c183bd043e 0xbb422c474b887a 0x19123a7c19d0e9b) (w 0x146c0fa47518292 0x1c361e6870c8a37 0x86a217c3fd085d 0x93c16547538a4a))))))) (q (q (q (q (q (q (w 0xa4c3aac0470006 0x10923acc7250eaf 0xfc41fc875b82ce 0x19ee0d2867a8ebb) (w 0x150a3afc40d0e75 0xe4c19683e50d8e 0x1d8617a826f0466 0xe4c31e85730e21)) (q (w 0x100c322457388c2 0x1d1c2554403880a 0x12aa3a3c47d080b 0xa1c3ae476388fa) (w 0x1d960df84b08ebb 0x15323b3c1bf0909 0xef421c454d8d3a 0x12ac3b384b08ed3))) (q (q (w 0x1dae15283f08ecf 0x8aa3a4c3fb0e91 0x12c43b6c37b06fa 0x1bee19286fa8edf) (w 0x160420347718ece 0x8fc1e783b28ee7 0x10f4130843a8eeb 0xbfc29f85608eef)) (q (w 0x98c21c42ff872e 0x12261cd84888a7f 0x11ba3bcc39b07e1 0x1152237c4950362) (w 0x123a3bdc4790606 0x11ec22b446f88de 0x37c14683648efb 0x112c04582fc8eff)))) (q (q (q (w 0xa041f8408b889a 0x2f419c42fd881e 0x10c415084088f03 0xf92204c3bf0856) (w 0x1b8a3c1c2a10536 0x9741da478581be 0x1da41d247878776 0x1de4152873a8ed3)) (q (w 0x98c33247898736 0x147c10f478b84be 0xd9404b83128f1b 0x16de10085b68f1f) (w 0xcb23c8c25b0c71 0x62410c47938466 0x11ac234840303be 0x1d123cac4a50946))) (q (q (w 0x1d9a3cbc225079e 0xa441b247998832 0x1c2c1898007012e 0x190c35f821a8523) (w 0x1e6e1a2822a8d7f 0x1e761bb83730455 0xfc41fc82af0eb5 0x13c4281814c8eb7)) (q (w 0x1e7e20c84aa8a07 0x8aa3d0c40f07e1 0xcec11547a387ae 0xf4c1d947a5867e) (w 0xecc12d872c8f4f 0xd1e1a3879a8e5b 0x12c23c7c78f06bd 0x86a3cdc41502ca))))) (q (q (q (q (w 0x3741b147a98402 0x1eb6100821c8f57 0x492372c2810dc9 0x1a7422544fd89fa) (w 0x83425847af8b7a 0x1e4e17a87928f63 0x11023d9c67f0e61 0x97c3cb47b58332)) (q (w 0x6cc04a81aa8f2f 0xd7a3dbc49908b2 0x1cc23dcc2af054e 0x1ee43d247bb86ea) (w 0xaa411547bd8612 0x1e943de87ba8f7f 0x1ef620d84ac8f77 0x19fc11584190e61))) (q (q (w 0x16ec22a47c1860a 0x1f0e207822a8b77 0x1c923e2c2430765 0x19323e3c2c704b6) (w 0x1ba425547c9863e 0x1f3613d878e8f97 0x6360c684ef0a11 0x112c22881af08e1)) (q (w 0x13be3a3822a835f 0x8aa284c2290f99 0xd923a3c67f0ec6 0x11416447638f3a) (w 0x1f2619287c8808b 0x128a3d0c27d0f41 0x89c1c047cd88c2 0x6140c484d28f9f)))) (q (q (q (w 0x1f4e05c81008fa3 0x88e111859d08d9 0x193a373c2a50dcd 0x11d422a47d584c6) (w 0x18d613e86348faf 0xf3433982a70871 0xb6c35847d985b6 0x1bae16f86ea8d63)) (q (w 0x8aa399c2250e65 0x1f6e206878b0df6 0xb2a3eec13f087d 0x1c9e12186730e4e) (w 0xd2611282290691 0x13f23efc0b90c65 0xc7c2d544fd825e 0x6d40d545ab864e))) (q (q (w 0x1f8e20687768fc3 0xfa23f2c2470599 0xc3c3d547e78296 0x25c04885788f57) (w 0x1f563ea83b28fd3 0x1e9a3ccc2290f31 0xaac11547a78476 0x1fb611e82ca8fd7)) (q (w 0xcb23f7c2f5065d 0xb7431d47f185ea 0x19de230867685bb 0x1cf2350c4dd0d41) (w 0x1fce112825b0f16 0x12aa2afc0ab0abd 0x14e42bd47f5892e 0x1fe626d81f48fef)))))) (q (q (q (q (q (w 0x1fee11582af0871 0x1fd620c87f50871 0x1ff6115831f0e15 0x121a2cec4cf0b39) (w 0x3341ab4487864e 0x200627584908fff 0x1342401c39b07f1 0x86a402c0cf01a6)) (q (w 0x1eb2104c1dd0412 0x18da357c2010d5e 0x5dc1dc480784fa 0x202e0bd843c9013) (w 0x2036193831f08a9 0x1edc1b1480f8736 0x1ede1e683b30742 0xd7a408c0750599))) (q (q (w 0x116a409c365012e 0x82c257445b8352 0x205e09383b4902b 0x3ca33bc2010ced) (w 0x4b2046c0ef011a 0x98c115413d827a 0xe6c407872d1033 0x20760b4843c9037)) (q (w 0x8ac0a382af07ed 0xc9c0fa864d0d76 0x117422c8515073a 0x1a8c10d86150a3e) (w 0x1fa404a80c9096e 0xc2c04883390472 0x7fc08386910d72 0x1a8e32c80dd0bca)))) (q (q (q (w 0x75c27583430bad 0x1a8e34886a30d77 0xfdc25181470a35 0x1bea28dc39d08be) (w 0x244004481f87f6 0x15ac3b4482186c2 0x208e33f83628ed3 0x1ae434886f11041)) (q (w 0x10c1b046f18cb2 0xa2416382cd0dd2 0x1bc637486f09043 0x209603a80770011) (w 0x209e32686e90e01 0x45c0b4812d0301 0x47c355420f841e 0x1aae1d983bb077a))) (q (q (w 0x142c1dc85a30db5 0x24c00481cb0046 0x1aac1d08459033a 0xcec2eb861703b6) (w 0x209c25b833d064e 0x19641218821014e 0x8e35c86910af2 0x76c249811f0ce9)) (q (w 0x1e9413186170772 0x116413d845f0456 0x1fa405384b70dc6 0x2405d85d70126) (w 0x20840118651003a 0x1a442bc86590486 0x1bc433946758d72 0xecc131822b04f6))))) (q (q (q (q (w 0x208401186750742 0x1a441218579104e 0xb1a011c6590d72 0x1a4441083390de2) (w 0x72a33ac6b90cb2 0x16a428986ab834a 0x185c25b83bd092a 0x76c05386aa8b53)) (q (w 0x175c19c87a50c2e 0x1ae433a827b0c76 0x186236dc6910cb2 0x124c1fd84610df6) (w 0x142c36385a307ca 0x184436d84b70a1e 0x1e9430b81db04ce 0x19d413d863b0bae))) (q (q (w 0x196441386950c2a 0x8c30786910d72 0xfec21c86128db7 0x1b1c2d183e50d6a) (w 0x18ac355850f0a16 0x185434a85a90db6 0x209c30880230c1e 0x185c0ed8267014e)) (q (w 0x18ec2eb83390f4a 0x196435c867504f6 0x7400441db8d22 0x203422e86510126) (w 0xce41ce882103b6 0x196435c8691104e 0x81c28d401d8046 0x2404a845d08b2)))) (q (q (q (w 0xaa43ce858b0bca 0xd7c064861906d2 0x9ec37687b90d86 0x8e41228023096e) (w 0x196434886b9003a 0x8ac3e4865883b7 0x1ae400e823903b6 0x76c11585ab0d22)) (q (w 0x1ae400e82390046 0x1a8c1b141db8d22 0x9140048659064a 0x142e35c8691003a) (w 0x143e08b8191082d 0xdcc25182070bc9 0xdcc2f2451b86d2 0x16a606480cb06c2))) (q (q (w 0x14f22d5c33b0d21 0x22c0a481a1078a 0x16340fa81f3074a 0x16bc10384db0aca) (w 0xdcc28d85e50b6a 0x19641a7838d096e 0x185c3468461062e 0x1b0c30c85a90b56)) (q (w 0x184434a850b0512 0x8b4011860f0cb2 0x1a4435c801d0472 0x19643e481db0c2a) (w 0x1a8c00440238d72 0x9141af82a90b16 0x8c115827b06ce 0x196435c801d0472)))))))) (q (q (q (q (q (q (q (w 0x2094328401d8d22 0x1964180830b0d72 0x7600e8691066a 0xbaa011c7110c31) (w 0x24c004408b8546 0xd9419087be83b7 0x6e40d5420786ce 0xb2a1e2c45d08aa)) (q (w 0x100425044b78cce 0x146e184845c8a17 0xc2422a81b908b9 0x14f40d5845c8a7b) (w 0x1bb4379453d8612 0x163613183b88acb 0xeea2b2c7030ac9 0x96410345a98486))) (q (q (w 0xe02103c2cd0592 0x96625784ad055e 0x16ae13383fb07ed 0x7222dac58f089d) (w 0x12dc2bc4659834a 0x194225bc2430b4e 0xeea333c31f066a 0x1b3233ac01f0042)) (q (w 0xf341da423d847a 0x67c10181f08d23 0x1a5634c87c28407 0x10e2127c25d049d) (w 0x206424c425d87ae 0x115c22a80990cc2 0x12b235ac4730d47 0x1ad235cc4130fc2)))) (q (q (q (w 0x115404c86b9101a 0x1a8a35ac47308ae 0xa9c1fc46a3901a 0x18c2a446b987e6) (w 0x15262fc85cd0c52 0x1aba16bc2d70a6d 0x14de2e285fd0316 0x4ac1dd82490695)) (q (w 0x171a2e2c0990012 0x19bc29b82d70b0a 0x171406381050a92 0x6dc3308147033a) (w 0x9242f78025045a 0x5cc00d807d0e46 0x16641b280c90cea 0x6ac004812b0776))) (q (q (w 0x103c1ed81510132 0xabc15582a70562 0x1ae40d58119044a 0xeec1ed401b8132) (w 0xcd40b9817d087a 0xfc414082a30b76 0x198408c84990036 0x1a8c11286b90356)) (q (w 0x115c22a80990d6a 0x10441f9401b901a 0x80436984b8804b 0xcd6155842285af) (w 0x92a1edc43b087e 0xe6c1da44118f0e 0x152636b84848a6f 0xfca2c2c41b0a1d))))) (q (q (q (q (w 0x120a20ac14f082a 0x103421d44838a92 0xaee13782ba8a93 0x12b22ccc30d0499) (w 0xabc21045c588e6 0x171e22f874c8843 0x10862568421095d 0x1db4154867f0701)) (q (w 0x53c01245cd8652 0x17be06f8364804b 0x10b233ac22905d5 0x1d9436046a3877e) (w 0x173425846af881a 0xf3421d45cd895a 0x1b4e20d881c8d9b 0x114236bc04b01c1))) (q (q (w 0xf643ee46db8d3a 0x1bb620684ac8dc7 0xd62378c47f0955 0xb9c11546f384de) (w 0x1d3613187908e23 0x8aa3b2c3d50769 0x38a3c8c40f079e 0xa1c16447bf8096)) (q (w 0xe4c32385be8f87 0xbb42a887fe8c8f 0x126419386948fbb 0x141c29a43db87b6) (w 0x1206240822a8a0f 0x173425782ab0ddd 0x147234ac25f0dd2 0x11e439c451d82d6)))) (q (q (q (w 0x1ce625f87ac8ddf 0x97239ac3890e69 0x12ec3e647ad85be 0x1b7625e86dc8f9b) (w 0x16823f7c3850fdd 0xe3c3a045a1870e 0x195e1c48656871f 0x1fca3a0c3870f25)) (q (w 0x12ec104479384be 0xe361c687d28413 0x153a325c4c10c95 0x894382454f870e) (w 0x1d2e261874a8e0b 0x16da1c2c3850fe1 0x12fc16b45b7897e 0x1d861c5876085af))) (q (q (w 0x1a2204c4c10811 0x1caa034c00109be 0xe9a26fc6390736 0xa1c103472b8726) (w 0x9c1d7813c8fa7 0x4f602684c8804f 0x10921d7c1bf0931 0xeea3f8c3f30d72)) (q (w 0x1fbc30044118822 0xfa23f9c6150c06 0xac43a2481984de 0xac402d47458872) (w 0x1f6039807c80b7 0x120e20d84830f79 0x1f323f2c0770fc9 0x128a25dc4bb0b62)))))) (q (q (q (q (q (w 0x15442d783570b8e 0x12ba2d8c65509ba 0x32c2f145c78e12 0x1c2623984988bc7) (w 0x20762f9826f0c05 0x174a2f1c0d70bc5 0x1622e9c0b90156 0xf607980ed007a)) (q (w 0x159202cc2e3087d 0x12f42df45658612 0x209605c81cc9043 0x209e0eb81090435) (w 0x452158c2b10849 0x1a22414c1310362 0x1fca415c66f08fe 0x76432f47f38a8a))) (q (q (w 0xafe11982be8cbf 0x20b60b8816b00fd 0x6c423687d10b3d 0x20be14683f88363) (w 0x492397c12b0e5d 0x123425040138026 0x1c434d448d885a 0x20c614388128d37)) (q (w 0xb22391c2870e45 0x131a419c06d0512 0xf3424c483581a6 0x1d960938764906f) (w 0x13c43b948398736 0x1dce3fc84b889e3 0xb2216bc01d05ad 0xc8c18847f982f6)))) (q (q (q (w 0x37436c431188ba 0xe6c17e881a8647 0x12e600e84b89077 0x131a41ec21d0a4a) (w 0x51c0c0483f816a 0x82c106811c9083 0x21161e885489087 0x106c25887770ed9)) (q (w 0x21263bb867e908f 0x190e00e84c30c85 0x133218dc31b08e1 0x74390447189ee) (w 0x21360f985171097 0x6e60da81b9095d 0xf2a427c473095d 0x94e1d383ab04a6))) (q (q (w 0x10f434c82af0455 0xf2e06788348757 0x2c441f4835899a 0x214620c822a907f) (w 0xc6e226831b08a1 0x134c27a859f072a 0xe6c35a44f5899a 0x214e04c81aa8d6b)) (q (w 0x10f242ac479095d 0xc941d54857881a 0x21661cd84108757 0x10f421f841d0f45) (w 0x1c461728710883b 0x7e425a441d883a 0x98c3b647a386d2 0x1b5242dc709109e))))) (q (q (q (q (w 0xa7420546d585ce 0xf3c173843e853b 0x1b5636a876e90bb 0x1d5a3b7c57104a5) (w 0x30c03d47578f26 0xf6e1ed843a90bf 0x15720c3c187043d 0x133238ec0b90e3a)) (q (w 0x5a4366486183a6 0x98c1a5486382de 0x10fa1a5c499064a 0x219617183d90336) (w 0x16ea2e9c32b0ba5 0xa341fb486788e6 0x15fe263857e90d3 0x17fa435c19d0ab1))) (q (q (w 0xe841da45ff8172 0x83402a80ee90db 0xacc04687be80ab 0x21be1e8843e8f7f) (w 0x3ba111c2550445 0x6942ac47bf8f7e 0x21ce0ec85ea90e3 0x126243ac1d90bf5)) (q (w 0x11420f2c1e507aa 0x3aa43bc1a505ea 0x10ea0b6c21102da 0xbc429447498e92) (w 0x14a620c873e85e3 0x35606a827306b5 0x5040b1c1630239 0x21e632b860c8283)))) (q (q (q (w 0xd3243dc0d70c19 0xa9c39e434d8452 0x21f61218673087a 0x8a4140875b0f1d) (w 0x16e0b8805a90ff 0xafa0b8c1710561 0xe1c15d42b18716 0x3561c480d48577)) (q (w 0x120a15fc4c10d45 0x13143ca43898236 0xe1e1c386f28717 0x10ba241c4c30cbd) (w 0x66420e442f897a 0x13161068846883b 0x19d232fc2fd10fd 0x59c08e4675844e))) (q (q (w 0x1bce1fe86108d47 0xb223cac16f0fe1 0x1ffa0bac3f702ea 0x145428681f30e9e) (w 0x1d3e184835e8a1b 0x20ba423c0cd070d 0xde41b1482f82a2 0x3c60db80f090ff)) (q (w 0x1120dbc3790bd5 0x77c0c34045809a 0x22062e1822a830f 0xb1c11282a707b9) (w 0x147c35f48838e7a 0x12a442446bf89ba 0x212635882c68953 0x117201ec1130079))))))) (q (q (q (q (q (q (w 0xbc2442c095012e 0xb8c41942f185f2 0x1c2c141835e9067 0x19cc1528726910f) (w 0x222e1e6872c9113 0xd5a446c2ab07e1 0x157a1abc01d01ae 0x157e30885d7103a)) (q (w 0x16c600e886b0b61 0xdfe112822706fd 0x16c606b82010b61 0x1ffa2dbc01d0b6d) (w 0x1bcc30947178e2e 0x180c33785b08de7 0x17922d8c61906d2 0x41c2f247ff908e))) (q (q (w 0x184440e8734908f 0x1cd600e87210d0a 0xe0242ec19710b9 0x1e241cd82af0ef6) (w 0x1f3e11287ce90d7 0x1c5e00e87170bc9 0x1d2a447c6890e69 0x1e24447860b03b2)) (q (w 0x1ba41b488471102 0xc941c082af0f9e 0xda439a474b8b62 0x1f6c30186890e6b) (w 0x1d2e2d8874b06fa 0x1a1430887ff0be5 0x1a1c00e83690e42 0x1c6c2ac47218e96)))) (q (q (q (w 0x3340ff82ed0c96 0x179430987170c1e 0x21ac00e86870c2e 0x16c43a583690e42) (w 0x1a8430745598c06 0x175c0f087350e9a 0x185c309876d0c76 0x15641be874b0d0e)) (q (w 0x786301801d0b62 0x7841a188470abd 0x16c43b6860306d2 0x14622acc1e1067e) (w 0x6d40fa84590fba 0xfdc0b2811d028e 0x7e4239866507b2 0x95a0b2c01d019a))) (q (q (w 0x14bc169822f0782 0x87410d87d1017e 0x27c0b286130e86 0x147c27080e7013a) (w 0x183c066810d0a1a 0x11cc2f985d70bca 0x180c00e81f90686 0xa5c15482af054a)) (q (w 0xda4435838104b2 0x7842d88473064a 0x78419f876d0ab2 0x4ac1dd409d8b62) (w 0x1bcc30c409f8492 0x3362808580817f 0x602073c01d0e0d 0x7407e410d823e))))) (q (q (q (q (w 0x40600e810081fb 0x3fa0b2c01d0659 0x7408140ff803a 0x78600e83588207) (w 0xcc212bc01d06a9 0x741994259803a 0xcbe00e832e865b 0xaf2198c01d06b5)) (q (w 0x7416042bd803a 0xcce00e86968583 0x13721aac01d0a4d 0x742de4359803a) (w 0xf0600e865486b7 0x1c5226ec01d0b7d 0x7427644e1803a 0x140600e864689db))) (q (q (w 0x192a286c01d0f5d 0x7425d4527803a 0x120e00e84828977 0x10ba2acc01d1041) (w 0x743b9442f803a 0x16c600e88708abf 0x14b22dec01d0d41 0x7433e452d803a)) (q (w 0x191e00e871e8b7f 0x121a00ec01d0d7d 0x192e36688370836 0x16fa32ac5510781) (w 0x151412c40ad815a 0x16ec23b811c8cfb 0x1a8602880ea8d2f 0x15e2174c2a305d1)))) (q (q (q (w 0x5ac38946bf8616 0x194c25c416b8e7e 0xe2a383c1030de7 0x12e41ac85250b5e) (w 0x212a38ac4bf0402 0x99401747178d02 0x9962aa836c805f 0x103439f82db0fb5)) (q (w 0x97c12d870086db 0x11442a683308e03 0x1c6e17a80e68a9b 0x1c7e17382e50e8d) (w 0x1c72390c0cb0e39 0x15141c24735834a 0x152e2a583308e97 0xa3a2bfc57f0815))) (q (q (w 0x65c03e4773854a 0x1e7c15287f880fb 0x10e424b87430cde 0xcec3d286b1087a) (w 0x19bc3d284190e86 0x4f23c4c6890e86 0x4f60a9800300ea 0x1ac4115873f0e65)) (q (w 0x1cd430a47338f5a 0x10641eb87588e6b 0x215c21e8713087e 0x1b4c0dd811c8eb3) (w 0x35c39a47ad8cde 0x1b24369811c8f5f 0x1a623e7c66f0962 0x89c3a1865102f6)))))) (q (q (q (q (q (w 0x1b8c3d6465184b6 0x4ec0c046e38d12 0x4f408e84350586 0x1e2424c81bb0dc6) (w 0x1edc25786fb0836 0xc9c337867f063e 0xa1c328827b0456 0x17432d80fe8587)) (q (w 0x1bec16184330596 0x19bc18f88230192 0xb0e328827b0456 0xe4c3eec80d0c29) (w 0xb0c272857507ca 0x1edc308839d0c1e 0xc9c33f828704ce 0x8ac37d83fb063e))) (q (q (w 0x1a24337865104f6 0x196c05685d68587 0x8b434483470c02 0xc7c41180c90586) (w 0x19bc32887890456 0xc4a056c74304f6 0x1b0c409831f0f82 0x19bc32887890cfe)) (q (w 0x2b63448743015a 0x1b8c427817910d9 0x8ac1938325106e 0xf341b6873f0832) (w 0x2b439282c90eb2 0x19bc3c486510d12 0x218c0da811c8587 0xe8409d884f08b2)))) (q (q (q (w 0x20dc1e683b30772 0x1c0a981808627 0x218c21a83b10cc2 0x213c398845908aa) (w 0x19621b6c8370cde 0x47c2a3851303a2 0xe8430a83b5070a 0xc4c11682c506da)) (q (w 0x1e2430083cd106e 0x1f6c37480ad0c06 0xc7c193866f05b6 0x106c37d43b18d62) (w 0x542ce44e58cde 0x151e364811c802b 0x19bc24c83d90866 0x180432d87ae8867))) (q (q (w 0x180c272843303a2 0x1ac419386e9015a 0x115434487890586 0xc9c18f83b1073a) (w 0xb0c16d86b10fb6 0xb0e3a1866f0d12 0x19bc13e87db0e85 0x1fd414944338586)) (q (w 0x2a400a44e58eaa 0x1a743f78385035e 0xf9200ac2f50a82 0xe4c00a8577103e) (w 0x175c01884550c2a 0xc9c18f83450526 0x126c31582db062e 0x1a2426182670cde))))) (q (q (q (q (w 0x180c3c486010e86 0xe74161860f015a 0x10cc27284330c22 0x19bc34487430dce) (w 0xb0c05686510f12 0x20dc37184ae802b 0x1b9c20c822b064e 0x1a243a183b10e7e)) (q (w 0x5416186510cde 0x20cc02d807c802b 0x1cc0cb818080b7 0x1d5c02d802f0032) (w 0xd1c3d287c7027a 0x20dc206820b0832 0x47441584af0dc6 0x219433787cf0836))) (q (q (w 0x6634480150e86 0xbe00a82e30e85 0x16e1eb8197087d 0xbc00c81970755) (w 0x17cc00ac743002a 0xfec3b485428033 0xe4c11987610e82 0x14ac16a85ca805f)) (q (w 0x7b41c383310632 0x14c408e81ad0636 0x102c2c081970322 0x163c15d88190292) (w 0x159c29c85510aea 0x19bc24d83a50ada 0x1d0c21386890916 0x1f61c9801904de)))) (q (q (q (w 0x2a617d81a70a99 0x2b60a581490afd 0x4f60fa87a3070d 0x15f42bd84db0aa2) (w 0x126c05480ad1032 0xc7422541ed84de 0xbcc2bb854f0d3a 0x131c05686831032)) (q (w 0x8dc0f680db01b2 0x19bc24d807d045e 0xe4c00c8743084e 0x6bc18e859080fb) (w 0xf942bb869d06a6 0x36c0a5813c815b 0x2a606c80a881b7 0xbcc19880ad04ad))) (q (q (w 0x2a4268859f0a5e 0xe9400b822f01b6 0x136c2b48551074e 0xf942be85770af6) (w 0xef424b83d900fa 0xa5c20c843d0872 0xe4c01786010f4a 0x122c3a1866f0936)) (q (w 0xbe00c826f0d12 0x16ec3d2809d0f3d 0xbc30a8473101a 0x1a2400a866f0c06) (w 0x98c24c402f8e86 0x11543e080990cc2 0x179203ec47309f2 0x65c32d87350196))))))))) (q (q (q (q (q (q (q (q (w 0x1eb430084af06f2 0x10640e8813f0f4a 0x1f421c843f0932 0xe743078611005e) (w 0x26633786890e86 0x2a633f87f50ff9 0xcfc14884a70131 0x894113826304ba)) (q (w 0xe74017807d0152 0x1a2400a866f0c22 0xfda017c60f0e86 0x215c3fa82a502e6) (w 0x19bc01787db081a 0x2022017c7430d12 0x12bc192822b04b6 0x11cc384813f0f5a))) (q (q (w 0x10643d2872d0742 0xf34389873f0cca 0x1a2400a866f005e 0x222c307402f8e86) (w 0x180400c83fb0ec2 0x1c2c30186110676 0x5437482e50fb6 0xc7c19384550c2a)) (q (w 0x1a243a1802f0e22 0xbc38886fb0cde 0xdb200cc7430cde 0xe74189824b0042) (w 0xcec18f87db0742 0x1c441728019064e 0x1ba434480150cde 0x663a1802f04be)))) (q (q (q (w 0x6440ca86f10239 0x1f63a186890cde 0x1f421d84970f3d 0x97c00c82eb0556) (w 0x1a243a1802f0dd2 0x7d200ac0150cde 0xa3a00cc16102b6 0x6443bb402f800e)) (q (w 0xaf4274838e80fb 0x2a61eb843e8133 0x195a056c41b0f61 0x1e3206cc0d70a96) (w 0x64421e40db86b2 0x56e33f84ae827b 0x58600a85ad0bc9 0x1cea0d7c40d0b99))) (q (q (w 0x13720f6c3f10546 0x8c41d2423789ae 0x9dc283814c8497 0xcc40ac803b0536) (w 0x15440fb81f306ae 0x11442ca859309b6 0x151419641f781ae 0x9762da884a84af)) (q (w 0xcc408182b90659 0xa3e171843c84ef 0x202149c7530971 0x20a14dc06f0052) (w 0xeba15dc05705ca 0x1b1c26e42c38376 0x12f41ac85b285ab 0x11fc21042eb87fa))))) (q (q (q (q (w 0x70c12942fb8236 0xc5e29c83c084a7 0xcc20bcc1790595 0x1c5c252433f84de) (w 0x340a486a686a7 0x13b407f81f5006a 0x212c28b83c109b2 0x18e031809886af)) (q (w 0x14ba04cc3170b41 0xf0218bc2d305a2 0xd4a1b6c2330cfa 0x96c37343538402) (w 0xd8a1d2c2c90596 0x16b21afc35f0dae 0x5442543a7820e 0xb5616a83e8875f))) (q (q (w 0xe161c285ff04b1 0x13c21d8c0d70c11 0x106c20b440b8542 0x6942704417822e) (w 0x2bc33d82588843 0x1aac33c87a88867 0x59c1f681528897 0x1d8a0b3c181008a)) (q (w 0x103c39943ed8502 0x128418e846c894f 0xd642d7820106a6 0x12f6374867288db) (w 0xb24165802702cd 0x65c0398059051e 0x20d407f402785c6 0x2d40e981d503fa)))) (q (q (q (w 0xccc06d883d0ca6 0x13320b3c0150972 0x3ec41f81f303f6 0xd541e5886081f7) (w 0x136c35280fb09da 0xfe207dc0150972 0x102a145c28b02a2 0x19c07d415f82be)) (q (w 0x7f40ea828f80ca 0x147c10e821f02ce 0x86a0b3c01506b2 0x4bc09a81c903d2) (w 0x14140a6440b802a 0x13a6055864689cb 0x1bd2278c2870c59 0x1b7a23ec49908fa))) (q (q (w 0x1ba41d5450585c2 0x42608485d68757 0xba2283c6930c1d 0x1bcc32b426184c2) (w 0x20dc1a281e685d3 0x45c08d841d08ea 0xb3415182ca83cf 0xd1617681648547)) (q (w 0x1e1a284c3750a11 0x9ec166412b8256 0x10fa295c077048a 0x1c411e43d987b2) (w 0x11e41828458847b 0x150e43f8846887f 0x1e622a5c47308a9 0x12fc3d4454d86ea)))))) (q (q (q (q (q (w 0x159e34688868a9f 0x197a0c3c4c3030d 0x12fc225456d8dca 0x141611385048897) (w 0x721c2c32b0709 0x5410e401d8986 0x130626085bc843b 0xd4a261c11b0c95)) (q (w 0x1b041894353897e 0x1c4c0f383348627 0xabc2e241e78d9a 0x1fac16442af895e) (w 0x81428543358c5a 0x207406b8062840b 0x18e2e582b50c06 0x7b421e81410871))) (q (q (w 0x17520a0c6b9081e 0x5b407641ed8156 0x10e606b85f082db 0x175a19fc0d7067d) (w 0x38a25fc60309d2 0x18c30840438086 0x11c14a40638be6 0x41407788468a17)) (q (w 0x185c31788008aef 0x189a2bdc6870c26 0x5043af457d83b2 0x213c0b787308aff) (w 0x163e0ec854e8b03 0xaf61f287f70579 0x26a2c8c18b1079 0x11ec40a409b8176)))) (q (q (q (w 0x165611981648b27 0x16761f886a307f1 0x168619286e90ff5 0x172a2d6c2ed065d) (w 0x1e12087c5e5021e 0x6541ec428d851a 0x6e23b801a87b3 0x1b8422c459d8b3a)) (q (w 0x11ee08e847b0372 0x7c401c81570a05 0x106425845b383e6 0x19aa2dac76d0456) (w 0x1a041d742a18542 0xe1e32a83868b77 0x21122dec1d70ba9 0x8d412c45cd832a))) (q (q (w 0x9660028598846b 0x166636682ab0e25 0x2a2253c229094d 0x2212054c22b0d62) (w 0xdec42a464b8736 0xa94339809c8ca3 0x195620c84b106ea 0x8fc1e788090d31)) (q (w 0x8fe34a86550456 0x1f6a0a0c2fd0281 0x1c0411543cf8a9a 0x14e416046558f92) (w 0x10343b5875e8583 0x11cc1a3834a8cbf 0x203c3a6822a8697 0x19ae0d786648cc3))))) (q (q (q (q (w 0x184c30885070045 0x19be3f983c08047 0x18ca157c473055d 0x220a271c54f09c6) (w 0x11402746338d62 0x1b42c5827f00a6 0x13e3ca83f2808b 0x5e2029c5990f49)) (q (w 0x90c3e285a9086e 0x5e6151822a80db 0xb1c444874d0dcd 0xa8e374809d0486) (w 0x9f420781750879 0xc3422d417585b6 0x6ac3f080f0858f 0x5e6121817881e3))) (q (q (w 0x11641d680930671 0x17ca1d6c49708aa 0x11b21c3c611070e 0x1f4422384378b3e) (w 0xff410183e705ae 0x12e426d85590d8e 0x10da22dc20105d6 0x88c21644378fa2)) (q (w 0xf9c16b845b088e 0x156436384d70406 0xbac18e84b909b6 0xff41a9829f0402) (w 0x80c12a87508407 0x10bc21681d5053e 0x14942ac84d70aae 0x804175831d0972)))) (q (q (q (w 0xf2a101c3fd06a6 0x18608080fd00c2 0x34427680890661 0x72a044c3c10aa2) (w 0x144c05584ed03d6 0x1f8c0d742238972 0xbdc0598276835f 0xbde0d7885684ef)) (q (w 0xa1c12280770599 0xbde0fc82f6848b 0x13b414981eb06a9 0x8942e1442d802a) (w 0xd94133870e885f 0x111e43f837905da 0x116222dc3910fa9 0x16da236c3290642))) (q (q (w 0x10c226bc18b0216 0x1622acc491042e 0xabc30a4059832e 0x146e28d8614855f) (w 0x180222ec45d0c29 0x19b430a458b8172 0x19b604e87308b87 0x14b212cc2590c29)) (q (w 0xf1c1698431042e 0xb4e00a83590b0e 0x7740ef84030919 0x14bc3e880150432) (w 0x5411b843083bb 0xbd4230850c846f 0x35c2c443c7802a 0x34606882768807))))))) (q (q (q (q (q (q (w 0x4d40d281d30b65 0x6e1cd801a84ef 0x1852184c3090c29 0x11dc30a41a98352) (w 0x115e22b861488ef 0x185222ac4550c29 0xe6c30a445988b2 0x121622184848737)) (q (w 0x18521d0c4430741 0x5410f445388a6 0x86600a8218843f 0x185218ac4430629) (w 0x11e430a447388e6 0x123600a849288f3 0x123a249c0150929 0x54248448f802a))) (q (q (w 0xc0e18186148923 0x1852182c3050c29 0xc3c30a4307860e 0xc361868614861f) (w 0x1292215c0150855 0x542504495802a 0x128e00a84a28943 0x86a23ac4750c29)) (q (w 0x54218421b802a 0xcce00a83328863 0x1b121cfc443073d 0x541aa44a58886) (w 0x14b6398861486ab 0x1d9a244c4890c29 0x1dec30a452f8886 0x18e631c86148b13)))) (q (q (q (w 0x12e21acc01506b1 0x541ad44b9802a 0xf0600a83c086b7 0x11ba26ec01509b9) (w 0x54270446f802a 0x19e6377861489c3 0x1852276c01509d9 0x110c148467b8ef2)) (q (w 0x1a1e3dd86148523 0x1dc2344c4430f1d 0x1eac30a468d8886 0x14f629e86148d27) (w 0x1402351c81b0c29 0x542864501802a 0x13e627c86148a1b 0xe2226fc4df0c29))) (q (q (w 0x171430a43898886 0x1b163be86148b8b 0x1852363c7090c29 0x1ecc30a43c5878a) (w 0x1b7e00a884c8daf 0x1852370c015104d 0x110c24345658aca 0x1b8e00a883c890f)) (q (w 0x1852377c85b0c29 0x1ad430a43118622 0x1bce40186148d6b 0x157a37ac8390c29) (w 0x542d8455f802a 0x15b6221856c8b63 0x1532323c0150c8d 0x221430a454d8886))))) (q (q (q (q (w 0x27604e86148e03 0x39a384c74f0c29 0x110c26140e7802a 0x1c3e00a871a8987) (w 0x185206dc01501b5 0x1a5c30a471790ce 0x152e2a586148d2f 0x10821d3c015074d)) (q (w 0x541ab4421802a 0x13a600a84e886af 0xdb229bc5370c29 0x5416a436d802a) (w 0x26600a809885ab 0x1852383c0150e0d 0x110c28441e783ce 0x97600a825c8a13))) (q (q (w 0x81221fc43f0c29 0x1f5c30a4205802a 0x16062c086148e37 0x16422c9c5930c29) (w 0x541494591802a 0xba600a82e88527 0x12fa146c28d0c29 0x11ec30a44bf802a)) (q (w 0x16762ce861488f7 0x1852151c2a30c29 0x194430a423f847e 0xd2e1a586148ca3) (w 0x1852163c2c70c29 0x198430a464b8c96 0xe1e00a83868cc3 0x10da101c0150405)))) (q (q (q (w 0x110c3374437802a 0x110c1e7466f802a 0xeb61d68614879f 0x222111c0150445) (w 0x216430a4089802a 0x11b623686148887 0x185200ac0150ab1 0x19b430a45599076)) (q (w 0x6e00d86148cdb 0x7f40f781570439 0x7540e981c5099a 0xa4a0f7c4db0a4a) (w 0x63c08e421d83ae 0x106424046158326 0x1252240c4b1095e 0x38c07747318d02))) (q (q (w 0xefc395408d811a 0x1cce0d2835481df 0xee239ac0670205 0xd3239dc2490252) (w 0x1bf4344434d844a 0x1c2c18f82908dfb 0x1d060fc86e28523 0x8a414083750d11)) (q (w 0x1f3415084a08453 0x15041ad42a188c2 0x1ea3a1c7ef0d13 0x5a4108474d818a) (w 0x1d460ce84588e9f 0x1c223a9c2ed08a9 0x6e40d547558502 0x19fc20d807c8eaf)))))) (q (q (q (q (q (w 0xd94064855c80fb 0x1c2430080ad021e 0x1b4c35887110116 0x1f425881690eee) (w 0x12e4329841b0cf2 0x43e17387b48117 0x171a173c4970875 0x5a421d807d092e)) (q (w 0x1f620d807d0962 0x5a420d84a90d19 0x1f6045807d0712 0x98c22081690711) (w 0x1ba419283490456 0x46c25285c70836 0x98e32483808117 0x66413186d50b09))) (q (q (w 0x11e4258807d0cb6 0x22e045841b095a 0x22c0ccc20d108d 0x1ac429f83dc8117) (w 0x12b404e82a308f2 0x66420d83890962 0x43a045c07d0116 0x1db4056410f87ae)) (q (w 0x211c32d841b021e 0x644366408b8116 0x6660c884c4821f 0x98e2f081ff0525) (w 0x166c2b882530635 0x74c0ea84f309a6 0xb9c3e5843c84a7 0xb9e20d81910a1e)))) (q (q (q (w 0x43a0b0c4eb02c1 0x178c365410f8836 0x13ac10d851f0a2a 0x664087838903f2) (w 0x43e04582e700fa 0x76424885230435 0x10ec1de861705cf 0x17121a4c08b0836)) (q (w 0xe26374841b0da6 0x64408783490b02 0x13ac2f1871c8693 0x67420b82a30c02) (w 0xaa41c0832108b2 0x66403e8169087a 0x117c3de841b0956 0x22e045810f0692))) (q (q (w 0x22c20d83890955 0x22e087834908be 0xca41c082a90279 0x22c0fc84b1095a) (w 0x1f620d807d0332 0x4e0e580130391 0x1a62045c0bd0011 0xdec32d822b032e)) (q (w 0x1632087c84706fa 0x24c2b2413d84b6 0x24e29e851b0e02 0x1b5a0e4c45f0ea1) (w 0xdfa190c40d0f16 0xca637485a10cca 0xd6a125c2550495 0x76410d42558d3a))))) (q (q (q (q (w 0x12e429282188437 0xe5406684068433 0x1c3c24f825c819b 0xd260d282f50b62) (w 0xcba1bfc5bb0db9 0x12c07543818d12 0x95c1e040418082 0x44608886a084af)) (q (w 0xbb405383810c01 0xe260ec842c8703 0x1060828041108d 0xe561ad81a50db5) (w 0x50219bc3370701 0x2fc1f241418f42 0xf5e1ba834a8703 0xa4c371831d0361))) (q (q (w 0x170a0d8c2eb06fe 0x15140ce832f05da 0x175c05783c106aa 0x153c13b8738815f) (w 0x60c17b43dd8402 0xbde0ec821f0436 0x101e1cd87a10cc1 0x90c14387c91091)) (q (w 0xe6c17e8660882f 0x1f6c3ec868c8837 0x15ac26e443b881a 0x192c18786d88923) (w 0x127e1cd8092892f 0x1c6a1b8c37109dd 0x101c2ac44a9860a 0xc1e183871a898b)))) (q (q (q (w 0x12ca279c7110879 0x13b2193c32706f6 0x36a1bdc5d70156 0x1c8a287c18b0216) (w 0x14563ae8287111a 0x3861b2881301c1 0x148e11583010d85 0x198229ec6470c05)) (q (w 0x27a29fc39b0dca 0x49c08e45598736 0x7430b4571829e 0x50c063810509d6) (w 0x14dc0a7811d028a 0x11740d4808f0ae2 0x19b4004834d061a 0x19ec13e8285054a))) (q (q (w 0x14fc33086b90826 0x1222047c5590736 0x50e1cd830d0fba 0x15640a181510011) (w 0x50e1cd86610d72 0xe6c33081510d71 0xeb40be8536828b 0x50c0a28009061a)) (q (w 0xe6c33086b90ab2 0x29c25b408f811e 0x5161e1848e8287 0x53e2bf865f0d5d) (w 0x3f60e584e701f9 0x1f0a13ec3d50e75 0xe7432a864d0552 0x254048851b04b2)))))))) (q (q (q (q (q (q (q (w 0x48c2674091812e 0x2e439b81cf1052 0x25e1a88594812b 0xd52186c0b90e85) (w 0x157a0e4c6430392 0x83c25843518196 0x19fc18083350d92 0x12406f862d0d86)) (q (w 0x1d400182890b4e 0x1a3c06485b0841f 0x602180c0df041e 0x46c0968425086a) (w 0xfdc23681ab0232 0x24c154839d0706 0x37c10783010e12 0xb2400380030092))) (q (q (w 0x81c03a82890b4e 0x180208cc0750512 0x8b430080b90b7e 0x32408c82891022) (w 0x1d410380df108e 0x20c400440758512 0x18ec2ef411980ea 0x4b6248872a8237)) (q (w 0x76424684490395 0x165422f87528357 0x9c43f341cb8c7a 0x7c401c81f2840f) (w 0x1b7c0e284ec83e7 0x15ac34e8252841f 0xd6c06d839303fa 0x120c2db86e309ba)))) (q (q (q (w 0x12dc30042718c42 0xc0601a85028513 0x46219ac3430c01 0xe6c1e243838e46) (w 0x8cc16083c0875b 0x5460a888688583 0xf0e1e684c307b5 0x1a21edc0ab01f9)) (q (w 0x198c10d4435806a 0x1db424044498d96 0x4bc0c6446d8416 0x120c32e81fb03fa) (w 0x63c32d44818436 0x22e05d808a831f 0x972191c30b0645 0xa0c3b1425d834a))) (q (q (w 0x12463ce8754891b 0x12c604082ad00f1 0xa402b806f00f5 0x41431d88470cb6) (w 0xa4084406f8212 0x64c08e40298cb6 0x42408280c70146 0x472063c65b108e)) (q (w 0x5a406381bb027e 0xa408280210962 0x196c084863b017a 0x31e3c081088043) (w 0xefc2608217046d 0xd0c30b82cf0327 0x42419e87110c26 0xaf20ddc06f0cb6))))) (q (q (q (q (w 0xf7c1db8391103a 0x12c408b805d003e 0x28c1fe874f0422 0x38c04780eb0c22) (w 0xa41678105062a 0xab41a1825f108e 0x1c4430982e10be6 0xc30c865b067a)) (q (w 0xaac25581bb0c1e 0x31c002806f0dd2 0x42405e863b0042 0x118422d850c803f) (w 0x6ec307801f0e12 0x31c17684ab0c32 0xd0c30b86e90042 0x1c4431d82ab0c56))) (q (q (w 0x1bc32d8109067a 0xd642d1848e803f 0x185c09483b7077a 0xce422981090686) (w 0x474293860f0492 0x6fc37b8485041a 0x2f4423801f08be 0x1c4430983430c2e)) (q (w 0x1bc32d8109067a 0x31c176825c803f 0x11840c9860f0492 0x1c2425284b50c32) (w 0x7c07980a3011a 0x18ac15682ab0c26 0xcf431d86170e22 0x211c32d86e90686)))) (q (q (q (w 0xc03782cf0212 0x3741b04003820a 0x17bc004401f8616 0x864238003003e) (w 0x424014c3770c75 0x1862010c8470042 0x211c18580dd0a86 0xb430a807880df)) (q (w 0xa0c05180a50456 0xde40288041008e 0x41403786190012 0x196c42381090006) (w 0xa0c31d402d8042 0x6d40b640478212 0xc2c04d802901da 0x41402380090142))) (q (q (w 0x126c42381090006 0x37c06e80088053 0x211c010802d0052 0x1c0c11540218006) (w 0xb610084ba8053 0x11e2d882150e65 0x772037c0a50221 0x11a428f85870b5e)) (q (w 0x190c1ac82d308d6 0x4241a1861703b2 0x1864309809b8402 0x76435e8642814b) (w 0x1ba41a18617014a 0xa5c19e865b0e22 0x17cc084863b0556 0x2f60c484cc814b)))))) (q (q (q (q (q (w 0x29408482dd0cb5 0x18642b98612814b 0x47410581bf058e 0xac0cb818f011a) (w 0xe94308839d04ce 0x201c31b807b00fe 0x414022800900e6 0x185c30780210006)) (q (w 0xd0419e822b00ae 0x42442380a50cb6 0x118410084a0808b 0x184c0cb8440811b) (w 0x2942478527077a 0x2341fd84610cb6 0x168c30c86170b5e 0x1fa063c60f06b2))) (q (q (w 0xacc105850b0c2a 0x9bc1f283fb0f7e 0x180c08286110726 0x211c32d80570be6) (w 0x374209852e81bb 0xcf41a0863b0eda 0x183c1d78575018e 0x1140528021108e)) (q (w 0x2ec12c40c78212 0x37610b82be8177 0xfec20786130982 0xd642c382850566) (w 0xcfc30840e38c2e 0xf042a8863b01c6 0xbb432d80510c1e 0x180c04e80a5049a)))) (q (q (q (w 0x2ec00485f30042 0x211c00180450212 0x185404140e3818e 0x20e02880a30182) (w 0x20c075804310bd 0x196c004805101c6 0x211c0528003020a 0x31c05d8021013a)) (q (w 0x422022c0450212 0xeaa022c0450686 0x17cc04d8613032e 0xa94041c619097a) (w 0xcf43b6822b052e 0xc6417f409b808a 0x15d40f0833107ca 0xfec1e083af0aa2))) (q (q (w 0x184414a826f0566 0x21400383a30c96 0x16c42f986030192 0x3cc06487e903f2) (w 0x8ac04d805701d6 0x84082832b0682 0x284022833d014a 0x1d32042c8470cb6)) (q (w 0x4142bb80f30086 0x196a021c65b108e 0xcf411582970106 0x211c1a0876d0dce) (w 0x8402280a50086 0xc042800900a2 0x22021c65b108e 0x196c001808500d6))))) (q (q (q (q (w 0xacc0cb841e80d7 0x14404e808f0082 0x23204dc65b108e 0xaca050c3fb0b76) (w 0x196c42380510082 0x10437380828083 0x210c30c809b0142 0xac06180c502d2)) (q (w 0x1ac0bc807b00fe 0x185c02882970086 0x211c32d80090456 0x21419e83410686) (w 0x2940108003020a 0x14b2001c109008a 0x199c19c40218826 0x10e26784e48083))) (q (q (w 0x1402022c0671009 0x9d2028c00f0022 0x6940e7406b8442 0x20e1c885c080f7) (w 0x1792042c2010439 0xe6c0a7409b86f2 0x15040d5832e8143 0x17ca051c5a509aa)) (q (w 0x13fa052c60f06da 0x180a05dc125099e 0x84c13b40c181ae 0x1962062c6ab0187) (w 0x31e1de84930c82 0x1ea02cc3cd00b1 0x3140b3407b8172 0xebc28b85f30172)))) (q (q (q (w 0xf72062c4b90a26 0xebc28b83590a3e 0x3ae3ef860c81c7 0x13b2076c30d0c01) (w 0x4462f186010172 0x186430882010361 0x65c27941178c26 0x5a621b82028253)) (q (w 0x158a009c4710025 0x5820b6c39909a2 0x211c0bcc4b90a4a 0x64e0568546831f) (w 0x17340c9837d0fb5 0x6942404193881a 0x109c060838f0c2e 0x144c29283c109b2))) (q (q (w 0x163c30c41ab8972 0x6406641b18c2e 0x64c30c808d078e 0xcfc198861104d2) (w 0x180c30b82f501ae 0xe8c0d580030c02 0x1a1428b818f084e 0x16d200cc3af0d02)) (q (w 0x86c42e81f90ca2 0x3041c786170b96 0x14941e084d9031e 0x6c2046c0190972) (w 0x234066c4b90a4a 0x66c3a48816811b 0x184408e826f07a2 0x43c0508593015a))))))) (q (q (q (q (q (q (w 0xebc2ba865b056a 0x86427e81cc8143 0x19427584cb0402 0x35c05c87070e6a) (w 0x1a1406884b90a26 0xf042a284d9075e 0xe8c0c9c0030c02 0x1bcc35c802e8357)) (q (w 0x157c0ce81470622 0x6ac30c402f8806 0x640c7808d0142 0x4bc00940198c06) (w 0x2e40478600811b 0x1740a140a1814e 0x63e17b85fa8287 0x10ec3c586e70979))) (q (q (w 0x149400c818f01da 0x52c07d418f8972 0x196405a81fd025e 0xba422484830842) (w 0x17ec2fb88750c8e 0x6ae25c85130872 0xb6c060863b06f5 0xe84076806d10fa)) (q (w 0x1b600c818f0356 0x63e2fd858f0bf9 0x3b4323814305d1 0x12e4292818f01db) (w 0x472036c01900da 0x18020a1c0ad0b26 0x7e405c8651047e 0x21d41318293085a)))) (q (q (q (w 0x1db20c7c01900da 0x5bc37d41bb8f26 0xb6c358869508f6 0xb2c0bd887c82df) (w 0x1e4c203868b02de 0x1b120b7c2430546 0x1cbc08e80090352 0xe6c2e680250516)) (q (w 0x5bc0dd8110804b 0x202a0bdc06d031e 0x6a639e82cb0832 0x4420dfc19510dd) (w 0x776036818f02de 0x77423680ad0239 0x5ec0d4823b037e 0x5ee036818f004a))) (q (q (w 0x146422c85450689 0xfc0fa800701e2 0x6040a381530092 0x49c345822d058a) (w 0x12ac08e81f90a3a 0x6ec23680ad0ca2 0xb7c35884790222 0x5bc30080d702f6)) (q (w 0x1e036818f004a 0x17f410088750525 0x15e2012c0070032 0x17406c82ed0116) (w 0xb2c1a6827f04ce 0xfe12187270ce6 0x15e405384e30c31 0x1ac431d83030d5a))))) (q (q (q (q (w 0x1b4203803f05b6 0x138a012c025000e 0x186430b81d90172 0x1e0128601000e) (w 0x16a43e2811f018d 0x1e0038602804b 0x196c00c80270be5 0x62407d4007800e)) (q (w 0x2d4174848300ca 0x69422480fd03fa 0x17cc27586170c26 0x3b4301800701ae) (w 0x2e402340198c06 0x6400186010182 0xfe00386128033 0x20fc0fe81fb0179))) (q (q (w 0x194275829301b6 0x17cc01f82e90c8e 0x201c330403f8c06 0x29c05c82888093) (w 0xfc174864700ba 0x172403984b680db 0x10b428780a70bfe 0x1b4305860903b2)) (q (w 0x110a003c007007e 0x2094188811f000a 0x12e41aa8513033a 0x2e400c839b09d6) (w 0xfe00380030c02 0x15541b783970f05 0x133c26883190ac2 0x1cd419f819300ca)))) (q (q (q (w 0x18441c380d10e0e 0x211c07285f30182 0x12e432986010172 0x15d41e085510a8a) (w 0x2102036c003075e 0xe8c03640bd8306 0x180c003803f0032 0x64024865a807f)) (q (w 0x1172024c007007e 0x9cc17682d50722 0x154403480d50296 0x68c412800f0782) (w 0x12e41aa8513033a 0x30427586110e0e 0x180405c810b0c06 0xfc15a80490006))) (q (q (w 0x182003c019000e 0x13ac33b4019907e 0x1c1e786170c32 0x7ec0c48012807f) (w 0x86c0b3801383fa 0x147c28984eb034a 0x185c2f983590972 0xfe1d1803f0c26)) (q (w 0x12601f841b000d 0xccc0c28189051d 0x184c050806182ce 0xfe2f9803f0092) (w 0x1792024c0b90145 0x2e4390844b0ce2 0x1f9408c84bd0c02 0xfc14384eb034a)))))) (q (q (q (q (q (w 0x125c004406d800e 0x1d4036839b0e5e 0xe2201fc007007e 0x8043e6406d8172) (w 0x2861b4810f0c32 0xde412887150c31 0x28e42383690f3a 0x13ac063c0b90e65)) (q (w 0xfc068c0030c02 0x904417800881ab 0x19ec3ad87910c72 0xde4244830f06ba) (w 0xe6c423879d06e6 0x8b4095864e81b3 0x2e41d682ed04ae 0x1dfc3498009098a))) (q (q (w 0x211c300800701b2 0x3541cd803f0006 0x5e41bc80cc807f 0xb430c40cd800e) (w 0x33430b884706f2 0x1b3a016c00706d2 0x1c2a066c5eb034a 0xe843ba854d0b72)) (q (w 0x147c01680070362 0xa4206ac03f06b2 0x147c06a81b10a9a 0xb401f800706b2) (w 0x7f40fd808c805b 0x120c10d808d8cb2 0xd6428f857d034a 0x86a06ac35b09aa)))) (q (q (q (w 0x13ac24181a50026 0x147c26a861701aa 0xe8c016835906b6 0x1afc004401381a2) (w 0x47c0e7872f014e 0x7c2016c0750b52 0x3ec0fe80d58292 0x1cdc069800f03aa)) (q (w 0x180403d855d071a 0x136426a84db005a 0xf041ad84b9034a 0xfc1d080070c46) (w 0x960ec8024805b 0xe8401280490c01 0x4c01f802d06b6 0x9c32d401381a2))) (q (q (w 0x7fc10783a6804b 0xb61ac851f0196 0x1261bc868b0285 0xde434985670011) (w 0x92402440d98612 0x2d4080404981b2 0x3962b2860081b3 0x80430080490c31)) (q (w 0xb414980b90bca 0xfc00384eb085a 0xe4410340498026 0x7ec08a8093099e) (w 0x2d405886010aea 0xebc14981850312 0x184c0b3806100da 0x12430885f309d6))))) (q (q (q (q (w 0x185c009803f000e 0x1c440df811c8093 0x43c21f81990b26 0x115a076c65b108e) (w 0x100422f83e70722 0x4bc0c68149040a 0x109c07686190aae 0xd642d7851f0216)) (q (w 0x67c0ce83af0aea 0x135441280b906aa 0x3b6001860106b6 0x19435283c90925) (w 0x7f40f587070e6a 0xf0426c83590b46 0x8d409240f186aa 0x6140c484cd09ee))) (q (q (w 0x3c41e085450432 0x67c41280ed0c26 0x13ac1ad835509aa 0x180430885f30172) (w 0x1c1d180490006 0x12630b8013007e 0x7642bc80a70391 0x1b430040ed8612)) (q (w 0x4c30b804901da 0x99c1c0406d800e 0xb841668391087e 0x1a6c038811f0776) (w 0x15d400481cd048e 0xebc349819d09aa 0x184c051835506b6 0x184405c84eb004a)))) (q (q (q (w 0xc30088470cb6 0x185c024807500da 0x1e0038013007e 0x4e199804509d9) (w 0xd42022c3870c05 0x3242af404983fe 0xe7c1e7814e80db 0x6ac2f84071800e)) (q (w 0x185c1c7848081db 0x147c0d280ed0182 0x13541e084d906b2 0x2c435340ed86b6) (w 0x7f40908123040e 0x19741c9842d03f6 0x179c2f488730436 0x13541ac851f019a))) (q (q (w 0x69425c84db06b6 0xe4c30e40f1805a 0x7e4149821b0d52 0x1144227845f095e) (w 0xd6428f870b05da 0x178207ec35b0d3a 0xb407e837901e2 0x15d4076854d034a)) (q (w 0x109c0038071075e 0xe7c3d087da80e3 0x148a076c071000e 0x61c03440f18dd6) (w 0x5240a5851f01f6 0x10841ac80510162 0x185c30782e90c8e 0x1c30180c10c22)))))))))) (q (q (q (q (w 0x1460768071056a 0x32406581b706c9 0x8b4035813281fb 0x4166856f0a66) (w 0x2cc02e8037098e 0x3f427680ff016e 0x109c13380f10c02 0xf0426c834f056a)) (q (w 0xa4a000c35b0ad2 0x33412983790df2 0xb541f2814907f6 0x1a7426d85750002) (w 0xd6c25c83af0ad2 0x1c30e86230726 0x62a684270936 0x32406584470bc9))) (q (q (w 0x54c0c1810c80d7 0x13ac03e84830cb2 0x15d403580ff00ba 0xebc26c84d50d3a) (w 0x141c30883c106b6 0x3b402880750002 0xc02000c00700e2 0x108423281850312)) (q (w 0x184c174857b0906 0x168c30180c10c2e 0xf84000800706b2 0xf2c03280fe80a3) (w 0xa4c0fd84cd107e 0x30c0c28189016a 0x189c2fd816700c2 0x12e426d83c109b2)))) (q (q (w 0x3f40a3842080e3 0xe7c038828707f2 0xc5c215407187c2 0x7e425987d107f6) (w 0xde422f846508c6 0x5842bd84830436 0x1c430783bf0be6 0x147c000861300a2)) (w 0x1c1ac85a30b0e 0x19b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139547061340758048),(1,1761313),(3,2031847),(9,224855429742614),(10,931042135182645058132087799841),(12,1752057487357517834),(13,1121525515335147634),(14,1139531660124422176),(15,8117553798961654112403),(16,9335174026811630264434),(17,109417084915129658790273098),(18,16174932001),(19,16174932113),(20,968390482211733654),(22,262173),(23,3501536899980256258043176708946773079834984474),(30,544755279439118144216088346768),(31,16644923623),(32,968387732626915470),(33,3910907925650737283078),(34,1053962173397303322),(35,63224133402646),(36,344093),(39,9298240006267967348906),(40,9335169523211867938848),(41,1121528813870309552),(42,76472675437228434505547921),(44,1121528813870243985),(45,1121528812326690961),(48,62127708831766),(49,8634058124474198917152),(52,2877773149089082458118),(53,916185046192895380210190139419),(54,10402365482),(55,66498779098929819039178891),(56,5132063720527578348415717385068576),(58,14698537099),(61,170432020537382),(62,16980517037),(65,1612416774937829446),(66,8388870169),(68,50032745381907),(69,118207768879242),(70,93695994230671415091544113),(71,1058472920454709362),(72,69521315270104604231188594),(73,124259512541298),(74,767558189237580618183309672458),(75,103366958025214777568649291),(76,3948067152569081397327),(77,139103053766684),(78,995415378846400626),(79,127008761372807),(80,14020610985033611501601),(81,995415922293219361),(82,126457662332950),(84,9187564032779678744752),(86,1139543211641249949),(87,9335173981174783205432),(93,3763315956463528132614),(94,91268994965547),(95,138554573144173),(96,1785883),(97,1414193512026939441),(98,927804752271171616),(99,7718232120),(102,9335169523211062632480),(104,16643940385),(106,1414189110893363245),(108,157232310370311),(109,3758489632),(110,111225640025577860217905185),(112,990912328102019210),(113,68727195123744),(114,986372990856740950),(115,50583642456090),(117,10552672637123050528800),(119,108203325485551235583762470),(125,1623493640064728121350),(127,157232310468622),(129,157231907782670),(132,1245217),(135,139104395960353),(136,119861130002464),(138,222104838832168),(139,9298240005711097380896),(140,1058466873409659014),(141,1135025317288575000),(148,132506990575761),(150,517972787999858726),(158,15503794342),(160,1085496717980836020),(162,1693419988130259017),(167,9335137998015014060238),(168,129758144454795),(173,1139544860841803964),(175,33853944816850376856051752),(177,98967926169768),(178,188022327492678),(179,5301993504),(180,37783359595007339177795636),(181,1121528813870252205),(182,4206335084793312657414),(184,138554573168781),(186,132506923425997),(198,4132304886632550826000),(215,9335137998013872963760),(220,139102986346675),(229,7627032830268672713277070407032911),(237,98416425255046),(240,1558296054712582170),(242,1121530463137374361),(243,623997044324487282061497999474),(246,119856968712215),(247,15976627795826120540183),(249,172627352502283),(251,34760528465067011962683442),(257,4612226512512260407344),(258,1711436585663029293),(259,1630361895557521419),(260,1441220608355901472),(263,32989174300698),(269,175929981108256),(271,175925618933792),(273,33538863005721),(276,9335110967620351402099),(286,1085481323139833991),(290,1058466323385409671),(293,13208332681419567013961),(295,1049465171377447046),(297,61484056214735868180431193447038656556),(298,371),(304,1080992017700995275),(306,15052962048396000591900),(312,72544182771079783263895584),(318,1121523315238051975),(325,129207784562827),(326,8670956121169920614514),(329,4026990624),(333,7674638256168789745799),(334,13429788193594314154028),(336,7707625170971705306018316785516572),(343,1139547608681250930),(344,12322888959833724805134),(349,72845344589573134576918664),(352,463918595677175822),(353,136904768463029),(361,544997682620997665),(362,58830449360938),(363,8389017642),(368,116562259992721),(371,544999333566054432),(372,6107168782),(373,563013732679901244),(376,34759827421229969580310534),(381,9335174029561348718773),(382,1085496717980950733),(386,120410819158130),(387,1121520566324584562),(388,120410953375858),(391,120410684416114),(393,626472924513770032253898473670),(397,921139219441970303187357696050),(400,9335174030111171895410),(401,8670956121173276205203),(403,1139540462392541341),(404,1085496718383620314),(406,1540278906820018198),(408,1558295504352788506),(409,2147663886),(410,16711360598),(411,1728663),(415,1558304301049856079),(419,16711778457),(420,563013181447528474),(421,76473745564587181741637746),(425,8389492828),(427,32340979518189348573102098),(428,413),(429,420),(431,990912328638890130),(437,138553096110173),(438,56630687948822),(440,626472924366164547869290889416),(447,563012083009683516),(449,1058466873409667279),(450,1540350927046369350),(453,940931148534689195368192213052),(454,157236001505294),(458,7718322258),(461,129208120270962),(463,15436898419),(464,15705333875),(471,416),(472,131956025983003),(480,428),(481,76171514199764861501964403),(482,124258907996274),(485,26105569286),(491,76473745564589931191795826),(492,136905372598441),(493,252229069071138841),(502,8670956115675248304282),(506,1058470171139219629),(513,172631714914354),(514,9335151511563212128460),(516,61147003124512628533347499552801423432),(517,11807312349999518785568),(520,8523413693231168536710),(522,139103993348269),(523,8892389116448727556303),(526,1121528812594897041),(528,7717863450),(533,1657386792527921232),(534,3758358550),(535,9335169526511208890573),(536,1657386792259289136),(537,517961790601494553),(538,2877885740179345498118),(539,37783359595007339177345073),(554,134155586912370),(558,124258908258418),(567,113652751979878864227467348),(569,139104933027954),(570,136905641074802),(571,136905640812658),(572,139104664330354),(573,76472675576862014193336434),(574,9335174025161289031864),(577,8120565792),(579,138554908246131),(582,8080597252170094690443),(584,71032472544650382047158386),(585,206716307046456),(586,1711436585126035516),(591,1058472920723677298),(592,1711436585663037500),(593,1711436585662906428),(595,9187564045424532250829),(596,1121520566727778418),(603,1040449725315334286),(604,432),(605,563016481593065532),(607,14630977568),(608,66528037625912),(611,213856219643910),(612,8486466158039661658246),(614,213308745809960),(615,222652312666118),(616,224851335921670),(617,224853617901608),(618,3449143),(619,8389533713),(620,3514655),(621,3547451),(623,71032952232058840738758770),(624,3355787290),(628,6107168793),(629,2031673),(630,2147696662),(631,76473745650166570851860680),(632,1058466322848489614),(634,61479310120983581885907971940762877992),(636,1139547610090455154),(637,3186987),(642,1040445326866129038),(643,128658296430691),(644,9335038907277064642675),(646,63779392733266),(647,7583760401),(649,3547447),(650,76171182131347190535807111),(660,9335174030110903369933),(661,986406529787338887),(664,3252597),(668,3514703),(670,14629994518),(673,1139531116342100001),(674,3514711),(676,1139543212648366256),(677,1139547610090717298),(679,175930249510944),(680,3514715),(683,175930249510960),(685,3285347),(686,157236001505306),(687,4026875930),(690,986406526230118514),(692,3449191),(694,8670987648570161209459),(698,3416427),(699,990895282450432033),(704,1139547609687761010),(708,1139534964968824946),(709,1753111),(711,175930250043424),(712,62126433763345),(713,1139531664151781490),(716,1121528813870227632),(718,9187537018878160076914),(720,132506722214088),(725,129204025663563),(726,188030649032726),(728,7718010906),(729,94904587819736584939773992),(731,8389001248),(734,119856968712249),(737,1139547609016713330),(742,1139543212648358057),(745,10201260055),(791,136354877808745),(792,13208413754460270542886),(793,614091105900292572029103235270),(794,1058459725644046478),(795,113813212446865),(797,14430077081),(798,1693419988130340967),(799,126458467762203),(802,3099395317540793450536),(803,6107168790),(809,3547423),(810,129207314800844),(811,157236269940750),(812,170432020283430),(813,1179681),(814,170432422887462),(816,129208120082546),(818,1139543212648366288),(820,191870416814152),(821,9335137998015416565948),(823,119861129666582),(826,117112015798416),(830,235851083202582),(831,139103053766856),(833,213310893555784),(835,1139547609620996210),(839,16912711741),(840,1121528813870399654),(841,990912325082046578),(843,616562451916671906465533198450),(846,3449203),(847,8634058125027579117706),(849,8671010163818982113394),(853,170432020283414),(854,16644243513),(856,132505379938511),(857,129207784136843),(858,1139547610694869106),(859,1139543212648317098),(860,129207784546474),(861,1761337),(864,1139544862318485724),(865,1139531116342493384),(867,1139547610493157490),(868,139104060407989),(872,13355960682153647882282),(876,1058466323049865370),(879,4026941466),(880,21475328025),(881,4026925088),(882,1139539913509396685),(886,1139544862318485692),(887,9335174000970690699378),(888,1139547610761887925),(889,1058472919582457970),(890,1121525515335049330),(894,990912328907702387),(895,117661570228358),(897,118211594494102),(898,8486488679886492393677),(900,990912328974811250),(901,8634067138824709456076),(902,76171514199766513923891408),(904,132505379938449),(905,1121528813870252208),(906,563016481458847816),(907,76473745587107379573063794),(908,1139539913509298381),(911,76473745654671269923790993),(914,8486466158589753508040),(916,13208413754460270772294),(918,1044962122311319758),(919,127008761307271),(920,1878069771338743868),(922,1288072925882269703),(923,170430141235250),(927,1121528814205984976),(928,12683968544),(930,9298244509318241714317),(931,9335174027361318961352),(933,1932107468168159302),(939,139102986330258),(941,9298240006267967611082),(946,136904701657257),(950,139103053611165),(951,1010267275345448851108805279782),(953,995415378242396298),(961,1630361895557636173),(971,1135039612953878729),(973,1139539913106604205),(975,1139544862318362829),(978,16711868620),(979,1121523315976560841),(988,130306826453197),(997,139104597410001),(1001,1058466322848104590),(1005,139104396075212),(1007,157236270391328),(1009,1139543212648112304),(1010,127007486197895),(1014,936862535436583047),(1016,9298240006267967209642),(1026,27447746566),(1033,120960977551507),(1034,1139544860908757149),(1035,127558852821161),(1038,119860592730187),(1046,8744693534779314937998),(1050,234211372563652614),(1051,1121530463808970936),(1055,26105536522),(1057,139100905865373),(1059,1277985),(1064,1139543212782420168),(1065,14161445043),(1067,1139543212648169648),(1070,132506654941329),(1072,213309081354280),(1081,136349911293980),(1083,1666395090623094871),(1084,10552672637123050078222),(1085,138553095847963),(1087,1139531116342124698),(1088,76473708761179823500034248),(1093,9187564043226314358990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2332797,get4 s2332797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2332797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb3c2f283790705 0xfec0a3842b0092 0x33414383f107f2 0x184c1ac83bf0b0e) (w 0x1c1cf80710c1e 0x1a2024c0510002 0xb3401882670112 0xc602e82b50d3e)) (q (w 0x22426382f30d05 0x81c19f822f0f06 0x15442f98045103a 0x14630886030782) (w 0x14401884eb0a1d 0xba4077822d002e 0x185c30786130e52 0x141c30180c10c22))) (q (q (w 0xebc2ba835b0ad2 0x5e00380010092 0xae421880bd07d1 0xd642c385f3056e) (w 0x1574300403180ba 0x174018804100a3 0x3fc116811f014e 0x1ca4077862f09da)) (q (w 0x185c307861300d6 0x15d400b85070c22 0xebc26c85690d3a 0x402483c106b6) (w 0x77c0af4001800e 0x16dc10484a30942 0x186423082010a9e 0xd6428f85af0c2e)))) (q (q (q (w 0x5e21383e10002 0x11841df820105cd 0x185c30786130c32 0x5e0008007002e) (w 0xc60a4840107cd 0x4d43c183190c89 0x12ec1048145040a 0x168c2d785750526)) (q (w 0x8042db850d0a3e 0x18642308359075e 0x141c30886170c1e 0x60038001002e) (w 0x7a41f3829d05a9 0x134c2c1859f0636 0xd6c34e81fb03fa 0x4dc097812c802f))) (q (q (w 0xe4c14980db002e 0x3401b84ce8093 0x7a427680ff05aa 0x167c18d81a703d6) (w 0x7ec0fe84d3022a 0xd6c34e83c109b2 0x21c0d08356806f 0xa82035c4ed0dbe)) (q (w 0x32c0f584bb0632 0x48432e407181ae 0x7ec0f580b5106a 0x76410d842d02ba) (w 0x13541ac851f0906 0x35c305860506b6 0x21fc2f24087800e 0x2d605c842c8113))))) (q (q (q (q (w 0xc2405ec60109d6 0x32c06480010112 0x392043c0870c32 0x2202044c0a70172) (w 0x162435886330472 0x61407d40cb873a 0x3360b380650312 0x143c02f883f03dd)) (q (w 0x7202fc4ed0972 0x1364028809d03b2 0x1f6a00ec0010782 0x7402880cb02ea) (w 0x400383c109b2 0x21c00e86168197 0x1a401a84e0803b 0x18c4058805f038e))) (q (q (w 0x29c15a8041045a 0x3fc309800d00ba 0x15a427683c109b2 0x7405e860f06b6) (w 0x185c04380070196 0x20c332401d8c32 0xa041ce4041829e 0xc2404987090052)) (q (w 0x18042ee8379067a 0xb405c80ab0bd6 0xc9c0144083814e 0x7e41af828107d6) (w 0x86c1ce867f0d86 0x24c2b287030122 0x7404180510612 0x29c1ac851f0002)))) (q (q (q (w 0xf0426c80ff00ba 0xa6043800709da 0x1c0c1ce84910c75 0x18042ef83090126) (w 0xb405c80ab0bda 0x1c27680a70052 0x7600e80870002 0x182c06b820f0525)) (q (w 0x163a014c01d0402 0x7401483590a3e 0xa3404585648053 0x83c1ce88730192) (w 0x8041498093005a 0x80414986ad017a 0x40148007003a 0x32402e87d28003))) (q (q (w 0xa62ae838d003b 0xb02028c0d10001 0x204308805d04de 0x8cc1ad85690082) (w 0x1b0430840418be6 0xb3c388809908f2 0x4740cd802b0082 0x41408780ad0b26)) (q (w 0x180c42380030c02 0x1062f9865b0212 0x20e0f085ab0929 0x180416080f906d9) (w 0x22e04b80878006 0xc30083c10a8a 0x24404180448123 0x1864100855f028e)))))) (q (q (q (q (q (w 0xd642d786030082 0x1062f983c10aa2 0x168c07382ef08dd 0x22c2ad859b06b2) (w 0xc30083c10a8a 0x21e1378086808b 0x80404882d30715 0x1ca40438399008a)) (q (w 0x8cc0208613077e 0x180c00186010be6 0x15a41ac85af0a3e 0x185c012804186b6) (w 0xa7c20440458c1e 0x14c423740878442 0x21c045c36f0aa6 0xefc19881e10632))) (q (q (w 0x10c410b84c0810f 0x1cc1644091859e 0xf8404382670122 0xd642d18587020e) (w 0x21e1df83c10aa2 0x10aa048c66906dd 0xc6404583ff053e 0x168c2c3833103c2)) (q (w 0x22e1e0855106b2 0xbb431e845f08a9 0xc741188090812f 0x25c073863d02ca) (w 0xe74308808b04da 0x196c0838601010e 0xf042a283590b46 0x183c30b83bf0006)))) (q (q (q (w 0x372043c001000e 0x22e31e84c1093a 0x22c1bf80830c21 0x21c100855f028e) (w 0x154402080450c26 0xf042c385a30b5e 0x183c301805106b2 0x40608617000e)) (q (w 0xb4c04587148083 0x1161ac85a30b0e 0xc30085ad0a85 0x3d406483c10a8a) (w 0xc1b686008107 0x11340a28070810f 0x2841c185070a1a 0xd642d785a308c2))) (q (q (w 0x196c171835b0d3a 0x20c30c80870be6 0x1152038c60f01ea 0x8aa045c6d9073a) (w 0xc3c1828009047a 0x22a048c0750cb6 0xd642d784a308be 0x2441b183690402)) (q (w 0x196c171870500e2 0x186404385f30192 0x183c30b80f50106 0x16b41b140718006) (w 0x3d403886130146 0xf042a286010192 0x6ba038c6170006 0x1e4385854301d2))))) (q (q (q (q (w 0xcb402e82ed0102 0x136400186010206 0x2e408282bb0a8a 0x164c08e802b0336) (w 0x4241e080ad00a2 0x26c038865b108e 0x17cc1198041020e 0xc30080070c1e)) (q (w 0xb4400a402b8002 0xcb403282f1088a 0xc30081030e6a 0x13641ac85a30b0e) (w 0x5616983c10a8a 0x3e416082670df9 0xefc083809b002a 0x8cc1ad85690e52))) (q (q (w 0x72c00186010c1e 0xac30987290722 0x168c30085f30466 0x15a41e0854506b2) (w 0x185c307800306b6 0x104000800700e2 0xe7404883c4802b 0x1a4c171842f0706)) (q (w 0x124a015c65b108e 0x13ac0158613077e 0x186404d801501a2 0x183c1ac85a3020e) (w 0x1c00080410c2e 0xb641f1824a802b 0x134429a853b04f2 0xac416082990076)))) (q (q (q (w 0x19f407c80b70166 0xc3008233008a 0x15a41e085390216 0x8042af860f06b6) (w 0x68c21a81028057 0x1a4c004800b0172 0x14401286130146 0x157c01585f300ea)) (q (w 0x1c400a82010dbe 0x42c3008617108e 0xf0426c8041069e 0x600380010006) (w 0x1b8c0fc825f0cd5 0x5633285490306 0x16640c185b70c31 0xae12f86750456))) (q (q (w 0xd1c24381c10079 0x7e434788370652 0x103c06d86e303a2 0x5ac389873f0306) (w 0x41e680150056 0xee0cb8712802b 0xf6000833b0e21 0x18041a385d30a79)) (q (w 0x5401d82e5007a 0x64408e40158002 0x106415481390de2 0x1a443d285990a52) (w 0x5dc38940418002 0x222c020802b008b 0x400a83a10d22 0xf4000803b0057))))))) (q (q (q (q (q (q (w 0x541d0802b1116 0x50433040158002 0xf600d839b0057 0x4fc09e85a108f5) (w 0x5ac3898529008a 0x2142020c3cd0d8e 0x10433a87cb04be 0x1a3c398404188e6)) (q (w 0x155c079852106d6 0xb0c24c81d1037a 0xf6408e404588ee 0x5ac089804500a3) (w 0x1c4c0c187450e1a 0x10401e873f07f6 0x78c24c4045879a 0x1864022805108ee))) (q (q (w 0x402083cd02d6 0x10416780628083 0x1060008015007a 0xee020803b0001) (w 0xc4c3ab80050dfd 0x60c06d40058b86 0x126400281e703a2 0x11d419d8325063e)) (q (w 0xf4020803b0e22 0x1600083cd002a 0x184174800d0199 0x142f986030c26) (w 0x7540c4821e800b 0xee03380d8802b 0x29201ec0210f49 0xcd42e840418172)))) (q (q (q (w 0x191c05c8334808b 0x1460008603097e 0x1232031c75b06c9 0x1c7c42b406581be) (w 0x38c3124067881a 0x2413e811c80e3 0x20637287a480f3 0xec066880501fd)) (q (w 0x12aa043c3c109b2 0x117c17684050f72 0x79a045c44d08a2 0xf340cb885d09be) (w 0x73c09880ba8123 0x25e0d286ab019e 0x112050c033001e 0x7b2022c0b90156))) (q (q (w 0x12dc1a1805d0cae 0x28e05380b90c02 0x29e19b81db08b9 0x2ae20b84a70ca9) (w 0x1a8a056c379108d 0x56402140b38502 0x16c421080b1006a 0x214c2a5400d801a)) (q (w 0xc300403589f2 0xe4443b839a8087 0x2de38c87a48163 0x2ee0398635068d) (w 0x19ba05bc39f016d 0x2e4064805d0fa6 0x2dc300855d071a 0x2de00084b90ca6))))) (q (q (q (q (w 0xa4a05ec2af0f49 0x2f605e81f90d76 0x32402e87d30181 0x12e4329855d071a) (w 0x2dc05e80cb8c02 0x20402840b78002 0x1802040c001073e 0x2dc1f08081018a)) (q (w 0xf4343809c8103 0xf40208600807b 0xf600080b70102 0x2e402380830181) (w 0x82040c03d0086 0x211c040834706fa 0x86000803d0212 0x1b1c1a381d1015d))) (q (q (w 0x3c41a403d8086 0x2061c6807b0aba 0xf84041c0e30c31 0x462057c021013b) (w 0x2de14385150eb6 0x10c30180d70691 0xda42bb40bd8c32 0x13c1fd817106a6)) (q (w 0x16c40a380c907e6 0x69430c820105ae 0x13e057839f0042 0x21e443d800d09d9) (w 0x3625c865301c6 0x22014c0290c01 0xa403a8323048a 0x12e4329802d0bda)))) (q (q (q (w 0x83c00e83328053 0x4d40e985b3038a 0xa410085b70a9e 0x136c1ac851f07c2) (w 0x18d431d401d8972 0x13a430085cf0bbe 0x1834075805d00be 0x84314887910f6)) (q (w 0xea202fc4b90ca6 0x1a421480118022 0xec431f8591086e 0x15a4199820f0066) (w 0x74c10085b706b6 0x68c1ac851f0a9e 0x74c2d981c3038a 0x8042db854f026a))) (q (q (w 0xf8415a801d00be 0x147c02780210916 0x425c84db06b2 0x10a400885f4803b) (w 0x135c21b806100d2 0x74c2db835b0ad2 0x153c10780d30666 0x4610083590a3e)) (q (w 0xec009816d0edd 0x34c008861b0bf2 0xd6c2b48653041e 0x16cc0d181c50386) (w 0x4d425c84db03a6 0xd6428f854f0b6e 0x741f086190402 0x13c00080210916)))))) (q (q (q (q (q (w 0x196c05d81088023 0x10a009c0110002 0x4c008801d8082 0x1804274811a8023) (w 0x194c01480eb0c1a 0x440ba87db0972 0x2a419d80ca8027 0x5d400985b70306)) (q (w 0xf6a009c0010022 0x94009402183ae 0x11fc37640138022 0x7c40ca816303f2) (w 0x1adc3a381470fc6 0x136c04182fd081a 0x6941cf83e10972 0xb02012c0110002))) (q (q (w 0x51c1fc826701ee 0x186410082d70b62 0x17cc0d2819700ce 0x94021860f0cb6) (w 0xe7c00980110002 0x361f0800c804b 0x940a780bd015d 0x961cf80130022)) (q (w 0x3241a3822507d9 0xb427685d10bc2 0x4c2fe8045010a 0xa600080110642) (w 0x177c0eb82230dc1 0xdb2019c3590a3e 0xd0c2d98601038a 0x153c2eb81d503a6)))) (q (q (q (w 0x18640b380850402 0xf8419080290c1e 0xd6428f8011004a 0x14400084b909b6) (w 0x36a008c013003a 0x12e42898293011a 0xfc0084013834a 0x1e2012c7a5003b)) (q (w 0x1b24070801f0f36 0x104c1ba828102a2 0x7e00e8011004a 0x12b2012c37d1029) (w 0x11fc10583470826 0x13c40bf83b88053 0x46433f83d30476 0x1842f982870fca))) (q (q (w 0x4400f86010172 0x44200fc613003a 0x105408e83430052 0x175c008801d0eca) (w 0xa60d280c10042 0x842eb83430039 0x7da010c1a50182 0x180405c82f500c2)) (q (w 0x180c01483910042 0xf8430981a5003e 0x47423f87ca803f 0x1f420685cd0cca) (w 0x4400e801f079a 0x861ea872c803f 0xed41d9813b08f9 0x8a41a3402987aa))))) (q (q (q (q (w 0xd1c084403b8006 0x9623f8025007f 0xfa020c4150239 0x1dca022c0030ada) (w 0x1c641f886c9009a 0x13601f84130d72 0x10401087190051 0x4400e8045009a)) (q (w 0x422010c01f0006 0xa600f801d0076 0xa430182550161 0x7c02180110042) (w 0x4c0ea84f4803f 0x6940f880e303fa 0x122c00883a307c2 0xd6c34e84b909b6))) (q (q (w 0xa6c2084021803a 0x414001865b0212 0xed40d682610042 0x1d940be8173023a) (w 0x1fc4212814707e2 0x4400f801d016e 0x2ac3d2888a8043 0x86008801d0042)) (q (w 0x204c359809f0011 0xa042b680630eb6 0x7c008802105fa 0x32417683668043) (w 0x1a740d2842108a2 0x7c04e402986b6 0x51c1f780288077 0xfc01d40298722)))) (q (q (q (w 0xa41fb4041803a 0xa602082810042 0xa43dc82ed0729 0x8602080210722) (w 0x7c05e801f0019 0x4c4430400d8042 0x53427d807b0e6e 0x144c0d2804307c2)) (q (w 0xb5c25c86df0072 0x7c0d286190402 0x3601d800d02aa 0xc1c34b83f50455) (w 0xa2c00480a7011e 0x1e9c05b86f50e5e 0x7400fc6b50736 0x1672010c011001a))) (q (q (w 0x127c37a839b0166 0x44006801d0042 0x860088021000a 0x1bcc031814700d9) (w 0x7c1cd86b50166 0x84008800d0006 0x3040174029803a 0x12e426d80290c06)) (q (w 0xe6c35a86190402 0x740068003003e 0xaa00fc0210022 0x341cd801f0036) (w 0xdc2006c011003a 0x14ac3d24011844e 0x89413d86c28037 0xc2c004401d8f4a)))))))) (q (q (q (q (q (q (w 0xcc04285d6803f 0x6c00f801d0686 0x1fb200dc0750002 0x93c23e401d80ee) (w 0x1cdc02e81d10596 0x97c00e8601071a 0x194c28480110456 0x400684b90a26)) (q (w 0x1b42008c1a50036 0x3ec04b82670292 0x174069800f0992 0x2e41c6855d00f6) (w 0x15d425c85130ca6 0x1c400a8601075e 0x761ac851f0c26 0x3ec1c980310635))) (q (q (w 0x34c04b81d30b2e 0xe342ae87370796 0x12e428986530172 0x1a740d283af0aea) (w 0x147c00a801f86b6 0x7a010c07106b2 0x18a413882d70816 0x147c03880210c36)) (q (w 0x69425c851306b2 0x84005801c8043 0x3400d86010022 0x22a005c0010916) (w 0x1a74016809b0a0e 0x4600681a506b6 0x1144135831904c9 0x141c0118353010e)))) (q (q (q (w 0x2fc30c86130be6 0xd3c1d78575005a 0x341ad869d034a 0x2c00880710022) (w 0xd0c2de400b801a 0xdc035829301ae 0x5424d848b0726 0x16c2008c3590a3e)) (q (w 0x9c41d880490426 0xebc2ba861b0c42 0x44308401b801a 0x126c006801b0c1e) (w 0x7c30340118916 0xe3403d87df001e 0x6c00a80110c02 0x144c32983590a3e))) (q (q (w 0x126c245800d0972 0x180a007c00b0002 0x12e426d86190806 0x2e00781a50016) (w 0x2e404a80d3008d 0x69402184b90a26 0xebc2ba8031001f 0xe4c22882f9089a)) (q (w 0x10c0d2835b0d3a 0x1864056808a8023 0x69443b86030022 0x10c308860f0726) (w 0x341ad869d0016 0x4604086008017 0x2e41c680a10ab9 0x1424277401580f6))))) (q (q (q (q (w 0xe8c35d80128037 0x54300401d8016 0x12e42898653003a 0x2a00ec00b0746) (w 0x1bc1704007800e 0xb34165869f0096 0x1db400d8385045a 0x42403980070f4e)) (q (w 0x2c1d0865b108e 0xf042a280430006 0x15200dc00d003a 0x2e408e80470192) (w 0x2b40128043020a 0x7e423865b0c06 0x1d9400f82f5067d 0xe8430880070be6))) (q (q (w 0xf042a880430016 0x2e00d800d003a 0x119c10182170e6d 0x12e4289804305d6) (w 0x184c0d286190402 0x3430880070916 0xbea003c01d0016 0x3427c8035036a)) (q (w 0xf4c01e400b800e 0x18da00dc76d06fa 0x1db420284ab054e 0x28a00ec0730a0a) (w 0x2d421686010d0e 0x34005839d000e 0x1d0200fc4b90ca6 0x7442e586ef0316)))) (q (q (q (w 0xe74239801f003a 0xb42f280070016 0x18200ec001001a 0x142f986870b16) (w 0x34005839d003a 0x163098001000e 0x160200ec8430ddd 0x740f1811d0036)) (q (w 0x14423810903ca 0x2c1ce800708e6 0x45a002c00d0002 0x122c0068005000e) (w 0x67c39b400b8002 0x2fc30c816903a6 0x184425c85130c26 0x4245800b0086))) (q (q (w 0x16003800d000a 0x6e415787a50695 0x13e401a81b3036a 0x4c0248610800f) (w 0x42005c3af0aea 0x176c37181fd0686 0x136c28986530186 0x7540eb81d30972)) (q (w 0x126c000848b0016 0x460068005084e 0xdc00dc0d504a5 0x15a425c84db0726) (w 0x7541ad869d034a 0x176400a8334803b 0x75c25c85130ca6 0x126c000848b0016)))))) (q (q (q (q (q (w 0x740068005084e 0x109c006800b0022 0x4002848b0936 0xe4c00b801a8023) (w 0x15d42b484b909b6 0xd6c34e81a5075e 0x44003401583aa 0x1e000800d073a)) (q (w 0x11fc32c81d1106d 0x1d941da811d023e 0x461e6807d0742 0x36c300818300a5) (w 0x1b1c0e88017816a 0x3400383cd0022 0x400284b90a26 0x14443a585d4800f))) (q (q (w 0x1e9430080110866 0x56c2d086f10832 0x20dc12d81d103c6 0x8b408e847f0586) (w 0x341d083b3102e 0x1400083cd00fa 0x1c06380428023 0x6c00a860e8037)) (q (w 0x122c24d8005084e 0x6e00686110002 0x6cc0dc83d70e2d 0x152c27c8035063e) (w 0x4006839d0036 0x4400dc0070006 0x8942d0879e8023 0xf340088473007e)))) (q (q (q (w 0x1400080070036 0x147c2a7800a800f 0x5430f400b86b2 0x133400c818c8023) (w 0x16dc16b81f302ae 0x74c0ea80110402 0x194c21380710016 0x69424584b909b6)) (q (w 0x40068007000a 0x114417c800e8017 0x183c1c98031089a 0x2c30880430c32) (w 0xebc2ba835b0d3a 0x2e0d2800d000e 0x1c92007c0070c31 0xb6c21e82a70686))) (q (q (w 0x462eb8347044a 0x24c04480a50c01 0x141ce801100a2 0x16dc0c180850016) (w 0x153c100820f0192 0x3c00683590a3e 0xc3c004400f8002 0xa6c21187b900ca)) (q (w 0x1c44094841d00b6 0x42442381050952 0x108a004c65b032e 0x174416807f00ae) (w 0x9bc16782c1087a 0x17cc00486030132 0x196c3078027032e 0x10c082839d108e))))) (q (q (q (w 0x1c00580050c22 0x26000800f001a 0x2e32d80590121 0x4c0e881770785) (w 0xe8434883a3000e 0x40048005001a 0x222c02c865a801f 0x341d0800f0006)) (q (w 0x3e00280010012 0x400480170009 0x6440ca811c8023 0x11d423b822b0b32) (w 0x440e888370f2e 0x140008007001a 0x2a006c00f0012 0x1c007800d0006))) (w 0x80050012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h23 h48 h55 h59 h61 h95 h97 h108 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have good : Claims4 f s2332797 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 (R u29 Z1504 29) 32),Z2762,(R (R Z4115 u48 48) u112 112)⟩,⟨Z404,Z1886,Z3010,Z404⟩,⟨(R (R u15 Z749 15) u31 31),Z2091,Z3517,(R (R u15 Z749 15) u31 31)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z2377 u112 112),Z3813,(R (R u87 Z1178 87) u119 119)⟩⟩,⟨⟨(R u65 Z127 65),(R u34 Z1719 34),(R Z2802 u114 114),Z4158⟩,⟨Z486,(R u34 Z1922 34),(R Z3199 u61 61),Z486⟩,⟨(R u27 Z926 27),(R u98 Z2148 98),Z3615,(R u27 Z926 27)⟩,⟨(R u29 Z1242 29),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3854,(R u29 Z1242 29)⟩⟩,⟨⟨(R u65 Z227 65),Z1782,(R Z2911 u128 128),(R u65 Z227 65)⟩,⟨Z593,(R Z1984 u55 55),(R u63 Z3269 63),Z593⟩,⟨(R u82 Z1009 82),(R u108 Z2258 108),Z3719,(R u82 Z1009 82)⟩,⟨(R u82 Z1334 82),Z2653,Z3885,(R u82 Z1334 82)⟩⟩,⟨⟨(R u15 Z305 15),(R u98 Z1837 98),Z2966,(R u15 Z305 15)⟩,⟨(R (R Z665 u79 79) u93 93),Z2044,Z3451,(R (R Z665 u79 79) u93 93)⟩,⟨(R u18 Z1094 18),(R Z2324 u111 111),Z3773,(R u18 Z1094 18)⟩,⟨(R u32 Z1413 32),Z2700,Z3949,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1513 32),(R Z2778 u50 50),Z4129⟩,⟨(R u1 Z421 1),Z1893,(R Z3017 u114 114),(R u1 Z421 1)⟩,⟨(R u32 (R u15 Z783 15) 32),Z2102,Z3546,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u32 Z1200 32),(R u63 (R u15 Z2398 15) 63),Z3829,(R u32 Z1200 32)⟩⟩,⟨⟨Z172,(R u98 Z1739 98),Z2872,Z4164⟩,⟨Z516,(R u98 Z1942 98),Z3223,Z516⟩,⟨Z953,(R u98 Z2160 98),Z3632,Z953⟩,⟨Z1271,(R (R Z2619 u55 55) u59 59),Z3864,Z1271⟩⟩,⟨⟨(R u65 Z237 65),Z1792,Z2922,(R u65 Z237 65)⟩,⟨Z618,(R (R Z2008 u111 111) u119 119),Z3318,Z618⟩,⟨(R u29 Z1032 29),(R (R u108 Z2270 108) u112 112),Z3733,(R u29 Z1032 29)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2665,Z3908,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R Z323 u23 23),Z1854,Z2977,(R Z323 u23 23)⟩,⟨Z705,(R Z2058 u112 112),Z3464,Z705⟩,⟨(R u82 Z1113 82),Z2329,Z3787,(R u82 Z1113 82)⟩,⟨(R u29 Z1452 29),(R (R Z2726 u55 55) u61 61),Z3956,(R u29 Z1452 29)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1548 u93 93) u96 96),Z2783,(R (R Z4136 u48 48) u112 112)⟩,⟨(R u65 Z443 65),(R Z1901 u97 97),(R Z3093 u59 59),(R u65 Z443 65)⟩,⟨Z814,(R Z2112 u97 97),Z3578,Z814⟩,⟨(R u87 Z1212 87),Z2488,Z3837,(R u87 Z1212 87)⟩⟩,⟨⟨Z194,Z1754,(R Z2884 u55 55),Z194⟩,⟨(R u27 (R u15 Z524 15) 27),(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u18 Z972 18),(R (R Z2195 u44 44) u59 59),Z3652,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),Z2636,Z3874,(R u18 Z1303 18)⟩⟩,⟨⟨Z275,Z1799,(R (R Z2938 u59 59) u61 61),Z275⟩,⟨(R u15 Z631 15),Z2014,Z3327,(R u15 Z631 15)⟩,⟨(R u87 Z1065 87),Z2281,Z3739,(R u87 Z1065 87)⟩,⟨Z1394,Z2680,Z3928,Z1394⟩⟩,⟨⟨Z333,Z1868,(R Z2991 u50 50),Z333⟩,⟨Z722,Z2067,Z3489,Z722⟩,⟨(R u82 Z1121 82),Z2361,Z3800,(R u82 Z1121 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z4104,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 (R Z1628 u31 31) 32),Z2793,(R (R Z4140 u48 48) u112 112)⟩,⟨(R u65 Z452 65),(R u34 Z1906 34),(R (R Z3119 u123 123) u128 128),(R u65 Z452 65)⟩,⟨(R u82 Z907 82),(R u34 Z2122 34),Z3595,(R u82 Z907 82)⟩,⟨Z1224,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3845,Z1224⟩⟩,⟨⟨(R u1 Z211 1),Z1777,(R (R Z2906 u119 119) u128 128),(R u1 Z211 1)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1971,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u82 Z997 82),(R (R Z2222 u111 111) u123 123),Z3686,(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R (R Z2645 u119 119) u123 123),Z3881,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R Z296 u66 66)⟩,⟨(R u29 Z637 29),(R Z2037 u48 48),Z3337,(R u29 Z637 29)⟩,⟨(R u18 Z1081 18),(R Z2300 u61 61),Z3763,(R u18 Z1081 18)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z2691,Z3934,(R u32 (R u27 Z1401 27) 32)⟩⟩,⟨⟨Z400,(R Z1877 u33 33),Z2997,Z400⟩,⟨(R u15 Z729 15),Z2080,Z3496,(R u15 Z729 15)⟩,⟨(R u87 Z1161 87),Z2365,Z3806,(R u87 Z1161 87)⟩,⟨Z1500,(R (R Z2752 u119 119) u125 125),Z4110,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u29 Z1507 29),Z2767,(R (R Z4124 u48 48) u112 112)⟩,⟨Z405,Z1887,(R Z3013 u114 114),Z405⟩,⟨(R (R u15 Z750 15) u31 31),Z2093,Z3521,(R (R u15 Z750 15) u31 31)⟩,⟨Z1182,(R Z2381 u112 112),Z3817,Z1182⟩⟩,⟨⟨(R u65 Z128 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2804 u114 114),Z4160⟩,⟨Z497,(R u98 Z1932 98),(R Z3200 u61 61),Z497⟩,⟨(R u27 Z937 27),(R u98 Z2151 98),Z3616,(R u27 Z937 27)⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2594,Z3858,(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u65 Z231 65),Z1789,Z2912,(R u65 Z231 65)⟩,⟨(R u108 Z600 108),Z1988,(R u63 (R u32 Z3271 32) 63),(R u108 Z600 108)⟩,⟨(R u82 Z1011 82),(R u108 Z2259 108),Z3721,(R u82 Z1011 82)⟩,⟨(R u27 Z1343 27),Z2655,Z3886,(R u27 Z1343 27)⟩⟩,⟨⟨(R u15 Z309 15),(R u108 (R u98 Z1839 98) 108),Z2968,(R u15 Z309 15)⟩,⟨(R (R Z670 u79 79) u93 93),Z2047,Z3460,(R (R Z670 u79 79) u93 93)⟩,⟨(R u82 Z1103 82),(R (R Z2325 u111 111) u125 125),Z3774,(R u82 Z1103 82)⟩,⟨Z1436,Z2719,Z3951,Z1436⟩⟩⟩,⟨⟨⟨Z88,Z1545,(R Z2779 u50 50),Z4131⟩,⟨(R u1 Z426 1),Z1894,Z3071,(R u1 Z426 1)⟩,⟨(R u32 (R u15 Z785 15) 32),Z2103,Z3572,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u32 Z1202 32),(R u63 Z2399 63),Z3830,(R u32 Z1202 32)⟩⟩,⟨⟨Z184,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2880 u55 55),Z184⟩,⟨(R u27 (R u15 Z518 15) 27),(R u98 Z1943 98),(R (R Z3224 u125 125) u128 128),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u87 Z962 87),Z2170,Z3635,(R u87 Z962 87)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R Z2620 u55 55) u59 59),Z3866,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1794 u97 97),(R (R Z2933 u59 59) u61 61),(R u65 Z238 65)⟩,⟨(R u29 (R u15 Z621 15) 29),(R (R Z2009 u111 111) u119 119),Z3319,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u29 Z1043 29),(R (R u108 Z2271 108) u112 112),Z3735,(R u29 Z1043 29)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R Z2673 u50 50),(R (R Z3909 u48 48) u112 112),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨(R u87 Z329 87),Z1855,Z2978,(R u87 Z329 87)⟩,⟨Z719,(R Z2059 u112 112),Z3465,Z719⟩,⟨(R u82 Z1115 82),Z2339,Z3789,(R u82 Z1115 82)⟩,⟨(R u29 Z1453 29),Z2732,Z3959,(R u29 Z1453 29)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1617 32),Z2787,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u65 Z446 65),(R Z1903 u97 97),(R (R Z3094 u44 44) u59 59),(R u65 Z446 65)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R Z2114 u97 97),Z3579,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u87 Z1214 87),Z2499,Z3840,(R u87 Z1214 87)⟩⟩,⟨⟨(R u1 Z205 1),Z1763,Z2897,(R u1 Z205 1)⟩,⟨(R u15 Z525 15),Z1955,(R Z3228 u125 125),(R u15 Z525 15)⟩,⟨(R u18 Z974 18),(R Z2196 u59 59),Z3665,(R u18 Z974 18)⟩,⟨(R u82 Z1316 82),(R (R Z2641 u119 119) u123 123),Z3875,(R u82 Z1316 82)⟩⟩,⟨⟨Z277,(R u34 Z1802 34),Z2946,Z277⟩,⟨(R u29 (R u15 Z632 15) 29),Z2017,Z3328,(R u29 (R u15 Z632 15) 29)⟩,⟨(R (R Z1074 u81 81) u93 93),Z2283,Z3745,(R (R Z1074 u81 81) u93 93)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z2681,Z3929,(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨(R u87 Z336 87),Z1872,Z2992,(R u87 Z336 87)⟩,⟨Z723,Z2070,Z3491,Z723⟩,⟨(R u95 (R u87 Z1157 87) 95),Z2362,Z3801,(R u95 (R u87 Z1157 87) 95)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2748 u119 119) u125 125),(R (R Z4105 u48 48) u112 112),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 (R Z1629 u31 31) 32),Z2794,Z4154⟩,⟨Z455,(R u34 Z1910 34),Z3177,Z455⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),Z3596,(R u82 Z910 82)⟩,⟨Z1227,Z2525,Z3847,Z1227⟩⟩,⟨⟨(R u1 Z213 1),Z1778,(R (R Z2907 u119 119) u128 128),(R u1 Z213 1)⟩,⟨Z542,(R Z1979 u55 55),(R u63 Z3265 63),Z542⟩,⟨(R u82 Z998 82),(R u108 Z2252 108),Z3696,(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),(R (R Z2646 u119 119) u123 123),Z3882,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u108 (R u98 Z1827 98) 108),(R Z2962 u123 123),(R Z298 u66 66)⟩,⟨(R u29 Z638 29),Z2040,Z3339,(R u29 Z638 29)⟩,⟨(R u18 Z1083 18),(R Z2302 u61 61),Z3765,(R u18 Z1083 18)⟩,⟨(R u27 Z1404 27),(R Z2696 u114 114),Z3935,(R u27 Z1404 27)⟩⟩,⟨⟨Z401,Z1880,Z2998,Z401⟩,⟨(R u15 Z735 15),Z2083,Z3498,(R u15 Z735 15)⟩,⟨(R u95 (R u87 Z1163 87) 95),Z2374,Z3808,(R u95 (R u87 Z1163 87) 95)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z2753,Z4112,(R u32 (R u29 Z1501 29) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u29 Z1509 29),Z2768,Z4127⟩,⟨Z406,Z1888,(R Z3015 u114 114),Z406⟩,⟨Z777,Z2096,Z3524,Z777⟩,⟨(R u32 Z1197 32),(R u63 Z2394 63),Z3823,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1735 98),(R Z2805 u114 114),Z4161⟩,⟨Z498,(R u98 Z1936 98),(R Z3201 u61 61),Z498⟩,⟨(R (R Z940 u17 17) u23 23),(R u108 (R u98 Z2154 98) 108),Z3619,(R (R Z940 u17 17) u23 23)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R (R Z2615 u55 55) u59 59),Z3860,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u65 Z232 65),Z1790,Z2920,(R u65 Z232 65)⟩,⟨(R u108 Z606 108),Z1991,(R u63 (R u32 Z3273 32) 63),(R u108 Z606 108)⟩,⟨(R u82 Z1012 82),(R u108 Z2265 108),Z3722,(R u82 Z1012 82)⟩,⟨(R u27 Z1344 27),Z2656,Z3906,(R u27 Z1344 27)⟩⟩,⟨⟨(R u15 Z315 15),(R u108 (R u98 Z1840 98) 108),Z2969,(R u15 Z315 15)⟩,⟨Z671,Z2053,Z3462,Z671⟩,⟨(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),Z3784,(R u82 Z1107 82)⟩,⟨Z1440,(R (R Z2721 u55 55) u61 61),(R (R Z3952 u48 48) u112 112),Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1546,Z2781,Z4132⟩,⟨(R u65 Z437 65),Z1898,Z3086,(R u65 Z437 65)⟩,⟨(R u32 Z789 32),Z2106,Z3575,(R u32 Z789 32)⟩,⟨(R Z1205 u23 23),(R u63 (R u15 Z2401 15) 63),Z3833,(R Z1205 u23 23)⟩⟩,⟨⟨Z185,Z1746,(R Z2881 u55 55),Z185⟩,⟨(R u15 Z519 15),(R u98 Z1944 98),(R (R Z3225 u125 125) u128 128),(R u15 Z519 15)⟩,⟨(R (R Z967 u81 81) u91 91),(R (R Z2191 u44 44) u59 59),Z3639,(R (R Z967 u81 81) u91 91)⟩,⟨Z1288,Z2623,Z3868,Z1288⟩⟩,⟨⟨(R u65 Z239 65),(R Z1795 u97 97),(R (R Z2934 u59 59) u61 61),(R u65 Z239 65)⟩,⟨(R u29 Z628 29),(R (R Z2010 u111 111) u119 119),Z3321,(R u29 Z628 29)⟩,⟨(R (R Z1046 u17 17) u23 23),(R (R u108 Z2275 108) u112 112),Z3737,(R (R Z1046 u17 17) u23 23)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2678,Z3914,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨Z330,Z1860,(R Z2989 u50 50),Z330⟩,⟨Z720,Z2064,Z3467,Z720⟩,⟨(R u82 Z1119 82),(R Z2351 u48 48),Z3791,(R u82 Z1119 82)⟩,⟨(R u29 Z1464 29),Z2736,Z3960,(R u29 Z1464 29)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1618 32),Z2788,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u65 Z449 65),(R Z1904 u97 97),(R (R Z3096 u44 44) u59 59),(R u65 Z449 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2115 u97 97),Z3589,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u87 Z1215 87),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3841,(R u87 Z1215 87)⟩⟩,⟨⟨(R u1 Z206 1),Z1764,Z2901,(R u1 Z206 1)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1958,(R Z3229 u128 128),(R u27 (R u15 Z529 15) 27)⟩,⟨(R u18 Z981 18),(R u108 Z2198 108),Z3670,(R u18 Z981 18)⟩,⟨(R u82 Z1319 82),(R (R Z2642 u119 119) u123 123),Z3879,(R u82 Z1319 82)⟩⟩,⟨⟨Z287,(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),Z287⟩,⟨(R u15 Z633 15),Z2018,Z3333,(R u15 Z633 15)⟩,⟨Z1076,(R Z2297 u61 61),Z3749,Z1076⟩,⟨(R u32 (R u27 Z1399 27) 32),Z2682,Z3930,(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨(R u87 Z342 87),(R Z1874 u33 33),Z2994,(R u87 Z342 87)⟩,⟨(R u15 Z725 15),Z2076,Z3493,(R u15 Z725 15)⟩,⟨(R u87 Z1158 87),Z2363,Z3803,(R u87 Z1158 87)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2749 u119 119),Z4108,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 (R Z1630 u31 31) 32),Z2795,Z4156⟩,⟨Z471,(R u34 Z1911 34),Z3194,Z471⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2134 34),Z3613,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3848,Z1235⟩⟩,⟨⟨(R u65 Z225 65),Z1779,(R (R Z2909 u119 119) u128 128),(R u65 Z225 65)⟩,⟨Z547,(R Z1982 u55 55),(R u63 Z3266 63),Z547⟩,⟨(R u82 Z1000 82),(R u108 Z2253 108),Z3697,(R u82 Z1000 82)⟩,⟨(R u82 Z1328 82),Z2647,Z3883,(R u82 Z1328 82)⟩⟩,⟨⟨Z300,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z300⟩,⟨Z651,Z2041,Z3341,Z651⟩,⟨(R u18 Z1087 18),Z2307,Z3769,(R u18 Z1087 18)⟩,⟨(R u32 Z1407 32),(R Z2697 u114 114),Z3938,(R u32 Z1407 32)⟩⟩,⟨⟨Z402,Z1881,Z3003,Z402⟩,⟨(R (R u15 Z747 15) u31 31),(R Z2086 u33 33),Z3500,(R (R u15 Z747 15) u31 31)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2375,Z3809,(R u95 (R u87 Z1166 87) 95)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z2755,Z4113,(R u32 (R u29 Z1502 29) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u29 Z1510 29),(R Z2776 u50 50),Z4128⟩,⟨(R u1 Z420 1),Z1892,(R Z3016 u114 114),(R u1 Z420 1)⟩,⟨(R u32 (R u15 Z780 15) 32),Z2100,Z3525,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u32 Z1199 32),(R u63 Z2396 63),Z3826,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1736 98),Z2859,Z4163⟩,⟨Z512,(R u98 Z1937 98),Z3220,Z512⟩,⟨(R u87 Z950 87),(R u108 (R u98 Z2157 98) 108),Z3620,(R u87 Z950 87)⟩,⟨(R u29 Z1254 29),(R (R Z2616 u55 55) u59 59),Z3861,(R u29 Z1254 29)⟩⟩,⟨⟨(R u65 Z233 65),Z1791,Z2921,(R u65 Z233 65)⟩,⟨Z612,(R (R Z2005 u111 111) u119 119),Z3317,Z612⟩,⟨Z1023,(R u108 Z2269 108),Z3724,Z1023⟩,⟨(R u27 Z1355 27),Z2664,Z3907,(R u27 Z1355 27)⟩⟩,⟨⟨(R u15 Z318 15),Z1852,Z2972,(R u15 Z318 15)⟩,⟨Z694,Z2056,Z3463,Z694⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z3786,(R u82 Z1109 82)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z2722 u55 55) u61 61),Z3955,(R (R Z1441 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1547 u93 93) u96 96),Z2782,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u65 Z440 65),(R Z1900 u97 97),(R (R Z3092 u44 44) u59 59),(R u65 Z440 65)⟩,⟨(R u32 Z791 32),Z2109,Z3577,(R u32 Z791 32)⟩,⟨(R u87 Z1211 87),(R u63 (R u15 Z2402 15) 63),Z3835,(R u87 Z1211 87)⟩⟩,⟨⟨(R Z191 u66 66),Z1752,(R Z2883 u55 55),(R Z191 u66 66)⟩,⟨(R u27 Z522 27),(R u98 Z1948 98),(R (R Z3226 u125 125) u128 128),(R u27 Z522 27)⟩,⟨(R u18 Z971 18),(R (R Z2193 u44 44) u59 59),Z3641,(R u18 Z971 18)⟩,⟨(R u18 Z1297 18),Z2630,Z3873,(R u18 Z1297 18)⟩⟩,⟨⟨Z244,(R Z1796 u97 97),(R (R Z2935 u59 59) u61 61),Z244⟩,⟨(R u29 (R u15 Z630 15) 29),Z2011,Z3325,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u87 Z1053 87),Z2276,Z3738,(R u87 Z1053 87)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2679,Z3917,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨(R u87 Z332 87),Z1866,(R Z2990 u50 50),(R u87 Z332 87)⟩,⟨Z721,Z2065,Z3488,Z721⟩,⟨(R u82 Z1120 82),(R Z2355 u48 48),Z3793,(R u82 Z1120 82)⟩,⟨(R (R u29 Z1468 29) u31 31),Z2745,Z4103,(R (R u29 Z1468 29) u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1623 32),Z2789,(R (R Z4139 u48 48) u112 112)⟩,⟨(R u65 Z450 65),Z1905,(R u108 Z3111 108),(R u65 Z450 65)⟩,⟨(R u82 Z906 82),Z2117,Z3591,(R u82 Z906 82)⟩,⟨(R u87 Z1218 87),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3842,(R u87 Z1218 87)⟩⟩,⟨⟨(R u1 Z207 1),Z1765,Z2904,(R u1 Z207 1)⟩,⟨(R u15 Z530 15),Z1965,(R u63 Z3235 63),(R u15 Z530 15)⟩,⟨(R u18 Z983 18),(R u108 Z2200 108),Z3684,(R u18 Z983 18)⟩,⟨(R u82 Z1322 82),(R Z2644 u123 123),Z3880,(R u82 Z1322 82)⟩⟩,⟨⟨Z288,(R Z1824 u44 44),(R (R Z2960 u123 123) u125 125),Z288⟩,⟨(R u29 (R u15 Z634 15) 29),Z2021,Z3335,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u18 Z1077 18),(R Z2299 u61 61),Z3756,(R u18 Z1077 18)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z2690,(R (R Z3931 u48 48) u112 112),(R u32 (R u27 Z1400 27) 32)⟩⟩,⟨⟨(R u87 Z345 87),(R Z1875 u33 33),Z2995,(R u87 Z345 87)⟩,⟨(R u15 Z726 15),Z2077,Z3495,(R u15 Z726 15)⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2364,Z3805,(R u95 (R u87 Z1160 87) 95)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z4109,(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 (R Z1631 u31 31) 32),(R Z2801 u114 114),Z4157⟩,⟨Z472,(R u34 Z1916 34),Z3196,Z472⟩,⟨Z917,(R u108 (R u98 Z2145 98) 108),Z3614,Z917⟩,⟨(R u29 (R u27 Z1236 27) 29),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3849,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨(R u65 Z226 65),Z1780,(R (R Z2910 u119 119) u128 128),(R u65 Z226 65)⟩,⟨Z579,(R Z1983 u55 55),(R u63 (R u32 Z3268 32) 63),Z579⟩,⟨(R u82 Z1007 82),(R u108 Z2257 108),Z3704,(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),Z2652,Z3884,(R u82 Z1332 82)⟩⟩,⟨⟨(R u15 Z302 15),(R u108 (R u98 Z1836 98) 108),Z2965,(R u15 Z302 15)⟩,⟨Z653,Z2043,Z3385,Z653⟩,⟨(R u18 Z1089 18),(R (R Z2323 u111 111) u125 125),Z3771,(R u18 Z1089 18)⟩,⟨(R u32 Z1412 32),(R Z2699 u114 114),Z3939,(R u32 Z1412 32)⟩⟩,⟨⟨Z403,Z1882,Z3004,Z403⟩,⟨(R (R u15 Z748 15) u31 31),(R Z2088 u33 33),Z3505,(R (R u15 Z748 15) u31 31)⟩,⟨(R u95 (R u87 Z1172 87) 95),(R Z2376 u112 112),Z3810,(R u95 (R u87 Z1172 87) 95)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z2756,Z4114,(R u32 (R u29 Z1503 29) 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
