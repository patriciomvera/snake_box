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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 100065759117336) (lf 548875) (lf 548875)) (lf 8486322021408760414342) (lf 15772278987) (lf 68727329415221)) (node (node (lf 96217938911371) (lf 15436374118) (lf 96217938911371) (lf 96217938911371)) (lf 106114751783085) (lf 133605092909203) (lf 3178765)) (node (node (lf 118209782145171) (lf 827459) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 8657805393) (lf 3227973)) (node (lf 10551681742394114621454) (lf 139100905971869) (lf 129758144512170) (lf 3539307))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (lf 15637881001) (lf 1712269) (lf 13872528070710125199416)) (node (node (lf 7674638247921714299016) (lf 14362722390) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 14430036119) (lf 3522847)) (node (node (lf 1269787) (lf 119861129461846) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 827491) (lf 3539279)) (node (lf 2214846489) (lf 35738222010417) (lf 16980484331) (lf 3178869))) (node (node (node (lf 2885902347) (lf 10603487262) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 114363102478534) (lf 139104664395965)) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 133603213598867) (lf 121510733439179) (lf 3211569)) (node (node (lf 85232590957988797898440714) (lf 15704342629) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272303001626) (lf 127558852591782) (lf 3440987)) (node (lf 864779649745649816) (lf 1459221260487163970) (lf 13577380161131920359472) (lf 3359103))) (node (node (node (lf 10537279629) (lf 138549069316126) (lf 10537279629) (lf 10537279629)) (lf 11879702699) (lf 14027448465) (lf 8657969217)) (node (node (lf 47830836387863) (lf 136351925076026) (lf 47830836387863) (lf 47830836387863)) (lf 12148170901) (lf 16980353243) (lf 3440955)) (node (node (lf 8043618172539877081226) (lf 138554572243056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723570860061) (lf 136905372803241) (lf 3309923)) (node (lf 1417385) (lf 126457663250566) (lf 1666395641519816754) (lf 9664225296)))) (node (node (node (node (lf 1335431) (lf 113259898847256) (lf 1335431) (lf 1335431)) (lf 2751782921) (lf 15772246155) (lf 112434528969722038816768052)) (node (node (lf 113810124955783) (lf 16107462768) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849705) (lf 133055538421906) (lf 3211543)) (node (node (lf 7896026205551422750854) (lf 16241279043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558553) (lf 12987084340327048937504) (lf 3162439)) (node (lf 10551960965571011592206) (lf 1581243) (lf 129207784521898) (lf 3342701))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 1062970472298791052) (lf 136905641238713)) (node (node (lf 1204243) (lf 15704899690) (lf 1204243) (lf 1204243)) (lf 32439284424723) (lf 2031830) (lf 3260709)) (node (node (lf 50029725442067) (lf 131955757547606) (lf 50029725442067) (lf 50029725442067)) (lf 106115288604825) (lf 1892455) (lf 3162451)) (node (lf 2214830105) (lf 11806208974138999439392) (lf 139104396091565) (lf 3342709))) (node (node (node (lf 13624254603) (lf 102265185058846) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 113813011087502) (lf 139104060407996)) (node (node (lf 14161436819) (lf 136351656640566) (lf 14161436819) (lf 14161436819)) (lf 8929061901273685835922) (lf 120960977617050) (lf 3277107)) (node (node (lf 120407060603027) (lf 16912449637) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648939) (lf 62129454243913) (lf 3277149)) (node (lf 319523) (lf 56630687899719) (lf 132506990739664) (lf 3473791))) (node (node (node (lf 43432789811215) (lf 12215148598) (lf 43432789811215) (lf 43432789811215)) (lf 11879702671) (lf 50033618231379) (lf 3195139)) (node (node (lf 47832446984211) (lf 117660629778496) (lf 47832446984211) (lf 47832446984211)) (lf 16443220149) (lf 138553297944732) (lf 3244349)) (node (lf 103914386186389) (lf 68723839311901) (lf 1925227) (lf 3424615)) (node (lf 1368103) (lf 7047094345) (lf 134706483716275) (lf 9664503824)))) (node (node (node (node (lf 89070240874630) (lf 126454038577176) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 129207314768011) (lf 136905641320629)) (node (node (lf 1187857) (lf 16644333688) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 6241820693) (lf 3293467)) (node (node (lf 10330428900450345598984) (lf 119860592590926) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953542169) (lf 63229100089443) (lf 3195211)) (node (lf 10671546511) (lf 1532087) (lf 68726792478765) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 119857237147676) (lf 84122371432583) (lf 84122371432583)) (lf 129205167038635) (lf 44535523106831) (lf 68727329366109)) (node (node (lf 5570224147) (lf 16912859260) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 51133398278219) (lf 3211559)) (node (node (lf 32437673615379) (lf 14630559834) (lf 32437673615379) (lf 32437673615379)) (lf 9150449853405433594024) (lf 1612345848116068390) (lf 3359063)) (node (lf 2214797329) (lf 11806492703664302850080) (lf 1974385) (lf 3449251))) (node (node (node (lf 11476885643) (lf 117658348077086) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 7583965263) (lf 8658067577)) (node (node (lf 29139004497941) (lf 113262180548666) (lf 29139004497941) (lf 29139004497941)) (lf 7852171315) (lf 6241869909) (lf 3359031)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 102816351084699) (lf 66528037642313) (lf 3408225)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 132506722107568) (lf 85771570872336))) (node (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 50033618214931) (lf 3293443)) (node (node (lf 47832446984199) (lf 128655746220096) (lf 47832446984199) (lf 47832446984199)) (lf 31339772796951) (lf 778319) (lf 3408193)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 1630362445917470762) (lf 3211625)) (node (lf 10847144904496058220550) (lf 58829979639883) (lf 134156727763122) (lf 133050571571216)))) (node (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (lf 15637749927) (lf 1941707) (lf 138555110105268)) (node (node (lf 114910844559501) (lf 12483674170) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607913) (lf 1540282755446259734) (lf 3408159)) (node (node (lf 101715094446217) (lf 131955220676686) (lf 101715094446217) (lf 101715094446217)) (lf 94298575369917379513745432) (lf 133606435250403) (lf 3359055)) (node (lf 35736342749213) (lf 1499295) (lf 13429788193594314358828) (lf 3391859))) (node (node (node (lf 1006739467) (lf 131951865233436) (lf 1006739467) (lf 1006739467)) (lf 129205167022219) (lf 12322848423588720590862) (lf 14020102025498824769596)) (node (node (lf 10403094675) (lf 113261912113206) (lf 10403094675) (lf 10403094675)) (lf 133603213615283) (lf 12765570287955625001034) (lf 3162411)) (node (node (lf 50031738740763) (lf 133055537627226) (lf 50031738740763) (lf 50031738740763)) (lf 33539064422427) (lf 128108608413863) (lf 3490135)) (node (lf 88521223381137) (lf 581699) (lf 62129454063665) (lf 3375485))) (node (node (node (lf 1206988891270258698) (lf 128653464518686) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 15906250925) (lf 5436416017) (lf 8658034801)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 8389369941) (lf 3522871)) (node (node (lf 120409073868939) (lf 136355146301546) (lf 120409073868939) (lf 120409073868939)) (lf 35738222026781) (lf 108807751488355205353373736) (lf 3514795)) (node (lf 368681) (lf 118211393151111) (lf 64329148555315) (lf 11678122000))) (node (node (node (lf 96216999387271) (lf 14362632278) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 3482023)) (node (node (lf 118208171548823) (lf 138551351017536) (lf 118208171548823) (lf 118208171548823)) (lf 1396146674501828630) (lf 6376087583) (lf 3522881)) (node (lf 18144022454295) (lf 139101174472885) (lf 130307900334251) (lf 3391851)) (node (lf 127005338427527) (lf 12175256455500754599946) (lf 68727597867123) (lf 86871619387416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102264782405656) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 13893197963) (lf 68727597867093)) (node (node (lf 113810124955787) (lf 15704342563) (lf 113810124955787) (lf 113810124955787)) (lf 97318524526737) (lf 133605361344659) (lf 3211535)) (node (node (lf 118208171532423) (lf 15435874371) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558581) (lf 6241787937) (lf 3260741)) (node (lf 10551960966121102983190) (lf 139100905906333) (lf 1062978719843958954) (lf 3178861))) (node (node (node (lf 13355786375) (lf 11678220316) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 1941725) (lf 1693423836756607032)) (node (node (lf 7674638256168252850316) (lf 14631157850) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284441139) (lf 118211661586583) (lf 3178789)) (node (node (lf 32437673631771) (lf 14362124374) (lf 32437673631771) (lf 32437673631771)) (lf 106115288703129) (lf 860261) (lf 3178833)) (node (lf 35736342749201) (lf 35738222010401) (lf 139104127639725) (lf 3228021))) (node (node (node (lf 5033385995) (lf 10940039198) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 936862535504150670) (lf 139104597410012)) (node (node (lf 14161207443) (lf 128655075131446) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 120410684874907) (lf 3244337)) (node (node (lf 87421711769747) (lf 16107044965) (lf 87421711769747) (lf 87421711769747)) (lf 1414163272302936090) (lf 127008761233574) (lf 3473755)) (node (lf 864779649745649808) (lf 1630279) (lf 132507057856721) (lf 3383707))) (node (node (node (lf 1171471) (lf 1425443) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 132505178595473) (lf 1056833)) (node (node (lf 47832447000599) (lf 138550948364346) (lf 47832447000599) (lf 47832447000599)) (lf 16443154611) (lf 14832853149) (lf 3506491)) (node (node (lf 1286173) (lf 136355683172466) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 131957033582760) (lf 3342691)) (node (lf 1482921) (lf 126458200121478) (lf 1666395641519685682) (lf 113259361976336)))) (node (node (node (node (lf 1204363) (lf 117657945423896) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 129207314800843) (lf 112434676543674628493180980)) (node (node (lf 113811198697607) (lf 16241279011) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783057) (lf 6241820755) (lf 3490073)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 1585337443887480864) (lf 3211591)) (node (lf 88521357615255) (lf 1581239) (lf 1941613) (lf 3285391))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 10994520700901422022666) (lf 1695823) (lf 16712114361)) (node (node (lf 1812111379) (lf 16107552880) (lf 1812111379) (lf 1812111379)) (lf 63225878470707) (lf 1753240) (lf 3309861)) (node (node (lf 32437539397643) (lf 133055269191766) (lf 32437539397643) (lf 32437539397643)) (lf 136902151184553) (lf 57731273482311) (lf 3277139)) (node (lf 35736342732817) (lf 11806492703664571351088) (lf 16175177901) (lf 3252619))) (node (node (node (lf 10403045515) (lf 105563719991326) (lf 10403045515) (lf 10403045515)) (lf 3288702989) (lf 1712209) (lf 1139544861982818492)) (node (node (lf 7748434236364146507923) (lf 138550679928886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 120960977551514) (lf 3309875)) (node (node (lf 102814874558603) (lf 128658296356966) (lf 102814874558603) (lf 102814874558603)) (lf 12550824107) (lf 62129454243881) (lf 3342685)) (node (lf 352291) (lf 56630687948871) (lf 132506990739632) (lf 3506559))) (node (node (node (lf 43432789794827) (lf 12482723875) (lf 43432789794827) (lf 43432789794827)) (lf 11745452199) (lf 63227757764691) (lf 3227907)) (node (node (lf 30238650327047) (lf 119859653066816) (lf 30238650327047) (lf 30238650327047)) (lf 9002857885867424759956) (lf 6376087631) (lf 3277117)) (node (lf 6936696433977169445004) (lf 95507501207548606221221916) (lf 59930565173323) (lf 3457383)) (node (lf 56628540153895) (lf 5436416009) (lf 134706483585203) (lf 126453501706256)))) (node (node (node (node (lf 1105927) (lf 128653061865496) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 1053962173398212746) (lf 139104664576181)) (node (node (lf 26940249612303) (lf 16912449571) (lf 26940249612303) (lf 26940249612303)) (lf 132504104607917) (lf 1761367) (lf 3490077)) (node (node (lf 84122774184073) (lf 13825253454) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023605) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 720663361889681550) (lf 1532079) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 10469810204) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498123) (lf 43435743043599) (lf 68727329235005)) (node (node (lf 3422773267) (lf 102266795671606) (lf 3422773267) (lf 3422773267)) (lf 92487031301390908245950482) (lf 51133398278171) (lf 3260711)) (node (node (lf 50029859659795) (lf 126458467762266) (lf 50029859659795) (lf 50029859659795)) (lf 1531963) (lf 1612345298024710182) (lf 3408215)) (node (lf 4362346521) (lf 12953559225) (lf 62129722695761) (lf 3506553))) (node (node (node (lf 13624369291) (lf 119857371365406) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 5436465169) (lf 8658067569)) (node (node (lf 86321931657363) (lf 117660227125306) (lf 86321931657363) (lf 86321931657363)) (lf 4094107701) (lf 8389369947) (lf 3408183)) (node (node (lf 120407194820747) (lf 138553901154406) (lf 120407194820747) (lf 120407194820747)) (lf 1548349) (lf 66528037642281) (lf 3440993)) (node (lf 1400995) (lf 98531217785703672605851654) (lf 1085497268139327664) (lf 86871082516496))) (node (node (node (lf 96216999387275) (lf 13825064995) (lf 96216999387275) (lf 96216999387275)) (lf 35737416605713) (lf 63227757748243) (lf 3326211)) (node (node (lf 84023517546404981246148614) (lf 131954281152576) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 31339772698647) (lf 778271) (lf 3440961)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 1630362445917274154) (lf 3309929)) (node (lf 127005338443943) (lf 50033081278475) (lf 1099011914909499570) (lf 136349106503696)))) (node (node (node (node (lf 4764852231) (lf 138548666662936) (lf 4764852231) (lf 4764852231)) (lf 12416589993) (lf 1663117) (lf 2039929)) (node (node (lf 114910844690577) (lf 12886327360) (lf 114910844690577) (lf 114910844690577)) (lf 132503030800529) (lf 12617996332616565440534) (lf 3440927)) (node (node (lf 10268876937) (lf 133054732320846) (lf 10268876937) (lf 10268876937)) (lf 94300641436780481642561560) (lf 128658297348258) (lf 3440975)) (node (lf 2214846493) (lf 1433759) (lf 139104396091627) (lf 3424627))) (node (node (node (lf 1812062219) (lf 133051376877596) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 12322848423038629232654) (lf 14020102025498287898684)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 133602810945683) (lf 12765570287955625000986) (lf 3244331)) (node (node (lf 50031738707987) (lf 136354072559706) (lf 50031738707987) (lf 50031738707987)) (lf 32439015923739) (lf 127558852821190) (lf 3539287)) (node (lf 106113677893785) (lf 614467) (lf 13577380161132188991568) (lf 3391869))) (node (node (node (lf 86321394720907) (lf 131951999451166) (lf 86321394720907) (lf 86321394720907)) (lf 12684992653) (lf 7583965201) (lf 1056889)) (node (node (lf 17044108140563) (lf 128655343566906) (lf 17044108140563) (lf 17044108140563)) (lf 93091568025198314593337364) (lf 6241820701) (lf 3211577)) (node (node (lf 6862900449933387776138) (lf 138554169589866) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723839311931) (lf 136905372803303) (lf 3539297)) (node (lf 434217) (lf 127007486173319) (lf 64329148424243) (lf 100065222246416))) (node (node (node (lf 113809185431687) (lf 14630469667) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446929) (lf 102158438020455122562727954) (lf 3514795)) (node (node (lf 118207768879239) (lf 13825065027) (lf 118207768879239) (lf 118207768879239)) (lf 1396146674501730326) (lf 6376054863) (lf 3547567)) (node (lf 18144022454287) (lf 106115557073053) (lf 130307900137643) (lf 3441003)) (node (lf 127005875298439) (lf 12175328513094792527882) (lf 66528306159701) (lf 10200834072))))) (node (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 15772377291) (lf 68727597867061)) (node (node (lf 113811198697611) (lf 15704809578) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849709) (lf 119861130453138) (lf 3244303)) (node (node (lf 118209782210711) (lf 15704342595) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136309) (lf 1585337443887579216) (lf 3293509)) (node (lf 10551960966121102983182) (lf 7084401006900703232156) (lf 129758144315562) (lf 3244397))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 1810573) (lf 1693423836756508728)) (node (node (lf 7674638256168252850312) (lf 1425509) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439150206995) (lf 118211594469526) (lf 3195173)) (node (node (lf 50029859676187) (lf 126458199326806) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184565) (lf 893029) (lf 3244369)) (node (lf 2214846481) (lf 35738221944865) (lf 15906726061) (lf 3277173))) (node (node (node (lf 5033517067) (lf 11678236702) (lf 5033517067) (lf 5033517067)) (lf 3020251149) (lf 114363102478478) (lf 139104597409980)) (node (node (lf 12013756563) (lf 131953610063926) (lf 12013756563) (lf 12013756563)) (lf 8929061901273753084066) (lf 120960977617098) (lf 3326257)) (node (node (lf 120407194837147) (lf 16241279077) (lf 120407194837147) (lf 120407194837147)) (lf 1414162721943142426) (lf 1908841) (lf 3490139)) (node (lf 864779649745617040) (lf 47834058006599) (lf 132507057856689) (lf 3408255))) (node (node (node (lf 17043571204107) (lf 1425571) (lf 17043571204107) (lf 17043571204107)) (lf 11879702695) (lf 16174948497) (lf 3162371)) (node (node (lf 30238650327059) (lf 12885450816) (lf 30238650327059) (lf 30238650327059)) (lf 12685090997) (lf 139103053766813) (lf 3522875)) (node (node (lf 85837127663781805736280084) (lf 138554706460786) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221912093) (lf 136355080093864) (lf 3359079)) (node (lf 1482925) (lf 5436416071) (lf 1666395090623021106) (lf 117657408552976)))) (node (node (node (node (lf 1335435) (lf 119856968712216) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 120410416439435) (lf 112434676557187076642734132)) (node (node (lf 113811198828687) (lf 16241680498) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607919) (lf 7852433491) (lf 3244315)) (node (node (lf 31337759301653) (lf 16912449603) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136297) (lf 1585337443753263136) (lf 3424585)) (node (lf 10805829775) (lf 1581231) (lf 68727060930667) (lf 3375473))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 10994736873683535806474) (lf 44535523139655) (lf 136905574121656)) (node (node (lf 1812127763) (lf 16241770610) (lf 1812127763) (lf 1812127763)) (lf 63225610002451) (lf 2031768) (lf 3326245)) (node (node (lf 50029725442059) (lf 136353804124246) (lf 50029725442059) (lf 50029725442059)) (lf 136902151184537) (lf 1612345848116297798) (lf 3293523)) (node (lf 2214830097) (lf 11806492703664571351072) (lf 16980484269) (lf 3375481))) (node (node (node (lf 11476787339) (lf 10603749406) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 5436465225) (lf 1056863)) (node (node (lf 15944596496403) (lf 105565599039546) (lf 15944596496403) (lf 15944596496403)) (lf 3825639475) (lf 120410617757850) (lf 3326259)) (node (node (lf 120407060603019) (lf 131956831289446) (lf 120407060603019) (lf 120407060603019)) (lf 12550824091) (lf 66527500755017) (lf 3318163)) (node (lf 417827) (lf 47834057990151) (lf 1085497268139327664) (lf 3539327))) (node (node (node (lf 43432789794823) (lf 12483584058) (lf 43432789794823) (lf 43432789794823)) (lf 11745452175) (lf 63228026200147) (lf 3260675)) (node (node (lf 47830836371463) (lf 12885729344) (lf 47830836371463) (lf 47830836371463)) (lf 1499191) (lf 778331) (lf 3350935)) (node (lf 8117288054694580748428) (lf 95509714816837451367415836) (lf 58830516477995) (lf 3506535)) (node (lf 56628540137479) (lf 12101532530700077023240) (lf 134156727894226) (lf 128652524994576)))) (node (node (node (node (lf 1006706695) (lf 131951596797976) (lf 1006706695) (lf 1006706695)) (lf 11879653543) (lf 1712331) (lf 139104933028021)) (node (node (lf 82209907429036952849072140) (lf 16912769148) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030833297) (lf 1540282755446358086) (lf 3522845)) (node (node (lf 10268893333) (lf 126457662455886) (lf 10268893333) (lf 10268893333)) (lf 66524816023593) (lf 106994141352965631956762658) (lf 3293515)) (node (lf 1318945) (lf 1532063) (lf 13429734148749317144620) (lf 3506545))) (node (node (node (lf 92368641532038) (lf 126454307012636) (lf 92368641532038) (lf 92368641532038)) (lf 129205167055019) (lf 12322848423588720623686) (lf 14020102025498824900700)) (node (node (lf 5570256915) (lf 105565330604086) (lf 5570256915) (lf 5570256915)) (lf 92487031319405306755432466) (lf 51133398212635) (lf 3309863)) (node (node (lf 32437673615371) (lf 128657491050586) (lf 32437673615371) (lf 32437673615371)) (lf 33539064487979) (lf 128108608643271) (lf 3424599)) (node (lf 4362346513) (lf 12953559217) (lf 62129722695729) (lf 3187075))) (node (node (node (lf 13624500363) (lf 10604027934) (lf 13624500363) (lf 13624500363)) (lf 15906218155) (lf 62127843434513) (lf 1056893)) (node (node (lf 99516339658901) (lf 119859250413626) (lf 99516339658901) (lf 99516339658901)) (lf 7852204085) (lf 6241869853) (lf 3424567)) (node (node (lf 120409073901723) (lf 131957099724906) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026805) (lf 108807456308923179341512744) (lf 3473761)) (node (lf 1466531) (lf 98531217821732469624815622) (lf 1990771) (lf 9663963152))) (node (node (node (lf 113809185431691) (lf 13825761358) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446957) (lf 63228026183699) (lf 3350935)) (node (node (lf 118207768879251) (lf 133053792796736) (lf 118207768879251) (lf 118207768879251)) (lf 11437233557518980268054) (lf 6376087639) (lf 3473729)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 1630361895557480490) (lf 3342697)) (node (lf 127005875314855) (lf 58829174300683) (lf 133605831098546) (lf 138548129792016)))) (node (node (node (node (lf 2617434119) (lf 86871887822876) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 1810641) (lf 66528306077753)) (node (node (lf 6493974569610265067656) (lf 1425475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607889) (lf 14430134471) (lf 3473695)) (node (node (lf 12416393353) (lf 136353267253326) (lf 12416393353) (lf 12416393353)) (lf 136901614297269) (lf 133056343859362) (lf 3457359)) (node (lf 18144022437905) (lf 864793395251757214) (lf 16175177963) (lf 3506547))) (node (node (node (lf 2885804043) (lf 136349911810076) (lf 2885804043) (lf 2885804043)) (lf 8633913990596238000266) (lf 114912858300615) (lf 139104664527069)) (node (node (lf 14161191059) (lf 119858981978166) (lf 14161191059) (lf 14161191059)) (lf 133603213631667) (lf 12765570287955624935450) (lf 3309867)) (node (node (lf 50031738707979) (lf 138553095848026) (lf 50031738707979) (lf 50031738707979)) (lf 11584825526706189451290) (lf 127558852821158) (lf 3359067)) (node (lf 106113677893777) (lf 680003) (lf 13577380161132188991536) (lf 3416479))) (node (node (node (lf 9731940491) (lf 133051511095326) (lf 9731940491) (lf 9731940491)) (lf 15906349229) (lf 12396716465226540187664) (lf 8658034753)) (node (node (lf 17044108140551) (lf 131953878499386) (lf 17044108140551) (lf 17044108140551)) (lf 12416622771) (lf 8389369885) (lf 3359035)) (node (node (lf 8043618172539944263826) (lf 133057014022256) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 68723570860085) (lf 132506789404841) (lf 3162467)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 63228563054643) (lf 102264245534736))) (node (node (node (lf 113810124972175) (lf 14631067738) (lf 113810124972175) (lf 113810124972175)) (lf 11215908654132547092496) (lf 133605361377491) (lf 3547567)) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (lf 1396146124410372118) (lf 6376054815) (lf 3178821)) (node (lf 18144022421519) (lf 139101174472877) (lf 129207851638955) (lf 3457387)) (node (lf 6715398561535624495238) (lf 12175328519691862294538) (lf 66528306159669) (lf 10939990040))))) (node (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 14698504331) (lf 66528305913909)) (node (node (lf 96217938911367) (lf 16107044899) (lf 96217938911367) (lf 96217938911367)) (lf 97318524493969) (lf 133055269986450) (lf 3457297)) (node (node (lf 118209782145159) (lf 16107044931) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558569) (lf 1585337443887579168) (lf 3342661)) (node (lf 10551960966121102950414) (lf 9298023808194401697964) (lf 1062978719843958954) (lf 3309933))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 58827831877675) (lf 1941645) (lf 16712114409)) (node (node (lf 7674638256168252833928) (lf 15436464230) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878454323) (lf 16711868569) (lf 3227941)) (node (node (lf 32437539397651) (lf 128657222615126) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280857) (lf 958565) (lf 3260753)) (node (lf 4362346527) (lf 35737953509409) (lf 16980517101) (lf 3309941))) (node (node (node (lf 10403029131) (lf 100066161770526) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 114363102445710) (lf 139104597278908)) (node (node (lf 14161240211) (lf 133053121708086) (lf 14161240211) (lf 14161240211)) (lf 8929061900174174208146) (lf 990912328639266970) (lf 3162419)) (node (node (lf 102814874558611) (lf 16643981413) (lf 102814874558611) (lf 102814874558611)) (lf 12685107371) (lf 66528037642343) (lf 3244381)) (node (lf 1335331) (lf 56630151028807) (lf 132506789224625) (lf 3441023))) (node (node (node (lf 17043571204103) (lf 12214255651) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 1728595) (lf 3187075)) (node (node (lf 47830836371475) (lf 113262583201856) (lf 47830836371475) (lf 47830836371475)) (lf 12416622741) (lf 16980353181) (lf 3178813)) (node (node (lf 85837127663781805736280076) (lf 138555109113976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311917) (lf 136355549880488) (lf 3408231)) (node (lf 98967590600866) (lf 7047028807) (lf 134706483716307) (lf 119856431841296)))) (node (node (node (node (lf 1335443) (lf 10201374744) (lf 1335443) (lf 1335443)) (lf 3288670217) (lf 129206509461643) (lf 139104933028083)) (node (node (lf 6420178585566483398790) (lf 16643981347) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849681) (lf 7852499029) (lf 3277083)) (node (node (lf 10330428900450345598996) (lf 117661569302606) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279136281) (lf 1859683) (lf 3162443)) (node (lf 10671579279) (lf 1581215) (lf 62129722712109) (lf 3408241))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 44535523139599) (lf 2072701)) (node (node (lf 3422740499) (lf 16644423800) (lf 3422740499) (lf 3422740499)) (lf 63225878437907) (lf 1794139) (lf 3162407)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 1612345848116297766) (lf 3342675)) (node (lf 4362346525) (lf 11806492703664571285536) (lf 1135039063399415980) (lf 3424633))) (node (node (node (lf 13624270987) (lf 113260301500446) (lf 13624270987) (lf 13624270987)) (lf 7315365933) (lf 62127843434569) (lf 25636634718)) (node (node (lf 46732801122323) (lf 12482797626) (lf 46732801122323) (lf 46732801122323)) (lf 4094074931) (lf 1810525) (lf 3391797)) (node (node (lf 120409073885339) (lf 133056342933606) (lf 120409073885339) (lf 120409073885339)) (lf 12550758555) (lf 66527500754985) (lf 3375457)) (node (lf 811043) (lf 56630151012359) (lf 132506990543024) (lf 83572547584016))) (node (node (node (lf 9961593089371192508422) (lf 12885426211) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 792729753094504590) (lf 63228026216531) (lf 3285391)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 31339772796967) (lf 778327) (lf 3375425)) (node (lf 8117414157133615939732) (lf 95509714830349899516968988) (lf 1630362445917470794) (lf 3178857)) (node (lf 10846928731713944436742) (lf 1663051) (lf 134156727894194) (lf 131951059927056)))) (node (node (node (node (lf 1543626759) (lf 133051108442136) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 1810635) (lf 136355885498548)) (node (node (lf 97316511015049) (lf 12215238710) (lf 97316511015049) (lf 97316511015049)) (lf 106114751733905) (lf 1540282755446358038) (lf 3359007)) (node (node (lf 10268893321) (lf 128656685744206) (lf 10268893321) (lf 10268893321)) (lf 66524816023577) (lf 106994141370980030466244642) (lf 3342667)) (node (lf 18144022470673) (lf 1499311) (lf 13429788191944845590572) (lf 3359091))) (node (node (node (lf 1138699) (lf 128653330300956) (lf 1138699) (lf 1138699)) (lf 129204361715851) (lf 12322848423588720623630) (lf 14020102025498824900668)) (node (node (lf 5570453523) (lf 12214362166) (lf 5570453523) (lf 5570453523)) (lf 133602945179827) (lf 50033349713947) (lf 3326247)) (node (node (lf 50029859659787) (lf 131956025983066) (lf 50029859659787) (lf 50029859659787)) (lf 33539064487963) (lf 128108608643239) (lf 3473751)) (node (lf 88521357631641) (lf 869298094524989600) (lf 62129722499121) (lf 3219847))) (node (node (node (lf 7453250302387237781643) (lf 126454441230366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685025453) (lf 7583965257) (lf 8658067521)) (node (node (lf 98966516703378) (lf 12483076154) (lf 98966516703378) (lf 98966516703378)) (lf 4094074901) (lf 68725718605853) (lf 3506487)) (node (node (lf 120409073868947) (lf 133056611369066) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026797) (lf 108807751456828358694338600) (lf 3490145)) (node (lf 1859747) (lf 127008023109831) (lf 64329148555347) (lf 10939924496))) (node (node (node (lf 87420906365063) (lf 14362001443) (lf 87420906365063) (lf 87420906365063)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 3449251)) (node (node (lf 87421443301511) (lf 136352327729216) (lf 87421443301511) (lf 87421443301511)) (lf 1396146674501828646) (lf 6376087631) (lf 3506497)) (node (lf 1302559) (lf 106115557138589) (lf 130307900334283) (lf 3359083)) (node (lf 127004935774343) (lf 58829979607051) (lf 2007157) (lf 85772107743256)))) (node (node (node (node (lf 4764917767) (lf 10469269532) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 1941713) (lf 1693423836756607080)) (node (node (lf 7674566190327676371080) (lf 13825851470) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7084346957107568115856) (lf 14430134423) (lf 3490079)) (node (node (lf 6789122479188201341064) (lf 138552290541646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 133056612294818) (lf 3490127)) (node (lf 35736342749209) (lf 1581121) (lf 132507057873069) (lf 3539315))) (node (node (node (lf 5033287691) (lf 138548935098396) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 113813078204559) (lf 139104664527037)) (node (node (lf 10403111059) (lf 12214640694) (lf 10403111059) (lf 10403111059)) (lf 133602945163411) (lf 12765570287405265141786) (lf 3326251)) (node (node (lf 85232590831888008332066826) (lf 15435874405) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1414163272303001642) (lf 1044962122311188646) (lf 3391835)) (node (lf 106113677861009) (lf 811075) (lf 13577380161132188794928) (lf 3506557))) (node (node (node (lf 95118293082253) (lf 136350046027806) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 16174948559) (lf 1056881)) (node (node (lf 30238650343447) (lf 133053390143546) (lf 30238650343447) (lf 30238650343447)) (lf 12685058227) (lf 12839492372788973043740) (lf 3391803)) (node (node (lf 8043618172539944263818) (lf 136355548954736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 68723570860077) (lf 136904835915945) (lf 3228003)) (node (lf 1482915) (lf 117661570228358) (lf 1666395641519816786) (lf 105562780467216))) (node (node (node (lf 113811198713999) (lf 15435874339) (lf 113811198713999) (lf 113811198713999)) (lf 11216124826914660876304) (lf 120410953375891) (lf 3383707)) (node (node (lf 118208171532435) (lf 14630469699) (lf 118208171532435) (lf 118208171532435)) (lf 828762948696850582) (lf 6375989279) (lf 3195205)) (node (lf 17044242358287) (lf 139101174472861) (lf 129758144512202) (lf 3506539)) (node (lf 8486285992611741450374) (lf 14698537163) (lf 68727329415253) (lf 11678187544))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226a2cbc5250b2d 0x10d24b4c7d904f6 0x24ec48e84eb08a2 0x13c421a44eb92be) (w 0x14b24b6c45112d7 0x14ba4b7c3b9077e 0x17024b8c1c9039e 0x1f0c3b2497392d2)) (q (w 0x1a5e3e186968ecb 0x25de0c189758dde 0x60a4bcc7c30ddd 0x13b40d3897b8272) (w 0x25f649d885f11c2 0x11124bfc04d011d 0x260e03f898188c2 0x1eba37cc67d0df1))) (q (q (w 0x261e37989858f62 0x1d4a4c4c5190a75 0x142c3d7c7af0f62 0x13cc285498b8c46) (w 0x151c30f498d834e 0x24cc09c88d8931f 0x264e34b874e9323 0x265633f87c10c9d)) (q (w 0x1f024cbc7c30f59 0x266e3a789998f86 0x267e285899d8c9e 0x1d3c4d0c7c30db9) (w 0x216c22d87d29347 0x1c143a686aa934b 0x142a4d3c3c103ba 0x19e43b549a9836a)))) (q (q (q (w 0x1eb24d6c5331357 0x26be32789999332 0x265c36849b1931e 0x26ce20584c4932f) (w 0x111a4dac2190acd 0x19f435049b7882a 0x24dc26a88389373 0x26f63e5864e9377)) (q (w 0x1a84327867d0f99 0x69c077897a8d43 0xd6441c49bf89de 0x211411a88489383) (w 0x270e09c8184846b 0x26dc22449c5834e 0x25ce2a38972938f 0x272627684f310a5))) (q (q (w 0x424e5c74f0a15 0x1b1a4e6c1d50582 0xacc35186c78f6a 0xc2c17b42b383ba) (w 0x27461ad83aa939f 0x1944302835d0c6d 0x275622f83e093a7 0x275e0d080df030d)) (q (w 0x191216ec2dd0585 0x1bba4ecc25304aa 0xeb419f89db9342 0x277632a81a706b6) (w 0x17c24efc59b0b91 0x1ef43a849e18c1e 0xe3442249e38f76 0x21e400849e5871e))))) (q (q (q (q (w 0x27a63ac875693cf 0x1e4c38e49eb8dee 0x1c7a4f6c7c90e3b 0x19dc36a471f8eb2) (w 0x1b564c985088cef 0x27be3dd87bd0de1 0x424f8c4f510a5 0x1cf24f9c149029a)) (q (w 0x27d63a7873d8f86 0x1b7a4fbc67b0dc5 0x27e634c86df8f7a 0x23324fbc9f70e89) (w 0x195447c49fb8cc6 0x23aa4fec6630376 0x27cc46a49ff8cc6 0x21f400849f390da))) (q (q (w 0x53c0a3814b10fb 0x2254008414793e6 0x21c643880108297 0x1102436c86d0021) (w 0x1f1c32749f387ae 0x280e1ff84ca9403 0x2344504a0589c2 0x572503c4ef121e)) (q (w 0x243a0aec15f0016 0x21420afc84f09fa 0x57e0af84ff09f6 0x28260a881530021) (w 0x188a368c7c30da1 0x1b443774a0b930e 0x283e1508340941b 0x1a6c508c7b10e69)))) (q (q (q (w 0x1cc250ac4991427 0x19dc34d4a178f86 0x21a643480109433 0x24b250dca110e35) (w 0x287647488bb0616 0x1eea50fca170e9d 0x19ec34f4a218f7a 0x1b6c3db86a48cf7)) (q (w 0x19bc364469f83ba 0x79a337c6a9056a 0x1bf41e0487990f2 0x225644a81e69447) (w 0x19d60ee86750d59 0xeba251c4a30891 0x23444d46ad93d6 0x14364f1850c944b))) (q (q (w 0x42513c60f0bdd 0x14642c04a2980a2 0x28b627785089457 0x1d3c38cc7c30e31) (w 0x28c63de873e945f 0x10e434ec71d0d39 0x24a42ad89249467 0x28de2d385ce946b)) (q (w 0x28e6331865b11ed 0x28ee0f9855d0a81 0x24824f8c9f110a1 0x27c64f884fd09f2) (w 0x20fa51ec40d0989 0x1f0251fc35b06b2 0x25e632783af12f2 0x151c2984a4186d2)))))) (q (q (q (q (q (w 0x291643280109487 0x214243ac8750021 0x2162523c4ef09e6 0x292e42e8a498a22) (w 0x13cc4214a4d89e6 0x8bc2d28582949f 0x7440ff4a518802 0x85410c85d083ff)) (q (w 0x29562b285ca94a7 0x236442b81231069 0x1f2e3ac87ca94af 0x1e4252cc6a1030d) (w 0x9742c24a5b8cf2 0x1f0c3bb4a5d84a6 0xf6c22347778f5a 0x29863d8879a94bf))) (q (q (w 0x1f0c3cb46e18dc2 0x29961ec844694c7 0xcc60f081e50661 0x299e26484170999) (w 0x13c4427808b1089 0x298c3c64a6989e6 0x1e643de86d294d7 0x29be1ec844894db)) (q (w 0x42538c7ad0c49 0x111a539c10301fe 0x276c1a04a758896 0x199253cc3ad14ef) (w 0xc3518a7b8f6a 0x15143104a7d83ba 0x2a062fd862294ff 0x1e62541c5f910bd)))) (q (q (q (w 0x9c42e747998f7a 0x13c45038a46950b 0x2a0e5418860940f 0x199633386650005) (w 0x111a333ca210f1d 0x17e42f1478f805a 0x2a261f18448950f 0x2a2e184830b1031)) (q (w 0x226a546c9db0685 0x1b92547c8970616 0xd8431c467d8cfa 0x188a548c64d09ba) (w 0x75c28e4a93861e 0x2a561ad88e68a3b 0x2a5e02880530b11 0x162254cc40b0891))) (q (q (w 0x29c254dc04d009e 0x166c2c04a718a8e 0x19e633c86f4953b 0x2a7e27884f3109d) (w 0x190a550c9c90816 0xd6453c4aa38bee 0x19e43c84a798c9a 0x17dc1a986468cf3)) (q (w 0x2a9e2cd8642954b 0x1fe2554c2ab14f1 0xc2c4254aab89e6 0x2abe15585e4955b) (w 0x42558c4e10989 0x13cc4224a4f949e 0x2ad650682f89567 0x162c5514ab7875a))))) (q (q (q (q (w 0x2145594ab98bbe 0x2af627988589577 0x190a55fc7930ef9 0xd02560c64905d2) (w 0x13b44514ac38556 0x1de63de8778958b 0x1dea563c5110ae9 0x177c2b7879b0f62)) (q (w 0x2b2633e833e8f37 0x1742565c58b0b91 0x1ed43944acd84e2 0x1c3a567c6fd0e53) (w 0xfe437e870f8f6a 0x2345224ad18782 0x102c26640898112 0x25a64b488aa811b))) (q (q (w 0x1e32569c58d0c75 0xc3c47b4ad5942e 0x2b661cd889a95af 0x133256dc3e10949) (w 0x16342df4add88fa 0x2b863d8876895bf 0x1112571c3d70891 0x13cc4254ae58096)) (q (w 0x2ba61b0882895cf 0xae015802f0949 0x2b9a575cad91095 0x87c2b24ae78736) (w 0x226a2b2c5c90b9e 0xf642524ae795ce 0x2896512884a95db 0x177a043c0871135)))) (q (q (q (w 0xe1233fc67f0f2e 0x1444478479785be 0x2ae42b74aef91de 0x2bc655f85729573) (w 0x42579c1511489 0x29ec37e47fd8ffa 0x29f237ec3c10006 0x186253dc2a30552)) (q (w 0x13ec4504af585d2 0x9c42e94af7913e 0x228427a88a295f3 0x2bf6278889e95f7) (w 0x2bfe32a866311f1 0x142a356c6ad0a0d 0x1d643ca4b0188b6 0x2c1620284ca9607))) (q (q (w 0x102c2204b0789c2 0x2c2e32388b09613 0x1912337c66f03b9 0x10643214b0d868e) (w 0x60c4c98506961f 0x131409084cf1623 0xd0a589c47d15ba 0x1ef434c4b1586c2)) (q (w 0xd044fc8184962f 0x188a58cc35b0346 0x17e44ccc64f1332 0x2c764ce85069637) (w 0x12e458fca310f89 0x19542698b218c9e 0xfcc37e4b2389da 0x2c9628c85ec87e7))))))) (q (q (q (q (q (q (w 0x190a593c9f90685 0x28640c34b2984ba 0xda41d64b2b85f2 0x282c1d64b2d8cae) (w 0xcec2f24a0b8cba 0x17dc30f4b2f8aea 0x2cc629d85ed0a8a 0x15ba599c2990b95)) (q (w 0x156c2e84b358b1a 0x126450f850a966f 0x2c5e58b873e943f 0x2ce609c84bd12f6) (w 0x39c59dc4690df9 0x2cea59ec499092a 0x1f243274b3b88e2 0x1dac59fc7930f93))) (q (q (w 0x9c42a285d08ed7 0x2d0618b83b10c4a 0x2d0e1f881250979 0x26f25a2c4230b91) (w 0x188a5a3c7450eb2 0x1d0a5a4c5070746 0x15d425c877d0f26 0x264c285477d87e2)) (q (w 0x1a422981851327 0x2d3609181829697 0x12f25a7c3d70949 0x14c5724b5189a6) (w 0x17e45a4863895cb 0x2d4e4fa85069693 0x1bb438b4b558976 0x2d5e00183fb0ce6)))) (q (q (q (w 0x10045acc5a10afd 0x2c0e581875696b7 0x116c0da8b0112e6 0x16ea4b9c89b0fb2) (w 0xeb25aec54908ae 0x28bc21a4b5f832a 0x286417c4b618a16 0x226a5b2c18316c7)) (q (w 0x264c0c14b67853a 0x2dae22885ba96d3 0x60a5b6c4d51639 0x2dbe0778a15942a) (w 0x22aa5b8c44d0a15 0x208a5b9c50b08a2 0x6843ff4b758336 0x2de60b9882296ef))) (q (q (w 0x18d431b84d706a6 0x193c3e5873896f7 0x25ea5bec4990f97 0x1d442834b7f8d42) (w 0x2e0e3e2864e9703 0x208a5c2c4dd1639 0x13544588b8786ea 0x134c5858b8989a6)) (q (w 0x2e2e2698b1c9617 0x1f12585c4cf1615 0x193c5c6c7bb0f7a 0xf025c8c635171f) (w 0x1ee431b47078e0e 0x2e56017853c9727 0x14b2350c6a10305 0x1dae45585470ed6))))) (q (q (q (q (w 0x226a4f7c9ef0c75 0x1dac4534b9793ca 0x226c1ad88988ed7 0x21144f283951733) (w 0x1e4659f87909737 0x1d6439c4b3f8b76 0x2e760778b7c8e73 0x2e7e3278b8d0c75)) (q (w 0x8ea11cc2391399 0x1f325d0c2c30016 0x193c1a28ba38cfa 0x2e9e4d888aa974b) (w 0x2cb25d4c3951089 0x1b62596c75b0df2 0xbe43e686d98df6 0x2d0444d4bab8c9e))) (q (q (w 0x2eb622584409683 0x6cc58e4baf8786 0x111401484409763 0x2ed64ce85049767) (w 0x942244bb78896 0x2e625dccaed07b2 0x18da5ccc3910716 0xd025c6c64f171a)) (q (w 0x2c0c2824bbb86c2 0xd4411d4bbd8b76 0x2efe32a88b086a3 0x65413880a30fb1) (w 0x2e42049c0630126 0x66c5bc4bc18bee 0x4442280c50176 0xd4c3ec807500fa)))) (q (q (q (w 0x1ee4282863b08b6 0x2c743e087c30e9e 0x22ac32988650c9e 0x2f0e03e884496f3) (w 0x2de42224bc58fb2 0x1d3c2824b799772 0x2ed25e3c7c10f86 0x227c22888ab0ca6)) (q (w 0x2de64558b791793 0x2f2e2208bb307c5 0x13b44558b791792 0x2f042f84b7989a6) (w 0x108c20c858b16f2 0x22ac3298427083e 0x22c426984ed0b3a 0x8e411d4b798b42))) (q (q (w 0x1441a84bc1809a 0x2de426288a286a3 0x2e825bcc4230832 0x14f401781f50472) (w 0x79c30c855f0a76 0x17b42fa858905c6 0x16842d28b790a32 0x14225bcc8650832)) (q (w 0x21143a7845b034a 0x1d404187c30fb2 0x120432780110f82 0x21942228bb31796) (w 0x2de45e488ab0cbe 0x69c4224ba19156 0x22c42698ba09793 0x2e8627685a1083e)))))) (q (q (q (q (q (w 0x2b562dd8ad50929 0x21125d0c59d1741 0x2e825e6c7d9034a 0x24c21c4ba18832) (w 0x1e3438d850b0b7e 0x1cd43e187b10e9e 0x114427784950e62 0x1c6e07781828127)) (q (w 0x2f2c44f83cb0125 0x168445886550832 0x229c20f84271156 0x162c233847d1142) (w 0x2de45d088a30b3a 0x1cc63e584948127 0x1e9a5d0c49d0881 0xf0430587050e9a))) (q (q (w 0x187c31282d5179f 0x1e343d68b5d17a3 0x14b25e9c5470cbe 0x284424b4bd58a8e) (w 0x16940f34bd78ea6 0x7d429e4bd98c22 0x29c3ec4bdb8abe 0x1414283845b032a)) (q (w 0x18d43dd87bd0ea2 0x132a5eec4ed09a6 0x2f7445184831452 0x16240fb8217042a) (w 0x108c20f84270a7a 0x2f64458855f0832 0x162c43285f70c1e 0x85e049851916f2)))) (q (q (q (w 0x2ef42a2849d0a75 0x107c4f9889f08a2 0x3242c584850832 0x24c28c82170bde) (w 0x12bc27684d316f2 0xd442654a299156 0x106421185a50b12 0x17bc45183518a32)) (q (w 0x24c28c82171452 0x21942d088b11156 0x1c0638083c0842f 0x18d2514c4511769) (w 0xf7a333c5bb0cce 0x2f6629d853d005e 0xf6c2a14bdd8a8a 0x2f860ca850a97bf))) (q (q (w 0x26d629d89b50a85 0x22c42f785f716f5 0x109c06380c9017a 0x162c24285a10846) (w 0x12bc049851916f2 0x2f8e24e8b7896f7 0x1eec3de87330929 0x2de42338b7b0f77)) (q (w 0x12bc57d88a10786 0x24c28c89b517c6 0x159c5ca4b7b842e 0x186402881e30022) (w 0x108c2f785890996 0x120c1a884190b42 0x85c4da8b7b1146 0x24c28c8b7910ca))))) (q (q (q (q (w 0x16845df40938b3a 0x4e45cd40938126 0xd4619f8345042f 0x2ed25bcc60f0c85) (w 0x2de44588b7b89a6 0x134222844b083a 0x2e56200858509da 0xbfc11d81e103fd)) (q (w 0x4042f8862b0722 0x129c3ff4bbf857e 0x1f442281a117c7 0x112c22d84450fb2) (w 0x1f043e1874f0a0a 0x22ac2698b1d0c9e 0x276411d4be589da 0x2f94458860f161a))) (q (q (w 0x10042c28865172a 0x2dde5bb8844961b 0x21940088a7301ea 0x6940da8b9694e7) (w 0x2c325f2c7d9172b 0x13b45bd4b0d8126 0x2dee455889f08a2 0x139c41181a91639)) (q (w 0x22c45f3cb79099e 0x2c3425387ff16f6 0x1ffa586c09309da 0x129c44b8b1301be) (w 0x21145598bbf0336 0x2b942c28a090022 0x2262504c8651772 0x1614112834f162a)))) (q (q (q (w 0x14143ab87590dc6 0x282444f8afd08a2 0x107427088231162 0x48426284cf09c6) (w 0x2c344518a67080a 0x1f62504c8ab0126 0x13bc5e34b0d836a 0x28b258ac4511627)) (q (w 0x2f2c225846117ca 0x1f0c44f874f0802 0x134c32787c1162a 0x2c5645084ef1156) (w 0x227c2288b130c9d 0x133c20e8bcb1627 0x2c544518405098a 0x2c5645088ab09de))) (q (q (w 0x22625bdc4011795 0x282458a4bbf872a 0x2c4a58ac8ab0cbe 0x10742708bcb15f6) (w 0x22c45bc84cf082e 0x197c50488a1162a 0x12f2504c0931156 0x3b459e83f3026e)) (q (w 0x125424c847108d2 0x1cd43e287bd0e7e 0x12f239fc7c70f62 0x11844bf47c58272) (w 0x14b41e189c70882 0x193c3e387b10ed2 0x3e4256497f9772 0x1da429683c3094a)))))))) (q (q (q (q (q (q (q (w 0x25fc32787c70f62 0x10042bf850f0b0a 0x3f4256497f8126 0x13b44bf4b13894a) (w 0x22bc2a3865912ff 0x17c40f28618962b 0x440ab80c50476 0x2c544518a6700a2)) (q (w 0x21942008bb90b0a 0xf0258ac62f0126 0x1d341e38b3d8e0a 0x77428786ab0a5a) (w 0x180c302820d0bda 0x263c31285c10bee 0x1d643d9876d0f2a 0x2ef428285930eae))) (q (q (w 0x1d5e22885470cb2 0x134c45184050989 0x227c57e8757099e 0x2294431889d162a) (w 0x282445788ab114e 0x2c5627c864e8f67 0x17dc5e3c50f0bd9 0x1da44c7852d17d3)) (q (w 0x1f1c3e187b10f5a 0x1da62a386590f82 0x17b42fa82e30c31 0x19643b4864e97d7) (w 0x26be4d786248ed3 0x227c2008bb71795 0x218c44e84d30eae 0x229c4578659114a)))) (q (q (q (w 0x282445588a109ea 0x2bdc3ab4bed8f66 0x133c20e8bcb113e 0x2fb44518405098a) (w 0x2294431889d0f66 0x282445788ab114e 0x13b43b488a68eaf 0x133c55147699156)) (q (w 0x1d3c3d68505131e 0x227c22889950cb2 0x196404984ed12fe 0x22ac50488af0a8e) (w 0x1ece3ab88b1114e 0x208a4bfc4051561 0x27941bf81a516da 0x10743ec89730c92))) (q (q (w 0x19642008bcb08c2 0xf2c3b44973914e 0x229c0498973113e 0x228445188af1156) (w 0x1da6458897f15f6 0x1da24b9c679075d 0x22c44bf88a30f66 0x187a3abca090eae)) (q (w 0x18442f847698f5e 0x158412881e71782 0x11145d985c90b9e 0x1ece200845f0b0a) (w 0x2e5a504c4650b9d 0x2c7457bc1a10366 0x13dc57dc4a70ffe 0x2f062698655113e))))) (q (q (q (q (w 0x274416a87a70c11 0x226c31c874d1132 0x27945cd8705072a 0x1cfc1e08271108a) (w 0x112c22684690b9e 0x218c44e8505092a 0x195427b861b114a 0x1ee43a786ef09a6)) (q (w 0x1ec439a87c10f86 0x82c2ac47058f8e 0x193a39ac52d0a66 0x2f0445083cb0e0a) (w 0x13dc45385d50caa 0x24c3ab87b3113e 0x6d45e2470590ca 0x117c2b2473f834e))) (q (q (w 0x134c5db85648f67 0x19443ab809309da 0x79a382c705115e 0xb7c52e85c90ac2) (w 0x17c43228417083a 0xeb23e3c60f16f2 0xe6444d8a8f036a 0xd0c09c884513ca)) (q (w 0x1f0c37d86ef0dca 0x226432787c10f9a 0x8941a3865b06a6 0x161457e86490fb2) (w 0x117c20a841d08ca 0x22c43e388af0aca 0x1d5c04988650e0a 0x10dc5178508868f)))) (q (q (q (w 0x2e1c44c46e580d2 0x173a382c139024a 0x14420e823b04a2 0x219453384c5069e) (w 0xf023e0c4050b0a 0x1f0445147c7959e 0xd1e0498757068e 0x1d5e44c8391112d)) (q (w 0x1f623e0c3af1135 0x69c0d2889b053a 0xd2c1a88898959f 0x1d121a8c2a1044a) (w 0x2e8c3274bc18eb2 0x2f1607782f89747 0xd025d3cba7114d 0x141a4d1c5071346))) (q (q (w 0x2e8c1a04b2d965a 0x229c5ea88aa9747 0x2fbe39f844497db 0x2fc631289870759) (w 0x134c5f9c6431161 0x3bc44b4bf5899e 0x2c544cd850897ef 0x2c7c25d499b89a6)) (q (w 0x6bc5f84b158c9e 0x10d258fc89b151e 0xf2c4b64bf18796 0xd24129823a97f3) (w 0x18e410b8b5097f7 0x1f0c3ac87b90e8a 0xd4444c86dd0dc6 0x22c426984ed0696)))))) (q (q (q (q (q (w 0x101420b88a30c92 0x2fec1f785ed0bee 0x14642fa857f00aa 0x219404983471456) (w 0xd462ad85c8842f 0x22c45f586531156 0x2fec20b84150c92 0x85c43285f500aa)) (q (w 0xd1c28c8a2b0afe 0x27b432742178126 0x1b760348184868f 0x1d160348a330309) (w 0xb1a28dc1d70a35 0x7440fe42c783aa 0x147e0eb851e83fb 0x8f211dc1d30475))) (q (q (w 0x744100423d83a6 0xb260ea82c88403 0xb0a162c1d50589 0x75416e42c383aa) (w 0x1f0e1cf896885bb 0x8b2041c0830111 0x19644c740898396 0x15562918554845b)) (q (w 0x2632305c5270c15 0xee41ea48658cc6 0xff61dd83fc87ab 0xfe21fdc3bb07f5) (w 0x148c2ab43f98776 0x156629185588aaf 0x1822306c5270c19 0x73415a46098a4e)))) (q (q (q (w 0xac60e682b0856b 0x16620f7c1c903dd 0x14942ca45998a4a 0x11ee1de847a8b2b) (w 0x11e223bc3bd08ed 0x72c1154479877a 0x7c60e481f08457 0xf421e9c3b907a5)) (q (w 0x73c28a43d18772 0x144e0e785128a2b 0x275a28bc1cf0a2d 0x196c549496989e6) (w 0x25ee27c897a931b 0x2c024c7c4ed16a1 0x13cc4e249d78cbe 0xace0e682b2938b))) (q (q (w 0x287a4f6c3bb16ad 0xeec1f94a1f89de 0x1ab633186ac87e7 0x2d2a519c4f116c1) (w 0x13b45c54a9389fe 0x2cee1de8b3a9603 0x2ef25a5c4f316d1 0x13b45aa4b518cbe)) (q (w 0x1d1627f874496ab 0x266a520c6571481 0x19744e5499b89e6 0x19c633880029397) (w 0xa339c6730005 0x19ac00146698cd2 0xe33680028cd7 0x772336c6a303b9))))) (q (q (q (q (w 0x1a9c0ee46a38d4a 0x1a9e35481dc8d4b 0xb6a0eec6ab03b9 0x1bfc1e042db8d9e) (w 0xf0638183c08d53 0x193a1f6c70d07d9 0x1ef416d464f8f9a 0xfb63d883ec85b7)) (q (w 0x1a2a343c7930d0d 0x1d64349468b8eb2 0x1a5637d86948d27 0x1c22355c7b50eb9) (w 0x1ed435746cf8f6a 0x1ae63da86b88d5f 0x19a237dc7b70e21 0x1edc35146698f6e))) (q (q (w 0x1aa63db86a88d47 0x1e8a37fc7ab0ebd 0x1eac33547038f56 0x1a963d586a48cd7) (w 0x1aca380c7ab0e01 0x1e2c39346b38f16 0xe3c580028e13 0xf02353c78b0d4d)) (q (w 0x1d3434843c18f16 0x1c363a687148d23 0x19c2388c74d0e59 0x1d3459e46718e9a) (w 0x1ade37686b68e2b 0x1b1235fc6ed0d7d 0x1bb436646c58dda 0x19ce37686728d9b)))) (q (q (q (w 0x420e8c1d10021 0x75c00841df83be 0x71e0e3801083af 0x420e9c1d30021) (w 0x210c00841d583aa 0x1c9e44080108ddb 0x42396c88d0021 0x2084008474d9112)) (q (w 0x1d7644880108eb3 0x423afc8850021 0x240f340118fae 0x3600681e68013) (w 0x1452007c00f03cd 0xefc28941e7877e 0x14561df85168a27 0x144a0f3c52103cd))) (q (q (w 0x148428a45138a42 0x145e32b89d08a2b 0x2ce238dc4fd0e35 0x694549478b89f2) (w 0x1e8e32a8b008f27 0x266a3d5c4fd1739 0x119c39847b18caa 0x1ede5d388ae8f6b)) (q (w 0x12123dec3c30881 0x1f3606481d507ba 0x2eea3ebc3f117e1 0x240ea4821825e) (w 0xd641d64843801a 0x121406485ee9103 0x222621185ce910b 0x1592446c9850c3d))))))) (q (q (q (q (q (q (w 0x153c4d348918b4e 0x2654377499b8a9a 0x2a4e37c83ae93a3 0x21123c8c7910b7d) (w 0xe6444b4b018732 0x19c43654b39908a 0x2d5e2018a44967b 0x2d861ac81230681)) (q (w 0x6125b4c3ff1795 0x211234ec43b0d3a 0x2afc3e44b8b830a 0x2e7645488ab166a) (w 0x61c07680e70ce5 0x2ef61b386749777 0x2fc61e683c50df9 0x2f1a4b9c35b12e5))) (q (q (w 0x143c2b74bc788ce 0x2ff64e883b097f7 0x2f724f7c9ef075d 0x30c2424bff8a1e) (w 0x2afc2878b349803 0x301610886749807 0xfbc1f889f3113d 0x3c0048a44980f)) (q (w 0x119c2f84c09801a 0x269a606c2a11817 0x16345cf4c0f844e 0x2d125cfc8a91156) (w 0x9c44f74c118ab6 0x156c2e485d10b16 0x27941c58bf693df 0x304e2c6879097ef)))) (q (q (q (w 0x30562628467092d 0x291260bc4190c91 0x22aa60cc4a507ba 0x1141fc4c1b8b92) (w 0xffc2224c1d8ae2 0x308623384c8983f 0x11d41f94c238242 0x309e1e18434984b)) (q (w 0x18d2614cb8f0c71 0x1be41d64c2b8b16 0xc941958c08985b 0x27464e883ac985f) (w 0x2d92618c5db0c71 0x60c4224b658556 0x30d61ba86469867 0x30de321858b0b75))) (q (q (w 0x15442a98249134d 0x16ec2df863713a6 0x12fa61cc78d0f72 0xfca61dc4370076) (w 0x1dca61ec3cd078a 0x2ffc30f4c3f8e2a 0x1c543c34bff8bbe 0x1dc42aa4c418b2a)) (q (w 0x1ddc59a4c438d46 0x1dde2fc8511045a 0x2e744da8511114d 0xfbc21e88a90a3e) (w 0x10f645684c51366 0x130c5728bb31489 0x2e362c68b8c988b 0x311e411837f02dd))))) (q (q (q (q (w 0x2bca624c593134d 0x16342dd4af382a6 0x313623788a09897 0x1322410c67d1041) (w 0xfbc2624c4f8242 0x126c21a846718a3 0x28044de8a110e3e 0x31562ad8bd898a7)) (q (w 0x2fce2fb85f917e5 0x185a62bc2e90c91 0x29843a04c5985d2 0x317601484a498b7) (w 0x317e30f85450b91 0x2ffa630c741130a 0x2e9c5008a61130a 0x318663084b897ff))) (q (q (w 0x31663218c590c91 0x6c354870b07a9 0x187c4b684370aa2 0x28044de89850e3e) (w 0x27d425f4c6388a2 0x226c422813910ca 0xe441c583991132 0x28c031843698cb)) (q (w 0x226c13887c307e2 0x107c1bf85bf1152 0x208c2c584270b42 0x133c26a8bf50c8e) (w 0x1c7c4f4878d0a0a 0x22ac22889bd132a 0x319e20b857e8f87 0x9c42328b0d075d)))) (q (q (q (w 0x1722586c5cb0b92 0x10546304c698896 0x91c2cc4c6187de 0x31b62ba8c6b8ade) (w 0x26a25fdc58b17f5 0x119437b87d913d2 0x172422585c9161a 0xe0c44d8c090aba)) (q (w 0x1924309835306fe 0x208c26785a717ea 0x6bc35649a989aa 0x30241bc889b18df) (w 0x208c2ae827104ae 0x139c1a985c90b9e 0x169c3218645083a 0x31ce3e3847898e3))) (q (q (w 0x2e262678b890c91 0x19ca5ffcbf317fd 0x15cc25f8041015a 0x30ec3394c7587e2) (w 0x144c2f280af07e6 0x1d845ff858b18ea 0x133c26887150e0e 0x14141e583c5079a)) (q (w 0x1c7c4f48495092e 0x28445308a310ef2 0x11445008b83137a 0x218c44e88a51156) (w 0xfce450846f113e 0x1412590c3f11641 0x27a424a84b9085a 0x2e0c4de8a111462)))))) (q (q (q (q (q (w 0x6c1ea4bff9402 0xf56228843712da 0x22641a982410685 0x17f4585864703ba) (w 0x133c43188a50bee 0x30ec25885de9877 0xf541f884b50a26 0x1aa438a870b0ec2)) (q (w 0x16fc2a385530aa2 0x134444e88a50b76 0x2984327867d08a2 0x1e344de871f1402) (w 0x27a428243d5932a 0x31d610985549877 0x31e64cc8c778c3e 0x28044c285110bae))) (q (q (w 0x1c043b8878518da 0xfc4590846d0d52 0x225a636cb830ef2 0x31ee1cc88990556) (w 0x226a63ec46f17fd 0x139c3244c7f875a 0x208c44d837f1903 0x12e2641c19b034e)) (q (w 0x1464233857f07de 0x119c2524c85842e 0x322651488aa990f 0xfca645c6750f11) (w 0x22ac45783d50926 0x162c62c43d5913e 0xf5626785d507aa 0x1f0c5e985f718c5)))) (q (q (q (w 0x22c444e88a5132a 0x24c45483f11156 0x22b424988af0b16 0xd0c1128a2a87e7) (w 0x19f41f884b51152 0x2274452864f18c6 0xd4c5d3852909a2 0x2fd432488990bee)) (q (w 0x12a424983f31712 0x133c26883d5115a 0x227c45788ab1912 0x169c45843d59162) (w 0x208c1c0864487e7 0x226c30f81af0bee 0xa5414e85451812 0x1f642e785c90536))) (q (q (w 0x2614282844b08a6 0x26f45008b1d13d2 0x22bc1f984b59162 0x318e57b850697a7) (w 0x3022642cc850ac9 0x2f4c44f4c8d852a 0x31625e9c8a307aa 0x32462ea8c8f8b4e)) (q (w 0x261430f85451619 0x226c3278a010df2 0x19242fb835306fe 0x135441183f317ea) (w 0x22bc1ea8bd3099e 0x12fa1eac8b11146 0x11346364b0d965e 0x6cc1d64bd38a0a))))) (q (q (q (q (w 0x1704106862098db 0x134c5144c938aa6 0x12bc21583d4992b 0x2fdc44d4c95992a) (w 0x27a45f08c94992f 0x165264ac451137a 0x166c25a4c998f0a 0x151456544b59162)) (q (w 0x17e430f86351937 0x28845008985096a 0x27a4282844b1706 0x16440ee44b5937a) (w 0x18d431c82d30426 0x17e458d87150c3e 0x22a45908bd308da 0x2884282844d096a))) (q (q (w 0x28045c189e9130a 0x218c44e88a5137a 0x12d664a88ab115e 0x6e40de8b410ffd) (w 0x142c22584530fb2 0x12bc21583d5032a 0x2d0645789bd13d2 0x2d025e9c19507a9)) (q (w 0x193c50086f9130a 0x12d426984d51046 0x1d8225acc951156 0x2d060f384790e22) (w 0x226c64ac29d0ba1 0x327e04988ac993b 0x162c246863507e5 0x2d42268c731943)))) (q (q (q (w 0x28844f484bd0a0a 0x2c845c189bd1462 0x229464f88a907e2 0x321264fc493113a) (w 0x28c44f485050896 0x22b464f8b83137a 0x321651488ab096a 0x1134639848d18bd)) (q (w 0x12f428280b50896 0x26f44c28a3113d2 0xfc45908a011706 0x124c64f8c851152) (w 0x12d4457889d114a 0x2faa62fca291156 0x5c21d4c858a32 0x22b264fc3cd0932))) (q (q (w 0x328e5ff8467042e 0x10ec2ba83cb03cd 0x199401d8041194b 0x1c545118761193e) (w 0x27a425e8505089a 0x284451887790e3e 0xfc45008b83137a 0x11c42348ca31152)) (q (w 0x229462f88a117fe 0x12d625a8863113a 0x317e2e78acf1601 0x182a651c5190afd) (w 0xf52653c62505aa 0x11444de89e917c2 0x134c257842b1156 0x329c30f43d5896a))))))))) (q (q (q (q (q (q (q (q (w 0x329e1bf83b697c3 0x2be21f9c4d307e5 0x2f4c28583af0896 0x17dc44d861f0a8a) (w 0x19245fa835306fe 0x1be44c289e907e6 0xf543278a01137a 0x133c25788af0856)) (q (w 0x134c45884d51046 0x12c44b643d5896a 0xbcc0f743f3892a 0x14c43128209002a) (w 0x11342a683ed0872 0x227445286b30782 0x325a104c98515c2 0xb4c38a81dd06ce))) (q (q (w 0x187c31b82130a9a 0x1cac23d85f91636 0x162c2d388b10412 0x2614431889d114a) (w 0x26f438f8b831442 0x125424c80b10916 0xfb61e58a011422 0x12d6294844b0ac9)) (q (w 0x10d401f80170ce5 0x2c425a86b38872 0x22841e58499092a 0x1534383889d10c6) (w 0x316445885f90c3e 0x824395847b0baa 0x126424580b107da 0x28444c2871f092a)))) (q (q (q (w 0x22941e58a01137a 0x133c1ea88af113a 0x182c4cc42099142 0x2f842aa81db0426) (w 0x1aa438a87710f4e 0x7720edca01130a 0xec41658365062a 0xa6c44d8c09075e)) (q (w 0x218c4528271053a 0x1264058847a86cb 0x15bc21683ed892a 0x12d60f380931152) (w 0x2c6a2aac58b115a 0x1ca42aa85f918ee 0x1c5451187710ec2 0x169c45884d90d52))) (q (q (w 0x22bc44e88a5089a 0x8242d888a107aa 0x1de450089851422 0x39c59c45559706) (w 0x6bc5cb460b81d2 0x11cc3594af98336 0x1c041e284950932 0x1d2e26f87470e96)) (q (w 0x5f442281450325 0x11ec359872e9673 0x2f4e24a84990162 0x14644548c510add) (w 0x28044c284671662 0x22b44518b830ef2 0xfd42b74b318786 0x182c33980931152))))) (q (q (q (q (w 0x1d840f38b31092e 0xf141e687150e0e 0x227445288ad17a6 0x280450888a710c6) (w 0x26f438f8b830ef2 0x2b3c5cd4c778b16 0xd4c1d1889b076e 0x17e458d86370602)) (q (w 0x169c45884d918ee 0x22bc2aa850b032a 0x82445084cf07aa 0x26f44f48b831442) (w 0x1ca425a45558b16 0x113438a8a230ec2 0x22b42c5889d114a 0x11341e28bd2896b))) (q (q (w 0x226c31983ae98ef 0x1514138829d0c3e 0x140c3ec85c90b9e 0x193c37c844b08a6) (w 0x31e264bca01130a 0x2ce263cca01130a 0x2ce606c819500c6 0x22a41fa860b0ce5)) (q (w 0x2ce421b83ef1946 0x31e43188b31092e 0x208c1e68c970a16 0x1ca426e81e707da) (w 0x288c0ed87710ec2 0x229435487150e0e 0x27a445385b1099e 0x1c7c63b88a3115a)))) (q (q (q (w 0x218c5008a11137a 0x1dc463c41db913a 0x2ce421c460b8d52 0x11341e2850b0932) (w 0x13742fc88230c16 0x76c2ea8c591162 0x228c457889d114a 0x16c445084cf07aa)) (q (w 0x1c7c5008a110412 0x76e2aa89bd13d2 0xe042a082151811 0xf0c2a285cb0706) (w 0x22c424a861f0c92 0x1364245848f1046 0x26142aa81db09b6 0x133c4578a011422))) (q (q (w 0x76e10488a71142 0x132a104c4051945 0xfb22aac14d0822 0x119c10b47c78f8e) (w 0x22b464bc4951663 0xd9614a83649953 0x31d630f8c750c45 0x8ea655c0c31489)) (q (w 0x143c2c08251072a 0x132c23384110bbe 0x2b3c42281450992 0x17242e5844b0a16) (w 0x16fc1248636995b 0x178416681dd0b26 0x154438a87610a26 0x17e458d8c930c3e)))))) (q (q (q (q (q (w 0x2884500898514c2 0x324e3e48a5b1706 0x32be2dd86310c3d 0x22b465483c31311) (w 0x227445285691926 0x229c5008a1110c6 0xb4c124836a9963 0x2c6c31b8c39074e)) (q (w 0x274c115436b8bf2 0x15c41fa824103ba 0x16fc1b581e7173a 0x229465888a90b1a) (w 0x1de44ca8863113a 0x1f2452d8b831442 0x1ba42a387611156 0x154438087150d76))) (q (q (w 0x136465785450aa6 0x261444e88a509ba 0x142c3e48a5b1402 0x22ac22889bd13d2) (w 0xe9c653889a9873 0x1d2a653c5bf04e2 0x218c44e88a515f2 0x142c38f8a011422)) (q (w 0x1d2e22889bd13d2 0x1d1e380874709bd 0x22744528caf95f2 0x32ce23385ec9963) (w 0x22743a58c771961 0x1c7c5008a1110c6 0x11444de89e90a16 0x22840ed8c391156)))) (q (q (q (w 0x132a3a5c3d5115e 0x21940fd884515e6 0x2fdc2a0889b151e 0x2ce42a2843707de) (w 0x2e9c4cc861f0786 0x123c4118495092e 0x142c3a584db0916 0x28444c2871f13d2)) (q (w 0x22ac2288a01137a 0x228c45788a103b6 0x11da0edc4cf07aa 0x1d2e2f085df016e) (w 0x15fa61cc47d042d 0x32d62ce8cb1880a 0x2912656c59d1959 0x1314265847f029a))) (q (q (w 0x147c29d83dd196f 0xf9c21a83ef195a 0x182c30f844d0a8a 0x227445285d50bf2) (w 0x1c7c500898514c2 0x14a42d889bd13d2 0x32e607d84a4995b 0x52452284ad07ba)) (q (w 0x11f426284c9080e 0x133c4578cad115a 0x13641ea88a303b6 0xeba656c4dd1046) (w 0x7741b38637049a 0x140c3ec8c9d0626 0x218c452844b08a6 0x10d401f83fc993b))))) (q (q (q (q (w 0x14ac2888cbb8872 0x1c4c3948c9d0e96 0x153438087151446 0x17e430f85450a9e) (w 0x1be444e88a51636 0x28044c28a610c9e 0x26f438f8b831442 0x106c04f452b89b2)) (q (w 0x8c3ff81b90e27 0x36433984a501b6 0x6140c1806300d6 0x112c22685030e0e) (w 0x1364431889d114a 0x327600984dd1046 0x6841e18cb90ffd 0x1f6464e850b086a))) (q (q (w 0x5244228a450f26 0xfbc090814500a6 0x133c23e84c50992 0x22aa64ec4dd1046) (w 0x1134228860b0a56 0x17e426c889d114a 0x32b429588a68c17 0x32744568493115e)) (q (w 0x26e44de871f13d2 0xf5445181db0c9e 0x1ba41b585be8a57 0x154464987010b1a) (w 0x142c29588ab045a 0x22b42fc861f0c16 0x229426e84d9193a 0x228c4578863113a)))) (q (q (q (w 0x26540ed849307aa 0x28044c2864f1372 0x27a438f8b831442 0xdae3e48a5b137a) (w 0x22c4295c4cf191d 0x32ba305c5d506d6 0x229430f86e98aa2 0x142c5008985113a)) (q (w 0x16ea649c9bd13d2 0x324c5f9858b0dd2 0x296c267889d114a 0x27a4228850b0f92) (w 0x162c65346e9937a 0x2a0462c88230602 0x142c0ca86e909b6 0x175430588ab08a2))) (q (q (w 0x28044c284cf115e 0x1f2452d89bd13d2 0x182e1ea836b1162 0x15142d383650ba5) (w 0x1d1c38a87a717c2 0xd96458889d114a 0x12b401181b9013d 0x18c06c841b094a)) (q (w 0x291442281850306 0x136c4118149028a 0x140c45587d906ca 0x112c226845108a6) (w 0x13140298121115e 0x22b423e84cf0992 0x3ec5bb43659146 0x1294374ca730206))))))) (q (q (q (q (q (q (w 0xd9428584350786 0x131426483ef00a6 0xdac30588ad08fa 0x26e44c2871f13d2) (w 0x193c50089bd0df2 0xf5445181db099e 0xd962ae8c8c83b7 0xd4c44d829d076d)) (q (w 0x18e45a4830106d7 0x22c2305cb1b0bf2 0x114c3ec860b191e 0x28844f481950a0a) (w 0x2e0c4de8b1d130a 0x28a445588af1402 0x208a539c5d503b6 0x22c4540c4e515f2))) (q (q (w 0x141422987d90c16 0x261451089e9032a 0x28045c189bd163a 0xf5445188af14e6) (w 0x182e0ed8a291156 0x32a2104c0930411 0x8244514a738786 0x19d2104c8a7115a)) (q (w 0x84c3ba859105a6 0x31e431a86390c3e 0x288450089851332 0xc5444d4b499706) (w 0x173c2a2829d0c4a 0x15bc2c881dd0b92 0x1ca40f383ed085a 0x12d438a8a230ec2)))) (q (q (q (w 0x22a45a486050c06 0x218c44e88a50412 0x22ac45083d5115e 0x2614508860b1452) (w 0x112c5c187791402 0x141422987d9089a 0x8260ed89bd13d2 0x18e418083a306d5)) (q (w 0x6545c18a211332 0xdac30187c686d7 0x227445282090796 0x22ac45083d5115e) (w 0x284458e860b1452 0x114c3ec844d1402 0x76c4de89e90a0a 0x2b3c5808a8e8413))) (q (q (w 0x187c2a285d1192a 0x182e50089851332 0x229c30585f718e1 0x114c3ec844b163a) (w 0x22c44de89e90a0a 0x10ea580ca291156 0x2be44118b3918a2 0xf2c24a849908ce)) (q (w 0x28045088b1d1602 0x22c454089bd0e3e 0x22bc4508b1d0412 0x8260ed83d51146) (w 0x101c06286e91831 0x27a580c4c50992 0x45c53384250096 0x2d1429a84a50dd2))))) (q (q (q (q (w 0x65457b87ff1602 0x85c28d4b0188fa 0x11f42f685f11602 0xdac2fb85f9115a) (w 0x27a4282844b163a 0x2c7c411436b937a 0x13942a2829d06a6 0x277c62f85cf0c8a)) (q (w 0x3242580c59b154e 0x18f42e44a819502 0x17b4638851a963f 0x11f430585f71602) (w 0xdac4588a81115a 0x141422584530fb2 0x22ac4de8b1d13d2 0x8240ed88af1452))) (q (q (w 0x141a0edc3d51146 0x328a104c63913c6 0x1dc0c9436b8126 0x208c3ec80f7028a) (w 0x2bdc0d781b50ffe 0x279444d8845032a 0x66c623889a87ab 0x182e2858865032a)) (q (w 0x31ba540cbd70a0d 0x1ac37e4b0186b2 0x2d2620b8ca29673 0xb5433a87890b2d) (w 0x8b4312824d041a 0x1d4c52d89850b82 0x151c2828b510eaa 0x1b5636a818296ef)))) (q (q (q (w 0xec25ebc3891135 0x3d45224c198dde 0x31c2434c4781f6 0xc5428b44878996) (w 0xd6c4bc4c5184f2 0x31be1e5849498bf 0xeaa63cc4670929 0x180c624831504f2)) (q (w 0x323631d86390c0a 0x324626484670bc5 0xeb2649c3ef0995 0x173a552c999154a) (w 0xebc1388ca78b3a 0x2e5c1ad864f0df2 0x13744f48a2c9953 0x5141a088230dc6))) (q (q (w 0x225c1558b050242 0x32a42258b9b0732 0x2efc45688b1108a 0x27a42854a2d908a) (w 0x32a6228899e977f 0x28b65168cad9156 0x21141ea8af31609 0x64c07b8caa960b)) (q (w 0xfbc208843700c6 0x1ffc0a284c90996 0x6540d781b31046 0x28b25cbcb9701ef) (w 0x138c4114a2d960a 0x2c744f2889b035e 0x108c2bf4b05899e 0x28b65828a2c9957)))))) (q (q (q (q (q (w 0x18e418085f70c59 0x1d4437c8a21075a 0x27bc22585090eb6 0x1a9435d808893df) (w 0x8341818241195f 0xd041d683af0082 0x193c36f86f9067e 0x226444b82ab1706)) (q (w 0x226c5cd83950732 0x22b443188a513ca 0x32f64588569108a 0x32f45f1caf717c5) (w 0x156c4f74cbd83b6 0x32fe4ce850893df 0x28b65168cbd1141 0xe140a284150995))) (q (q (w 0x17242e5861504ae 0x166c553855b0c92 0x27946568cbd872a 0x32c2660c1db108a) (w 0x26f44f48b730b36 0x32c64518cc10a3a 0x22ac228834701ed 0x21144f2889b197a)) (q (w 0x2e1c11d40f783b6 0x1604208825315f2 0xd1e2cd86490afe 0xd1c4558451172d) (w 0x3dc28e87c90e3a 0x138445188451962 0x294a07bc8a3145a 0x2bcc0fe84cb082a)))) (q (q (q (w 0x14ec29e8399005e 0x30fc2ab43478ab6 0x76c1a38cac945b 0xd0461185e4970f) (w 0xe6444c88970556 0x2e5e4228b9b072a 0x177c611c6310add 0x1324265846707de)) (q (w 0x30fe26e8823028a 0x2e0c53086df172d 0x32b645385111402 0x22a442288a3170e) (w 0x12742634b879162 0x14244f1863a9963 0x22824f1c4dd06c2 0x2e1c4564cbd81fe))) (q (q (w 0x32b25c3c0f70a3e 0x76c22888ab068e 0x330645888a9108a 0x17640f483a705ed) (w 0x14f431b889b112e 0x2e6c1c78399172e 0x16ec2df8545108a 0x298436f8a2114b6)) (q (w 0x28045c187c90cee 0xd1c45488ab0b1a 0x3304458884503b6 0x2e1c45888a9195a) (w 0x3dc28f88a3115a 0x2e1e01781fc868f 0x14f429d839914a6 0x169c3214b978ab6))))) (q (q (q (q (w 0x33062f085f7195b 0x2ae263dc39518f5 0x1324265846707de 0x298463d8cc09573) (w 0x2e5c45385111402 0x22a422584511156 0x2e1c29d4b9783b6 0x2e5c4cf4b878a7a)) (q (w 0x2c3a5cbc51f115a 0x132c23385e30bee 0xf5463d8af30992 0x22b45008a61108a) (w 0x228c4228347172e 0x304445540f781ee 0x3da1a3c44b08a2 0xf7a07bc8a3160a))) (q (q (w 0x14f40178a4508fe 0x10542e44b058a76 0x10445828577172f 0x15de2ad84c90996) (w 0x2c162ce84650b91 0x15dc09087930fb2 0x15de0ed842b0ab6 0x3052660c4670989)) (q (w 0x129c4508bf7080a 0x142c44d81a10ffe 0x15dc455845110ca 0x27a45008a1103b6) (w 0x39c24d4577937a 0x16742bf4c1588e6 0x11ac2268b389987 0x305424a84350876)))) (q (q (q (w 0x32d259cc3cb193e 0x5f42854cc58a3a 0x1c741e58c530872 0x11444de89e90f92) (w 0x1ffc0d0850a98a7 0x114462988a1094e 0x15dc4538cc51156 0x3dc0ed89bd13d2)) (q (w 0x14411d45779146 0x331e26c850498a7 0x156c5a2c41d1689 0xd3c6294cc983b6) (w 0x32246648cc4869f 0x15de4518577099e 0x1922243c4870989 0x1922629c5a314ba))) (q (q (w 0x208c1bf8c898b42 0x2194285889b0336 0x331622889bd13d2 0x2ccc3ad8a931135) (w 0x95c2258c090a16 0x1854641835304e2 0x156c32485cb0b92 0x1622549c59b154e)) (q (w 0xd3e2658c53069e 0x28b2664c35b0759 0x5242644ccb8422 0x101c522847f199b) (w 0x2c7426e8823196e 0x156c29d83dd1162 0xeba65bc1db0a3e 0x68465b4ccf86b6)))))))) (q (q (q (q (q (q (q (w 0x156c5ec84a70ffe 0x32de28f81db0856 0x26543c68bdd0b75 0x10ac0d087ff094e) (w 0x32a45eec45103b6 0x147c65b88ab0b1a 0x178265bc8b11152 0x19d41158601054e)) (q (w 0x334643188a50d7e 0x1c1c26c85ff0c69 0x16fc120854b19a2 0xfd45ae85710b76) (w 0x22ac5ce84510b1a 0x1e34288889d114a 0x280453089950f72 0x152e4548b830ef2))) (q (q (w 0xf2c2168c230e95 0x288c3b987290e6a 0x2c7422684d90e2a 0x26543a785110a16) (w 0x1de45008a6115c2 0x2fdc24c47359706 0x226c25388a10796 0x1cd40d081a70ffe)) (q (w 0x26f439c854b0b62 0x22944588cb7114e 0x22b40ed861b113a 0x15dc45480f71146) (w 0x1ce438f8b388e6b 0x13142d38b968e97 0x156c29d8bd9093a 0x308e1bf86489673)))) (q (q (q (w 0x2f7444d88230b16 0x114428588650336 0x15143138c3697bb 0x185418e862c986f) (w 0x22ac4ce8bdc863b 0x2ce60ed842b1672 0x740f786710d69 0x1eac24c83f50416)) (q (w 0x1d2c2968533182a 0x218c44e88a50796 0x1c1a3a5c7390a22 0x177c22686730916) (w 0x2c7406e80db00d6 0x1a840c285f70a16 0x227445286431906 0x19ec4ca874f10c6))) (q (q (w 0x2f765008a61137a 0x2f740d085a716e5 0x129c55c87ff0242 0x29843bc874b1142) (w 0x28045c1874f15c2 0x229c2888995137a 0x22b40ed87351672 0x22a428f80f71146)) (q (w 0xd1c5da47358aee 0x22821a3c4cf03b6 0x6843a587ff094e 0x26f45008b1d15c2) (w 0x22b40ed8347114e 0x15dc39a84cf1152 0x10145ac40f781ee 0x18541b88646868f))))) (q (q (q (q (w 0x1cd62db863a8aef 0x19b4115c6b90455 0x280453085de8d73 0x17dc2d086428e97) (w 0x192259ccc7b0bc6 0x2dce2d18b598706 0x17025dac6151811 0x38c44b497392e6)) (q (w 0x38e18f832f0ffe 0x11442c685d70ccd 0x2c841f888ab173a 0x22a445680f709a6) (w 0xf1c02086fc8ccf 0x14442968575079e 0x263c333855b114e 0x11d45e08ae10ef2))) (q (q (w 0x26f45008b8308da 0x218c44e88a51642 0x22a41f888ad03b6 0x199e2a280f709a6) (w 0x2f761c083831811 0x2c3411484750ce5 0x13445c487071132 0x15d4431889d114a)) (q (w 0x309a60ac56f0b16 0x22ac2e4853b0896 0x30962368c24984f 0x226c3ec84651929) (w 0x1ffc3d181b30362 0x22ac450855b094e 0x22b40ed8a2918fa 0x30ca641c0f709a6)))) (q (q (q (w 0x1ab2082c0d9020a 0x2f743234c3386b6 0x32de26784d51046 0x133c26a8b731045) (w 0x208c5ee864a96e7 0x16ec26784d50b16 0x22ac3c684511452 0x189c2ad855f132a)) (q (w 0x320c45880f70a8a 0x133c6624cd183b6 0x10745494cc59452 0x76c66288ab13be) (w 0x2a4e64188b119a2 0x112c22889df1155 0x1ffc57b899e998b 0x334e66281db094e))) (q (q (w 0x3c41e2813d0df9 0x125c24a84bf015a 0x17943ce87391782 0x11bc63e850f09a2) (w 0x226466988a117b2 0xe6463d8395112e 0x22744528a93108a 0x22b407b842b10c6)) (q (w 0x33566688c831162 0x30244b685ad184d 0xc7429d8bdb0786 0x334464188b103b6) (w 0x1742613c9bd0e3e 0x10d44558cd78896 0x2e1c1e1821512da 0x1c7c613853b0a7a)))))) (q (q (q (q (q (w 0x334466a851f137a 0x17943cc8b82984f 0x22845ec846f0a1e 0x2a4c4228c7b19a6) (w 0x10ac61383f11152 0x320c45888ad01ee 0x6cc5b34a9399a2 0x1f642ce87ff0b9e)) (q (w 0x22842258453094e 0x28a463e85051156 0x1d3c0ed84d30f46 0x2d9e45680f7132a) (w 0x16843ff8bf518c5 0x3dc4ca874f094e 0x76c5b388b10c4e 0x31be2378c6e984f))) (q (q (w 0xf3c1e38c1518c5 0xfc428888b10a5a 0x151461388a90cce 0x2b845e089950e9e) (w 0x2e0c3bc8a0114c2 0x31bc45084a70ffe 0x2a4c45389bd0e72 0x199e0ed88ad01ee)) (q (w 0x133c44d8c231045 0x142c28281b30352 0x2d9c45885a1198a 0x129c3ff89950e9e) (w 0x26f439c8c6f1142 0x22b407b8a93114e 0x174a5b3c66703b6 0x112c44d87d9053a)))) (q (q (q (w 0x14140d98c238362 0x1d3c269854b0f46 0x228425387ff132a 0x76c4de873918de) (w 0x14442b7858b0cce 0x229c4568b830ef2 0x2d9c45483f11526 0x2bec450454b81ee)) (q (w 0x229c4de873918de 0x76c45680f71526 0xf3c1e38c148ccf 0x3052613c51107e2) (w 0x10ec299844d0032 0x22c43338c27086a 0x22a41f885110a96 0x2b84530877916ce))) (q (q (w 0x28045c1871f1782 0x3dc54988a7137a 0x127410b40f7915a 0x152e4c4851917b2) (w 0x2b3c333c44b0b9d 0x17d2549c5070a0a 0x2d245bc4b678906 0x13845bc4c278126)) (q (w 0x2d42637c09318c7 0x27ba63dc4510b1a 0x11446324c7d86b6 0x22ac2ad851a98cb) (w 0x15143138c7b0bda 0x10642624c7b9152 0x331623e8c838846 0x208c3ca8af9177d))))) (q (q (q (q (w 0x22ac5ee8451186e 0x1e8a3cac55b0abe 0x2be625387ff15ee 0x85c07b4bbf83b6) (w 0x329261bcbff08ce 0x1c54020803b0ec2 0x327c4c7844d1676 0x1ce45e087790a0a)) (q (w 0x26f45c1874f0e3e 0x30dc45483f1132a 0x2efc4508bff08d2 0x218c44e88a509a6) (w 0x22aa5dfc0f70baa 0x31ec2828bb11846 0x1c7c64e8a29163a 0x26544de874f0cf6))) (q (q (w 0x129c66282170ffe 0x2efc45181db08fa 0x143c2bf4bff81ee 0x125439b89ab0a5a) (w 0x101465188a70796 0x228c10b809308ce 0x308e2288c4a8127 0x146c1e58c790bd9)) (q (w 0x22ac2ad8c4b914e 0x26f43c687391846 0x189c04988a9132a 0x3dc5df81db0a8a) (w 0x2f4a049cbff1142 0x28a438f873909b2 0x31ee22883cb137a 0x229c1e587cb192d)))) (q (q (q (w 0x228407b842b0a96 0x332a3e5c09317fe 0x31ec66385bf18ee 0x1d3c228858d1846) (w 0x1ce438f89950f1a 0x320c5cb4c77937a 0x3bc1ea4b97898a 0xc84197889703fa)) (q (w 0x179c3ff84970c5a 0x15045cb8af708ce 0x331c2678bd30786 0x218c44e85050a16) (w 0x1252190c8a30baa 0x15bc26c842d1942 0x112c2e4858b096a 0x229c5ec850f0642))) (q (q (w 0x22c445085d50856 0x331c5e943219152 0x1ee45658634885b 0x1f1a25ac44b132a) (w 0x10b422684b509b2 0x125423385ed0bee 0xc8429483cb0a36 0x1ce43bc8c771156)) (q (w 0x2e0c3a787b90e3e 0x1f2c4548995137a 0x2efc5ff88a10126 0x218c44e88a51162) (w 0x76c07b85d50c36 0x16845f387fe8127 0x3dc04981db094e 0x143c4d5852c8643))))))) (q (q (q (q (q (w 0x32424a85ef0e6e 0x229c23384850796 0x183c2a28c27042e 0x1ce41f9442d9142) (w 0xf2c4de8c370e3e 0x12bc216854b114e 0x10ac07b81db0126 0x22aa1f9c3211142)) (q (w 0x30dc1f984cf154e 0x3dc04981db0c1e 0x228a190c3211142 0x24c0ed832118de) (w 0x32dc514432181ee 0x183c2ad855f1156 0xfce07b809303b6 0x183c5148c711155))) (q (q (w 0x10b607b809303b6 0x1f0c1a98b5f1135 0x32dc4d486470656 0x18b4180842d099e) (w 0x24c0ed860f07e6 0xfce4ca86ef01ee 0x78c4558c650585 0x2fd45858cb70b4e)) (q (w 0x17bc23384811642 0x183c1f9851b0bda 0xfc407b809303b6 0x312a25ac3211152) (w 0x1ce425a88a107e6 0x24c0ed860f137a 0x318a1f9c32101ee 0x303424b44b5998a)))) (q (q (q (w 0x1bbc3688a1705f2 0x1ffc44b81b3075a 0x226c19780e3063e 0xc041728c2f1812) (w 0xd4c12e87950c5a 0x10b42678b790c8e 0x228c25a88a10c1e 0x76c07b809307e6)) (q (w 0xf2c3da85ec81c7 0x228407188a70a36 0xc841f988a3096a 0x76c07b80930c1e) (w 0x38e20e85ce8127 0x2ea207bc05f0139 0x16a432241db834e 0xc8644285ec863f))) (q (q (w 0x1ffc22281a11785 0x1ef21f9c4a70802 0x2c8c24a842d87de 0x13411d454b88de) (w 0x1ed665584868f2b 0x1ce4282844b0a95 0x22844ca89bd0e9e 0x1ef62718b748a97)) (q (w 0x1334090818f1715 0x26e450b849508ce 0x18c283875b0e9e 0x27943de8486831f) (w 0xf0c0c7873f1136 0x24c44f8441088a 0xf5c29d418f9142 0x227c57c854a8f7b))))) (q (w 0xffc0c7454b8126 0x112c3e1c093113e 0x2bec4ca874f0a0a 0x22b4458854b1146) (w 0xa97 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(21,118211594215559),(65,113810124980367),(67,864778549227216960),(68,1342130966025822218),(70,1058466323049865370),(73,95666102321231),(113,132506990649520),(123,53199119357155448965939336),(130,708166688986333843892734263322),(163,707150362641645626),(165,1134987379708313724),(174,981886983952629915),(175,117661569892447),(199,4908885406506117343895755479040092),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(237,102816014671905),(238,14905419600110310195234),(239,99515601338502),(243,194621209362531),(247,1324087979945549830),(248,1324114368224616454),(254,819750800968704134),(255,1035923583082487942),(256,1035927981128999046),(260,38690238436155800974491680),(267,133606435078318),(277,1751932143837470730),(278,1693419988130340967),(282,1058439931279917086),(284,8966176068551625236614),(285,837765199746654346),(286,1053944578930204810),(344,11289668611578937106450),(345,282280554095039643588122443794),(346,11289920815357093109778),(353,837769598330101906),(354,1089973376620331187),(355,1089973376486105234),(356,1089973376620322962),(365,126034796609696959604080660),(366,837771247731761298),(398,1139547610493149365),(399,1139544862318100653),(400,1099011914909565142),(408,1116998273120780461),(419,139103993348315),(423,76473229078274415552708782),(424,1121528814205984976),(434,72846377854950238275879057),(437,1094503917571096750),(480,1805998431794692162),(488,12027664488512367419398),(489,12027736546106405347334),(490,986383984965722142),(502,846853145309238580850876645446),(505,616565171889058550592509714465),(508,1486237360290619402),(509,1486246156383641610),(510,1486246157188947978),(534,114363101438023),(542,2765621837830279283924554691233563019112849502),(571,12470404365078758055954),(572,12470512451469814947858),(573,12470512453668838203410),(579,1089992070801309898),(593,7933050325029493072014),(602,1139547611231641815),(629,827018908498869183998549639238),(646,1715941832947007520),(649,194620672491619),(650,194621209395299),(651,11806479192865622130736),(653,15705358563),(654,16242229475),(655,16242262243),(661,1139547061408899165),(677,76171514204237121289175132),(682,1058466873409249419),(683,13282196222757367775272),(684,13282196226605859799080),(690,1117025214578606288),(699,1139547609687875765),(714,1639371844329750572),(715,1639378441399517228),(716,1639378441600868396),(772,13724918087124272185396),(773,58491163808912233521369104454070698015),(774,13724936103172250435636),(807,28992077918),(818,14351864145614343323654),(819,132506990280785),(820,14499438098204019736582),(821,14647012050793696149510),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,3449143),(828,3023169),(829,3514655),(830,3547451),(831,1860050425496748114),(835,3481873),(837,3514649),(840,3318043),(841,3514653),(842,3547421),(843,3383583),(846,232756606401022273084432007182),(847,11548112178695171801122),(848,4722789838828884672534),(849,14499591230488700059682),(850,14647165183078376472610),(851,14794739135668052885538),(852,1769969634775728194),(853,3187043),(854,3468402252761268617248),(855,3186983),(857,67963555842068352477073370509482319890),(859,3350823),(860,247605539200120032794440384522),(863,3350827),(866,3350833),(867,3186995),(870,3350835),(871,3187015),(872,3383607),(874,316941063208379509286795165718),(876,3547447),(878,86441664446133808216096785),(879,3416379),(880,3039547),(882,2596381189803045151770248386699281),(884,968369587530842145),(886,711649014735487006),(892,3547457),(893,3219787),(894,247613397955916365074981273606),(895,3252579),(896,1787984033285210178),(897,3252597),(898,9334903777290224918555),(899,1837523629186285634),(900,3285329),(902,3318091),(903,3187019),(904,3318099),(905,7674759853358191853704),(906,1824012830304174146),(908,3383631),(909,10551929453568162258970),(910,3481935),(911,3514703),(915,1035908187906162790),(916,3187027),(918,1089951383434608754),(920,576512435189071942),(922,940873120095311652825176965169),(924,3514711),(926,3383643),(927,932340789974409249),(930,24181431293125797785845777),(931,307039356319764441765111152668),(933,4722888963654916227154),(934,1080944184179867760),(939,11677417526),(940,702641815480746012),(942,1116972981198831736),(943,1053922586415644778),(946,3383655),(948,1589841045327085672),(949,594280738511653838059383537734),(955,37783396492999086157127754),(956,3416427),(958,264948790558054204299589312554),(965,27808651491856696322809878),(967,936862532081139847),(968,4722875449007474868272),(969,576504185093308433),(970,837765199746654351),(971,7084401006900636123292),(972,3416435),(973,35063092006408789468790858),(977,8389353504),(981,576508585757302815),(983,3088737),(984,562999986569347103),(985,1117025214578606287),(986,8929282601847367581898),(987,74962256289185969814274142),(989,1715923140913807430),(990,1044962122311327951),(992,96721149902591346377883680),(993,599229175598891261934774763612),(994,104575551798932479471476767),(996,28455207006),(998,8523377662784412475530),(1003,826976288808761382545797021775),(1022,684627416971264024),(1040,15975443367817631907869),(1057,810746350761476242),(1074,193519415730207),(1076,819735405792378934),(1078,837749804301860922),(1080,864771402066083904),(1082,927821796849270862),(1084,963869287847886934),(1086,981864992377716826),(1088,96718788228419618752167965),(1092,132505983910064),(1094,1896085819988279400),(1096,1139547061341700304),(1098,1135006073687965820),(1204,1288059732078305294),(1205,1504246261309063238),(1206,1504264403250921542),(1207,196819561537603),(1208,196819561537571),(1209,2596457948433226846538286995210272),(1210,2629919),(1211,11843233051280771596310),(1212,4722789856972772868128),(1213,10551947470165694996502),(1214,708176663915671796788658446358),(1215,139103993290962),(1216,113813010653326),(1217,113813010899089),(1218,3449209),(1219,3088705),(1220,1094503917638443206),(1221,38690090862203210492739616),(1222,1693419988129865753),(1223,1558314196654440474),(1224,8486484160886587252763),(1225,1292603468108398624),(1226,27717009502),(1227,3088695),(1228,576527280542302264),(1229,2454431560583631633385445453561890),(1230,23690477662),(1231,70375053066272),(1232,3383611),(1233,316941063208289452138929848346),(1234,1080950781651853342),(1235,247613397955916374972330999842),(1236,5132051341429269123312427354267739),(1237,3481959),(1238,1914086473058533414),(1239,576527279736995896),(1240,4722911482203815600222),(1241,1058466873409683663),(1242,1117024664487215302),(1243,113813078196366),(1244,3547423),(1245,1080983767806247005),(1246,28723642462),(1247,86441553801716306798895135),(1248,8855139778499468304443),(1249,86441664500191847218667534),(1250,10551947473466041819150),(1251,13893157006),(1252,14631026783),(1253,15200662103973998108704),(1254,1094477525801844870),(1255,11437526296992653131814),(1256,4722789856972772933664),(1257,14020088512500382261301),(1258,1085493968060866694),(1259,1585329197549879313),(1260,139104596893867),(1261,2629947),(1262,37781330205429911647502367),(1263,1139543212648366288),(1264,1139547611231568050),(1265,316950432973840409806546141213),(1266,1581086),(1267,963850593868234838),(1268,3514721),(1269,2892097),(1270,32039412249651836778266630),(1271,41377110001486974984885928550029819936),(1272,119861130018911),(1273,1040449725382910154),(1274,2892123),(1275,2842939),(1276,2580767),(1277,105565599572026),(1278,1134995627320746113),(1279,119859653386330),(1280,28186771550),(1281,120960977592474),(1282,139102919450778),(1283,14362468447),(1284,132506990280849),(1285,4464634519132641361952),(1286,2629943),(1287,1414228693312036890),(1288,3449175),(1289,2810143),(1290,28412966809682179250143254),(1291,3383639),(1292,2547999),(1293,2810191),(1294,9150548936445525671993),(1295,4722758340022389440534),(1296,3416445),(1297,1747451636638875714),(1298,932350685579051038),(1299,1139547611231699122),(1300,576522881019379791),(1301,1094504467595583658),(1302,297137347494842347175432175656),(1303,2892111),(1304,3416411),(1305,4722726814275510779936),(1306,9187528005075795230806),(1307,139104395854000),(1308,16644571265),(1309,1085494517078286505),(1310,990912328639307915),(1311,1134992872366907451),(1312,4612109392529710120989),(1313,13208413754460270542886),(1314,95667310641286),(1315,14362591327),(1316,8633787858466026315806),(1317,8929278060856559296542),(1318,8929278060856559296607),(1319,711649014735487071),(1320,1058470171138973869),(1321,132505111175335),(1322,9150670557827942449320),(1323,8486340030308973068315),(1324,4722789838828884639758),(1325,3481969),(1326,129206173802669),(1327,1040445877024571527),(1328,3449203),(1329,3383667),(1330,968388282986643591),(1331,14698561690),(1332,86871016267871),(1333,3039601),(1334,3039543),(1335,968387732895285383),(1336,15200693644017011580984),(1337,103371828443077428936163415),(1338,113812742193233),(1339,1445688469694595098),(1340,235228254685759019721720832026),(1341,16616688732438838669006218255830958086),(1342,2028404384168011861222355525255174),(1343,13873000952519625441336),(1344,38689094629932990963384342),(1345,9298275992726473170974),(1346,132506990542897),(1347,13651153631026661179442),(1348,8486466158039661658246),(1349,1116976274834137143),(1350,1445688469694529562),(1351,864791195691196473),(1352,14020088509750730776605),(1353,871582634145186394437883494431),(1354,7600923318221502128187),(1355,129207784136843),(1356,1058466322848465038),(1357,129207784038539),(1358,1139543212648317098),(1359,13825720415),(1360,129206240657503),(1361,139104060407925),(1362,6490997537324055928356929943306272),(1363,1139544862318485724),(1364,2332712332674627857776404397793306),(1365,86871619919896),(1366,7084261359569871495198),(1367,13651108582383788974135),(1368,139102919475402),(1369,11678236767),(1370,1445686270402904086),(1371,316932297315487608762469187606),(1372,7505387898412236316570225952514146),(1373,932331993881993311),(1374,128653464518751),(1375,3481963),(1376,139104060407989),(1377,11585073225236054728730),(1378,14631157855),(1379,13355960682153647882282),(1380,1950091627960090666),(1382,132506722107441),(1383,1085464828652560415),(1384,247615211787421710526913724426),(1385,114852675792884724251983932),(1386,2596428236361126785955893902704710),(1387,9150449786876590481433),(1388,12886204480),(1389,8486470663288824971398),(1390,1094495120404332698),(1391,111225898334040836727767088),(1392,3449191),(1393,1040449725315760270),(1394,114363102093451),(1395,12885680192),(1396,7084252354570109820987),(1397,12885426206),(1398,968389382498336903),(1399,8634112159971199967296),(1400,1914089222441615402),(1401,986383986577334406),(1402,138555110105277),(1403,11677212697),(1405,9187446918293343682652),(1406,13825851487),(1407,16913006721),(1408,3468402252761201508381),(1409,3023201),(1410,132506923630737),(1411,139103993290906),(1412,1058466322915647686),(1414,503678057627796674783938580335646133010491),(1415,139104597278923),(1416,38689094629902750971019286),(1417,1117010919182352567),(1418,4722789871818260496410),(1419,2842911),(1420,2535533952831065964220534805897230),(1421,4722929499351238295608),(1422,70375053164576),(1423,9335156015712461103312),(1424,38689574254288856049926223),(1425,68725584314442),(1426,1099011915513651410),(1427,1292566082363932698),(1428,1139544860908822701),(1429,232749654376493142173167042574),(1430,316950432457322560296885420061),(1431,7505387856700126030729720984199195),(1432,133606434783315),(1433,1085497268139204777),(1434,13356005721448725102666),(1435,1121528813870252208),(1436,916152102300232630950345728082),(1437,247615514129579594972783525894),(1438,11326598117525976858630),(1439,4722875449008146071632),(1440,34458149440711615975153682),(1441,856686849419560108616812060701),(1442,16175136989),(1443,23287824478),(1444,1094504467595583709),(1445,4722726788434101485590),(1446,86441664356061815668711446),(1447,1040449725517127830),(1448,4169450606599028310096),(1449,1562819445750726688),(1450,4722780864068645552154),(1451,932356734974050438),(1452,1139540462862180509),(1453,139103993348303),(1454,13577380161132188983369),(1456,11584848044704326213661),(1457,1292563883072307222),(1458,2332709854981049872613224501952534),(1459,1094498968963268755),(1460,1035948325181456591),(1461,13577380161132188991567),(1462,576512435457097757),(1463,28412966809694823701012506),(1464,12987084340326176464928),(1465,9335110942878587396187),(1467,174245177351906528020343124732747532861474),(1468,1139547611231781084),(1469,1058472370632261839),(1470,576512435188973590),(1471,38689094625413994817773590),(1472,1873567820039290912),(1473,27918336094),(1474,576529478088654877),(1475,8560329705972183711912),(1476,9335115453625107456091),(1477,86444616281004057234194446),(1478,38690238436166247341867068),(1479,25569525854),(1480,4722929496601989464156),(1481,15200693646216236204092),(1482,11677212689),(1484,100616991907901),(1485,95665900724254),(1486,594281947437473454887581499466),(1487,594281947437473454887313047612),(1488,968389932321726666),(1489,4722789854223926706202),(1490,4722789853673566847002),(1491,72544035462848368903880798),(1493,4722789852024635015190),(1494,113813011087441),(1495,113813010128967),(1496,576512435524476953),(1497,114363102478471),(1498,9335174032306101125288),(1499,114907555807324),(1500,968389382498762887),(1501,67962582286409492337299852447543574538),(1502,1012672734756945604285477224482),(1504,3514715),(1505,932340790109265950),(1506,11437373169657520209951),(1507,134156726853715),(1508,95668115349537),(1509,1035945575999725770),(1510,95668115996705),(1511,307044495029306091031178526772),(1512,62476312257366017395436925937101897794),(1513,3813882065134348640283093646355903765662941218),(1514,13208413754460270772294),(1515,12550783040),(1516,1044962122311319758),(1517,1121523315976364201),(1518,1139514621251879069),(1519,1040455772629418119),(1520,931043344366755122988932989012),(1521,136903627489313),(1522,11678122017),(1524,133604756594787),(1525,1135043461848514770),(1526,108207716328588271648784454),(1527,7674777890848391045153),(1528,2028456387322359815825276063072266),(1529,8707854090374562619507),(1531,106114549735447),(1532,12322934004626561294410),(1533,1630433372470599754),(1534,4722789856972504432672),(1536,119861130453143),(1537,15680754848495592890442),(1538,123616539322239865447612450),(1539,69823399119540917132550219),(1540,98967724851368),(1541,134156727500883),(1542,134156726722611),(1543,17780452892579304667063722362439794722),(1544,1121528813870358736),(1545,38690238422652149052342320),(1546,276899940508884174517193856664947793233092460054904838),(1547,139102986526908),(1548,15200693613226860347424),(1549,1062977069368328304),(1550,896368328807712184897381187659),(1551,120410483581070),(1552,120960977158227),(1553,111225898334040836727963727),(1554,2332724719933924086383570313297926),(1556,4722929496601049923644),(1557,14020592919508079771740),(1558,15975456864322930016288),(1559,1121502422503899308),(1560,940873120095320660024565923891),(1561,37782400265209922911076384),(1562,1139544860908806301),(1564,1094503916765896878),(1565,1932114615195107408),(1566,2028466291749552967052931537059858),(1567,503678055072470576503757586962286996373597),(1568,277331515939669829995897307180),(1569,2271889873848535090615370251567138),(1570,66196474086762586370695314),(1571,968369587665166474),(1572,20771479616325677961960456857401491490),(1574,963865985487167571),(1575,120960977616923),(1576,96718677800186443045756969),(1577,1139539913106604205),(1578,9187564043226314358990),(1579,1139545411738632373),(1580,1139547061408858332),(1581,3039579),(1582,968389378673074311),(1583,38690238337060664039047200),(1584,40047780524329398506173834062591647826),(1585,1139547611231781083),(1587,129758144512221),(1588,132506990739537),(1589,901329760961728956335557001259),(1590,11806492703664571351065),(1591,9335174031210683523246),(1592,76473561187227781028364380),(1593,282280555275775397087674908690),(1594,931039717589282765553613455432),(1596,1540347077346385990),(1598,41377110001486974984885928550029811744),(1599,96721149902591346377949216),(1600,139104060145821),(1601,15906595026),(1602,9298276039463637147858),(1603,118210788769875),(1604,139103993299132),(1605,13466573562360965169186),(1606,34714232180086052712446159812967899255549509206050),(1607,1139547061408899292),(1608,111833755868118619438080050),(1609,120960977158219),(1610,1085495067505336465),(1612,1783487032405606444),(1613,132505110683753),(1617,1094504467595583690),(1619,132506923434160),(1620,576522881019273248),(1621,129207784677578),(1622,139104597450972),(1623,262473513392650549699564290058),(1624,8117553798961654456474),(1625,134156727894099),(1626,132506923581659),(1627,9335151475274898186331),(1628,968389381894381703),(1629,827043686533885362014318616646),(1630,783713756471517270),(1631,576512435524599840),(1632,120960977551443),(1633,132506923581642),(1635,12987084357369613426768),(1636,96718788498638895130804256),(1638,990912328638898323),(1639,96718788498638895130738720),(1643,132506721845329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190a3e3c04515a1 0x112c21647cb883a 0x2f0428284950972 0x26544de874f0e72) (w 0x11bc216c093113e 0x22b457d88a1110b 0x18c0418b8a9597 0x1d6c4dc89c715a3)) (q (w 0x2bdc23f849d0a0e 0x28143ff84c50242 0x227c25384e107fe 0xffc2434af98126) (w 0x2be45afc4e11617 0x24c44f8acb1146 0x95411d454b8a96 0x15fc1c4804d1597))) (q (q (w 0x1cfc28e889b0b12 0x1b0257cc44513e6 0x2912360c27f0d46 0x18325bac07b00ea) (w 0x2e2e2ef85e505a2 0x21125cbc5a30c89 0x102c3da4ba9830e 0x2f9e0908ad0977f)) (q (w 0x27ca5fac4e30995 0x24c44f8bff8802 0x125400f83d2984f 0x4e40c44c37892e) (w 0x2fdc1c489b91132 0x125444d88450e76 0xf0c031873f00fa 0x2ea2625c441088a)))) (q (q (q (w 0x64603180d90322 0x2be25d4c5a118b1 0x2c7422588a10802 0x24c44f8505110a) (w 0x228c45689bd13d2 0x31962cd856495f3 0x1624026c04d0889 0x143c33f4c77881e)) (q (w 0x14144da84670e9e 0x27cc225841d087a 0x24c44f8ba707ae 0x102c45788ad0bf2) (w 0x2ea221ec093113e 0x13841a7467f883a 0x19fc20589f30a3a 0x24c44f843d1162))) (q (q (w 0x102c5db818e887b 0x10f40c7c093113e 0x27ca21ecaf90a96 0x227c33fc40b08be) (w 0x17e45c84ba98126 0x15fc2c5859b1162 0x152c4578ba90a3a 0x227c57c840b115a)) (q (w 0x2a9a21ec43d0126 0x10f40c74ba989c2 0x1004661418f95f2 0x132c23f8be6887b) (w 0x311257cc40b1366 0x26cc2658c45818e 0x2fcc6304c7b8816 0x106420b8b1308ce))))) (q (q (q (q (w 0x111c01389b503fa 0x22b42a588af13e6 0x1ef41eb85430432 0x24c44f818f0a3e) (w 0x117c4da4bf39146 0x2fcc2a583d718c3 0x24c44f818f0a3e 0x325e1ff89f297e7)) (q (w 0x152c1eb8bf318c2 0x24c44f818f0a3e 0x312e6258be497e7 0x22843e188851145) (w 0x17e431c47c3915a 0x2fcc5db87c2910b 0x1ebe3d785068f87 0x1aa4010870b07a1))) (q (q (w 0x151c22b85fb0a5e 0x2294455876b174e 0x2b844538093113a 0x1ba46434bb79402) (w 0x111c1f7804f0972 0x1f45f246e98882 0x2b3c1f78845088a 0x15142c585d10ade)) (q (w 0x2fce1e1852d0aca 0x14145db88a70dd2 0x1444049889f163a 0x26f45e089950e9e) (w 0x2e0c3bc8a0115c2 0x228c24988af114e 0xffc2204c61915a 0x14145db8bf3190f)))) (q (q (q (w 0x1444049889f163a 0x280457089950e9e 0x22bc4538b830ef2 0x2ede4568c610926) (w 0x2edc5f9c44b0a09 0x15c25dbc9950e9e 0x7742c785bd0482 0x18942978715040e)) (q (w 0x151c22b85fb0bfa 0x227445288ab174e 0x1eb43c6851110c6 0x1de45008ae1132a) (w 0x2792630c8a71706 0x15bc44d858b1526 0x110422383ef0e7e 0x2a4e282844b1152))) (q (q (w 0x15bc2b880450df9 0x15142a685c90b16 0x14b42358473003a 0xf0c29984950932) (w 0x14142258c611526 0x22945db88a1163a 0x24c44f8863113a 0x1ce44ca874f0a22)) (q (w 0x1de45008ae1137a 0x22a445788a71706 0x1aa43854a93915a 0x63c3e18a92976f) (w 0xde4604418f8a96 0x9e433a454b86fa 0x7ac29747c384ea 0x4840c24a938a9e)))))) (q (q (q (q (q (w 0x3bc0c34c9d908a 0x13941bf8646993f 0x152c3234ca19046 0x76e0ed8bd6994b) (w 0x2dd45ebc3ef0889 0x85c23384811646 0x24c1f9889e9987 0x116c3ec844b0a0e)) (q (w 0xfce455899d0a0a 0x226a662c40106d5 0x2f261c583991792 0x2f2a598cb310859) (w 0x228459888a30816 0x14142258cc507e6 0x24c44f818f133a 0x2cc601381fc87e7))) (q (q (w 0x2f1e59a8bc70971 0x332e38a87a70c11 0xf0c0778bc3088d 0x332c2468495092e) (w 0x1ee439c863505b2 0x225c5cf8995137a 0x227c44e88a51792 0x22ac454858d0126)) (q (w 0x115c3ec8be31142 0x141c282844b08b6 0x175445883f3133a 0xfce45788ab031e) (w 0x228c23384011895 0x129c4508c6f042e 0x141457b844b0ffe 0x24c44f899d0a0e)))) (q (q (q (w 0x2d3c0c889c69787 0x2bec457419187ae 0x62400d83d297c7 0x19ec07787ab0272) (w 0x105c58743d3937a 0xf4c422807d088a 0x10b423486a90e16 0x112c307889d114a)) (q (w 0x2f2444b852908ae 0x22ac282845b0fb2 0x24c44f81db1132 0xe721e9c99d0a0e) (w 0x312e0bb819b1942 0x21141ea8af31409 0x76c1e988a31896 0x183c049889f1792))) (q (q (w 0x1cc21e9c99d0a0e 0x227c22383d58786 0x119c0648b750126 0xf4c28d85ed0bde) (w 0x1414225845b0fb2 0x2f0c5f188a1133a 0x227c45783f30c1e 0xf4e455818f0126)) (q (w 0x1ba43a18c031369 0x141c282844b180e 0x24c44f83d7133a 0x26d21f9c61b1156) (w 0x227c1eb87318a32 0x112c37447438126 0x2f0e3a78bc10a0a 0x186c3a183f31151))))) (q (q (q (q (w 0xfce0c783d31162 0x26543a78bf3190d 0xf5c1f987439146 0x10b21f9c093113e) (w 0x2f8e4508c8508ce 0x1f424c80ed1089 0x11143398bf38786 0x2f1c1f783f70882)) (q (w 0x115c2fb87d90e0e 0x141431a844b08b6 0x1ee439c8bc10ef2 0x2e0c23484710e9e) (w 0x16342168995137a 0x22744528be31152 0x227c45888ab10c6 0xdaa5e3c8a10126))) (q (q (w 0x30745ce436b8816 0x288c355870f03ce 0x141431a84570c06 0x2e0c3a787b90ef2) (w 0xdac454858d132a 0x14a41f98bc71146 0x24c44f889d114a 0x22c430d88ab0baa)) (q (w 0x9f21b5c18f07a6 0xe8c2de8249041a 0x1b144548b9f0b1a 0x115c3ec87071986) (w 0x1414312844b08b6 0x180c3a7878d0f5a 0x22943d18ba7132a 0x151c049889f113a)))) (q (q (q (w 0x2e9a1f9c8ab114e 0x30e428d85ed0bee 0x22c41f988a308fa 0xfce1b5818f07a6) (w 0x77431d82490b79 0x14bc38a82071892 0x1414312850f08ae 0x1eb43dc8ae10bda)) (q (w 0x17dc302874f0f1a 0x2654500846708d2 0x2274452842d174e 0x22ac453854710c6) (w 0x112c53984408d8b 0x26f43a787390a0a 0x227c451840b132a 0x19d2539c5d50126))) (q (q (w 0x16f43128249041a 0x1e343d684570e0e 0x2e7c5a886050c06 0x22a42c68ba7132a) (w 0xfcc45086c514e6 0x22c41b588a70a8e 0x63c431889d114a 0x2c721b5c3d31156)) (q (w 0xf5c4ca89bd1786 0xf5c3a18093113e 0x227a1f9c093113e 0x2cea362c093198a) (w 0xfdc220844517e6 0x2f842d9856f07de 0xf0435587a503ce 0x116c22b87d91446))))))) (q (q (q (q (q (q (w 0x1ce43bc85050896 0x2e0c234874f0f5a 0x22a42168995137a 0x218c44e88a50d8a) (w 0x14a431788ab0baa 0xf064508093113e 0x66c41184e51999 0x2dd403e8483108a)) (q (w 0x116c3ec8c1f08d3 0x1d0e28385050896 0xfcc1e088a3133a 0xf4c4558093113e) (w 0x12ea1e0c18f06d6 0x1dac09c850f1966 0x1ba454783c313ca 0x17dc3d68bc10c4a))) (q (q (w 0x22645d38995137a 0x14142258bc903b6 0x24c44f899d0a0e 0xfce45588a70a8e) (w 0x102c1e18bad16ed 0x143c28d8bed0ad2 0x261411685f70bda 0x22943a787530eca)) (q (w 0x1d0c45388ab10c6 0x228c23e862f1156 0x8b6049889f07e6 0x4e44de8bc10979) (w 0x226c42283891132 0x111c1f7873f00fa 0xfce049889f0882 0x1d0e5d38be90ed5)))) (q (q (q (w 0xfcc1e1842d08ce 0x1414225845b0fb2 0x2284455899d0a0e 0x1ce463c43f3845a) (w 0x111c1e189bd0e86 0x112c22d87d908d2 0x227c4ce85070a0a 0x8b445088ab0126)) (q (w 0xdac1e083f31146 0x1112116c18f07a6 0xdae5ba8a45081e 0x17221e0c4011301) (w 0x156c4f983d38832 0x2e8410b43f388be 0x327c44b442d8802 0x11145cc8b9b00c6))) (q (q (w 0x17242c584190c76 0x1d444dc8a2108be 0x24c44f85070eb6 0x8b42ad8afb1142) (w 0x226c20c8bee88d3 0x1f642318c950b92 0x24c44f8469172a 0x11a6116855b1162)) (q (w 0x117c3b5c4010881 0x119c24a83c3133b 0x22843a78a17042e 0x14142258b7a94e7) (w 0x189c1904a7394e6 0x2f2c20c8b690b92 0x2c745ca87d908c6 0x24c44f8a730a36))))) (q (q (q (q (w 0x8b40c7846915f6 0x1ab444d4469915e 0x19141388353076a 0x117c2d38af70b9e) (w 0xc821dac4a70ffe 0x31c45bd8b690a36 0x2a3e10d85d094e7 0xed630783b514e5)) (q (w 0x18b418083b318fd 0x2e542e183530df2 0x1f645bc86470eb6 0x112c231841d0a0a) (w 0x24c44f860f076a 0x8b40c788af08d2 0x1d440d285068767 0x2dd451888450fb2))) (q (q (w 0x119c24084b90106 0xffc62388a3169e 0x27cc4e383ef0806 0x1ba445143b587ae) (w 0x2c7424e847d1462 0xed428d8beb1706 0x227c0c7842d095a 0x117c1d9861b0126)) (q (w 0xed6049889f045a 0x12a2216c0ef12f5 0xed61da83b30c36 0x1292234c2df0585) (w 0x111c5ba848101ea 0x170c1eb88908b87 0x184c1b246e988c6 0x29cc2e485cf0aca)))) (q (q (q (w 0x1f6437484630b4e 0x2c7457b8b950ffe 0xed4049889f0c36 0x63e0c7822d0766) (w 0x142a116c2a10bdd 0x1f1a1b2c5bb1606 0x1de452d857116ba 0x14445c187c9173a)) (q (w 0x1634049889d114a 0x11221d9c8a91156 0x48450143b587b6 0x112c60f8063030a) (w 0x26f43a7867b0a16 0x134c45184cf132a 0x24c44f88b1031e 0x1f1e2498b0a8dd3))) (q (q (w 0x280a539c2290ae9 0x208c3748845028a 0x24c44f84cf09ba 0x63c45884d31146) (w 0x1de43cc8c3e8dd3 0x102c45485111706 0x137441181450996 0x63c26988a3099e)) (q (w 0x333257dc093113e 0xf6c2a04b518906 0x942448b4e96ef 0x27cc223804f148a) (w 0x12240c84b9987ae 0x24c44f875b1372 0x270c4b487569737 0x118459c808e8eaf)))))) (q (q (q (q (q (w 0x22b40c88467138e 0x1c0058c2707ae 0x1d3c4dc8a631736 0x22840c784cf0eb6) (w 0x6463748093113e 0x644285844b17fd 0x646049889f1142 0x142c2258c1713e5)) (q (w 0x265410c874f17ba 0x64428f85430a76 0x1ba445184d51046 0x227c1eb818f099e) (w 0x15020c8c8a10126 0x2fc5a74b39842a 0x2dd45324b9b818e 0x6e40b7436b86d6))) (q (q (w 0x6143ff870501a6 0x18c03e88450eae 0x1d5e20084448e0b 0x1ba4267836b0e0a) (w 0x227c0c784d51046 0x112c4de867b0126 0x1d3c4eb87d90a16 0x14b2532c8ab132a)) (q (w 0x30542d9852f0042 0x31845c584b10ade 0x2f04453862f0a22 0x2e0c3cc8779137a) (w 0x1c543d38a0115c2 0x227445288ab08ae 0x1d5a3d3c18f09a2 0x484422818500c6)))) (q (q (q (w 0x22a41b58a650286 0x275c22587d90f4e 0x26f43a7867b0a16 0x208c37488ab132a) (w 0x227c450818f09aa 0x103c11d47578126 0x2dcc5c4857f0b02 0x8433947a78b36)) (q (w 0x14bc296878908ea 0x15142cc8b0d0452 0x2e242e482471132 0xfbc2d3856f0aea) (w 0x18bc431889d0882 0x22a428885b11146 0x2c362d385c894cb 0x29941e1852d0a8a))) (q (q (w 0x1e64570850b0896 0x28043a78bc10ef2 0x14444ca89bd1706 0x14743ab87a71152) (w 0x228c4568191114e 0x24c44f818f0dd2 0x24c3b5889e8323 0x1da63b4850a8eaf)) (q (w 0x2dcc5c487950b09 0x1ba420a84490b42 0x1dae049889f031e 0x2dd403e8c9d0e09) (w 0x1b3c61b470580c6 0x1dac45147959446 0xdfc3e047578eae 0xf543ab476b86a6))))) (q (q (q (q (w 0x228c456819108de 0x142c22b87948eaf 0x26544de874f0e72 0x24c44e88a51156) (w 0x302418e81fc8f2b 0x17442e4821504b2 0x28443a9850b0896 0x14f41e183db092a)) (q (w 0x1e54295855b0a76 0x147c0c784d10a52 0x22b4451846f0eae 0x24c44f86e90322) (w 0x30541fb8672863b 0x7c1e480af0e0e 0x1e6424b84950bca 0x2e0c39c8bc10ef2))) (q (q (w 0xc744538511137a 0x227445287571152 0x63c26886e910c6 0x228c456819108de) (w 0x11244c98af88323 0x133c63d840b0896 0x24c44f83d7031e 0x48408281fc863b)) (q (w 0xae2648b4f0056 0xffc5028be70891 0x264c1eb802b08fe 0x150c64b82190896) (w 0xf5c18e851f0f7a 0x1ba40c8818f099e 0x1312015c093113e 0x133c082c46707fe)))) (q (q (q (w 0x24c44f8191031e 0x6140a88844863b 0xfde031812115a2 0x6440498c87113d) (w 0x1d5e10a81fc8a57 0xac45083d50a55 0x112c4cf402b863a 0x306a015c02b063b)) (q (w 0xf0c29685450b66 0x15bc22584470b16 0x1de4570850b07ee 0x2e0c500874f0cf6) (w 0x22a42888995137a 0x131426489b307de 0x24c44f818f099e 0x22b401588a70322))) (q (q (w 0xd3e205834e87ef 0x142c55c844b1889 0x2e0c3a787790f32 0xd3c4548511132a) (w 0x644374818f099e 0x229c28e8093113e 0xae1fb88ad0056 0x179c55341918d8a)) (q (w 0x1f6422d88ab0f4e 0x133c10b848106d6 0x1d0c45742178896 0x111c58783c30c1e) (w 0x275c3ec8705088a 0x133c049889f1156 0x135441186e90056 0xd3e285844b031e)))))))) (q (q (q (q (q (q (q (w 0x142c225821716f5 0x24c44f89950e9e 0x644374802b031e 0x1dac32441919146) (w 0xfbc2b7858b0b6e 0x1c14355844503ce 0x112c22b87d91446 0x1bbc3bc850b13ae)) (q (w 0x26545c1867b13d2 0x227445288ab137a 0x17542678093113e 0x208c26886e90056) (w 0x26a4454818f09aa 0x228c374802b0a52 0x2d5a0c8c191031e 0x1254450848107b2))) (q (q (w 0x1c1422384450786 0xd3c4eb84670fb2 0x135441184cf1156 0x227c0c786e90056) (w 0x85e285844b0126 0xd3e2d38b790ac9 0x27a4285844b042e 0x6444de867b0e72)) (q (w 0x63c374802b099e 0x183c3db402b9146 0x16e41d841918bee 0x2614377850b0c4a) (w 0x26f4500899513d2 0x281462284c4842f 0xdae0c784cf07fe 0x24c44f802b0dd2)))) (q (q (q (w 0x2c0c2e0402b863a 0x14ae22d89d707ef 0x228c2678c971615 0x227c0c788b109a6) (w 0x52464945b38126 0x307c2c58b750ade 0x2e0c56787790b9e 0xecc57d8511108a)) (q (w 0x31ec2d988a9114e 0x1f6445684d9099e 0x228c26e8823172a 0xac0c788b109a6) (w 0x1f642308093113e 0xac049889f172a 0x2dd40418bcc8767 0xecc5a88c1f0b67))) (q (q (w 0x134c45184dd1046 0xac0c784cf1162 0x1f621d9c093113e 0xecc049889f08c2) (w 0x125a1d9c02b172a 0x313425f46c588de 0x111422383ef07ae 0x111c23783d48dd3)) (q (w 0x228c5cc85b31142 0x24c44f802b115a 0x12cc24a88a087ab 0x111c37483c307ae) (w 0x22822d9cbc10e72 0x4845cd818917ee 0x6843ff80d30c16 0x1cfc03e889b108a))))) (q (q (q (q (w 0x19ec4f485b300c6 0xecc28184cf137a 0xac0c784d51046 0x185a2d9c093113e) (w 0x16cc1ea460b8646 0xac5f288ad1146 0xf56049889f08c2 0x2fdc1ce81430325)) (q (w 0xf545f245b381b2 0x8745ee43d58056 0x5c410ec0a3013e 0x1252374cae500b6) (w 0x874324470588de 0x87622284190836 0x2e9c45084a7115d 0x191c0c485f717ee))) (q (q (w 0x226c422837f0272 0x874031873f00fa 0x2bdc0ed87ff1132 0x13544118195099e) (w 0x227c01583b3031e 0x11844de867b0126 0xf54049889f1146 0x170a1eac02b17ca)) (q (w 0x2df22e1c3d708c2 0xf0c1ed8a450b66 0x76c0ca84470dd2 0x1ffc2e188a11792) (w 0x133c1d9802b15ee 0x76e049889f031e 0xdfc324842702e9 0x1cfc5ba889b01a6)))) (q (q (q (w 0x65457b87ff03b6 0x135441184610056 0x227c0c784cf0766 0x1cfc05241db8126) (w 0xcc2df889b04e2 0x32dc3c6858b06fe 0x6444ca86430c8e 0x11840ed8af70ffe)) (q (w 0x208c2818195099e 0x227c015818f09aa 0x2f941d988ab0126 0x646451802b07aa) (w 0x64423181950439 0xecc45184d51046 0x24c44f818f099e 0xcb430541db8056))) (q (q (w 0xdfc14e8647076e 0x227c0ed873f1136 0x208c0ca84cf0126 0x1ffc0c788a309aa) (w 0x64401583b315ee 0x133c4d4834e83b7 0x1f6423181db1146 0x24c44f8191172a)) (q (w 0x63e1d9818f0056 0x63c049836b113d 0x1034522418f8766 0x227c230818e8323) (w 0xae0158be50126 0x29c2049c5f91415 0x27dc1a1418f932a 0x15843138ca483b7)))))) (q (q (q (q (q (w 0x152c30a8646843b 0x17442d482991812 0x19121a7c21d0b92 0x189c2a5836b8846) (w 0x30bc31643b38ac2 0xecc2e4863d0b52 0x22bc331889b069e 0x22c432f88ab0cb6)) (q (w 0x2ccc2a5434f8caa 0x107410e85a70c92 0x196c45786631136 0x1954458865f1156) (w 0x189c321434f869e 0x152e38f877e87ab 0xd0a015c34f0055 0xf542e4434f8cfa))) (q (q (w 0xecc10e43d58b4e 0x18143018c48843b 0x16ce09784ba8767 0x2cb22e1c4d31865) (w 0x10fc266460b89ba 0x232231ec47f094a 0x14642c446e9862e 0xf6426184488e7f)) (q (w 0xf644e344c395da 0x19e633c8ade8e87 0x1dae09881350ce5 0x1e5618983630759) (w 0xd8c1d682d50c71 0xd6c5468cce8f4f 0x4cc09b86708f6f 0x1f6626a8b008f83)))) (q (q (q (w 0x260a3ffc465146d 0x3443448238802 0x99c3ab4863801e 0x9a42e74757804e) (w 0x218e00488629133 0x225a452c39b108d 0x21422448a78736 0x22be20f85849153)) (q (w 0x211a458c03f13d9 0x31c2624993914e 0xaec2f949a98996 0x27b61c086468be7) (w 0x22d44fbc38f108d 0x29960f9853c946f 0x199a538c35b0125 0x198c4de46678b16))) (q (q (w 0x5c405c81749573 0x2b3e10c82008173 0x2b4643489cd16cd 0x2bde15c86110bdd) (w 0x293a57cc2570b9d 0xffc54f4afb9576 0x29a45274b019392 0x2e6c1eb84490096)) (q (w 0x2072581ca9f148e 0x29a42244b0f835a 0x29a654f8a4707b2 0x293a596c461153d) (w 0x2a42599c4c7017e 0xd0c2fb89a10f72 0x161428e82250be2 0x111403f8ab29523))))) (q (q (q (q (w 0x111a596cb2d153e 0x150a5abc3d900f6 0xffc5964b7383d2 0x2cca596c9c9153e) (w 0x272454f8a471772 0x107402584c69667 0x2dd620684410892 0x11045ba841d1665)) (q (w 0x2a7c52384a507fe 0x14345694b339392 0x13144e4450d88b6 0x143444c885a96eb) (w 0x19340ab884906c2 0x10742678abd10c2 0x2724271881d035a 0x108c2668b2d0fa6))) (q (q (w 0x2dd420e8445011e 0xf645278b2d1392 0x23e54f8a471666 0x272244ccabb0889) (w 0x10745724b33899a 0x28f40478a9f1666 0xffc4e48a9f011e 0x1782047ca9f1392)) (q (w 0x29ac2dd4a3d8556 0x217c54185470bbe 0x100c44c4a6b8c9a 0x14a41ec8a4f13aa) (w 0x291c4e4808f08fe 0x321c4e44899953e 0x226422f89d5953e 0x13742864899953e)))) (q (q (q (w 0x534424881d06c2 0x2aac52781b102b2 0x107426584a714d2 0x1f4c54f864d07fe) (w 0x272423f8861165a 0x29ac4ea885b148e 0x163459687d308b6 0x226442d8abd10c2)) (q (w 0x272423e885d149a 0x12740478467148e 0x31da047ca47011e 0x291c1ec8a4f083e) (w 0x6c65508a9f0afe 0x15fc0d8841f1611 0x291c23f847d0a3a 0x6c655089c9153e))) (q (q (w 0x14364d9841d1611 0x272454f841d1365 0x320c548857e9133 0x55c062884906c2) (w 0x207444c8ae5149e 0x2ee4266812109c6 0x23c55081b11366 0x272454f8a4710c2)) (q (w 0x29a457d408f8a52 0x272423f8a9f0892 0x80413741b1948e 0x22661c281e104ae) (w 0x19241cb838d0c2a 0x2b9420f864318b2 0x12c0ac814d1566 0x293c27084cb00a2))))))) (q (q (q (q (q (q (w 0x14a454f81b107b2 0x291c23e847f011e 0x272454f83ff1392 0x272458084c48363) (w 0x272404781b109c2 0x293c23f84c6811f 0x27cc4e48027083a 0x2a7c52383d70892)) (q (w 0x23c42b8b011606 0x29a423f8a4e8363 0x6c42a1851f0a1a 0x2c0c56e8a9f07ae) (w 0x2724580808f10ae 0x2c042248abb148e 0x23c42b8a4707ae 0xa1452a408f953e))) (q (q (w 0x13cc04741b183c2 0x143654683ae811f 0x19363268309156d 0x132a4e4c0c103a9) (w 0xb8c16149d5883a 0x18da523c5f50bda 0x11f42fa4a4d8b22 0x17b417185f4949f)) (q (w 0xb0c2fa4a6988fa 0x333a535c47d14d2 0x23a33cc27b0cf2 0x8640fe4a8d8736) (w 0xeba29dc53b0a86 0x2b12548c3590356 0x2b2c2bf4a9f951a 0x2a3444f4aa18b12)))) (q (q (q (w 0x20c0474aab89e2 0x2ace1eb85428107 0x2aac04180ff140d 0x20c5554ab7811e) (w 0x54431e8a068107 0x23c5558a9f0106 0x129c3ae4083956e 0x18f6184830b0ffa)) (q (w 0x1cb431e81af1551 0x21b43ac81d714d6 0x130c44f463d90d2 0xe642788a8d0c7a) (w 0x54c0a28121072a 0xe3c5738a9f0326 0x14ca1cac08f0106 0xe54450463d8786))) (q (q (w 0x22821cac4ef151a 0x11123acc4ef151a 0x128c26647fd93aa 0x40c522840d02a6) (w 0x23c1ca8759113e 0x20c2788a9f151a 0x54465e8192872b 0x2a340478083072a)) (q (w 0x14ea041c4ef153e 0x119c2f2439587ae 0x2a345798ac48947 0xdac323489f811e) (w 0x1b8637085e286d7 0x2a7a503c2ab0bc5 0x23c0c5889f0986 0x2edc1e8418b8106))))) (q (q (q (q (w 0x1e642f143d18772 0x227e15582f68987 0x299c3fe847f0321 0x2a3427687431146) (w 0x26dc571418b8316 0x12744e3419187ae 0xefc2908a7c9147 0x29161eb8540936f)) (q (w 0x62e546818b15f9 0x2a36252802907c1 0x2a7e01380290a85 0x20c047818d0315) (w 0x112c5eb40838eb2 0x62e2ad853c811f 0x636151835d067d 0x33609480cd02c9))) (q (q (w 0xb0a094c5110bc1 0x105c16f85870692 0x3242d086430c8a 0xd2630785ef0bda) (w 0xd762c084190b11 0x23cc4b080691631 0x24643f788dd10b6 0x1d144b988608b0f)) (q (w 0x1d66330845504f6 0x1f8c48f827b0f6d 0x212422a87448f6f 0x2e923a2c8d10fba) (w 0x12aa4b9c8f90ca6 0x8ec0fc854307ba 0xd2c16181e503a6 0x12741ef4aa98192)))) (q (q (q (w 0x1411b8c770a76 0x1f943d587da9557 0x25cc3db87590fa6 0x6542c389fd0e8a) (w 0x8941508aa9023e 0xb41e182e105ba 0x2845d983dd02be 0x48454f82610046)) (q (w 0x150c3e684cb02b6 0x8ec1cd81d303f2 0x3241a582c303ca 0x158c555823b071a) (w 0x107c20c84270b3a 0xb0c0f281e30846 0x1514064835d0696 0x173c2a1856285c3))) (q (q (w 0x8ec24e826104d6 0x101420484150642 0x79431682e10afe 0xd2c16182dd03c6) (w 0x17b4064834906ba 0x11441b242dd8bde 0x3bc24b42e18cbe 0x212c0d287de8697)) (q (w 0x216c091883886cb 0x1374283449d91ba 0x1d162cf85808b0f 0x10da3acc0ef1655) (w 0x197c5b547b788a2 0x32ac265832092e7 0x193a4fec05500a2 0x21b2554c35b1592)))))) (q (q (q (q (q (w 0x2312555c00d0012 0x3c5554ab78b9e 0x2400686ec9557 0x3c4384abb801e) (w 0x174255ec009001a 0x188a562c5cb083e 0x14642a14ac98f5e 0x23bc1e588e89597)) (q (w 0x2bce28c853c95cf 0x6c257dc3c30a85 0x168c2c04afd8b52 0x116c48c4b01845e) (w 0x135441f4b0388a6 0x13544134b2d89a6 0x2dae2cd85ca9667 0x2b6a5bac3f10869))) (q (q (w 0x137449e4b7d8902 0x1912596cb2d1062 0xf2c45c4b898c1e 0x2e6628888c0972b) (w 0x302a06bc0d7023d 0x163442c4b9d8bee 0x2e862118646973f 0x2aea5d3c2551575)) (q (w 0x1d125d6c289050a 0x5342654745845e 0x1d403d86ec976f 0x2ee6228850880f7) (w 0x2aea5e1c5470b79 0x2a9a5e3c2950536 0x19225e4c59b18ae 0x156c2e54bcd883a)))) (q (q (q (w 0x2be62d48af897af 0x112c0418663133d 0xe0c40e87d30356 0x16a45e6837d1096) (w 0xdc432241ab88ca 0x29842f243718c2a 0x2ec63318bb097bb 0x15de2bb842306e1)) (q (w 0x2a3e20e8561151d 0x10745478b1f0c59 0x2eb44224a8f8ac2 0x27a4634850a963f) (w 0x172a5d6c0830dee 0x6bc5d683af04e2 0x19241a98375103a 0x2a3c2b086630b4e))) (q (q (w 0x2a3c1c4884a951f 0x19122bbc5771576 0x189c6564a8f8b36 0x212c54287d8975b) (w 0x20742d3864506f2 0x1384273841d10a6 0x189c55d8083175a 0x15de2bb88490ac2)) (q (w 0x1f662bb841d1619 0x15dc58f85a70b95 0x2c3630a8642950b 0x185432382e50c59) (w 0x15de2bb87d9150a 0x21123ecc3f10979 0x163459f4a85845e 0x20c2e14b1f8ca6))))) (q (q (q (q (w 0x2cfe1cb88448b87 0x25b25f0c4d310a5 0x13dc3e48be38e3a 0xd1c651885307de) (w 0x217c5f586590b42 0x2c5504be58a32 0x2aec0fa81f30586 0x17b42fa86110472)) (q (w 0x27f437641f58a32 0x21124fec0c90bd6 0x17bc3088abb03e6 0x14641ae81f513fa) (w 0x16962008ca30b4a 0x27f62f689fd0bdd 0x27f431385a50a79 0xd741ed83d70a32))) (q (q (w 0x157c29e45a58a32 0x135c3dd863493fb 0x214c4f88173103a 0x119c4288483018e) (w 0x1eee63b86ec89af 0x17dc30c82e909ad 0x1eec24180bd0642 0x107c2d0886117d6)) (q (w 0x19642c58423084e 0x10f4200885b1946 0x211205ec85f0a32 0x1eee2c484d7846e) (w 0x7841178567170d 0xf6c2d280bc97cf 0x2f9205ec3c307ae 0x216c05e884f0786)))) (q (q (q (w 0x8ec0f9853d0aba 0x169602a85191576 0x94c5a4864917d5 0x146406482bb0b4a) (w 0x95c55d45a58af6 0x2f962ae86490b9e 0x159c0f083970475 0xc8430982c317ca)) (q (w 0x2d2420a87cd17d6 0x1bb41ee8bd90af6 0x146405e80550b4a 0x1f365428aba8b4b) (w 0x8d22d2c4050b49 0x121211ac5a50666 0x1bb22d2c3df000e 0x1692542c3dd0902))) (q (q (w 0x17d45428be5880a 0x2f428c8055046a 0x120c20886ec846b 0x146411a835c97d3) (w 0x1eee28c87bb046b 0x2a145f6c5a117d5 0x2fbe11a8ca30a32 0x2fbc28c85a517d9)) (q (w 0x8d465180bd0f76 0x1f4c22a8ad48b4b 0x196410f84670142 0x168442d856717d6) (w 0x8c65a8427083e 0x2f641ef8545153e 0x213c1e1885102be 0x328c2c5885f017a))))))))) (q (q (q (q (q (q (q (q (w 0x11562d28519046a 0x115456e805117dd 0x146411a85890b4a 0x328c2af8ba6846b) (w 0x2a145f28bd906ba 0x8d430880bd0a32 0x14f401781f488ab 0x328c12a8abb0abe)) (q (w 0x8ea0fac2350a32 0x14f401781f30472 0x8d428c8abb0abe 0x207441087208473) (w 0x31405d817312da 0xa8442783c30dda 0x1c59f82c28b4b 0x94c11888490b4a))) (q (q (w 0x214c1a8885b0472 0x105420b84190836 0xd740fa83ef080a 0x17d411a8611017a) (w 0x7d643084550a32 0x8c62f782b705b9 0x2f9455042398a32 0x17bc06482c3072e)) (q (w 0xb7222ac5190bda 0x2a1411c8455057a 0x14640fa85ed0bde 0x28aa05ec235017a) (w 0x2f6c55d85a313b2 0x183c1a485ef056e 0x14641ae41f58a32 0x8d40fa80bd09ae)))) (q (q (q (w 0x7d62ce8566817b 0x2aec15b85ef0c22 0x8dc1198ca30a76 0x150c10c800500aa) (w 0x8ce05e89890a32 0x8ec06481f90dd9 0x184457b85ed0bde 0x1bb40fc823a846b)) (q (w 0x17b42f780c90572 0x2aec11a81f48473 0x14642a1821904aa 0x7d611980bd1312) (w 0x1d0215bc4d30971 0x214c4f882b7111a 0x7e43768be90902 0x21842338651108a))) (q (q (w 0x217c2fb861317d6 0x150c0f282350472 0x2f44c485450a32 0x7d465183ef0466) (w 0x8ce267864883eb 0x1f320d5c1ab0b9d 0x14642a1821903ea 0x14641ae80bd1312)) (q (w 0x7d60298160817b 0x2ff210cc40b0889 0x8d60d986630612 0x8e628889ad0f91) (w 0xb8c2f580c9058d 0xae63c685ba856f 0x1e4215ec0bd10b9 0x1c5a163c66104f6))))) (q (q (q (q (w 0xf1451642dd8d7e 0x1f4a22ac5230772 0x22e226bc1a7036a 0x218a29dc8c508a2) (w 0x22ba2d2c291052e 0xe3444b46bf882a 0x1e4620f8bcc8e83 0xd923ddc49f1801)) (q (w 0x1f403d436589ae 0x1f632b8cce80f7 0x2b7a3e2c4f90f89 0x3c42147cd8ca6) (w 0x210e32888849043 0xd2a422c65315a5 0x13d4362434b89fa 0x221627b8b428d8b))) (q (q (w 0x1b723ebc4f70fad 0x13bc66346dd89fe 0x13e627c89c289df 0x327a3cac6510f29) (w 0x13cc55c488d89fa 0xb8627882e09313 0x2ee24d6c1cf136d 0x198c63649b78cbe)) (q (w 0x27661de8c729387 0x308a516c5271995 0x198433c4a858cbe 0x11561e584548cf3) (w 0x2c6a4d8c6591361 0x13dc3be4a9f8ca2 0x28a632f8a288efb 0x1e9a55cc5251891)))) (q (q (q (w 0x14941d947a78cae 0x266e291899a8767 0x2eea3b4c65b0ed1 0x197c5ae4ad389fa) (w 0x13be32a84ee95ab 0x1eda27ac4f50e09 0x13c44db470589e2 0x26de2788a288f6f)) (q (w 0x278a514c4f71641 0x195c62f49e38caa 0x2aa632b8aa895bb 0x27ba56fc66318f9) (w 0xd644bc49ef8cc6 0x19ac342806e95ef 0x2c6e0128c5c8d0b 0x14ba590c4cf0991))) (q (q (w 0x102c3fe4b3f8a22 0xbc29c8ace9687 0x1a8c36d8318805f 0x15fc02a823a8633) (w 0xba431646db8b02 0x34007875c96bb 0xf7c2a14ba78012 0x2eee1f884be9773)) (q (w 0x17225ecc3f10ae9 0x1ebc3124bdb884e 0x6ae2d481aa8f5f 0xc7a5f2c46f0bbd) (w 0x3c0eb4be98c2e 0x7425f6c009001a 0x90c35c4bef801e 0x1bae35386ea97e7)))))) (q (q (q (q (q (w 0x17b21dac08b0769 0x53c2654bf788fa 0x300630b864497ff 0x2c82601c7990bc1) (w 0x2e3c4214b2188ce 0x2e7431c48438ca2 0x2f043dc8b9d8976 0x213a603c9bd132a)) (q (w 0xf2c5e94c0b8796 0x217405e885897a7 0x305615582f8817b 0xd12594cb290c8d) (w 0x131409084670dc2 0x243af46e18996 0x74a60bc00f001a 0x21d260dc00f0012))) (q (q (w 0x21d6007800d0012 0x3076316863f0b95 0x1584611c7910ba1 0x2f342e74c278532) (w 0x308a619c5a7185f 0x18b210ec38d043a 0x20c22e2c6450b8a 0x171410e4c238246)) (q (w 0x2e1e2ad8b868b8b 0x309c1c68bb50b89 0x302210ec21d0526 0xde41be85c5871a) (w 0x183c3164bb5843a 0x308e09c8c229813 0x2ed414c85611839 0x16a42e2421d843a)))) (q (q (q (w 0xa6610e832b064a 0x87419583250b89 0x172c314831e864b 0xc941be8293043a) (w 0x37c405421d8532 0x196c4cf429981de 0x4bc09c881c864b 0x200407088ba8b8b)) (q (w 0x3400840e18532 0xa6623185d08023 0x1a72314c47d14cd 0x194c3e444ff89fe) (w 0x2ed607782fa8d3b 0x3076184819f0759 0xcfc1a080410111 0x81c16a81dc984f))) (q (q (w 0x11bc5034c398a4e 0x20bc2728646940f 0xb0a61fc92f1242 0xc2c5fe4c458016) (w 0x311e1e5843897fb 0x2d9645d80e116c9 0x270a624c4cf02e1 0x136438a4c4b8df2)) (q (w 0x2ef61b18bbc989b 0x32fa62bc7c30f51 0x1cd64ca87b90e6a 0xeb426c82d51459) (w 0x31762c688450c6e 0x2c7462fc4d90e0d 0x2b5462e83630f86 0x2654377878d0f72))))) (q (q (q (q (w 0x315c3044c5d8b1a 0x17dc1164c5785aa 0x31862088588845b 0x2f7a634c20503e1) (w 0x28741d64bdf83f2 0x31be00e81f098db 0x31c618683050ce9 0x31ce2de861d0c6d)) (q (w 0x1f9463bc07f0431 0x112c228845b121e 0x31ee031844698f3 0x31f633686af03e1) (w 0x13744908b51105d 0x15c263fc4cf09a6 0x134c2844c87957e 0x327620589a8992b))) (q (q (w 0x2eca64fcbb313cd 0x27a42834bb38816 0x134c09c83430dc6 0x69c279835b0cae) (w 0x329609a86649943 0x9e415483430cda 0x2b74554867d04ea 0x21dc49188fd0c9e)) (q (w 0x69c279835b0cae 0x32de32b818e9967 0x24a265ec55b0c59 0x24b450e8a55196e) (w 0x295649281e311d2 0x18b42b1831d0b9d 0x195c27981a714aa 0x2aa218ec1e311d2)))) (q (q (q (w 0x27422b1c8e909e6 0x69c279835b0cae 0xc04130831c94ab 0x14642bc88e914aa) (w 0x267a18ec9270bde 0x3284494892118f2 0xc0450e862d0ac2 0x195c18e887914aa)) (q (w 0x13cc493822f044a 0x282a18ec8e9034e 0x69c1ad892d143a 0x7cc4fe457991d2) (w 0x29f2505c51913fb 0x61c126813500da 0xaa417886370686 0x2b7433d87b90cfa))) (q (q (w 0x26244ca864f1552 0x21dc49188fd121e 0x69c279835b0cae 0x32cc4944cb78606) (w 0x864544845f0026 0x248465b840b04da 0x89452a83031942 0x21e41018a0b124e)) (q (w 0xc742fb85790c22 0x249c11788e91176 0x32663528c98863b 0xc7449582ab0ac5) (w 0xc7642882251176 0xd6c32b8a1d13a1 0x158e47481a709e6 0x14a44948a351589))))))) (q (q (q (q (q (q (w 0x1634643869c946b 0x12ac19388789943 0x28d465e8289050a 0x13cc2b18ca11252) (w 0xd3c3274563844a 0x143c2b18850869f 0xc742f785690a36 0x117c2e7456391a6)) (q (w 0x24a41838cb70b16 0x9c462e83ad0c6e 0x265456e86ef0f72 0x21dc49188fd124a) (w 0x69c279835b0cae 0xa2414288789967 0x32cc5c68929146a 0x13cc2bc861b0c22))) (q (q (w 0x23a41ad86571176 0x21442fb85d5044a 0xc762b188d3063a 0x158e27981a713a1) (w 0x8942bcc0831551 0x22ec18e892b0556 0x327a18ec8d311d2 0x133c63f84cb029a)) (q (w 0x214251ac4d31242 0x2e3632b835b0ac6 0x161263fca1d0ac5 0x32de2ce8c9f8802) (w 0x1e8c2c284051241 0x330e428859d034e 0x267c3d18c791241 0x24a432b8083034e)))) (q (q (q (w 0x23a449388511986 0x1674202858498f3 0x214452a88e89987 0x1a9435d8c2694ab) (w 0x69c33e8add0482 0x248c041864f1552 0x1aee1ad865710ee 0x267a613c2690889)) (q (w 0x1b0c62f827f08b2 0x18e462e86a50cea 0x32cc3dc8add044e 0x23f40418995034e) (w 0xd6c32b88771246 0xc0c2f785f7124a 0x146c5c6830b060e 0x17542b488e91176))) (q (q (w 0x10641a84cb390a2 0x28d626e882f146a 0x28d4662c44b10c9 0x21924f7c1a713de) (w 0x174414787e508a6 0x219251accc50ab6 0x28d651a892908a2 0x18dc26c87a90c11)) (q (w 0x24a42c687350f86 0x1ee451a890f13de 0x26244ca8add13d2 0xd6c32b88771246) (w 0x1cd60d380830baa 0x2e3450e83030616 0x214447488bb1966 0x1cac23b49ef98f2))))) (q (q (q (q (w 0x17842f286a70bfe 0x1e6411381310272 0x195c5c18aa91746 0x5e41d64a3586b6) (w 0x26545d18bab0dde 0xbf400c8a58971b 0x89c09889ad01d6 0x28d40d386d90452)) (q (w 0x20c3278aa91746 0xd6c32b88771246 0xc1c1818a358556 0x31e44f7892b14aa) (w 0x234c47488bb063a 0x4e45d1431d90a2 0x27be428892113e2 0xc7263cc4850be9))) (q (q (w 0x28c45ce431d8736 0x116c64a4b9d9442 0xe3418e4c958ca6 0x32ce0a4808c863b) (w 0x161a663c5191969 0x48c1a086e313d2 0x332e041864e8b0f 0x333e1d78ccd8df2)) (q (w 0x2962668c0eb0cc9 0x19b433280eb00ce 0x158c13b82730606 0x334e1ad865715ba) (w 0x7a466ac22504dd 0xcfc66dc06319b3 0x1b444d0818705ea 0x9fa17ac6ef0d2e)))) (q (q (q (w 0x1cd4361892518ba 0x4d435d86a519a6 0xc2c18383030262 0x158c5d18241143a) (w 0x248c47e8add1552 0xd6c32b88bb10ee 0xa8427985d511d2 0x69c4698851063a)) (q (w 0x1aea13fc85111d2 0x29541838303146a 0x22ec428827f1256 0x234c474831d0542) (w 0xd842c3427f8736 0x1b5218ec65509e6 0x1954279813909a6 0x9fe1c6827e8b0f))) (q (q (w 0x1aee1c0838310f1 0x320239ac55d16d5 0x2ff44964a358b52 0x1aec10f821b1812) (w 0x29561388663125e 0x2aa63078ba11711 0x24b450e85f714fd 0x29fe5bc86430b96)) (q (w 0x2e86474866118fd 0x24bc62ec60f18fd 0x234c417835904fe 0x31b263fc8e90cc2) (w 0x193c32386f90c1e 0x31b647486630106 0x146c2cd80e3154d 0x30243078a270ab6)))))) (q (q (q (q (q (w 0x2952071c301143a 0x26344964a558106 0x295432385f70c1e 0x26144bd892109ca) (w 0xec437786f30d2e 0x9c4184892f0cc6 0x183c4cc892c931b 0x335252ac0830bee)) (q (w 0x132c4904c8180c6 0x2742669c1210272 0xd4c66ec0830cc6 0x168428d4cdf91d2) (w 0x30245bc8ce18abe 0x337c1808a1d144e 0x198c5aa4cdf8d76 0x24842f8813908ce))) (q (q (w 0x337c26784e50c82 0x2662320c85111d2 0x24b450e80830cba 0x23a432385f70c1e) (w 0x119c62e85f096ab 0x4e44f88b470976 0x23a433188511242 0x19042738b5493e3)) (q (w 0x190613f892f11a6 0x263645d898d10a1 0x20c4bcc66312f1 0x20bc4748359168f) (w 0x19041388b5591a6 0x20c07189d098bb 0x243a071c8e90cc6 0x151417084191306)))) (q (q (q (w 0x2e8413d8c090fca 0x2d5417280e31252 0x190c2c5825d070a 0x20bc474835918da) (w 0x38e469827f125e 0x24a41d6898714fd 0x183c63f863f143a 0xd64636866301c6)) (q (w 0x9fc497882f11d2 0x21443208c5d11a6 0xd6427089f081c7 0x24bc07184cf11d2) (w 0x234c320882f04fe 0x1836246860c81c7 0x199231fc6af0cd9 0x2e9407280eb007a))) (q (q (w 0x190609c897b09f2 0x24a43f2845b058d 0x96443c8289050e 0x30fc30a86490b16) (w 0xec4183866d0c82 0x2ff433d86f9125a 0x20c33189890c9e 0x24bc43b892311fa)) (q (w 0x58c45d892b0556 0xd541ab835304e2 0x25e442882c791d2 0x1abe04188e904e2) (w 0xaac5d1841919a5 0x190c33188bb1256 0x48464847e591d2 0x27bc5c18ba30f32))))) (q (q (q (q (w 0x23a43f285f70cc6 0x22ec49582ab10a2 0x9fc497808311a6 0x9bc0f482f68fcb) (w 0x19b40318225060e 0x4e432084f9174a 0x193c36c89bd0cf6 0x7a4183889e8c83)) (q (w 0x18c01e826f135a 0x61407280eb044a 0x132409086a1174a 0x178c23386411242) (w 0x1e6433d86d90bc2 0x23f45c189bd0c9e 0x24ac15588771246 0xd5432385f70cc6))) (q (q (w 0x1abc3f2835306ae 0x24bc45d88d30106 0x38c42888e904fe 0x1abe0418b828c83) (w 0x48c487c3410dbe 0x22ec49582ab10a2 0x198c4bcc8e906b2 0x38c4748641105e)) (q (w 0x333c474464191a6 0xb8c32349ad84e2 0xa2443c89ef85be 0x26b43308929050a) (w 0x2e3243cc8e9125e 0x23a445d88d3143a 0x33842f649ad8542 0xb0c19780c91812)))) (q (q (q (w 0x2de432383810d76 0x20c3f289ad0c1e 0x9fc3208851125e 0x273c66d833c8d77) (w 0x1a5c36889a1030a 0x28741d68a790dde 0x48c47488bb125a 0x191c12e87968fcb)) (q (w 0x25e43f2860f16f2 0x214449786bb105e 0x9fc32088790542 0x1aee474866311a6) (w 0xb8c0b984270c95 0xb2416280c50176 0x2ec2138172858b 0x17a415b8a47018a))) (q (q (w 0x20bc16286470c92 0x190435d835306b2 0x23a413f892f11a6 0xaac071892a82e7) (w 0x38e45d88d30542 0x3841388ab50751 0x22ec405830910a2 0xc2417a8c1c856f)) (q (w 0x202c45d80e10c9a 0xade42882b70cc6 0x2144070898d058d 0xadc1ac882f1016) (w 0x197452a42c591d2 0x24bc323860f125a 0xd4c45d880b0612 0x38c0b988e9056e)))))))) (q (q (q (q (q (q (q (w 0x2d92163c8d304fe 0x7e413742c9989e 0x14440318225124a 0x249c0c0834513ce) (w 0x103420581210292 0x24840af84c9098a 0x119c164885112f6 0x191c2fb85e10bc6)) (q (w 0x1b7c3cc897b1242 0x305436b86d30cf6 0x20bc16282c71256 0xc2415b835306b2) (w 0x234c0b9880b01c2 0x23a413f892f1176 0x268a0afc0e310a2 0x139449081390cc6))) (q (q (w 0x5ce26788510106 0x19920c0c12314ed 0x61407280eb0072 0x92c3368123169a) (w 0x1b8c349867b02ce 0xeb418383030682 0x21dc49188fd075e 0x48c26788e91176)) (q (w 0x5cc41781810cc6 0xe6041885111d2 0xe41ac84e7105d 0x234c071815f11d2) (w 0x21440d3827f125e 0x17dc553403991d2 0x57e307864681c7 0x2b0a01cc39b0071)))) (q (q (q (w 0x11120b3c6ef1342 0x19f45614173883a 0xe3401c41818eb6 0x14cc1f385588073) (w 0x4c4652424b8a5e 0x334215bc66d04ff 0xe445042c581ca 0x178430685e48073)) (q (w 0x1aac3d48513058f 0xd22164c66d0cea 0x17f42f042e38a32 0xbd63b081dd0a26) (w 0x155a1d4c0c90585 0x93c2df85bd07d2 0x166c2e745578492 0x134c09c8b9c8ab3))) (q (q (w 0x22841cb80388bc7 0x2a6c02887fc8c1b 0x283c2f146418b12 0x9642c245e38272) (w 0x16ac2e7464d84a2 0x113421a45ab88ca 0x1c5c38383fd078e 0x1a4e28885e4886b)) (q (w 0x1aae26783530c95 0x166235dc4e702bd 0x1dd412547979916 0x202e15f8b668fcb) (w 0x20be428839b1141 0x23aa428c117013d 0x21e647c88778f46 0xad2450c30b1049))))) (q (q (q (q (w 0x134c49d42b5967a 0x18cc31148bb92ce 0x502469c7ad075a 0x126a0a0c66b0d1a) (w 0xad2335c3b9077a 0xec215ac1cd0166 0x249e183868d84ee 0x24b60778b630e35)) (q (w 0xdb616786eb06d9 0x2f5a375c3030cd9 0x2312497c25d04ae 0x1fba4bcc8c10ab6) (w 0x263658187e308a2 0x15024d1c1251621 0x134c61449ad8abe 0x158414d85d093cf))) (q (q (w 0x1ba440049f188c6 0x2b5c40246e99516 0x3460d4a0f9516 0x29563078320943b) (w 0x13d253bc5a1193d 0x13544d14a798786 0x1fcc18587da9347 0x2a2e2a28cd694ff)) (q (w 0x1eda208c4110b09 0x263a1fbc45107ee 0x2f844304ab587e2 0x2c0e332878295af) (w 0x187a588c2a11745 0x274259ec5270a46 0x274642f88470616 0x248649080ef1179)))) (q (q (q (w 0x5c25aac4d30295 0x2ef462f4b6380be 0x24007801096cb 0x2d9e09c88b28023) (w 0x7d25b1c38316c5 0x17420fac4290172 0x1a240794b8d8aba 0x1a261f48a2c81e7)) (q (w 0x2e8a0fac1f502e1 0x6d43e84a2d8556 0x11342824b9d835e 0x12f461284ba9743) (w 0x198c18586249747 0x306e1e5853297c3 0x2462612c03d0ce1 0x5b2614c9170b1a))) (q (q (w 0x228441e4c3f883a 0x22e4185891c9143 0x218c1858ba6989f 0xcbc2af862c974f) (w 0xe0c1c08aaa98bb 0x31fe272864898db 0x34004800f0e99 0x32460d7882c9917)) (q (w 0x327e155846f0bc9 0x2bde33181af15ed 0x221c4a18907134d 0x97e02f825e934f) (w 0x32964ad84d31269 0x96e1c3825b02d9 0xd42668c13d0ce1 0x2fec2e54cd3882a)))))) (q (q (q (q (q (w 0x334609d8cd097f7 0x1bf218dc69f0635 0x66c414446b88d6 0x335e26a88288d3f) (w 0x221266dc5a706a1 0x94450e488589aa 0x22144134251843e 0x3c63c4cdf91b6)) (q (w 0xde45f64ce19042 0x6943e84ce386fa 0x208463c4ce58336 0x238c27c886098f3) (w 0x339458787d299cf 0x33960cd8b4c961f 0x33a640a81b311e5 0x33ae0d381a11009))) (q (q (w 0x33b60d381b30ff1 0x31e60078bed18f1 0x3c006800910f9 0x1cfc12a8ca290fb) (w 0x247c614863a8e7f 0x6f414883b69853 0x33be2058aa0837b 0x2f42410c821144d)) (q (w 0x166c36d4bd1891e 0x1b14509897a99e3 0x339e673893c99e7 0x24f20dec37b0379) (w 0x173a67ac8e30272 0xf5c4da4cf78832 0x340048bee99f3 0x2e5e1be8b9697df)))) (q (q (q (w 0xae2599cb3311a9 0x26c44db89950c62 0x27ca15cc4510a8e 0x115c5e84cfb99ee) (w 0xc9458e89b10f5a 0xf7a5e8c547132a 0x2022016c02d0942 0x116c3e643df88a2)) (q (w 0x1f360e985888943 0x20e23dac4050f69 0x24da3e8c7d108b6 0x72461c4cfd908a) (w 0xdd61ba8c6c9873 0x2dd2623c4fb188d 0x13cc6724b7589ee 0x2dc62788b7098db))) (q (q (w 0x32525e1c6591785 0x196c5d04c9589da 0x2fa60f28be89743 0x2fca35cc1cb0d71) (w 0x14946204bf38396 0x1d6627e87589883 0x2dba64cc5251931 0x14943cb44fd89fa)) (q (w 0x262e32d898a8f2f 0x14aa279c4f30da9 0x198c2b1452b8cbe 0xc760cd831c8ac7) (w 0x29ea0ecc1d90aad 0x19544f34557839a 0x268e27689a28dab 0x178a305c6550c15))))) (q (q (q (q (w 0x198464645e389da 0x279e32d8b708cc3 0x1f6253dc4f11741 0x197c1fb47d989ee) (w 0x2dbe32e8bfc87ef 0x16aa5b8c6531825 0x13b436a45ab852a 0x1b560cd89a289db)) (q (w 0x28d2305c1af0c15 0x13dc5d149a38706 0x178e32a85e289ef 0x2f4a21ac4f10869) (w 0x95450e44f189f6 0x28d6605885689f7 0x23825d0c66b11f9 0x841e847af8f5e))) (q (q (w 0x98c22243d18a5e 0x11f426242638b0a 0x2f4e26a893a9747 0xd725fec1a513ad) (w 0x11446234c0b83a6 0x33ac676884a9827 0x23340d98802988f 0x102c65589a88367)) (q (w 0x119c2678a80991b 0x47a540c4cd0996 0x3a672c0d30372 0x139c5b1816f0702) (w 0x212a675c0d30066 0x8dc630469f8d3e 0x5ae0dc816a98c3 0xaa66bccd711d5)))) (q (q (q (w 0x69c40e4ced872e 0x1a7e34f8cff835e 0x340647381a7109d 0x215a681c4e50991) (w 0x239a682c8ef034e 0x2eee47888eb1776 0x1bb643881a70dd9 0x30960ee80171849)) (q (w 0x20f2683c3570ce9 0x73c2f24d0989ca 0x1540264d0b839a 0x1562378692809b) (w 0x2fa2346c3150d19 0x1a4e6788a9d04a6 0x2a964ca86ef1549 0x1f2678cae711cd))) (q (q (w 0x117c2204d0d84e2 0xace12082b29a1f 0xaa688c3150d81 0x31c2fa4d138736) (w 0x69c55e4d15818a 0x34660a486ec9a2f 0x2e7441481ad0fbd 0x11ae239846a835b)) (q (w 0x178e36f835b0bc5 0x275620589d51611 0x2e7615f84810be9 0x121a68dc4070989) (w 0x9c2a04d1d8832 0x49c09586649a3f 0x4ae0eb8c0a824f 0x15fa543cc21150d))))))) (q (q (q (q (w 0x283c45a4c0b883e 0x308667e8934941f 0x257a4e8c08313a1 0x216267ec6510ca6) (w 0x3486429884f1452 0x348e04181390975 0x2112692c0690fe9 0x2b744754d2786b6)) (q (w 0x34ae0d388f09a53 0x1f8a696c1a711d5 0x23aa3f1c8e7036a 0x214a697c7e7036a) (w 0x34ac42c4d2d9a5a 0x34c6253881a9a57 0x3086475835b1841 0x11443dfcc3b0f7d))) (q (q (w 0x308604189371842 0x24444738d010b85 0x20c58e45c3923e 0x11443df88449877) (w 0x20c1ad81a710b6 0x1f144fa85048f7f 0x1efc479884b08a2 0x30ec695808307e2)) (q (w 0x2c4460347bf9842 0x20c68949f58106 0x307406f89769623 0xe3401549778106) (w 0x2b72610c083180f 0x114c3d84add8106 0x2b74473884b0fbe 0x173c1388d2906ca)))) (w 0x20c20e83650846 0xf63 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(21,1425502),(22,13826056343),(23,128106460790951),(28,117660227911766),(38,114363102224523),(42,111829881547431942942285874),(61,932325396946477086),(62,11806479192865622065184),(65,95),(67,864778549227216960),(68,1342130966025822218),(70,1058466323049865370),(71,113808983597131),(73,37783396492972694723559456),(92,8117414157133615882380),(94,1040418382992457758),(102,703177750965524787600633831443),(107,455616342022563348727372857480),(112,963870386016215063),(113,1139543212648267893),(121,118477903405421912725274630),(123,53199119357155448965939336),(130,120960977592403),(147,117570471193471488559898630),(148,13651113095330943262770),(149,129202415288454),(160,1825580289944514897476308764278790),(163,707150362641645626),(165,1134987379708313724),(174,981886983952629915),(175,1139547611231649980),(179,11843327642267988451354),(181,56825306493165181198278796),(185,121509928059022),(192,13023919262985399754778),(197,1121528813870399654),(198,11585118260682304167978),(199,4722911480553876996152),(200,127008023109774),(213,9335137965575863779358),(214,105563586428961),(216,9150670557827942441133),(217,864793393237540897),(222,869295894763380881),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,911232676960712175905661231149),(237,1562782060006162458),(238,14905419600110310195234),(239,99515601338502),(243,194621209362531),(247,1324087979945549830),(248,1324114368224616454),(250,39216688545572549826014866463673000076),(254,819750800968704134),(255,1035923583082487942),(256,1035927981128999046),(260,38690238436155800974491680),(267,38690090848692410603995168),(268,1058466322915647630),(270,139104932995265),(277,1751932143837470730),(278,133605830336563),(280,9187577560622870315189),(281,139104060145757),(282,423374102792110105),(284,38689869460746878073749542),(285,837765199746654346),(286,1053944578930204810),(293,891425031574052344718489354278),(296,128105185681579),(301,41875144472763757057525538908229812372),(303,71333560125763489681875089),(305,71335294263840300300902575),(319,117570471193471488694116358),(332,1085495067438088337),(344,11289668611578937106450),(345,2312442299146564760276648040136722),(346,282270278373146871828672757766),(347,16616688732437931716369072554770653190),(348,38690238458684245210284111),(350,1058472916629209118),(353,837769598330101906),(354,117570471175457090184601610),(355,921139219441970303187357696050),(356,4125806661722910743014263376384913609589063714),(365,126034796609696959604080660),(366,2711851),(368,508966138500735008),(369,9335174031210683621558),(378,549957784193497929607120731413282958934050),(396,2028399433919380983149711151349784),(397,2434136759790973803798492227059736),(398,562982392370028573),(399,1139544862318100653),(400,1099011914909565142),(402,66526762369056),(408,1116998273120780461),(419,139103993348315),(420,9335174031210683580598),(421,1540278906819895327),(423,4722789854223926640666),(424,1121528814205984976),(430,15772434602),(434,105563720646689),(437,16980541628),(438,2515266397298923009767857142906908),(440,1139547610761617589),(442,1139514620849135674),(458,69823804979453883109982342),(468,950361788171845811),(473,2535600817311215543840439949131810),(474,1040445326933483655),(480,129206508986510),(488,59485062437019639940397353020015837255),(489,132506722107595),(490,1139547611097432272),(495,927825093705998360),(502,846853145309238580850876645446),(505,1121528813870309583),(507,4169432585602442068000),(508,1486237360290619402),(509,1486246156383641610),(510,1486246157188947978),(520,1062978719373934731),(534,86441553801713007995387935),(538,67797402372312751034125638329254297610),(542,132506923581647),(554,36271648796553706618806312),(564,851282596369686674),(565,2332724718724998235238793394339846),(571,12470404365078758055954),(572,12470512451469814947858),(573,12470512453668838203410),(579,1089992070801309898),(590,8855274911783164182555),(592,13577366650333239312401),(593,1666447868322136114),(602,1139547611231641815),(609,1878064824006098994),(619,86871082803233),(629,827018908498869183998549639238),(630,68727262109756),(631,1585335794150318160),(632,465561775529117575924014466722377843097634),(633,38689020788883260604366870),(634,1540294300586926150),(635,57491443542417847953778846112267059206),(636,10551947470165694996494),(637,130304208887976),(638,3210048751038095417370),(639,23879015370781403396653070),(646,316932297315501115712523730970),(649,194620672491619),(650,194621209395299),(651,11806479192865622130736),(653,15705358563),(654,16242229475),(655,16242262243),(661,4169432586699873189905),(669,1080977172481056822),(677,2974031),(682,1058466873409249419),(683,2028404386284037923462673126735878),(684,1139543212648169648),(689,35738154893343),(690,1117025214578606288),(699,9335174030106943537182),(700,562985691509047338),(707,37782289530698984778358806),(714,1639371844329750572),(715,1639378441399517228),(716,1639378441600868396),(722,7121262966551994310710),(725,16174653585),(729,104575551798932480008347677),(737,623987673857923992202624065584),(738,711654509138894875),(753,126039482375444899868139551),(761,9003105606938620502163),(772,13724918087124272185396),(773,563001634830352413),(774,14362820694),(788,133605361377434),(798,1612398074918617126),(799,10884029392041627942946),(800,8670987648569691422859),(806,129206173704365),(807,28992077918),(816,4237577169922119083631047376055497164277121058),(818,14351864145614343323654),(819,132502963200081),(820,14499438098204019736582),(821,1540282755446235158),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,3449143),(828,309519165923712737481087778833),(829,3514655),(830,3547451),(831,8892389116448727556303),(834,193138594659002634868287946758),(835,3481873),(836,297140974715045566830726365236),(837,3514649),(838,96718788480624495413166097),(840,3318043),(841,626472622208528154501192302766),(842,3547421),(843,3383583),(846,233104854622302),(847,105563720744993),(848,4722789838828884672534),(849,14499591230488700059682),(850,14647165183078376472610),(851,14794739135668052885538),(852,1769969634775728194),(853,1139544861981777981),(854,3468402252761268617248),(855,3408000),(857,67963555842068352477073370509482319890),(859,3350823),(860,30225285546889652440727562),(861,1139547611231387805),(863,15772295338),(864,277328793864097631546246447120),(866,1540294300586926102),(867,3186995),(870,3350835),(871,3187015),(872,3383607),(874,576510782163099670),(876,3547447),(877,8707921672960638042284),(878,10551893412126692425745),(879,3416379),(880,544759813427198308464242081834),(882,2596381189803045151770248386699281),(884,1116992773347090489),(885,960671696029278924051612762146),(886,7084261373319203307553),(892,3547457),(893,3219787),(894,247613397955916365074981273606),(895,3252579),(896,1787984033285210178),(897,3252597),(898,1504264403250921486),(899,1837523629186285634),(900,3285329),(902,3318091),(903,3187019),(904,3318099),(905,7674759853358191853704),(906,1824012830304174146),(908,3383631),(909,10551929453568162258970),(910,3481935),(911,3514703),(915,1035908187906162790),(916,3187027),(918,1089951383434608754),(920,9150679567226556440774),(922,9335137998015349260457),(924,3514711),(926,3383643),(927,1094503917571096749),(928,12953501750),(929,118211392684167),(930,1085496717980590253),(931,307039356319764441765111152668),(933,4722888963654916227154),(934,1080944184179867760),(939,100067437764751),(940,26296202859679909463449614),(942,1116972981198831736),(943,1053922586415644778),(946,3383655),(948,4464634540575400001568),(949,123615100291544634567647238),(955,37783396492999086157127754),(956,3416427),(958,32342381650910976496230442),(965,27808651491856696322809878),(967,936862532081139847),(968,16980254908),(969,576504185093308433),(970,11806479223652350337056),(971,37480832969646964994277410),(972,3416435),(973,35063092006408789468790858),(977,8389353504),(979,114859759342597481028821024),(981,576508585757302815),(983,5030498134089692000425592370954272),(984,4888607949871474802586450868019259),(985,1117025214578606287),(986,1090000317608321238),(987,1585329197416046624),(989,14631461015),(990,1044962122311327951),(991,39881586497194622075508374291788455995),(992,122407096840658888262115334),(993,123616834470152191827386402),(994,12765561280205473407007),(995,1089992070801252439),(996,28455207006),(997,139104597410001),(998,8670987639219748421766),(1000,1080949682140225564),(1003,100949254004974105169363023),(1004,12765628834750780792858),(1009,927847086018904097),(1010,1010267275345448851108805279782),(1022,986402131404865678),(1023,139104395591825),(1029,1094498968963309715),(1040,76473745663672969002844328),(1041,129206509232273),(1047,14362001438),(1057,4612231017210527318076),(1058,14020088508102268911676),(1064,62870046267198069988769932),(1073,819754099772031030),(1074,193519415730207),(1076,819735405792378934),(1078,837749804301860922),(1080,864771402066083904),(1082,927840490828922958),(1083,981890280272166944),(1084,1135026965750218784),(1086,981883686357368922),(1088,96718788228419618752167965),(1090,12765628834200219279389),(1092,132505983910064),(1094,10551929453568162258958),(1096,1139547061341700304),(1098,1135006073687965820),(1100,313091682872998208164800610350533086134406),(1103,11437499272096421175334),(1104,9150404801458388541468),(1105,118211661652110),(1106,100067302621214),(1107,12215115830),(1108,932356186829086859),(1111,129206643671210),(1112,32039412249651836778307590),(1117,1135043460169924701),(1129,8357145077019869316715450512900128),(1159,576493741612089370),(1168,8043744286519219970071),(1171,96718788228417418722279441),(1174,26296202859679909463449626),(1175,1121528813870096557),(1204,1288059732078305294),(1205,1504246261309063238),(1206,1504264403250921542),(1207,196819561537603),(1208,196819561537571),(1209,1657386792527921231),(1210,2629919),(1211,316932297315483092517182980121),(1212,9187527987483609186358),(1213,10551947470165694996502),(1214,708176663915671796788658446358),(1215,139103993290962),(1216,113813010653326),(1217,113813010899089),(1218,3449209),(1219,3088705),(1220,28723126303),(1221,4464634535076902141984),(1222,131955220938833),(1223,1558314196654440474),(1224,8486484160886587252763),(1225,12214255646),(1226,27717009502),(1227,3088695),(1228,576527280542302264),(1229,299613227610234528381664591906),(1230,132506923425990),(1231,70375053066272),(1232,3383611),(1233,139104395567261),(1234,1080950781651853342),(1235,72539681625892216029675560),(1236,120960977551507),(1237,3481959),(1238,1121523314097201318),(1239,576527279736995896),(1240,544999334170386526),(1241,1058466873409683663),(1242,1117024664487215302),(1243,7584055375),(1244,3547423),(1245,1080983767806247005),(1246,28723642462),(1247,86441553801716306798895135),(1248,8855139778499468304443),(1249,1441187618913452057),(1250,10551947473466041819150),(1251,13893157006),(1252,98416425255046),(1253,15200662103973998108704),(1254,1094477525801844870),(1255,11437526296992653131814),(1256,614073271440088705760091176990),(1257,14020088512500382261301),(1258,1058466322848465050),(1259,1585329197549879313),(1260,34458075595187426402304018),(1261,2629947),(1262,37781330205429911647502367),(1263,1139543212648366288),(1264,1139547611231568050),(1265,37782916783059432370339869),(1266,1581086),(1267,1585333594590093344),(1268,3514721),(1269,2892097),(1270,1139544860908757149),(1271,139102986346675),(1272,1121528812259319953),(1273,1040449725382910154),(1274,601677549331022881359477039130),(1275,106115086336030),(1276,2580767),(1277,105565599572026),(1278,1121523315976298665),(1279,119859653386330),(1280,28186771550),(1281,120960977592474),(1282,139102919450778),(1283,111829918476942290041921591),(1284,132506990280849),(1285,9187573052624927580329),(1286,2629943),(1287,9150449851754151936057),(1288,3449175),(1289,2810143),(1290,28412966809682179250143254),(1291,3383639),(1292,2547999),(1293,2810191),(1294,98967590625448),(1295,4722758340022389440534),(1296,3416445),(1297,1747451636638875714),(1298,932350685579051038),(1299,1139547611231699122),(1300,4722848418613416312911),(1301,1094504467595583658),(1302,38689869402176441069002778),(1303,2892111),(1304,3416411),(1305,4722726814275510779936),(1306,8486430102296889712670),(1307,100059853537310),(1308,16644571265),(1309,1085494517078286505),(1310,13651113095330338922551),(1311,1134992872366907451),(1312,4612109392529710120989),(1313,13208413754460270542886),(1314,1044962121573064870),(1315,8966135548799832473746),(1316,8633787858466026315806),(1317,8929278060856559296542),(1318,114852675792886373519163437),(1319,1094498968963571890),(1320,1058470171138973869),(1321,132505111175335),(1322,9335174031210079535318),(1323,8486340030308973068315),(1324,4722789838828884639758),(1325,3481969),(1326,129206173802669),(1327,1040445877024571527),(1328,3449203),(1329,3383667),(1330,1044962122311000233),(1331,14698561690),(1332,1094498968963571893),(1333,73450582456316567458594962),(1334,3039543),(1335,968387732895285383),(1336,37783396492972694656450592),(1337,13355924648406880313355),(1338,113812742193233),(1339,139103993192618),(1340,1540340481685938263),(1341,1585333595462557769),(1342,2028404384168011861222355525255174),(1343,9150404794861318774800),(1344,542278793643060786316869632022),(1345,9298275992726473170974),(1346,13577366650333239771215),(1347,916142128071627735384957280306),(1348,8486466158039661658246),(1349,132502963167313),(1350,8486470663288824971407),(1351,1139544862318485692),(1352,96718788228419618215272465),(1353,13208413748962376736809),(1354,7600923318221502128187),(1355,129207784136843),(1356,1058466322848465038),(1357,129207784038539),(1358,1139543212648317098),(1359,563016481593081912),(1360,8670987639222433071242),(1361,139104060407925),(1362,626464155521392693809531781152),(1363,1139544862318485724),(1364,139104933011644),(1365,837768498281513018),(1366,7084261359569871495198),(1367,13651108582383788974135),(1368,139102919475402),(1369,1040455773166624934),(1370,12765709907790410670106),(1371,8707800051580771631158),(1372,2535581007851665260734022372622370),(1373,810742502202261534),(1374,864790096045736000),(1375,3481963),(1376,139104060407989),(1377,11585073225236054728730),(1378,16175136944),(1379,13355960682153647882282),(1380,38690090862203211298045984),(1381,1094503917571063974),(1382,132506722107441),(1383,1049465169229701254),(1384,601707171482019217629267410998),(1385,8296213655892576140887563882840074),(1386,1657386792527913033),(1387,1135026963468754974),(1388,12886204480),(1389,8486470663288824971398),(1390,562985691509030944),(1391,5050916748228279681007576045543456),(1392,3449191),(1393,1040449725315760270),(1394,114363102093451),(1395,8486466149785069477952),(1396,7084252354570109820987),(1397,12885426206),(1398,968389382498336903),(1399,8634112159971199967296),(1400,1914089222441615402),(1401,1094503917638443174),(1402,138555110105277),(1403,423374103060545565),(1404,1139543210836074669),(1405,127008760971335),(1406,9335169526511208620205),(1407,16913006721),(1408,1139539913509036205),(1409,13466420430076284846086),(1410,132506923630737),(1411,139103993290906),(1412,1058466322915647686),(1413,1089992070801309903),(1414,1139547610761887925),(1415,86871888756769),(1416,159),(1417,1117010919182352567),(1418,4722789871818260496410),(1419,2842911),(1420,2535533952831065964220534805897230),(1421,118211594018951),(1422,70375053164576),(1423,4612194984016132948048),(1424,120406858768467),(1425,68725584314442),(1426,1099011915513651410),(1427,1292566082363932698),(1428,139104597278893),(1429,232749654376493142173167042574),(1430,138553096110173),(1431,7505387856700126030729720984199195),(1432,819750800968704143),(1433,981886983817895994),(1434,13356005721448725102666),(1435,1121528813870252208),(1436,1044962120431968425),(1437,247615514129579594972783525894),(1438,206716776947813),(1439,13208386729564038815782),(1440,34458149440711615975153682),(1441,1058466322848104590),(1442,16175136989),(1443,35738154827808),(1444,1094504467595583709),(1445,4722726788434101485590),(1446,86441664356061815668711446),(1447,1040449725517127830),(1448,1094495670428213395),(1449,1562819445750726688),(1450,9297816614570505773147),(1451,968388282986668167),(1452,1139540462862180509),(1453,139103993348303),(1454,1121523863249158325),(1455,1139543761330290895),(1456,11584848044704326213661),(1457,76472675437228434505547921),(1458,2535548816574497813508442351271970),(1459,6863008500583537827867),(1460,1035948325181456591),(1461,1139543212648366256),(1462,576512435457097757),(1463,4464535439940503601184),(1464,4612194984015461744688),(1465,127008761233447),(1466,12322906976431257542726),(1467,1044962121035858055),(1468,1139547611231781084),(1469,1058472370632261839),(1470,73450730012249808406995078),(1471,38689094625413994817773590),(1472,1873567820039290912),(1473,27918336094),(1474,576529478088654877),(1475,75264524642109965081100456),(1476,1139547611231781052),(1477,921139219441970303187357958226),(1478,1085494517749383337),(1479,25569525854),(1480,4722929496601989464156),(1481,15200693646216236204092),(1482,7600878270131204579382),(1483,1139544861915488429),(1484,8486321992267675230262),(1485,1040449725315375251),(1486,1094498968694874259),(1487,8633787863964255625246),(1488,1540348726613663766),(1489,1094495670428688586),(1490,4722789853673566847002),(1491,74960116241692341310070841),(1492,1139544862318485723),(1493,4722789852024635015190),(1494,1139547611097538780),(1495,113813010128967),(1496,51683221053465),(1497,1058466322915647623),(1498,11437373169657520111647),(1499,990912328102027403),(1500,8523413693231168536710),(1501,7018293144695921616952871096942618),(1502,123617277192009961460531234),(1503,8929282601847367581903),(1504,3514715),(1505,13577348635934797389872),(1506,11437373169657520209951),(1507,8892141388778314014750),(1508,1139543212648267957),(1509,1035945575999725770),(1510,139104060317884),(1511,307044495029306091031178526772),(1512,21270163250965454835942612282580156448),(1513,1117012562409136157),(1514,13208413754460270772294),(1515,1121528814205984944),(1516,13355924648408021327914),(1517,132506722107533),(1518,1896078671618916402),(1519,1040455772629491847),(1520,1693419987324641335),(1521,1914091969341636678),(1522,13651113095330339184727),(1523,614090803705735664514888999083),(1524,9335169527061702738093),(1525,1135043461848514770),(1526,124806650757288),(1527,98967590600871),(1528,2028456387322359815825276063072266),(1529,30225396254380090508771338),(1530,120410080518298),(1531,1099011914909573335),(1532,12322934004626561294410),(1533,109416679050727388246532170),(1534,1585329197549871121),(1535,990912328102273181),(1536,9335169527061367193780),(1537,1878064824006230066),(1538,123616539322239865447612450),(1539,1581150),(1540,1139547611231748280),(1541,129207784579274),(1542,134156726722611),(1543,17780452892579304667063722362439794722),(1544,1121528813870358736),(1545,12322934004626561294350),(1546,11437499272096421175318),(1547,1053941280395296874),(1548,15200693613226860347424),(1549,13208332681419566997542),(1550,96718788228420168440864793),(1551,120410483581070),(1552,193),(1553,981870484633411611),(1554,16616688715104353277841031299877453839),(1555,936862535503978671),(1556,7707939643711617773674649356976188),(1557,14020592919508079771740),(1558,15975456864322930016288),(1559,1139543212715114672),(1560,940873120095320660024565923891),(1561,139104395690160),(1562,1139544860908806301),(1563,846849518089057877544720253000),(1564,1819518574713471015),(1565,8590688288),(1566,2028466291749552967052931537059858),(1567,7711459685072970612876),(1568,33853944816845430396043308),(1569,2271889873848535090615370251567138),(1570,837769598330101899),(1571,105563720712225),(1572,6936696433977169379421),(1573,1950094376806318105),(1574,14942425704639981224002),(1575,9150512902143969075257),(1576,96718677800186443045756969),(1577,1139539913106604205),(1578,9187564043226314358990),(1579,19940793260981850140194676532354359330),(1580,1139547061408858332),(1581,3039579),(1582,1121530463137374361),(1583,15053106169082238533698),(1584,1058470171944280203),(1585,1139547611231781083),(1586,9335169526511544615120),(1587,129758144512221),(1588,1324114368828596230),(1589,901329760961728956335557001259),(1590,1288061931101593622),(1591,1324114368224616471),(1592,123617129618052973334986786),(1593,63145794043468081231188187460934246448),(1594,931039717589282765553613455432),(1595,8670956117324985655441),(1596,8966099522201434030248),(1597,114363102445583),(1598,252569993078367505851036745734),(1599,1139540462795194525),(1600,792729752825061391),(1601,15906595026),(1602,9298276039463637147858),(1603,1914089222441812010),(1604,139103993299132),(1605,1080962878159519856),(1606,1058470171944542355),(1607,1139547061408899292),(1608,927827290380312609),(1609,120960977158219),(1610,12987070839973459787793),(1611,1040451924875935951),(1612,33853944816827836330737698),(1613,132505110683753),(1614,1058466873409659027),(1615,111829881506892948957519927),(1616,4612194984015730294826),(1617,1094504467595583690),(1618,1135035763588415581),(1619,132506923434160),(1620,576522881019273248),(1621,129207784677578),(1622,139104597450972),(1623,262473513392650549699564290058),(1624,8117553798961654456474),(1625,8670956118424497135763),(1626,132506923581659),(1627,132506923425962),(1628,968389381894381703),(1629,827043686533885362014318616646),(1630,1121530463808970936),(1631,576512435524599840),(1632,120960977551443),(1633,132506923524266),(1634,193528072773663),(1635,1094507216374653147),(1636,96718788498638895130804256),(1637,3539072),(1638,2629760),(1639,576496490458251296),(1640,122407096840672632358789126),(1641,1121528814205984971),(1642,792729752825872427),(1643,981890282352779328),(1644,792729751214448679),(1645,1139547611097522384),(1646,35738154893344),(1647,856725236208822013031818412063),(1648,73450582451812417672675496),(1649,1139535513248047272),(1650,55616380669045303061651592),(1651,708177872841491411418101317646),(1652,1080969473886650401),(1653,626446022704158281875865084041),(1654,1499230),(1655,71032730817082911062605962),(1656,8486466157489234174016),(1657,34759975013187609233186838),(1658,9298140900131283918875),(1659,132505111453872),(1660,9150666051479267893455),(1661,8892371093253386789040),(1662,136355549028477),(1663,86871888109601),(1664,927847086958428193),(1665,1139531116342124698),(1666,1035933478015516705),(1667,1012665177679282912195445588002),(1668,9335169515515353694236),(1669,203417369329699),(1670,11806713413031996907552),(1671,132505044336838),(1672,20106845313730116569565395107298164752),(1673,1302622),(1674,133605830647955),(1675,7084360466806669058079),(1676,542275771476216340261331058721),(1677,120960977617035),(1678,1090001416717295830),(1679,1044962120431689863),(1680,579421832443497163427190292510),(1681,12765561280206010277919),(1682,9297807599670978142223),(1683,114852565058373786924490811),(1685,1053947876525031457),(1686,981890282486972449),(1687,981890281547448353),(1688,1135044009724444696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2762694c08319d9 0x108c5a449d994f6 0x34d620e88889a67 0x27a409d860313b1) (w 0x26f469089f509da 0x276604188550baa 0x348609c81db1a45 0x348e20e84230ac9)) (q (w 0x34de20b864d1a69 0x30a6473835b1851 0x27d43ec835b11e1 0x2a540418b831462) (w 0x8b431c4a9593ea 0x7ac17d422d8682 0xf1c65d4d39861a 0x2d240ee89330e1a))) (q (q (w 0x113c2c585930c0a 0x3144330863b0c72 0x26f437c8a210e3e 0x15a4267864f1706) (w 0x244443d893111fe 0x24dc67e808306b6 0x1c43af45939276 0x19865cf885a8c9f)) (q (w 0x170a386cced1179 0x20c44482711a26 0x170c5c78c288b87 0x34cc57f841d099e) (w 0xd6c4ec45c38106 0xe724ecc84b10be 0x33b419987b1051e 0x20c20e88891622)))) (q (q (q (w 0x1ec458887be8f63 0x34cc57f84cf0b86 0x2a5409c89d88b87 0x178c0d38b808f63) (w 0x26ba3dfc8f710be 0x159461449d98616 0x20c57f8b831442 0x2bfc58887b0952b)) (q (w 0x1c403b81d48f63 0x4842fb81930bde 0x34b4697822d0c72 0x2c7436f8a21032a) (w 0x1ec4475835b1706 0x2fac3dd8481152a 0x20c57f84930a36 0x1dc240812a845b))) (q (q (w 0x1f8c0c98a8d00e2 0x133c4fa8b1d0242 0x20c473835b15fe 0x2e0203bc1b701f2) (w 0x1dc4278d010bc6 0x20c57f84cf11ce 0x8fc11d858480ef 0x1fbc620839b00e2)) (q (w 0x180c31d8a7b0326 0x28844f48121036a 0x27d458e84ed120e 0xccc4db8b83137a) (w 0x23ba11fc0830ad2 0x8fc31cc8f30572 0x18e211fc08315fe 0x20c57f823f06b6))))) (q (q (q (q (w 0x8fc4db895e847f 0x133c0db80f90aca 0xbbc29940f9895a 0x8fe04187be836f) (w 0x2e0c47985e310b5 0x15943d18d050572 0x3e40418aff047e 0x108c20e84cf00ee)) (q (w 0x164a03bc4ad082e 0x8b403b88eb0aca 0x108c20e84e9099e 0xe5c45a40778b86) (w 0x2c446238b1c81f3 0x133c57f8077094e 0x29a03bcc210106 0x114449b422d8066))) (q (q (w 0x20c015423f9222 0x164e61088f889d3 0x1724465854513b1 0x170e04189670732) (w 0x20c0d38b530f89 0x170c4db89608bc7 0x256c1f885e310c2 0x24f447c8aff123e)) (q (w 0x26dc2b289608b87 0x247c26785c31a66 0x159603b8423083a 0x133c2538bb11035) (w 0x20c03b88f90aca 0x114442d40779842 0xc4c3364565909e 0x178e03986ec8b87)))) (q (q (q (w 0x18e632f866311e5 0x30ea3d8c5c50681 0x133c1cd869f1472 0x1f8e64888e68f7f) (w 0xaa4eccd331a45 0x1da3dfc0830f7e 0x23ca3dfc7bf09ce 0x301c3df49c19382)) (q (w 0x33b416147bf8106 0x289c2f682df0902 0xdac19983510a36 0x108c20e80770c1e) (w 0x33a24fac0830f7e 0x141c28287e308a2 0x12ea3f1c0830c72 0x19f42e287b1181a))) (q (q (w 0x20c3a7873d0eb6 0x12ee3f1802b0736 0xdac1a984a713ea 0x133c03b87bf0c1e) (w 0x27d60418c070106 0x6a435682711a69 0xdac1a984cf1062 0x129c40680770c1e)) (q (w 0x29ee04188eb0f7e 0x1be44e183090e19 0x27fc283870d8eb6 0xdac1a984cf11d6) (w 0x20c40d480770c1e 0x1efc4fa84a7101a 0x26dc49b49c38106 0x27d448889c3043a)))))) (q (q (q (q (q (w 0x139c03b87bf099e 0x76c2d949c380ee 0x6543568829025e 0x8ec03880510326) (w 0x34842bb8261053e 0xb7c2f884670f76 0x29741388bed044a 0x15642b0857f0b0a)) (q (w 0xd4c307833313be 0x129c30784bb0106 0x3084038c08306a6 0x29ec38687e28327) (w 0x129c406835311d6 0x107421184170326 0x1dc4e1860f06d6 0x76e04187bf099e))) (q (q (w 0x3441e7812702c9 0x1e1438786a51976 0xfdc12685970f06 0x1c6452d854512e6) (w 0x1d3c3aa8c090d2a 0x1edc101832b0eb6 0xde449b887d08a2 0x6a40ed821d172e)) (q (w 0x244440688311266 0x64c47f893110f6 0x1074211841706a6 0x18bc2678d3306d6) (w 0x1efc25380770c1e 0x139c04189c30ad2 0x114c372407780ee 0x64e1c988d4824f)))) (q (q (q (w 0x238a093c083024d 0xe6c42441db8f46 0x1dc46681db034e 0x13a403b81930726) (w 0xa5414d8aaa8327 0x20c603819286f3 0x12ee1c984e88327 0x150a2d9c1f31359)) (q (w 0x49a356c3dd03f2 0x2d4c4424127834a 0x1b96041839b1092 0x1d6c1a983091895) (w 0x129c283836b1006 0x20c41381af099e 0x6bc372802a8e1b 0x233446a84cf104e))) (q (q (w 0x64c273808313f6 0x308403b88db11a2 0x23742a387ae8057 0x238432d84cf13b2) (w 0x34cc46c8827035e 0xc2c015808300ee 0x1dc47088b3119a 0x1b9427381928dcb)) (q (w 0x183c38646e59842 0x22cc27389fb119a 0x4b406881648e1b 0x1e0c3c286650d4a) (w 0x14bc126859703da 0x30242a283f705c2 0x1d9406682030656 0xd4c67181a90d2a))))) (q (q (q (q (w 0xdac401875b0e9e 0x133c41384a70a0a 0x235c46a886b0c5e 0x2364287860f119e) (w 0x87446e84510cbe 0xb8c38684e70106 0xac2b486e50692 0x64c03b88d11166)) (q (w 0x1bfc3c2402b8976 0x3460d3885e819b 0x2c52096c1a7108d 0x2fb441041938106) (w 0xae694802a8353 0x9c403181e904dd 0x1b641d8818705f6 0x87604186f91372))) (q (q (w 0x60a170c0831591 0x20c0c341838106 0xcae0418494830f 0x141a1a4c0830a15) (w 0x20c0c243f78106 0x6260418188830b 0x12e224ac0830979 0x20c28444b98106)) (q (w 0x14160418504897b 0x126a24cc0830931 0x20c24b449b8106 0x12fe04184be892f) (w 0x10da283c0831395 0x20c21c44378106 0x10ee041843a8873 0x2902284c08314b1)))) (q (q (q (w 0x20c595450b8106 0x1a960418b188b2f 0x2a7a372c08313ad 0x20c5a646ff8106) (w 0x1c3e0418baa8e1b 0x26623b2c0831329 0x20c50047af8106 0x1efe04189bc8f77)) (q (w 0x1aca3e4c0830f91 0x20c5d246b38106 0xfb604183ec8fc7 0x2b7a350c0830d41) (w 0x20c4f148218106 0x26560418c36910b 0x2c7a4ccc083133d 0x20c11c499f8106))) (q (q (w 0x1d2e041874a8473 0x262a3b4c0830ed1 0x20c11a498b8106 0x26b60418cbe846b) (w 0x2e424d8c0831361 0x20c42149bd8106 0x14ae041852a9087 0xc924e1c08316dd)) (q (w 0x20c34e43258106 0x272e0418ca08d3b 0x182a4ebc08316e1 0x20c1a7460b8106) (w 0x19ae041866a869f 0x28b24ecc08315ed 0x20c5e849e38106 0x63e041818e93eb))))))) (q (q (q (q (q (q (w 0x26ba15cc0830571 0x20c5c249af8106 0x28b60418ba09403 0x822520c0831775) (w 0x20c65442098106 0x85e041821694b3 0x2dfa50ac0831429 0x20c5404a5d8106)) (q (w 0x2a060418bfc94f7 0x2a9254ac08316d9 0xe3445640838106 0x1ce424c4a9f91ea) (w 0xc843088ce0954b 0x2b7e14284e89593 0x167e2cf864d0b9d 0x126a326c26109d1))) (q (q (w 0x1d644604af79426 0x12e23acc92510ae 0xe2c01c492587de 0x21741cd88ac962b) (w 0x2a444ba81849633 0xe5c4564b1d8246 0x10343964b1f918e 0x14ae2a2852a8e5b)) (q (w 0xd22595c1230309 0x1bf25a4c6970e9e 0x1bf25a6c48b016a 0x2d3a248c4910156) (w 0x28bc25e46fd88fe 0xd4412c8b36945f 0x43c055818284b3 0x69c58c40ab81b6)))) (q (q (q (w 0x1efc4f485049633 0x2c6454f4b538cb6 0x26604c81749633 0x6245b6c9b91995) (w 0x2dc651086ae96df 0x1840b6811b014d 0x2e0636288ea96ff 0x12fa50dca1b0875)) (q (w 0x64a5c1c5e518b6 0x2bdc0c44b8588de 0x2e4614484e8971f 0x12fa5cbc46f097d) (w 0x2c0c2cc4b17962e 0x1c844dc81849607 0x2e7e3318abc8e43 0x32b41ce8417184d))) (q (q (w 0x2e86199863915fe 0x19141cb8af9053d 0x172431385611742 0x18e457f845f0b9e) (w 0x18e457f85a71622 0x19141b98b9e9743 0x27ea1b8caff06e2 0x189c2b083711742)) (q (w 0x18e422f85a70b92 0x23ba1b8ca3915fe 0xd445bd4ba18cc6 0x198c4784b7b88be) (w 0x2b0457c8b9e974b 0x23725d5caff0c92 0x198c47a4bb18556 0x2f4604284e89777))))) (q (q (q (q (w 0x2eaa509ca13092d 0x18e44f88aff0b4e 0x18e24f8ca3906e2 0x13a25d5c37108c6) (w 0x27c44448bfd851e 0xdc631c83711756 0x22261b8866311cd 0xb1c19d85010fb1)) (q (w 0xa143818b9f0596 0x89c2cc84e90f0a 0x1de43cc8b7517b2 0x1db43b3871f1782) (w 0x186c57f862f0a5a 0x222431c85b11472 0x11d425f433b8a22 0x1e0c3c3866519a2))) (q (q (w 0x72c11482270b32 0x1d9c5e0877917b2 0x2e0a280c3f10eda 0x2c0a23ac475055e) (w 0x1f62381c229044e 0x2f04355c3430d56 0x2f643c0877f0cfa 0xfc431784750e06)) (q (w 0x298424785de8ecf 0x2f64236877b0efa 0x4ec33287031446 0x14044b88767027a) (w 0xcec1dc83c7079e 0x16c457f862f0a4a 0xcee28888890c72 0x12cc5c5848f0f35)))) (q (q (q (w 0xf3e2b7877b14c2 0x1aaa280c66311d9 0x11d22efc13d0452 0xf3c25c413b8276) (w 0x1ea4383846d097e 0xf1c2ef813b0ce6 0x25c4297852d0042 0x19f45708bc112de)) (q (w 0x15bc3c0877b0efe 0x151431385610676 0x14442d385cf0b92 0x186c31c8aff0c5e) (w 0x22241f885011472 0xc8403b8cac8277 0x27fc09d8bbb0c1e 0x18e451c837115fe))) (q (q (w 0x1dc27083d480ef 0x28e457f8ba50a36 0x121203bcba10c72 0x14742f8800b00e2) (w 0x27fc16f82610476 0x19141c285850afe 0x139c20b84e11a6e 0x15641ea8627099e)) (q (w 0xccc03b859b13be 0x18e451c837115fe 0x1c425d89fa80e3 0x1de13284e880e3) (w 0x28e457f8cdb00e1 0x2c345cf40718c72 0x28e457f82850512 0x2eb42e5413b8c72)))))) (q (q (q (q (q (w 0x1074274841f0276 0x2bfc51c863900e2 0x93c123834280e3 0xc863748a0e8277) (w 0x10da19dcd291169 0x16a45ac43718e42 0x4e458b84f8878f 0x11b63b28c18879f)) (q (w 0x2f3223acadf0b9d 0x10542bf44858b36 0x34dc12986488a03 0x1eea129c5a9153a) (w 0x12f22efc5e114c2 0x67c4bb4639899e 0x1c8652d87c88d57 0x2223b3cc4f11cd))) (q (q (w 0x90c02283fb05ba 0x2f041a28341097e 0x17943cf879d0cfa 0x1ce424d42dd8272) (w 0x130e26186ae8edb 0x1dee0e581cf0ae9 0x12fc0c484330935 0x1df623185ce8867)) (q (w 0x2923bfcc2d1995 0x20ba3c0c0790062 0xe2458a4785834e 0x1f223c2c78511d2) (w 0x134c1fb478795e2 0x49e1f881268f37 0x1f660308465014d 0xe2417c2e516b9)))) (q (q (q (w 0x2afc3e440398976 0x194c3b28b929113 0x118460f496f8b1a 0x27c622d84bc92ef) (w 0xd224fdc2cf0cdd 0x177425f49ff88a2 0x28e630a836a941f 0x310a250c27b0941)) (q (w 0xbbc1254af18422 0x2c0e38f87be95ff 0x1e1a58ac757088d 0xd34264478787e2) (w 0xfc425f434d8bd6 0x2c5e5b8863a8bd7 0x29f25accbd511dd 0xd0c01e8017044e))) (q (q (w 0x1efc33d86a1030a 0x19c25aec6af0dbe 0x25b4382803b0036 0x1f5e58187d696e3) (w 0x2e0e32a84dd1359 0xf2c552caa50f7d 0x92416b8a7c9717 0x2ac087820f002a)) (q (w 0x2ae0c381110762 0x26f2107c35b162d 0x9dc2e142d78bf2 0x170e1d783ad04e6) (w 0x288a4decb3b0655 0x105c2224a7d88b2 0x22060cc8880962f 0x1aba055c0ab0759))))) (q (q (q (q (w 0x22242ba4b3b80e2 0x126449088528aeb 0xc2c466488989ea 0x11b44254b9391c2) (w 0x4e446e4b9f80e2 0x17e42f04ba1926e 0x2eae01f8664974b 0x1efa5d6c2ab0fc5)) (q (w 0x283466446538ca6 0x15bc4824a0d982a 0x85a5ddc3bb077e 0x1c458c89630616) (w 0xe5c463838d11ea 0x37c52e8938979b 0x1114253881707fe 0x1fc58c8bcd08c2))) (q (q (w 0xe5c463838d00e2 0xe6c42e839311be 0x9542bd823c979b 0x2b3c11ec26f009a) (w 0x111c2e885cf07ae 0x118c1478b57088a 0xe5c1c98bcd12ba 0x15ee274825580fe)) (q (w 0x2c6432f845b1331 0x349a2bdc57b0fe2 0x340c2648965099e 0x20ec10c846712ae) (w 0x48409189390936 0x217438d842d01de 0x2c641cb839b118e 0x2fd224dc4470786)))) (q (q (q (w 0xc242b1483b880a 0x2c4442e84a7102e 0x23d41ad8397118e 0x257240bc8ad071a) (w 0xd242258451166e 0x1bbc3a7807d04e2 0x3bc5c5894f0eca 0x23d446388171256)) (q (w 0x2174456838d072e 0x2dea40bcb191622 0x123c304494f8b3a 0x1ee41ad820f0c6e) (w 0x2c6461d4acf8eca 0x2d5e267839f00e2 0x1f1a5bdc41d13e5 0x11442df47c796ae))) (q (q (w 0x1e341a986490b16 0x2b743b28ccf12ca 0x1c446f8b191236 0x1f1c5abcb57073e) (w 0x15ee2bd8b568f8f 0x2c7a3e3c7c71256 0x15ec4dc892b0e36 0x1f1c49c81391996)) (q (w 0x237c588885d1632 0x126a2bdc39f00e2 0x95403f892b198a 0x77212acb1110ba) (w 0x2514484830316e2 0xb14387449b9116 0xeb41aa83370cda 0x4c426583ef0936)))))))) (q (q (q (q (q (q (q (w 0x25144848121026a 0x2c4442e8b191116 0x1efc38f87650dde 0x77224dc39f00e2) (w 0x19c41a087c786aa 0x394075806b0aae 0x19f44dc86a1030a 0x2c7e1cf80711996)) (q (w 0x24e424d84cf0f6d 0x95448d8b1f0272 0x1d3c3dc89b90e72 0x24243b28ccb0f7e) (w 0x217458c888b128a 0x231c1cf80711622 0x9d445687f1072e 0x237c2bd827904f6))) (q (q (w 0x111c017823c84ab 0x1fc14c877d088a 0xbe2318397051e 0x8f612a895d09d2) (w 0xd5c14cc2b70309 0x26e40758303060e 0x332c284846d199e 0x1cb215bc39f00e2)) (q (w 0x299c3a187fd08fe 0x61449589390242 0x14244dc80ef09f2 0x2c4442e8b191996) (w 0x19b224dc39f00e2 0x5fc162834106aa 0x1c3c13f86ea8af7 0x19f42ab857b0d42)))) (q (q (q (w 0x15ee1cf80711996 0x15ec1398357199d 0x1c43b286ef124e 0x126c0328067073e) (w 0x2c6444589451212 0x61224dcb1110ba 0x14244dc80eb04fe 0x9cc1aa866d1996)) (q (w 0x251448483b1075a 0x249c588885d1116 0x1bae1cf80711632 0x26e407582730531) (w 0xc0c6658509056e 0x2c6444589451212 0xe7c0388b1110ba 0x1c458c89270dd6))) (q (q (w 0x33341cb88c7073e 0xe5c463849b00c6 0xe7c03888df09d2 0x162211ec23d0fe2) (w 0x126214cc40f046e 0x205c4b1449b81de 0xd4462c46eb8616 0x166c2c28415082e)) (q (w 0x1402396ca9d0a3a 0x15642cd8bd70a3a 0x17dc5d489388efb 0x26141a186210272) (w 0xeb437786f31342 0xd4c3be89630616 0x2dac2ac8545090a 0x2c64396822504c2))))) (q (q (q (q (w 0xe7c0388b1110ba 0x3322396c397118e 0x1c458c86ef0dd6 0x1cb44b28765073e) (w 0xe7c0388397118e 0x1bae274891b12ba 0x15cc0908c931271 0x90412683430f0e)) (q (w 0x1de4665867d0492 0x1b42bd45738d5e 0xadc1ab830700d6 0x1d9437783af0762) (w 0x259215bc39f00e2 0x8343f88cc90ffe 0x1d943778b1f0dba 0xe7c0388ccb1372))) (q (q (w 0x2c4442e82b704e2 0x24244a2888b1632 0x132c20a8cf68e5b 0x1cb409081391272) (w 0xe7c0388d350ae6 0x2c4442e82b704e2 0x24244a2888b1632 0xbdc19a83ac8ae7)) (q (w 0xe7c0388205041a 0xe5c2b988c68e5b 0x246c3758957115a 0x237c12a895d047a) (w 0x102c320423d953e 0x22635e808884ab 0x29722b9c4150e25 0x112c52f464181be)))) (q (q (q (w 0x26604d80988d7b 0x223204dc1bf014d 0x177a375c0ef15ee 0x11444eb45df8a22) (w 0x30ec59084968e27 0x22aa3bec7bb1422 0x2e044744787872e 0x4a609489348fe3)) (q (w 0x205e0ca809d06c9 0x215c5258c031675 0x2db427c485d90ba 0x49e26981269117) (w 0x22ca117c22f09d1 0xf9c2dd48ab9a52 0xa2c27448c787ca 0x242603f844691bf))) (q (q (w 0x129248dc4670655 0x24ae1eb84810202 0x23a447a805511d5 0x23d249cc8f111de) (w 0x1c447888ef0bbe 0xf641ff84488bbf 0xa3c2e848f58116 0x15862b085d092af)) (q (w 0x13a24aec07909d1 0x340c34f49638116 0xa5c19483b69497 0x2c6630785ec953f) (w 0x2a7a58fcc2100e1 0x138464741bf837e 0x2c8632b8cc8953f 0x1e6a4f8c65f13e1)))))) (q (q (q (q (q (w 0x197c4ff479b8caa 0x108e2118d1c93ff 0x822346c65d0d19 0x196c17042098caa) (w 0x2d5e0e58cae85c3 0x2bc258ec1991639 0x195c5064af18a46 0x195632a8a00941b)) (q (w 0x2dfa500c3bd1699 0x124c4444b4d8372 0x11ae1de846a9113 0x85a15cc65f0571) (w 0x72c38142178cc6 0x2db63318c3a8e07 0x20a5b8c1af1529 0x1c41d740838cba))) (q (q (w 0x1a5c377865d873e 0x19640c74b7f830e 0xb5e32882d6831f 0x2962107c657041d) (w 0x198c5b846518cbe 0x197e38d80388cb3 0x198e0a0803b1119 0x29665eb841f166d)) (q (w 0xfda556caad108d 0x2dc642583ad13d6 0x29325c0c41f0889 0x4846244a4d86be) (w 0x218225cc4bf0972 0x16344424ba99a4a 0x132c0a38826910b 0x51e25784cf09ba)))) (q (q (q (w 0x1722086c10d02c9 0x167428085cf04a2 0x37c45e416586ba 0x11c0ba4251901a) (w 0x5ba023c16102ba 0x4e4468415d84b6 0x17aa12dc84f1222 0x311411d45018272)) (q (w 0x120416085f4979b 0x300e02581608583 0x26b2603c04f0825 0x1a7a606c1a508a6) (w 0x23da60cc19502e2 0x2ab442f40d181a2 0x2e4e5c988b2983f 0x2314479830b12bd))) (q (q (w 0x30a6328895e984f 0x9760af825d16f1 0x24ec616c30b1641 0x15bc2a58436986f) (w 0x216c13d87d28a97 0x612620c84b0fa7 0x1a44454b499692 0x23ac47387df119a)) (q (w 0x9ec6674c4380e2 0x310e621884a988b 0x247a06bc1c301ad 0x18c4b441c389a6) (w 0x312e07a80ca9893 0x28fc413836911c5 0x313e30989ec947f 0x2442023c04702dd))))) (q (q (q (q (w 0xf2c19541c38386 0x2884615858498a3 0x78426987510476 0x7fc2fb88f90f36) (w 0x17c44f08397188e 0xafc1cc810105fe 0x239c03883911256 0x4064758481000e)) (q (w 0x7fe2bf84fb0b11 0xd141ad82ab12c9 0x3bc42b43998686 0x2c0427444fb9182) (w 0x25965888c469257 0x2c06479845111cd 0x1582615c45111b9 0x184411845618512))) (q (q (w 0x278262dc1ff0463 0x13ea647c0c7018a 0x125c195834b172a 0x317a5cac32b146a) (w 0x32461fb8349089a 0x18ec3d3824d0cd9 0xebe1d783ad041a 0x104649c24116ad)) (q (w 0x1ec2650c341067e 0x19223d8c81d06b2 0x2aea654c4e70b4e 0x3da657c283050e) (w 0x333a65dc0790062 0xe6c42d4cbf8fa6 0x1f2438e843a998b 0x333603984e89993)))) (q (q (q (w 0x235409285c5104d 0xd6447341259846 0x63c47745c5905a 0xc244754c2391e6) (w 0x2d9c45e4cd1901a 0x3386144873496cf 0x32fe0388cbf1095 0x338e42d81991071)) (q (w 0x24721e8c3d10a59 0x1d3c1fb4c299852 0x2df2676c69719d3 0x81c2974b7d800e) (w 0x146468a42138426 0x105c4f9802a8a5f 0x1e442d3864909c2 0xec428b81b28f23))) (q (q (w 0x144446c41b380e2 0x2e644614cf791b6 0x344e1c988cc9733 0x26721f5c3eb0921) (w 0x16743d9449187ae 0x12464738491094e 0x10ea3d9c26d09d1 0x2b9c664499d8e3e)) (q (w 0x4e46894ae780e2 0x22c3ef88e70f26 0x21c425807100f2 0x2d22664c4e911d6) (w 0x11f458d4d1380e2 0x114c4ae87de9637 0x21c42580631a26 0x3142689c96311ce))))))) (q (q (q (q (q (q (w 0x4d438b83fd1436 0x22d41c888cd0ed6 0x286e43788e50dd6 0x133c21d871919d1) (w 0x119c26684c907de 0x18c68981211436 0x212c00980710ad2 0x23bc47484af010e)) (q (w 0x332458d8cf111ce 0x258c01380291596 0x286e1f78ae692c7 0x332666589b91655) (w 0x21c4b1895d06c9 0x12c0a48870810f 0x239c0318ae692c7 0x258c26683ef011a))) (q (q (w 0x33341b24ae7810e 0x33c419d80630dd6 0x2f4429484931096 0x2b9c233848310e2) (w 0x14a42498ad9010e 0x48c1fe84fe95cf 0x3b433987170d3e 0x23940918b8f01ce)) (q (w 0x20a442584af10de 0x22d434f86ea89ff 0x33c427f88cd0722 0x13342338bd111ce) (w 0x15a40318037009e 0x14a42498ad91096 0x286c473404f95ce 0x21c4241808d099a)))) (q (q (q (w 0x124c0438063009e 0x1c4664404f8a52 0x212c031869f119a 0x12c43881571052) (w 0x2b640438ae7009e 0xbf436c8cca809f 0x2ee415080ef03d2 0x202c04685f5116a)) (q (w 0x2a6c43884830a5e 0x124c02788ef0a32 0x2b64425808700e2 0x21c42978628809f) (w 0x23a404385191536 0x18a44744391809e 0xd8410444ff809e 0x1a7c27084cf11f2))) (q (q (w 0x17c454685f71366 0x55c06280bf119a 0x12c4b188711052 0x11f456c808709fe) (w 0x13e1c8804f11d2 0x12ec466813916dd 0x18c06c80ff1096 0x21c402788eb00e2)) (q (w 0x67428440ff810e 0x1fc274419d80e2 0x6741b0c7df0413 0x21c42408a8d00c6) (w 0x4020cec805010e 0xafc2f884ad0c56 0x67406f88b50902 0x10ac252843f100a))))) (q (q (q (q (w 0x21c424080ff151a 0x290a080c04f010e 0x2dbc3e482f31356 0x124445a88f31846) (w 0x40425388f71a52 0x23ac03880630272 0x10ac25283c311de 0x21c424080ff151a)) (q (w 0x289402788cd010e 0x21c424080ff151a 0x1e4a043c4bb010e 0x4e43ef88e700e2) (w 0x12ec42588eb119a 0x13c042808100e6 0x319a039c4e9010e 0x2d0c47540818b36))) (q (q (w 0x25ec043c0630242 0x3fe077888d0306 0x2d4a080c48513bd 0x3fc466419d89a6) (w 0xafe09c84be81ff 0x24c44a28be51245 0x21621c8c5270a42 0x10fe42b885300aa)) (q (w 0x23ca248c0250f1d 0x2bb227fc7df0dca 0xa642744107820e 0x103c02685848c57) (w 0x1740268056881f 0x13603a8ae50806 0x2b744d685b7041d 0x285c37c88d280af)))) (q (q (q (w 0x22dc5ae405d8e76 0x72c05782f1117e 0x243c3508277059a 0xd6c56e877f069e) (w 0x27ac59040758cae 0x195e588885e859b 0x1e3e5f78bed0315 0x1ef455985c71629)) (q (w 0x2cc43a145c787ae 0x8ea1cacab3072a 0x16742cf85cf04c6 0x8ee22f8cb70802) (w 0x13a22cfc4810be5 0x120423445f38ac2 0x57c3078b190bde 0xddc1bd800e88d3))) (q (q (w 0x14d406084a48bdf 0x17b631385ed0be2 0x220a469c44b1935 0x248e0e581cf17b2) (w 0x17644a2c7a9159d 0x6342b885790f86 0x19f434e8abf0b1a 0x258e1ad896f1996)) (q (w 0xbe24a2c7c31289 0xa8c590890f02f2 0x332c36c86f90606 0x115c383417986b6) (w 0x286e0bc8a178f86 0x258c2ec86890b79 0x296c0c685710af2 0x332c33e869d157e)))))) (q (q (q (q (q (w 0x83c1ad896f091e 0xfa4607418d8b1a 0x275c2de8307031a 0x1be434e8a5b0a2e) (w 0xd6c4b7848f1996 0x18320c6c58d041e 0xcac48e868999f2 0x1c7c2b685d712d6)) (q (w 0x5c24c456d8e72 0xfe423b86710872 0x179459a84b1016a 0xf9c2a489510ada) (w 0x251c485888f0e0e 0x2afc3df87390e3e 0x33f435787990d3a 0xd6c4b7848f0b62))) (q (q (w 0x2384114858d041e 0x1f0c2dc872f0e2e 0x16c467e858d128a 0x223c13a81dd11c2) (w 0x217a1f3c94704f2 0xf9c4cf8a1b0736 0x17541558ac30a3e 0x6344b1894509d2)) (q (w 0x19f44a3890b111e 0x123c2d88cfd1996 0x1634107835b12de 0x195a1f3c8e112b2) (w 0x16c467e83e702f2 0x19c13f417991c2 0x15c21f3c1870306 0x1da21fcc1cb039e)))) (q (q (q (w 0x8f2258c5b50b6e 0x954677423d8726 0x134422687068a93 0x12fa2b6cc3b1332) (w 0x2f0409986a10162 0x28bc21b45d78f7e 0x133426483ef099e 0x1d3c31c84c48caf)) (q (w 0x6141b8869707de 0xbe21b8c6570242 0x1b6406f86a1066e 0x8f445646399996) (w 0x195e2288b82847b 0x10ce23880e70865 0x2ef44b782d50efd 0xc2c3bf44718f86))) (q (q (w 0xfa45784769977a 0x7746268c3a915b 0x1e54346827308b2 0x15624b1c7650dde) (w 0x22c2244485890a 0x12121ecc40b07b2 0x87c59c455986a6 0x1dfc19b870e933f)) (q (w 0x286e1cf80710d42 0xe7c038861d0efd 0xe2c1cb889a80e3 0x1dfe0978828873f) (w 0x132c44dc3ef165d 0x48468184e508ce 0x198e3318182944b 0x26d2517cd290641))))) (q (q (q (q (w 0x17e44b749b58a1e 0x2a6e5818b74951b 0x2b3e13d81a315b9 0x130a1a1cb570685) (w 0xaac42189e30966 0x2b2c11e4ad98bf2 0x2b962688a229597 0x83a554caa90479)) (q (w 0x293c11e4ae78b16 0x1f6c03488b8949f 0x1fcc034891c9607 0x196e32d8348962b) (w 0x8f2597c76f0495 0x278411e45f58bea 0x2cc60158b7893c3 0x2e7a59ccb7d0479))) (q (q (w 0x1f4e60f884b0fa6 0x23cc4e08ce3199d 0x30c25bacb1f11ba 0x1d9448781930f72) (w 0xe9c4d74193963e 0x1e342a8844f0b82 0x31ca227cb1f0eca 0xeac18983151572)) (q (w 0x1f0e38387c3163e 0xa0c1438d17195d 0x218428b88489573 0x1c842e045179096) (w 0x93464c45c1963e 0x11bc2fc874a8e43 0x4cc2194b7d963e 0x2d665ac88f28867)))) (q (q (q (w 0x328221bcc3d086d 0x2e0e10682ab0606 0x8f2442c19b1109 0x14641184a2b9456) (w 0x11f623e823c971f 0x8f215dc2bb0479 0x184c11e46118c22 0x17c62f8823c8c27)) (q (w 0x185a28cc5190479 0x273411e46178baa 0x147e2ea851e939b 0x8f22f4c5e90479) (w 0x2c7c1d845e78bce 0xeae58f83aa8763 0xd22244c5d50911 0x2c7c1fb4349963e))) (q (q (w 0x183e307823c87ef 0x1892311cb1f0c45 0x2c7c30f4625963e 0x188658f86208c3f) (w 0x8f2241c4830479 0x2c7c2df44818902 0x16ee58f85ba8b7f 0x18ea31acb1f0c69)) (q (w 0x2c7c2de463b963e 0x18de58f86368b7b 0x141225ecb1f0979 0x2c7c1d64505963e) (w 0x142658f8508875b 0x287a28ec5d50a39 0x2c7c61d4a1f963e 0x2f965f5823c973f))))))))) (q (q (q (q (q (q (q (q (w 0x1e4a519cb1f1465 0x2c7c3874793963e 0x2de65bc823c8e1f 0x1eaa5a5cb1f1695) (w 0x321411e47ab963e 0x2fbe2ea8c5897d7 0x1eba3b2cb1f0ec9 0x2c7c63a47af963e)) (q (w 0x308e58f8cca981f 0x1aba3ddcb1f0f75 0x2c7c3df46af963e 0x1f2658f87c88f7f) (w 0x1f8a514cb1f1451 0x2c7c35047e3963e 0x30c6651823c8d43 0x121a25ac4b50479))) (q (q (w 0x1cc411e44878baa 0x2efe2ea8bbe8e63 0x8f25a8cb510479 0x29a411e4a6b94d6) (w 0x266658f899894d3 0x8f2548cb1f1521 0x2c7c11c4ad195a2 0x1d2e58f874a8473)) (q (w 0x8f2513ca270479 0x2c7c4d64bf797ee 0x13ce58f84f2935b 0x8f25f4c5d517d1) (w 0x17546004b899712 0x3026604823c9803 0x8f2523ca470479 0x2c7c4874c3b98c6)))) (q (q (q (w 0x307658f8c1c921f 0x8f2314c6290479 0x1aec11e415f82be 0xb8e171823c8d77) (w 0x8f20eccb1f03b1 0x2c7c4e84a0b9416 0x2cf658f8b3c93a3 0xd3a36acb1f0da9)) (q (w 0x2c7c493434f963e 0x1cfe39f823c924f 0x27d24f1cb1f13c5 0x2c9411e49f5963e) (w 0x26be58f89ae964b 0x8f23dac5d50f69 0x202c11e4b9d973a 0x1a4e2ea86929017))) (q (q (w 0x29ea52ecb1f14b9 0x17542114a7b963e 0x2a7e2ea8a9e8847 0x1aaa61ecd150479) (w 0xac11e46ab963e 0x2e8e5d1823c8057 0x2e1210ecb1f0439 0x31e411e4b85963e)) (q (w 0x11b658f846c98b3 0x8f252aca550479 0x2c6411e4ac99592 0x220658f88809633) (w 0x2eb258ecb1f1639 0x2c7c5ae4bad963e 0x190658f864096bb 0x8f2055cb1f0155))))) (q (q (q (q (w 0x2c7c2e14af395e6 0x2e2e58f8b8a8b87 0x8f22bacb1f0ae9 0x2c7c54a434d869a) (w 0x2c2e2ea8b0a952b 0x1df23ebcb1f0fad 0x2c7c5b7477d963e 0x2a9658f8aa496df)) (q (w 0x2dc249cc5d51271 0x17542ef4b71963e 0x231e58f88c68bbf 0x21725afc5d516bd) (w 0x2c7c261485d8baa 0x293658f8a4c8987 0x8f25a4cb1f1691 0x323c11e425d84ba))) (q (q (w 0x49e58f812698c7 0x8f20d4c1a90479 0x8c411e4c4f989e 0x311658f8c448463) (w 0x222a1ccc5d50731 0x2c7c648488b963e 0xb06160823c98cf 0xeba639cb1f19d9)) (q (w 0x316c11e43af963e 0x1e463c8823c98b7 0x8f2234c4690479 0x14bc11e459f8b3e) (w 0x13e027823c8a5f 0x303202bcb1f00ad 0x2c7c0c64c0d963e 0xe462ea8390831b)))) (q (q (q (w 0x25122b6cb1f0ad9 0x2c7c02e45d5963e 0x17b62f6823c80bb 0x18e2039c0730479) (w 0x2c6c11e4639963e 0xdc658f8370928b 0x14322ebcb1f0bad 0x2c7c238450d963e)) (q (w 0x1da658f876888e3 0x2a6a4b1cb1f12c5 0x331c11e4a9b963e 0x2b6658f8ad89637) (w 0x8f258fcb310479 0x29fc3ef423d971e 0xcf4120865c94ff 0xc0c178866d06ae))) (q (q (w 0xcf633e86f9060e 0x2f62598c9c111b9 0xc2466e4b8f8a22 0xa1c141800c98eb) (w 0x1f242888c8698f3 0x321e1ad8636990b 0x2362647ca210c75 0x5c2648c8db0472)) (q (w 0x2cfa64dc0b902c2 0x18c53a4ca38a8e 0xd542688a1694eb 0x11b466e8999173e) (w 0x22d415585de996f 0x28ce2288a32998f 0x332646e865111a1 0x2162665c2ab0e1d)))))) (q (q (q (q (q (w 0x622667c8370336 0x6bc51b418980da 0x7dc2a04a378336 0x2a7c4624ce987ba) (w 0x135426d88bd142e 0x27645cf89990626 0x219c45f88c919ba 0x6bc4598359116e)) (q (w 0xf544624ced904a 0x26641888a170896 0x219c45f8cdd13b2 0x133c0d78359116e) (w 0x200441288b309b6 0xc4625d8ced094e 0x2294091810d18d9 0x1be44dc8695075a))) (q (q (w 0x200418883f70eb6 0xd640d78ced094e 0x13a425d88b3104a 0x6bc32a410d9196) (w 0x22d2086c10d104a 0x43608683118e82 0x27da34ac6511189 0x43425447418336)) (q (w 0xd2422588c507aa 0x2c2c45c48a5899e 0x133c08688a513fe 0x43641284d5117a) (w 0x1d3a452c405090d 0x28dc08689d98eca 0x1d045cf410d904a 0x121a3a0c10d104a)))) (q (q (q (w 0x2e7a4fbc40509c2 0x20943a088b5035e 0x28dc32a410d821a 0x43608688cb104a) (w 0x1b143a0ca110f75 0x2c2e08d809e946f 0x2e7a676c1a70621 0x211c6768cef899e)) (q (w 0x2654287868899db 0x1c2c383848b0e96 0x19741ab86a30cea 0x27fc2dc88c11172) (w 0x219c45f88c51362 0x1d3c37788b3116e 0x2e7c3df87390eca 0x187418a831307d2))) (q (q (w 0x341c32e45b99192 0x1a2622b8a170e0e 0x4e42ec8a251179 0x89c1ab834f067e) (w 0x18340c888908bb3 0x271445c888900c6 0x137c22683e5095e 0x1a9c33a87490e0e)) (q (w 0x231455388c30bb2 0x17ec2fc88cb0d12 0x187c18983150bee 0x22dc43388bf0c4a) (w 0x2324459810d02c6 0x1ce433d87ad0dde 0x19f43dd8a610f7e 0x112c3e48abf1846))))) (q (q (q (q (w 0x1d943a78865173e 0x11b226fc847034e 0x18743838357180a 0x1c62fd85fd00e2) (w 0x14a43a589df1731 0x317c607848b1196 0x1a8c33a87710e0e 0x1eb445b8867117e)) (q (w 0x19722ecc5b10eca 0x16e42ec8357159a 0x1c43d78313062a 0x112c26f854507d2) (w 0xc440d38865173e 0x23243b286ef0e9e 0x211c45b8867117e 0x1c667684bb1166))) (q (q (w 0x26642258651156d 0x16e620a8ba289bf 0x4b6453812d0621 0x17c2188c257070d) (w 0x10145d145d98542 0x1c2e4dc8c228d13 0x13a23a4c4d31359 0x2c440d5477195fa)) (q (w 0x6b426581210e36 0x2e8c01c837d078e 0xbb457c8465082a 0x16a4270864904ae) (w 0x172a0d5cc231372 0x189c59441ad8c4e 0x192412b85cb09c2 0x2fba313c5a909c2)))) (q (q (q (w 0x6ac31385a909c2 0x189e588869e8357 0x7960f283731801 0xa4e2d48293185d) (w 0xa4c1b9cb1106c9 0x229c14a8a08914f 0xdf431348a78b52 0x2e1a313c8a70706)) (q (w 0x229e0f08bd7050a 0x2122149c37d0525 0x18921becbb5113e 0x2bfc1634a178a8a) (w 0x1a9c33a87a50eea 0x173a512c303060e 0xa140d881ad0f96 0x2f5a0d6c5a909d2))) (q (q (w 0x33745a388a104e2 0xa163bf88ea8363 0x156c49781010a3d 0x12f23bfc5a9114e) (w 0x17dc32188a7899e 0x1bdc4c289e90c42 0x2e4c46683ad0de6 0x24be2e5854511c2)) (q (w 0x2ade37b89e90979 0x20a425e812f0301 0x60655b83ad11d6 0x2284185812f1275) (w 0x1d6c33e8ac3050a 0x133c1768181097a 0x95c57c844b125e 0x1dfc0f28be906a6))))))) (q (q (q (q (q (q (w 0xa4c0d681ab1346 0x4be17685a90c4e 0x60631089870759 0x6b43bf812f17dd) (w 0x602097c5a905da 0x2f4c0d841818616 0xbb44d68cd70302 0xa4c4d186270356)) (q (w 0x173c22585cb0a8a 0x2e220d6c5a90ee2 0x97420e85a915f2 0x4be56f812f035a) (w 0x173c22586271331 0x17dc2d4831f04ae 0x107423a412f825e 0x16a409783530c92))) (q (q (w 0xbe463782f6825f 0x22f44458846835b 0xa7469a41b19166 0x796273869f161e) (w 0x27940bb8c21188d 0x308434f428592ca 0xc7e50981868527 0x11d65358c3d0c51)) (q (w 0x11d4527834d17ed 0x2842d281c0869b 0x2bb40118b03013e 0x61406c8063094a) (w 0x1a5c423812d0306 0x129c1fb874f02aa 0x564568841d084a 0x2f943148121029e)))) (q (q (q (w 0x11d4534847d025a 0x8e1a684e1099e 0xf740a7c4050a35 0x2e8c011847d094a) (w 0x40c350884682ab 0x4840aa80d9025a 0x2312081c47d0992 0xf8429a85c91466)) (q (w 0x105464183ff1172 0x21a405f84a50786 0x13241f780530206 0x8c23e812d1746) (w 0x40e2fb85d88047 0x8c267812d173d 0xfc38b83fc8047 0x219c4b684390d66))) (q (q (w 0x11442b484af116e 0x55438e87c882ab 0x1194581843882ab 0x15142e4842b0896) (w 0x32d42ce850f0a5a 0x1efc3dd871f15c2 0x5544628b1b1182 0x556011803901ce)) (q (w 0x19420e0c59b1875 0x146465a88c5025a 0xe40aa83cb1182 0x112c4cc41558046) (w 0xff62378994869b 0xe04431829b09bd 0x23141e385a70c92 0x434273812d08a2))))) (q (q (q (q (w 0x137e1478a58884b 0x14d60a4814d10d1 0xa3c0dc8b4d0f02 0x194422988c50fb6) (w 0x26642258b9f099e 0x3b43b545a5825a 0x116424c81850e0e 0x1f6c1e1806309b2)) (q (w 0x260c22084451196 0x169445c83ff16be 0x43445b8867117e 0x12ec4598847112e) (w 0x1eec5088b9f0956 0x266422587bf0cf6 0x2e5a2d2c12d0072 0x7c0738a231756))) (q (q (w 0x222c268813907ca 0x169445e8889146e 0x1abc4cc8a111462 0x22fc01c8b9f0f76) (w 0x211c09688b710ce 0x230a00fc4bb1166 0x12fc1e085dd0aea 0xfc3ed88b9068a)) (q (w 0x4e4032806b007a 0x18c3578a310dbe 0x1a121a2c12d1116 0x19cc332856d14fa) (w 0x134406e80db068a 0x2e7c4cc888b14ba 0x4b445b8867117e 0x200425d88b3108e)))) (q (q (q (w 0x232a06ec01f094e 0x1ac212867318ce 0x23d406d88b91606 0x14d40c281830026) (w 0x22dc43388bf0242 0x20044238897021a 0x37445e801f094e 0x1d943a7812d1332)) (q (w 0x2fd206dc7bf0cf6 0xd1614785cf0832 0x194445c83ff1305 0xd160968345118a) (w 0x22e41ff8cb10881 0x36c1a287db08a6 0x22f427189990896 0x434096801f01ba))) (q (q (w 0x225c1cd8071112e 0x4b434a88b8803f 0x36e53087ba80e3 0x12a206eca310d5d) (w 0xc2c1d6410d94b2 0x308c37c83aa868b 0x144c06685948757 0x28fc57488f8819b)) (q (w 0x2e1431984c2884b 0x1106155846f13c6 0x14d64228a210d5d 0x15b61a289eb07ed) (w 0xec22cac54f0c41 0xc2c10b45a593d6 0x189e3a084968bb3 0x126024805302d9)))))) (q (q (q (q (q (w 0xe2029c76d0f7d 0x34a423380d90c4e 0x109451f88cc8c4f 0x18ce26789ac884b) (w 0x112234ac393119d 0xc2c50d46b387de 0x654024869e8e2f 0x1eec1558bdc8093)) (q (w 0x1d7c393886d0a22 0x127e24f86268edb 0x315a161c9ef0585 0x14d466e8b47091e) (w 0x25d4386462792de 0x6660cc80ef1102 0x4423b8c46713c1 0x10e2087c10f07d6))) (q (q (w 0x310432e43eb886e 0x3bc51644379096 0x199c5dd477f91fa 0x1abc38f877912d6) (w 0x15a41dd83b90f7e 0x1efc034899c8ccf 0xeec1dc839b109a 0x13a4333828f0fc2)) (q (w 0xe6c426466791f6 0x1ce433580ef1003 0xefc15585e50f3a 0xcdc1d64863877a) (w 0x23945e281a70e36 0x69c686810c912f 0x242c2ad8c09121a 0x1b6444b83010616)))) (q (q (q (w 0x19ac39d86f91372 0x218c588884d01de 0x233c61088e50926 0x23fa086c4bb09d2) (w 0x69c64b8063079e 0xef41dd845f138e 0x233c08688fd07ae 0x308447286670976)) (q (w 0xd0a086c4e91002 0x22041ac82730606 0x1bbc4728a91124e 0x1a6434b838d0dbe) (w 0xe4c46781231656 0x44808069032e 0x43465389048003 0x43f0828f08ca))) (q (q (w 0x3482000c10d1056 0xd6c1ae84d3044a 0xe3423a88e511fe 0xe4c46783bd0a32) (w 0xd0e1c688e4832f 0xd6c5908b8300f9 0x19f41c688e50ccf 0xaac2f2879f0df2)) (q (w 0xef448083bf032e 0x24141c988cf05da 0x98435f4197821a 0x225e2cd8bd706a2) (w 0xec41a282710ab1 0x38c0c045598616 0x12142a2835309ce 0x28aa071c59b0b96))))) (q (q (q (q (w 0x298c0718261155e 0x225c48585590dde 0x24342cd838d11ca 0xefc1c988cf032e) (w 0x40868905077a 0x38e0d383428003 0x6061de83bf155d 0x10b447f8b1b119e)) (q (w 0x26e43cc8393119e 0x3bc335873b0e66 0x2414071800111fa 0x146421e4001821a) (w 0x23f433f88fe81c7 0x38c155886305ba 0x43448283bd077e 0x634a800111f6))) (q (q (w 0x38e1de83bb057d 0x2272000c0011139 0x4426810d8736 0x166c1f98bee8003) (w 0x11f427189b2832f 0x233c21688fe857f 0x18c09083931686 0xef41dc86eb0306)) (q (w 0x117c10c42dd81de 0x233c07188ff0cd7 0x1f8233fc84d0726 0xb7433f807f034a) (w 0x1cec39989b91462 0xe6c42680ef145a 0x255c3f042dd91fa 0x1a422585450cff)))) (q (q (q (w 0x26ac21d896b0a5a 0x3bc51687370e3a 0x23f41df83bb0772 0x23ec40080011206) (w 0x112c33f42dd85ba 0x23ec21d896b00d2 0x220447f882b057e 0x308c5e086f901c6)) (q (w 0xee43e4871d0f7e 0x23941cd884d0776 0xb741c988cf071a 0x28c459d40698a8a) (w 0xb764d587c8857f 0xefc1dc80690a5a 0x2002034c0011206 0x36c0c0443b81c6))) (q (q (w 0x1a634a80690303 0x22720c0c181119d 0xe4c44e406980d2 0xbcc2538a2c8cff) (w 0x201c3dd8ae10a66 0xee418583091216 0xbce0008903077e 0x227403487410686)) (q (w 0x25ac469856e80d3 0x2b8438e8abf0a5a 0xeec1dc87bb0f92 0x24140008903077e) (w 0x6d41d8434380d2 0x308c37c8a1105e6 0x118c3f085cb04e2 0x2b8429685450b92)))))))) (q (q (q (q (q (q (q (w 0x15bc2c583b90f76 0x24141df87c9157e 0xeec000890300d2 0x2392179c34311f6) (w 0x162c2e582f3051a 0x2afc296856f0a8a 0xee43dd87c915c2 0x1a448283bf0776)) (q (w 0x644e80011206 0x1a647281a71099 0x37647f80dd01c5 0x372071cbc101c5) (w 0x146c1c988cf08ea 0x1d0a06ec89d05da 0x1d3c540428d8116 0x227441187e10eca))) (q (q (w 0x200406e8001120e 0x3bc02940dd913a 0x23f4086884d05e7 0x3761de83b901ba) (w 0x374086c67f0301 0x6063bf880081bb 0xeec1dc8be30f91 0x448380dd11f6)) (q (w 0x20ac1a98c7e81bb 0x21340d38881068a 0xe34472830b0736 0x16dc4d64343913a) (w 0xd4c2678069168e 0x242c5c48b790736 0xe342c588e50686 0x1f2437c8abf1776)))) (q (q (q (w 0x227433f88cf1846 0x2132034c001120e 0xe6c3df88cf01c6 0x11d40c040e38726) (w 0x2f0439c843b11fe 0xe4c46785190f7e 0xbb444e80dd021a 0x1a407188fe81bb)) (q (w 0x1f2455f8b35121a 0xeec08680dd120a 0x22740008907077e 0x14641c984748003) (w 0x41cb88b680d3 0x183c6564001913a 0x38e20f8c3081bb 0x612086c1f909d1))) (q (q (w 0x15d20c0c06b026e 0x3721a1c56915de 0x25d41d640dd8056 0x68c23643b98306) (w 0x25d41d841a384f6 0x17f457843bb830a 0x2eca1dec6250c46 0x56a1dfc40b1816)) (q (w 0x60a0adc4cb1352 0x280424b443b964e 0x6d42d289f08a67 0x42688bce836b) (w 0xf5c3d580388b4b 0x14641a345c98786 0x19fe35684e88b97 0x7cc50e46958a32))))) (q (q (q (q (w 0x14e44ef8be70db6 0x13ac5c9862083e7 0x19f438c8985067e 0xd243ad874f0ea6) (w 0x284644898d06a6 0x2f9a050c35d044a 0x9b4050425384a6 0x87c110811f032a)) (q (w 0x28741c6855d0446 0x2bcc2a282530db6 0x2ec1e185f703e6 0x129459282a10576) (w 0x12041608b9d0bea 0x105c58f81d3095a 0x1054200841b0812 0xd742d08c3107de))) (q (q (w 0x28634a85190b96 0x13a205dc48117d5 0x2ec0e981f3846e 0x2ee28c835d0d2a) (w 0x7ce28c81f306b9 0x9ac0fe81e11799 0x17b42fa8af30576 0x74c24082c1173a)) (q (w 0xd7434a80bb03e6 0x187a050c0a10a32 0x2045e440bb8a9a 0x7ce1c1825e8103) (w 0x7240e78c1b10fd 0x6041628ae483fb 0x26645cf867b089a 0x59210fc0010f7e)))) (q (q (q (w 0x45f840818102 0xbe450c81828443 0x94e2538cf88447 0x33a212fc28b11e5) (w 0x34a4462426b8abe 0x23cc5988cdc84db 0x8346128b2a8517 0x2dd433d82a70482)) (q (w 0x1a84487834f0516 0x216c4a188870f7e 0x338c598883911ba 0x1a8215dc00111e6) (w 0x66c42d42c181de 0xbc448744eb9072 0x2cc446e86a10516 0x13a41cb88c50517))) (q (q (w 0x216c0ab81211842 0x5460a8814909d6 0x299a0abcb1110b5 0x14e624184eb82a2) (w 0xeda2a6c6190be1 0x10c44cc45cb91be 0x299a218c509154a 0x19c2064c1510192)) (q (w 0x2f1417e8c3903da 0xaea2f6c00101de 0x13043fe42bb893a 0x54403184c19406) (w 0x13060a884c08c33 0x1fbc30c81a50a11 0x231407784c100fe 0x24a41cd885b072e)))))) (q (q (q (q (q (w 0x1aba1cdc4e908fe 0x69c28444c18dbe 0x1eec33b82fd0032 0xc1c181866d04fe) (w 0x23cc42d8943110e 0xaac665800111ba 0x23740468955044e 0x3642608341067e)) (q (w 0xd6c58885390556 0xe6c681896111e6 0x2832260c8dd02a2 0x67e18480df033e) (w 0x130406580d3102a 0x216c46e853911e6 0x340c4b080c91622 0x13a41c681510736))) (q (q (w 0x3241c682ba8193 0x13a429c80a91622 0x326274839304da 0x32e0d38c2111e5) (w 0x3bc06489190862 0x2d820a8c85b1252 0x322a15dcc6d13f2 0x9b21cdc3290646)) (q (w 0x11fc275415182a2 0xfaa0a8cb1102a2 0x2c5a136c7bf0e3e 0x3bc51b43eb883a) (w 0x2e8415582228983 0x3bc1dc44eb91ba 0xfc46358bd88a73 0x231461385388c33)))) (q (q (q (w 0xa843b8453991e6 0xd4c46e83410696 0x2584307815f186a 0x24dc26789bb09a6) (w 0x1a6c50886990dbe 0x1c6c34b874f07ee 0x54406586959252 0x2c4442d8787118a)) (q (w 0x30c060854c8197 0x6fc019837f19ca 0x32c25440c183c6 0x1e6c16885a48187) (w 0x26143a7862307ee 0x24b434d869707ca 0x3bc38d84fd1696 0x23cc61381a70197))) (q (q (w 0x78e4af88c51286 0x1e6c16883e90b49 0x1d3c311862507ee 0x88c34d8697130a) (w 0x2372168c1831696 0xa844e682d90682 0x17dc1f485f10b4a 0x1d3c31186250692)) (q (w 0x1a6c34b86df130a 0x250c00580070d32 0x134c4af80c30902 0x1172150c151126e) (w 0xb14392818100ca 0x42688ae50e02 0x15341f489ae8a9b 0x24dc4a188870692))))) (q (q (q (q (w 0xb44150818513b2 0x250c0a8893712be 0x1e1c4628b1110b6 0x6ec2138c9a8543) (w 0xdfc32488150712 0xa844b08c27061e 0x2e7c26789bb09a6 0x2c440a889370016)) (q (w 0x6ee3c3895f118a 0x105c150c98309d1 0x1840a880b90056 0x20e406181a50fde) (w 0x654588885b0336 0xe6c060430f8376 0x20e4187837b0bde 0x66c47988150fde))) (q (q (w 0x6ec0d381a1034a 0x23ca060cb1110b6 0x57c1a9837f0d56 0xfdc3cd84cf12c2) (w 0x1b5434b88390e9e 0x6ee0d080df0306 0x6ec187c4a71029 0x231406180c10377)) (q (w 0x216c0a889370f0e 0x400140c19622 0x30e00086708007 0x2b4a1c4c0010ce5) (w 0x43a3439b8002 0x16960008700884f 0x288a2f7c0010e29 0x438345f18002)))) (q (q (q (w 0x19ce00086a88ce3 0x19a2332c0010cc9 0x43e046698002 0xece00083b28d53) (w 0x266a36ac0010ed5 0x462647018002 0x13c600084f08e0f 0x10d238ac00118bd)) (q (w 0x416244358002 0x155e0008556858b 0x50213fc00104fd 0x415a41418002) (w 0x1c6600089f4856b 0x2d72381c0010e05 0x42bd471d8002 0x2ae00080aa8af7))) (q (q (w 0x1a1215bc001056d 0x463346858002 0x636000818c8e4b 0x258a1f3c00107cd) (w 0x433147338002 0x1cde0008b648cc7 0x1f0a39dc00115c9 0x465b47478002)) (q (w 0x6000810e8ed7 0x2d3c2408bd10e99 0x2143a6410f8322 0x1ebc081870e8903) (w 0xcce199860c8207 0x492017c393005d 0x66c54a412582ee 0x1dfe091834e8ee3))))))) (q (q (q (q (q (w 0x2e0456088990c91 0xe340a6839309c2 0x10345718d2900a2 0x1c723c3c085000a) (w 0x211c461812d117e 0x278c0e682a7055e 0x8046488203121e 0x8061e1800503d2)) (q (w 0x80e46689e31169 0x8041378271168e 0x484454851d04aa 0x1a7c1c98787084a) (w 0x2b8c6948051071a 0x5340a98085081a 0x80420e8ba28403 0x1ff4042840d088a))) (q (q (w 0x2852100c085081a 0x1f6a06bc0d701c2 0x22d445988cb0cf2 0x1c6a070c8c51186) (w 0x38412ac0ef15ee 0x10742628467197e 0x112c45483c308c2 0x8046948039088a)) (q (w 0x1a7c090840d010a 0x5640a6842502a6 0x214222845f071a 0x2d7c61d40e1881a) (w 0x21422280e1083e 0x35a070c201081a 0xe140f08331006a 0x118456086490fa6)))) (q (q (q (w 0xe408484451702 0x22a41e184e108be 0x4842068085088a 0x1a7c002800b02b2) (w 0x3840a68153071a 0x111201acd290402 0x35e206808508be 0x2dc2137ca1f0071)) (q (w 0x14d44654331983e 0xcc429c80ef1186 0x232a137c03904de 0x230c4598825110a) (w 0xbce212853905e6 0xbcc60f8cdd1095 0x9bc26784c508ce 0x38401a842501ae))) (q (q (w 0x111422588a90786 0x80401c840d010a 0x1a7c0ac81211a52 0x22bc0a68153071a) (w 0x1442068085088a 0xd620680850ffa 0x23c446d8c2d12b1 0x110a028c95b1186)) (q (w 0x1baa042c3e3083a 0xd427440d788ce 0xd464e87cc806b 0x3864d4803503ae) (w 0x113416c824915e1 0x1ebc4d7856308da 0x224c0a9c1a71332 0x13220acc8cb0616))))) (q (q (q (q (w 0x19942f8420188fa 0x21840d3859284df 0xb7616e8b3e85e7 0x117c2ce840f0475) (w 0xcc61f28a008477 0xc2c31185db05f1 0xe1669488ca85f3 0x11b41b383150cd9)) (q (w 0x1d943778795168e 0xe4e1fa8a72871b 0x181c06782a505b5 0x19cc35183550626) (w 0x33e0f786b10cd2 0xd5433682c51989 0x7be443894311ba 0xa9619f80410681))) (q (q (w 0xb6e47981a710b5 0xd0648782f10d41 0x127467181670cb9 0x59e46e88f31662) (w 0xd5c4d58a611449 0x1f243dd846d0a22 0x25544e18add168e 0x13aa1f1c8871286)) (q (w 0x1832206c30901be 0xaac496840f8322 0x2d5a221cba111ba 0x2eb44458357007a) (w 0xc0c18382ab121e 0x164e253860c8a73 0x1cb42bd46078e36 0x222c37786d90452)))) (q (q (q (w 0x188e3b28c23175a 0x221c4a1894d07c6 0x188c15b467392aa 0x250c33982531232) (w 0x188e28f8955110e 0x24dc311835719b9 0x13ac075840d102a 0xaac5d0892d0c1a)) (q (w 0x278c46e44eb91ba 0x1c2c30346239742 0x103435d46079742 0xd6c4b08607102a) (w 0xd4c46e88f31662 0x5409b8000881b 0x60c4b483f70692 0x1a2c33d89e90222))) (q (w 0x19b2000c0df0342 0x102c07040158cca 0xa3c12f41119766 0x97e28c8a468307) (w 0x212203cc0790bc5 0x23e22f1c8cd034e 0x262303c861034e 0x26634f8ab90702))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1062182780209906294825939099673),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(10,247603725516224686323537100806),(15,12214755382),(17,986406528108871734),(21,995415378846400626),(22,13826056343),(23,132505044115601),(26,14698537099),(28,14362787926),(35,4462669911486872350414054800654482),(36,66498410321676530493775905),(38,114363102011531),(39,8670956108524597166144),(40,6490995069910369124448569723273248),(41,47834259308566),(42,111829881547431942942285874),(43,4612194975767178207264),(46,103670001262959565684015136),(52,71032915284528045936205938),(56,131955221250102),(57,71032878373012853006155840),(58,3691708065215589379378009461702673),(59,1450151),(60,58034896413577013934284833),(61,932325396946477086),(62,11806479192865622065184),(64,139104396075234),(65,9335043359739870642208),(66,69521389052605890435334278),(67,71032029719146590541930511),(68,1819512526527094794),(70,1058466323049865370),(71,113808983597131),(73,37783396492972694723559456),(76,42041298014327739239642242684191645729),(77,62871263855890825760309384),(80,1058472920454709362),(85,3568508561317665510629469065947051408496967690),(92,8117414157133615882380),(93,1693419988130259017),(94,1040418382992457758),(96,1080944732324888602),(97,1823976541990764550),(100,1080984320984899696),(101,20106885878557182997556400210248458266),(102,4132561623151285133356),(103,38091735754146079547223765975945909532321244069894),(104,1116998271308333089),(107,63774047033422727061168142),(109,371),(110,76473745654661374050680946),(112,8670960626971927199878),(113,1058472920052482162),(121,118477903405421912725274630),(123,53199119357155448965939336),(124,105564860842038),(127,47524667728132812164930309793295630367),(128,1139543212648366268),(129,7748177509188844838934),(130,120960977592403),(131,968389382498607239),(134,15503515783),(135,594281042256097556076757401712),(136,1058466873409667279),(146,981886983817388059),(147,4612167953620597465105),(148,916146359274931756155043266610),(149,129202415288454),(150,12214255649),(151,139104395567159),(157,1414190210337841178),(160,222846737750257574251306500102),(163,66196141946249932333359162),(165,1134987379708313724),(167,126459072700619),(168,131956093378672),(169,299615343193502847287676911647),(170,581898013867880926772034002967),(171,16107044894),(172,5111617867775685849833351393320991),(173,66499000662538279307149450),(174,5111711971772808855189187672096916),(175,1139547609687883890),(178,132506923581620),(179,4868253730072366973605221719531568),(181,56825306493165181198278796),(185,121509928059022),(188,614088988508747883508341940279),(192,10551947481160811274251),(193,797233351043711040),(194,1288047087694594062),(195,1288047087694561294),(196,10551893411576601034759),(197,1121528813870399654),(198,170161124172583240076370522944585802842146),(199,66528037625912),(200,127008023109774),(201,37783175028475312430604314),(203,626470506330044367624853905523),(204,26296534919090934823247901),(206,68727597654096),(207,37783174906860529969782809),(209,508942495779119121),(212,9335173996571838972018),(213,1139543211574140983),(214,93702598165047054264844328),(216,65893320177534707198853134),(217,792339660444858289422978187312),(218,4169378527561963143185),(219,108202661326179745518772275),(221,5050914267512092084483130803871770),(222,869295894763380881),(223,869298093518168209),(224,9335174030111171895410),(225,1135026966689980494),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,111234457600773039487164461),(237,1135009366786129952),(238,14905419600110310195234),(239,99515601338502),(241,41210936123061253877660359395373211674),(242,1139543211708235809),(243,194621209362531),(247,326701980344701923074022205257883479891978),(248,1324114368224616454),(249,76473265746556739791331473),(250,39216688545572549826014866463673000076),(254,1612415116274950179),(255,1058470170803470504),(256,990912328974418034),(257,58035302350015978734583834),(260,13892722831),(263,563009333223759931),(265,1612345298024603689),(267,544997681681334304),(268,1058466322915647630),(270,8782716688776668839248514517295126),(271,247615513834305568113009352727),(272,247614305093061500953086279690),(273,16926990841650492131721238),(277,1751932143837470730),(278,62870636635070971071570060),(279,15772000427),(280,1121525514999603314),(281,139104060145757),(282,35737819283481),(284,517972787932479526),(285,132506923425978),(286,1121525515335147634),(287,1080983771161509969),(293,891425031574052344718489354278),(296,8043600154838469697559),(297,8855477611153751400601),(298,26297162157928485549760538),(300,1121528813870252205),(301,8043708259925788049435),(302,1139547609687761010),(303,71032915243979706371031154),(305,71335294263840300300902575),(309,1121523315238051975),(310,2028466291749552971558727704526862),(311,30226244867647978648715270),(319,14351832620417824284678),(322,1245217),(325,4868253730072292988437552559284250),(326,118211392954503),(329,10604478497),(332,1058470171138973835),(336,13893189777),(338,1414163272303001611),(344,11289668611578937106450),(345,2312442299146564760276648040136722),(346,34456525915544701768908806),(347,2028436574538595664740951072702495),(348,563016481458937935),(349,2398342469450127876118),(350,1058472916629209118),(351,2842816),(352,391843406298734618),(353,9335043395481851289746),(354,14351814606019314769930),(355,921139219441970303187357696050),(356,4125806661722910743014263376384913609589063714),(358,13023964301730452537376),(360,20106885878557181853853751396178018326),(363,563016481593196636),(365,1080969474289303585),(366,517972787999858726),(368,544999332760715296),(369,9335174026812368273522),(377,138549069316129),(378,549957784193497929607120731413282958934050),(380,931024605758256125914135322646),(391,1121528263039909912),(392,9298023808194401697969),(396,2028399433919380983149711151349784),(397,2434136759790973803798492227059736),(398,562982392370028573),(399,3210102781589172961294),(400,1116998272919207993),(402,8120827936),(405,188022327492678),(408,2028471242300673572443619741220870),(409,14362001467),(413,12885426230),(414,589433529093262897542433812401564720250903),(416,18136064266755552825303066),(417,69520318695538267999698986),(418,11806461178467179749408),(419,139103993348315),(420,23622975520),(421,1540278906819895327),(422,1712160),(423,32989308600346),(424,1121528814205984976),(430,15772434602),(432,932350685579051024),(434,105563720646689),(437,16980541628),(438,2515266397298923009767857142906908),(440,66196436616743308373516302),(441,12886081569),(442,1139514620849135674),(444,8892168412026620747834),(446,767579045237236939775961128998),(450,16912449590),(452,1841990940500246534),(454,960679253881880512021227913248),(456,1666451723256750181),(457,13355924648407215857675),(458,69823804979453883109982376),(460,777502511240898437642916806682),(461,1012721393541430119660534218762),(463,1499200),(468,950361788171845811),(469,35738154893360),(470,1441187618913452064),(471,64475265903537215234865257122017591328),(472,1441187618644951072),(473,309521584144435491191459741730),(474,1040445326933483655),(476,19647258430245742634549270),(477,19647110820264355939172366),(478,62476170258213150600646983293805625378),(479,1058470171944542343),(480,129206508986510),(483,1139543211641249949),(487,27506087995559712257204238),(488,7261360160768999016161786257326152),(489,132506722107595),(490,1139547611097432272),(492,8670956121173276352647),(495,927825093705998360),(497,39881586242154793436902133908132724768),(499,963203790936997240536834424849),(501,14832754830),(502,103375628089504463476916294),(505,1121528813870309583),(507,23623073824),(508,199018853261347),(509,1486246156383641610),(510,846849518568709254457546358856),(518,41377089686910275375493276264953020447),(519,1040445325859471446),(520,1062978719373934731),(529,130306826485875),(530,1135012671697158205),(531,37480390175752495332655132),(534,86441553801713007995387935),(536,391856600438267926),(537,856757880895007686586643243027),(538,8276050094276458866470414835113994),(539,792354167776081625900378226718),(540,1504246261309030414),(541,18136064199188913963876374),(542,132506923581647),(543,7505070978810781734718419558088734),(544,37783175023969513712836634),(545,2676403880956371528608055507274922307856105503),(551,4464621016031213133857),(554,36271648796553706618806312),(564,626472923849592661209804882034),(565,284756435391235136135400341510),(566,35737886392352),(568,67959316865511071794822338479277752352),(570,8338914727845095194738),(571,12470404365078758055954),(572,12470512451469814947858),(573,12470512453668838203410),(574,120410953375858),(576,72543186917134474973069424),(577,120410684416114),(578,1139543212648005808),(579,990912328907702387),(580,119860928594035),(584,114363102060679),(586,1558296054712582170),(587,188022327492630),(588,188022327394326),(589,1540278906014588959),(590,8855274911783164182555),(591,1728663),(592,13577366650333239451665),(593,1666447868322136114),(600,4464634545524208705568),(602,1139547609620996210),(604,856711332602670283501880361034),(605,187),(606,193520221159456),(607,1558295504352788506),(608,517963990765592607),(609,63779392602162),(619,86871082803233),(623,1121528813869981841),(628,174),(629,326709956585003475765550050731639445913631),(630,68727262109756),(631,1585335794150318160),(632,56831271426894235342286922207321514018),(633,3394561215127013769238),(634,1540294300586926150),(635,57491443542417847953778846112267059206),(636,10551947470165694996494),(637,8486322015906839584791),(638,3210048751038095417370),(639,12987588797364873723936),(640,104576031409769848825667615),(642,23623073872),(643,1855549572299366432),(644,17594266599438),(645,562985690770702365),(646,19647258443765338347929626),(649,194620672491619),(650,194621209395299),(651,792357794553666578273781809182),(652,129208120270962),(653,15705358563),(654,15436898419),(655,15705333875),(661,1049400838805782545),(663,1058472916428152946),(665,56826525291048662833821779714289778694),(666,563012083009683516),(668,156547503083042128428006817740758154731546),(669,1080977172481056822),(676,8670987648569691291822),(677,32644945174223510810738702),(678,26125590745149408267513019398759465249525490442255),(682,1058466873409249419),(683,247605841542286926641138581510),(684,792358098593123057195991621664),(688,1121528812326477993),(689,35738154893343),(690,1080977170870444062),(694,4464526432741584461856),(697,914318695018381448),(698,58830449360938),(699,9335174030106943537182),(700,562985691509047338),(701,1115125743146102711470055765401584230054576134),(707,37782289530698984778358806),(713,136901681160278),(714,13872496542763081728041),(715,16926990841650492131688462),(716,1639378441600868396),(719,9003029039695694815346),(722,218259769688136),(725,16174653585),(729,1121523314097250473),(732,990912328974868594),(733,1657386792527921232),(734,1657386792527921200),(735,1657386792527724592),(736,62129386946608),(737,7870367244415686452791706793541649),(738,7600923335263932358715),(739,72846304045475188767637681),(740,8523328116590299766815),(741,869298094524858513),(746,170161124192880507379636556270046649131042),(747,409868250168680467),(748,544997681681326112),(751,70730646814484620961644594),(753,864793393640194081),(755,134705409843314),(756,134705409581170),(757,12765628834200420999194),(758,421969577030705656456758333513648002187274),(759,222657816199240),(760,213311967363144),(761,136905372598441),(762,124258908258418),(771,1135012669817847841),(772,13724918087124272185396),(773,68723839270941),(774,14362820694),(775,139104933027954),(776,136905640812658),(777,139104664068210),(779,136355884990579),(780,901329760961728956335557140559),(783,206716307144808),(784,1693419988130267192),(785,594277112176858300195380060191),(786,206716307046456),(787,20771621605576233774097302412956287008),(788,120410952908914),(789,129207784562827),(793,14831714336),(794,1711436585663037532),(795,1711436585663037500),(796,18438295717155610491609113),(797,1711436585126035516),(798,1612398074918617126),(799,10884029392041627942946),(800,3357573164031870754841),(806,1450155),(807,70728027169676516144496746),(808,7583948832),(809,28723617905),(810,8388870173),(811,563012081130143773),(812,6107439133),(813,193522167316512),(814,1441187618913386528),(815,86446092128594904578514970),(816,8855491084563197567006),(817,3189129079498501617188107814150684140422447110),(818,1751918947952836614),(819,53175488817531951890484530488921219104),(820,1769933346462318598),(821,1085496717511090318),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,224307083640904),(825,179610698221409561374890615317449401709117292385878022),(826,15089887040847405711394),(827,3449143),(829,3514655),(830,3547451),(831,127008761372807),(834,23575307942155871548686342),(835,3481873),(836,1058466873409724530),(837,3514649),(838,11806461178465904492561),(840,3318043),(841,626472622171607639805522198643),(842,41377089686916921811170006811160076314),(843,3383583),(846,28455182449),(847,105563720744993),(848,17594266632214),(849,14499591230488700059682),(850,309504657042854804172140847118),(851,14794739135668052885538),(852,14942272545964605792262),(853,2398346975798534291481),(854,1040455773166362759),(855,416),(857,113812742193227),(859,3350823),(860,30225285546889652440727562),(861,1139547607540146290),(862,1040445322906624081),(863,15772295338),(864,277328793864097631546246447120),(866,1540294300586926102),(867,3186995),(870,3350835),(871,3187015),(872,3383607),(874,15089702383366206349318),(876,3547447),(877,8707921672960638042284),(878,10551893412126692425745),(879,3416379),(880,544759813427198308464242081834),(882,193521630052369),(884,1116992773347090489),(886,7084261373319203307553),(892,3547457),(893,3219787),(894,8523382168583599734931),(895,68727597850680),(896,36573880323514956138250274),(897,307042983687595643459164323846),(898,1504264403250921486),(899,1824026575273435208),(900,3285329),(902,10551803340134145040406),(903,30790016974870),(904,3318099),(905,563012083009577008),(906,1837537374155546696),(907,36572404385814731508932630),(908,37481165033591828967620640),(909,10551929453568162258970),(910,145657469609199642671983077534381105168402),(911,3514703),(912,33853944816827836666282018),(914,15054128499942016802848),(915,1035908187906162790),(916,3187027),(918,6491138615640113003696900110884896),(920,9150666053678626553970),(921,2535600812172100020686518409756689),(922,9335137998015349260457),(923,309515236398254127075517857826),(924,3514711),(925,1747451637243011144),(926,3383643),(927,1058472919582482546),(928,343),(929,118211392684167),(930,1085496717980590253),(931,34714767659307675242682296609782993418094194884642),(932,68725584298016),(933,63779392733266),(934,1080944184179867760),(939,100067437764751),(940,4665484102188652763256395961466894),(942,1116972981198831736),(943,1053922586415644778),(946,413),(947,9150512907648506642489),(948,8295815049477050233384640035700768),(949,279804675381586495686838599712),(950,4746653355892999837050313785360439),(952,6107160605),(955,37783396492999086157127754),(956,3416427),(957,199018785882147),(958,986372986628210710),(959,270248416054075421),(960,62870636662092568835793031),(962,14362001441),(965,27808651491856696322809878),(967,9187564043223227007144),(968,9335137995815252361330),(969,43432789884945),(970,11806479223652350337056),(971,37480832969646964994277410),(972,3416435),(973,193522435842080),(977,8389353504),(979,114859759342597481028821024),(981,47833453879327),(983,8121122872),(984,777474102996887604790609461278),(985,1400975),(986,1058470171944599667),(987,1585329197416046624),(989,420),(990,1044962122311327951),(991,428),(994,12765561280205473407007),(995,1000285777286429109445917474850),(996,424),(997,139104597410001),(1000,1080949682140225564),(1003,3948067152569081397327),(1004,8892123365033888587912),(1009,32438948806682),(1010,1010267275345448851108805279782),(1016,103371201321342812893478934),(1022,986402131404865678),(1023,139104395591825),(1029,1017933924591100018),(1035,58034933307062961994530849),(1040,616566985867709920896671506464),(1041,129206509232273),(1047,136904768463029),(1053,129207314391194),(1057,563016481593065532),(1058,14020088508102268911676),(1064,62870046267198069988769932),(1070,579425458704447166655320440862),(1074,193519415730207),(1076,819735405792378934),(1078,837749804301860922),(1080,864771402066083904),(1082,927840490828922958),(1083,981890280272166944),(1084,1135026965750218784),(1086,981883686357368922),(1088,11806208973589243486237),(1092,103371201177208933120139334),(1093,409860003831472142),(1094,10551929453568162258958),(1096,1139547061341700304),(1098,1135006073687965820),(1101,7505387883296789250697935456788507),(1103,11437499272096421175334),(1105,118211661652110),(1106,1058466873409716339),(1107,193528878202912),(1109,12482723894),(1110,277330306866190676790396420130),(1112,32039412249651836778307590),(1117,1135043460169924701),(1123,1657386792527667271),(1146,986406529787093127),(1156,936862535235526801),(1159,32989308665882),(1165,188030649032774),(1168,8043744286519219970071),(1169,1630431714076123171),(1170,1558357077675171922),(1171,11806208971389213605905),(1173,139103993348269),(1180,7505070978810781986962331767668786),(1186,986406525491798130),(1191,1121528814138736847),(1198,9731956871),(1206,1504264403250921542),(1207,563013732679901244),(1208,196819561537571),(1209,1657386792527921231),(1211,120410415964302),(1212,9187527987483609186358),(1213,10551947470165694996502),(1214,708176663915671796788658446358),(1215,139103993290962),(1216,113813010653326),(1217,113813010899089),(1218,3449209),(1220,28723126303),(1221,544999331955408928),(1223,1558314196654440474),(1224,8486484160886587252763),(1225,12214255646),(1227,3088695),(1228,655392),(1230,1932087675817869326),(1231,127006882013353),(1232,3383611),(1234,1080950781651853342),(1235,72539681625892216029675560),(1236,120960977551507),(1238,6174670880),(1239,8121024568),(1240,66528239034471),(1241,1058466873409683663),(1242,1117024664486985827),(1243,7584055375),(1244,3547423),(1246,6936831699963000815044237310640134),(1247,86441553801716306798895135),(1248,8855301932278463569979),(1249,544971292731113504),(1250,10551947473466041819150),(1251,13893157006),(1252,98416425255046),(1253,563012083009732650),(1255,11437526296992653131814),(1256,74960116142554318387806238),(1257,14020088512500382261301),(1258,1058466322848465050),(1259,563012083009585200),(1261,2629947),(1262,37781330205429911647502367),(1263,1139543212648366288),(1265,517946946456313882),(1267,1585333594590093344),(1268,3514721),(1270,1139544860908757149),(1271,139102986346675),(1273,1040449725382910154),(1275,1139539913039593587),(1277,2312442301262406305528384630046738),(1278,1121523315976298665),(1279,193521630437408),(1280,247616118444865889210602700806),(1282,139102919450778),(1283,111829918476942290041921591),(1284,132506990280849),(1285,9187537021625127215218),(1286,309519768837001462063827255318),(1287,104576326593708772664172570),(1288,3449175),(1291,206723823378488),(1293,19647221536770239666315286),(1295,391857152744226838),(1296,3416445),(1298,276899572657911084732245871725231149004965029429477410),(1299,1139547610090455154),(1300,481935743771099215),(1303,136352327991353),(1304,3416411),(1306,8486430102296889712670),(1307,63228026216470),(1308,139104932561077),(1309,1085494517078286505),(1310,13651113095330338922551),(1312,856725237389638869256136818714),(1313,13208413754460270542886),(1314,1044962121573064870),(1315,8338874179505261527154),(1316,8633787858466026315806),(1317,76472638710391065552306209),(1318,14020088509751536082989),(1319,1017933926738837618),(1320,1058470171138973869),(1321,132505111175335),(1322,9335174021863693795442),(1323,8486340030308973068315),(1324,136905372786864),(1325,3481969),(1326,409860003831472150),(1327,1040445877024571527),(1328,3449203),(1330,1044962122311000233),(1331,14698561690),(1334,3039543),(1335,968387732895285383),(1336,37783396492972694656450592),(1338,113812741693455),(1339,139103993192618),(1340,1540340481685938263),(1341,8080583716077746520086),(1343,9150449851753615007760),(1344,193521630044177),(1345,9298275992726473170974),(1346,13577366650333239771215),(1347,916142128071627735384957280306),(1348,8486466158039661658246),(1349,132502963167313),(1350,4612231017211802509372),(1351,1139544862318485692),(1353,13208413748962376736809),(1355,129207784136843),(1356,1058466322848465038),(1357,481935193277063238),(1358,1139543212648317098),(1359,1139547061341610099),(1360,8670987639222433071242),(1361,139104060407925),(1362,5839044630),(1363,1139544862318485724),(1364,139104932561010),(1365,837768498281513018),(1366,7084369466306188484638),(1368,139102919475402),(1369,1040455773166624934),(1370,12765709907790410670106),(1372,58035080966602087740874785),(1373,810742502202261534),(1374,864790096045736000),(1375,3481963),(1376,139104060407989),(1377,11585073225236054728730),(1378,16175136944),(1379,13355960682153647882282),(1380,75263971181234360897831026),(1381,1058472919313989746),(1383,4612194960923368349713),(1386,1657386792527913033),(1387,1135026963468754974),(1388,37783396492986988374745143),(1389,8486470663288824971398),(1390,562985691509030944),(1391,16174686381),(1392,3449191),(1395,1067421837338091579),(1397,12885426206),(1399,8634112159971199967296),(1400,277330306866150144393750085666),(1402,138555110105277),(1405,127008760971335),(1408,1080977173152145472),(1409,7600878292668978028559),(1410,132506923630737),(1411,139103993290906),(1412,1058466322915647686),(1413,62870046267196970477142156),(1414,1139547610761887925),(1416,159),(1417,1117010919182352567),(1418,9150512881256066441231),(1419,121509995208846),(1420,1139547610090717298),(1421,1085496718316494962),(1422,19647221500728248306376718),(1424,11806479192865622130720),(1425,68725584314442),(1428,139104597278893),(1429,10551803340134145040398),(1430,138553096110173),(1431,960749673774033640112840310822),(1433,981886983817895994),(1434,13356005721448725102666),(1435,1121528813870252208),(1436,8486470661086043594866),(1437,3408064),(1438,25233924197),(1440,34458149440711615975153682),(1441,1058466322848104590),(1442,16175136989),(1443,35738154827808),(1444,360305564456271886),(1445,360305564456271894),(1446,66498594717059124198318225),(1447,1040449725517127830),(1448,990912325082046578),(1449,8120926288),(1450,9297816614570505773147),(1452,886437612163876186140134916160),(1453,139103993348303),(1455,1139531116610969715),(1456,11584848044704326213661),(1457,76472675437228434505547921),(1459,8043618185727237677083),(1460,1035948325181456591),(1461,1139543212648366256),(1462,6174548000),(1463,17044175241230),(1465,127008761233447),(1467,1044962121035858055),(1468,1139547610761887858),(1469,1040453024387555530),(1470,4612231017210795745367),(1471,19647258394216945615552526),(1472,130306021081230),(1473,52174531574135881825911143057186021425),(1477,56630687948822),(1478,1085494517749383337),(1479,109412029908202684592807978),(1480,16174686377),(1481,9150449853955188408377),(1482,103371644007166290231484498),(1483,12765664862997775466522),(1484,8634112154473641828406),(1485,1040449725315375251),(1487,753696),(1488,8855419042361449373723),(1489,990912328974811250),(1490,13651153631026661310514),(1491,74960116241692341310070841),(1492,9297870661063897899023),(1494,517946396431958042),(1495,113813010128967),(1496,8855274888140710928435),(1497,1058466322915647623),(1498,11437373169657520111647),(1499,990912328102027403),(1500,8523413693231168536710),(1502,123617277192009961460531234),(1503,8670987648570161225843),(1504,3514715),(1505,13577348635934797389872),(1506,11437373169657520209951),(1507,8892141388778314014750),(1508,1139543212648267957),(1509,1035945575999725770),(1514,13208413754460270772294),(1517,132506722107533),(1519,1040455772629491847),(1520,1693419987324641335),(1526,124806650757288),(1527,1139547061006073971),(1529,30225396254380090508771338),(1530,120410080518298),(1532,12322934004626561294410),(1533,109416679050727388246532170),(1534,16174686353),(1535,990912328102273181),(1537,8043618172539877081231),(1539,1053962173398212751),(1540,1139547610493157490),(1542,50582836731921),(1544,1121528813870358736),(1545,12322934004626561294350),(1546,11437499272096421175318),(1547,1053941280395296874),(1548,66498004475292510776819745),(1550,11806208974138932191257),(1551,9150449851754554531870),(1552,193),(1553,432),(1555,9150666030035837517881),(1556,1117024662808625184),(1557,1080966170586767418),(1558,96718677800160054364004384),(1559,1139543212715114672),(1561,139104395690160),(1563,6490985157319089344654892337651744),(1564,1819518574713471015),(1566,124255217016946),(1567,7711459685072970612876),(1569,539804123892523433964757057568),(1570,508942496047562769),(1571,105563720712225),(1572,1288108112200589337),(1573,64987511238522682488291475),(1575,1139531664151781490),(1576,1540287703248683087),(1577,1139539913106604205),(1578,9187564043226314358990),(1580,8043744285425212391538),(1581,9187537018878160076914),(1582,1121530463137374361),(1584,1058470171944280203),(1585,1139547605325471858),(1586,9335169526511544615120),(1588,1324114368828596230),(1590,1288061931101593622),(1592,123617129618052973334986786),(1593,19260997664),(1594,292766964819165209),(1595,8670956117324985655441),(1596,810745251450986635),(1597,114363102445583),(1598,252569993078367505851036745734),(1600,792729752825061391),(1601,15906595026),(1602,517973337956999210),(1603,14020088509751603241019),(1604,139103993299132),(1606,1058470171944542355),(1607,1878069771338743868),(1609,32040223802816536584192010),(1610,12987070839973459787793),(1611,1040451924875935951),(1612,33853944816827836330737698),(1613,4462669911486872350414054800588938),(1614,1058466873409659027),(1615,111829881506892948957519927),(1616,6368939089060312379133258705018920),(1617,108203325485551235583762470),(1618,1135035763588415581),(1619,132506923434160),(1620,139104395690141),(1621,129207784677578),(1622,139104597450972),(1623,6641625099887354978334),(1625,8670956118424497135763),(1626,132506923581659),(1628,968389381894381703),(1629,435807790716356108556700885127),(1630,1121530463808970936),(1631,72542633438249964938723358),(1632,120960977551443),(1633,132506923524266),(1635,579425458704555253046377447483),(1636,1080977172749303840),(1637,517946396499173398),(1638,9731956875),(1639,1053929184693141537),(1640,8043645190834743615543),(1641,1121528814205984971),(1642,792729752825872427),(1643,981890282352779328),(1644,792729751214448679),(1645,1139547611097522384),(1646,35738154893344),(1647,856725236208822013031818412063),(1648,9335137998015349252265),(1650,55616380669045303061651592),(1651,708177872841491411418101317646),(1653,626446022704158281875865084041),(1655,1810464),(1656,8486466157489234174016),(1657,34759975013187609233186838),(1658,9298140900131283918875),(1659,8634112156672665083962),(1660,9150666051479267893455),(1661,8892371093253386789040),(1663,86871888109601),(1664,927847086958428193),(1665,1139531116342124698),(1666,1035933478015516705),(1667,1012665177679282912195445588002),(1668,9335169515515353694236),(1669,203417369329699),(1671,132505044336838),(1672,20106845313730116569565395107298164752),(1676,542275771476216340261331058721),(1677,120960977617035),(1679,1044962120431689863),(1684,183),(1685,1053947876525031457),(1686,981890282486972449),(1688,1135044009724444696),(1690,16175046832),(1692,11437526317883373985814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e602f838302e9 0x1bb2375cd290259 0x654051878100b6 0xd9403c869f188e) (w 0x7fe5f681fe80f3 0x210460f86ff09e1 0x1efc3d5871f0e72 0x1e2385c3cb033a)) (q (w 0x1f6203cc36508ca 0xd94623869f0066 0xdc23c0c1950512 0x26743df437188a2) (w 0x8dc20847878796 0x1f065d888c48823 0x1f0e267864915ad 0x1a123e6c74f13fd))) (q (q (w 0x276c1a247d3807a 0xb1439d47d99586 0x19ec4f4818113ce 0x1f8626988931292) (w 0x1fbe26a89e907ed 0x32a2400caf10c41 0x133c04148078702 0x61403684f69057)) (q (w 0x23ac09c88cc89ef 0x6142a684f6909b 0x19a407944f78d42 0x13e44bd806d01e7) (w 0x134c16b454d8302 0x113422884f690c7 0x13de3df8bc10cf6 0xd541ab82050d81)))) (q (q (q (w 0x22161a289c3139e 0xa06141828106c9 0x32ca03cc28f00f1 0x19e4007428388fe) (w 0xaac261467981a6 0x225e2038bf48987 0x1a2244cc70703b9 0x11f4641468989c6)) (q (w 0x294210809c913b 0x1844ae809e814b 0x65434f83650062 0x30846238b111842) (w 0x30841b248a19622 0x311a457cb111153 0x2c4461088af0062 0x2414384e8915f))) (q (q (w 0x311c0ca811f01aa 0x22143c3650d3e 0x95c14382e50436 0x22bc0ca8029014a) (w 0x2c441b28c4701f6 0x32e462340299842 0xbca10dcc211622 0x340425380d10572)) (q (w 0x311c23282db08c2 0x308458888a106ca 0x152c1f88d2c850f 0x9c2b3853f0a1e) (w 0xe1c05281e100c6 0x34ac06a858d0622 0x12240b080a102da 0x1a7c457844b032a))))) (q (q (q (q (w 0x11846808421094e 0xbcc1b2846505b6 0x190c1438d05000a 0x1c450841d083e) (w 0x311c07d80290436 0x1d2a013cc211622 0x9c5d185f9136a 0x190c17982871a0a)) (q (w 0x1074014821b08ce 0x107c20a84a701a2 0x22841b28c4708ca 0x187a013cb111842) (w 0x14fc2a287650f5a 0x311c25380d103ee 0x12942f38b111842 0x244d88d0507ba))) (q (q (w 0xba457a86170706 0x3ec34f80270bee 0x119416d84a701a2 0x2c444508365188e) (w 0x12e2013c4bb1842 0x34ac1f887bf1782 0x1294233848901c6 0x34b415c8d0507ba)) (q (w 0x1c3248bff05e6 0x105425380d101f6 0x340423282db083e 0x1074013836508c2) (w 0x1a7c4508421032a 0x1e6108b11188e 0x119c09684c31725 0xf742a0821b03f6)))) (q (q (q (w 0xae430f8d050a8a 0xbcc3d686ff0bf2 0x2e8c30b864b0eca 0x5d406a80071936) (w 0x107c68082db004e 0x119423084150842 0xd9420e84a701a2 0x2c444508c470d3e)) (q (w 0x166108195000a 0x1e23f8149098d 0x140038bb70dd9 0x13a2013cc210d3e) (w 0x138c013402980f2 0xbca013cc210d3e 0x1a7c23f81491496 0x31e427440799842))) (q (q (w 0x1e420386ec814b 0x1e60138c21000a 0x138c0b782df02b9 0x1bb4069847f1896) (w 0x311c0028195080e 0x38e3178c210d3e 0x1e4071814d1a31 0x14610869f004e)) (q (w 0x5e44b340279622 0x278c1d18cca80f3 0xe0c1c0800c81c7 0x3ee54d8d2a801b) (w 0x2afc69583f90e8d 0x16d4377878d0f72 0x28429386050c06 0xeac3b287c9089e)))))) (q (q (q (q (q (w 0xc2c56c87af135e 0x308462384a701a2 0xae468286eb06b6 0x344696860705b6) (w 0x5766108c47094e 0x1bac1858aa30f5d 0x107425380d102ba 0x311c20f836508ca)) (q (w 0x9c440b415d9842 0xc2c1a98c030756 0x454096804702da 0x57408b80fd01ea) (w 0x178c34f8027032a 0x107425380d11a02 0x30845888c470842 0x5761cf820281fb))) (q (q (w 0xf840ae852f01f5 0x34b422580050786 0x212c013884d1a02 0x5d41a9816d01fa) (w 0x34c0ca8421083a 0x2c44610869f188e 0x10840b680c7094a 0x65407a80d3083a)) (q (w 0x2c44610869f188e 0x192c06a8616818f 0x80c3038353008e 0x12244db8b1309a6) (w 0x2134696869f032a 0x311c253884b004e 0x205a07dcc211622 0x35408d8c03014a)))) (q (q (q (w 0x311c0ca80471832 0x11e1b2869f00b6 0x58639882bf1481 0x19ec12081890aad) (w 0xd3c2e0820d05e2 0x63c09687bf121e 0x3446828d290a8e 0x181c04c881682df)) (q (w 0x2dbc26984e900c6 0x36408b8115136e 0x5bc0b08467094a 0x112c07d804706a6) (w 0x21344768d2d0bc6 0x1194479884b004e 0x16c01b8d0101fa 0x1a7c00280c70dda))) (q (q (w 0x107c253841d06ca 0x11e6108b11188e 0x34ac27482370d7d 0x112c02383c31536) (w 0x1bb468080271a5a 0x30840028b11018e 0x30842308364808f 0x13a2023c0471622)) (q (w 0x1ddc16d4099805e 0xe04174859f0c0e 0xa3c1408c9b001e 0x34ac28d83ef0066) (w 0x260c04f80a3162e 0x1bb4274807f1046 0x9c0028195009a 0x22a403080d11a0a))))) (q (q (q (q (w 0x2c44610869f008e 0x3e5888c21188e 0x14442f082ab0dd5 0x17e459d87991a56) (w 0x1b6a026cc2101a2 0xb6c2e9828f052a 0x11c30f89b10a8a 0x162c2fc83650a3a)) (q (w 0x181c0688863009a 0x34b468287650f5a 0x2c4461085e3004e 0x31e33a8670809b) (w 0x301c2098c790145 0x13a40fa84290702 0x14441f8856f0b16 0x340469681951a56))) (q (q (w 0x3ee34f836500c2 0x139c07d85a117dd 0x341459d8779009a 0x2c440138c210d3e) (w 0x2ce2026c00f008e 0xae416d40fb81ea 0x10a42d0859d0c0e 0xeaa07ec0d10812)) (q (w 0x34a45a68c1f04e2 0x12fc42583530242 0x34ac1f885010972 0x1efc5e0819501fa) (w 0x30841b2805b1a0a 0xac0238adb08ce 0x34040138d2d0bc6 0x3c14280fb0dda)))) (q (q (q (w 0x2c44026869f000a 0x29405340fd9842 0x29602d80d50226 0x2940b68c0310a1) (w 0xd94376805b01fa 0x1a7c0238005032a 0x9c0158b111842 0x3c142804d01f6)) (q (w 0x2c442538c46801f 0x34d2007c00f1842 0x133c4db82db051e 0x13a46108b7b1a02) (w 0x2c44052c417009b 0x122c5a040fb801e 0x1de424a84bf0ade 0x162c3df8b3b1782))) (q (q (w 0x34ac20983f10852 0x2a400585290a5e 0x2e6808d2d0242 0x13a41cb89e30259) (w 0x2e6c1a985e30016 0x1840b681750242 0x30840ca849301f6 0x3c0238b11004e)) (q (w 0x2c44610836501a6 0x2e5888c210d3e 0x2c2a054cab909d1 0x65460c81751806) (w 0xd9207dc3650d3e 0x3ec6108417009a 0x16c013800f008e 0x1a7c002800b0dda))))))) (q (q (q (q (q (q (w 0x1366108b1106ca 0x140058ccd0dd9 0x3ee6108b1106ca 0x1242148bfd0b5d) (w 0x1a7c02d802b0142 0x218a07ecc2106ca 0x12421441138b16 0x2941b2869f00b6)) (q (w 0x3430380fd0226 0xcc08b811b04ae 0x3ec0c8809f0146 0x1bb4068805b009a) (w 0x129c34f83651a5a 0x1461081950016 0x3c0238b11004e 0x12ec6108b11188e))) (q (q (w 0x20243288814800b 0x2de2005c005094e 0x228c252400d8b42 0x140c124863a801f) (w 0x17bc2dd85bd03ba 0x16ea013c6030766 0x9c22b8b530c62 0x1eb418683050c3e)) (q (w 0x1d944d78a210f1a 0x2c4469540278d5e 0x339405f8c3e808f 0x193c084404981a6) (w 0x32944db4025804a 0x105448b89550996 0x10740b4846108ca 0x29c0248025023e)))) (q (q (q (w 0xdfc002838b013a 0x305c19482970066 0x654023837b06ee 0xc8c2e5403380c2) (w 0x6fc0ca805f182e 0x2142024c0470066 0x17242234025804a 0xc404b8859010a)) (q (w 0x230c012811f071e 0x245a012c4170716 0x133c20e8025136e 0xa7406a895502ea) (w 0x6540de83b7182e 0x11c01981bf000a 0x47404d40258092 0x6540ba8031883a))) (q (q (w 0xc8c60b82910092 0x11c01981bf004a 0xf0c68f875e809b 0x1c7c0b884390096) (w 0x26dc3df894b099e 0x245c4aa8567031e 0x18c225846108ca 0x13408c80f7014e)) (q (w 0xc8c4ac8c170522 0x6540128301065a 0x1240238033037e 0x305c1488030804b) (w 0x1842018c1bf0646 0x305c25482eb146e 0x24d40778031037a 0x50c0a480c510b2))))) (q (q (q (q (w 0x9406980b902d6 0x65401981bf0092 0xe2c46180050f0a 0xe3c42c4025808e) (w 0x9440981a10063 0x6940184025808e 0x9602380250fda 0x94667838f008d)) (q (w 0xc60618088804b 0xd22019c21f14b9 0x11e38a849907ca 0x26ba024c06d0da9) (w 0x8e2025c9991516 0x15d2026c0190036 0xbf2020c0410086 0x16cc274405b8556))) (q (q (w 0x2165c5893280bf 0x24ea044c35b18e9 0xec05540978d8a 0x2764158b9e8137) (w 0x20204fc2cd0f35 0x133c1fb40a58a32 0xb444c28b3c814f 0x2ae4bd81390d36)) (q (w 0x19dc50882f9092d 0x1040c240b9930a 0x6c01d85328083 0x14245cf873907ca) (w 0x26643df8aa50d42 0x2fe51b887b1262 0x266448988730661 0xec00d8431173e)))) (q (q (q (w 0x1ce424b86a10a12 0x34e55280c58f7e 0x1a2c33d86ef0135 0x1d94350850919a2) (w 0x24c447588bd0f7e 0xe24023409b90f6 0x33d4259887b1262 0x2d401d89e9173e)) (q (w 0x126400d86a1092e 0x11e28487bf0e72 0xf941fe86cf0e75 0x2e7c4cc873909ea) (w 0x9c459b40d58f7e 0x1ca42f840f78896 0x136422683ed01f7 0x1eec5cf89991422))) (q (q (w 0x23cc0c18b3681fb 0x34c51a8aa48213 0x61402187868227 0x1134628846b00d6) (w 0x266407689b91422 0x4565c58c230f76 0x1ad208bc7a31035 0x61208cc1f10186)) (q (w 0x2f0433d8b971162 0xe845c1411b8f7e 0x2dba08fcc15023b 0x1ac4334806b026a) (w 0x305417e830d03e2 0x50e61186d90556 0x19940ee83570b85 0x1a340c380ed0186)))))) (q (q (q (q (q (w 0x4d43ad86f91372 0x114c3c9865b0262 0x219c45f8b030fb6 0x2e404b41619172) (w 0x25e50887f11422 0x1bcc61685591279 0x33cc04b893b11d6 0x227a04bc33301de)) (q (w 0x5a62a28625132e 0x10c202dc0ef00b5 0x9c4025416b81de 0x307c10b885a8097) (w 0x22e20b6c84b10be 0x22fc0778867022a 0x19444a6411581de 0x454089416f922a))) (q (q (w 0x5e6332876e82e3 0x44e089811502dd 0xcfc1d2817b1095 0x199a08ac2ab175a) (w 0x1abc36f87650dde 0x232c21688e282df 0xe4406a417b927a 0x60e01c86af0f32)) (q (w 0x2092004c0091771 0x1a8407789210ee2 0x6620c4c1250c1a 0x22f4418893b0616) (w 0x134c639842c8343 0x6f618580ca834b 0x196c1f280211401 0x27a424c834b05f6)))) (q (q (q (w 0x1bdc02e81350da2 0x30b42b683b90dde 0x232202ec30b06b6 0x6fe46088bf0e32) (w 0x9a0f0c35b0c4d 0xd6c29a41f78a8e 0x7ee425860715ae 0x2184101cad700ad)) (q (w 0x8de4d289ac8437 0x95e3098381151d 0x2322140c28f1411 0x183445a88b302c2) (w 0x3bc06287aa82c3 0xa161ad89d0818b 0x238442f86a50fe5 0x230c0f088c4850f))) (q (q (w 0x22d445f88671166 0x3bc0aa88b88523 0xa5631f81ac82ab 0x1f6c14bc4531331) (w 0xa14430429d81de 0x14541c48762850b 0xafe59e89468573 0xb3641287711179)) (q (w 0xb464d6842f0929 0x207c41988851079 0x335c59984d50556 0x308c36c86f905a2) (w 0x20c41ac87d885cb 0xb9446a88eb1276 0x61436e8397059a 0x1efc2748a310cf6))))) (q (q (q (q (w 0x5dc34f85b11676 0x140441b42e5824a 0x2ccc26884d508f2 0x60400182d10e56) (w 0x1de433d8923030a 0x3bc07580e51462 0x1a7c3508b3b0f7e 0xba6166812502ee)) (q (w 0x1a840c480d90141 0xd641a242eb824a 0x23ac49d88310df2 0xbac1748c2311aa) (w 0xb940bb869f059a 0x12c23642e59a52 0x213409c8b9311c2 0xf1c5608bec85d3))) (q (q (w 0x166c0408ce109ce 0x235c10f88b285d7 0x251c10f88c885e7 0x148430c894085f3) (w 0xb1410f83118f06 0x1efc33d8181003e 0x2212191c9230d42 0xbac19143298556)) (q (w 0x1de42d8862f05d2 0xc8e17283971676 0x11b44f383671001 0x23841a285f90f2a) (w 0x2d9c67a886b1726 0x1efc4f4884d0272 0x1d943d68c230df2 0x134c3f088ca865b)))) (q (q (q (w 0x61435082d11176 0xcb4198c7bf0cf6 0x28c42d885290646 0xef2191c3971676) (w 0xc2c4f383450492 0x23ac49d88bd056e 0xc8c43d893111aa 0x27a42d88529072e)) (q (w 0x1eb461186f90f7e 0x4ec06643238eca 0xbac303886316fa 0x11bc09c85011a56) (w 0x1e1469685e301a2 0x16c42948323000a 0x2cec51886df05ca 0x236a066c4e902ee))) (q (q (w 0x175c33242eb956a 0x22fc46185f107e2 0xc8e3df867b0302 0xc8c01982c50621) (w 0xb4417c84d113ce 0x1a840c0892313d2 0x1efc33d818500da 0xba435082f305f3)) (q (w 0x28c431785b1072e 0x29459d87791246 0xba2188c4e9019a 0x28c41cb8331072e) (w 0xc4627483111676 0xa6c2748bfb14c9 0x34ac62c83f10aba 0x7940528c4f078e)))))))) (q (q (q (q (q (q (q (w 0x2cec3bc8365000a 0x10bc0ce40a582ee 0x4b40778b6f131e 0x34459d8a310272) (w 0xe5c002878502ee 0x178c052860709d2 0x33417281770622 0x270c185804a814b)) (q (w 0x24ec69488bd019b 0x2940bb8d2d11d6 0x259c1ad8ac2814b 0x324a0cec8f71192) (w 0x81414a41e5917e 0xb961ad87d88537 0x36407780a10c19 0xc8e538893c8623))) (q (q (w 0x22e2196c0630321 0xcc6473891d0ab2 0x65e0cb841716f5 0x29429483310306) (w 0xcc66948c230df2 0xd5c10282290af5 0x270c5d6889f01d6 0x1d9c52e888b0fb2)) (q (w 0x96c48e89171172 0x239c489887311a2 0xcce61186d902ee 0x60c2e3834d19f5) (w 0xcc4199851f0a52 0x247a198c0a51a52 0x234448e88b9185a 0x1bfc471437791ce)))) (q (q (q (w 0x222a1bdc8e11726 0x60c1bd837f865a 0x34a461186f906ee 0xcc605285290662) (w 0x170c34683570f8d 0x18321c3c6650186 0x286c1a980ef0f22 0x34a445c876719ba)) (q (w 0x29446888e70662 0x19c16782b48717 0x1424350870f00ca 0x9a467d42cf99ba) (w 0x9a61eb845f088e 0xe7413484e70311 0xe3e1c58d2902ee 0x6221c8c2891719))) (q (q (w 0x5dc694839d04d2 0xf1c62c43a58716 0xe3c1c883a5100e 0x34a40bb839d04d2) (w 0xe2c22f83310716 0x34a43b38cdc8717 0x239c468891f06b6 0x17321c7c38b014a)) (q (w 0x151422f8d0f0832 0x26141d8862504e2 0x1e6c3ad87530df2 0x233447088e31726) (w 0x3d45aa87c4874b 0x119c34c8b4f1462 0x18c04583cf09f2 0x111c256840307de))))) (q (q (q (q (w 0xe9422f83d713e6 0x34a41c7838b07ae 0x2f84108866e81eb 0x26141b383b1178a) (w 0x4cc30286f90db2 0xb843ad87530ada 0x18343cd84d30196 0x2e4c470886b11ae)) (q (w 0xcc446688e31166 0x232a065cd290716 0x1e8c4b38949037a 0x69447c41bd8272) (w 0x18341c581bd116a 0xcc407a80cb1a52 0x65c04b40cb89d2 0x22f446a80a51222))) (q (q (w 0x5a204bc0cb1a52 0x3d655987bd03d2 0x2f8432d83e90779 0xd5c49d830b10f6) (w 0x1bbc3d683450762 0x2f1436b86d113d2 0x25c28f80f50c1a 0x29448885b10a52)) (q (w 0xaac475893b0616 0x32c46a8d29117a 0x22f418588d50646 0x32c475893b1a52) (w 0xf0c2258a1e812f 0x21f451d8289171a 0x24840d084e7189e 0x4bc1ce82690c1a)))) (q (q (q (w 0x2354052891102ee 0x32c69488bd11d6 0x99c2e64097812e 0x112c4f984470832) (w 0x15142748349148a 0x1720b4c3d70c4a 0x27a40b4860d1242 0x30b437986f7130a)) (q (w 0x22f41858097127a 0x2354475893b1a52 0x32c43d89311222 0x5dc680405d814a) (w 0x5dc1b280a50132 0xb14336405d80ba 0xd5401e8279012f 0xadc4458a5d06ae))) (q (q (w 0x257c155890f0fc6 0x4e44a3888f1192 0x221c4a18032814b 0x32e328805d118a) (w 0x24740b4c767042d 0x34a466480cb1232 0x194449b40cb80ba 0x17406581979222)) (q (w 0x68622d85068197 0x222a0d2c0631691 0x2374613844300c6 0x34a4065805d118a) (w 0x23845c98216837b 0x14a40c1837f04cf 0x6f469480cb0856 0x24dc2ec88bc837b)))))) (q (q (q (q (q (w 0x34a402e81bd1276 0x9a6237834a837b 0x22d20dec1a70379 0x21bc4738d290066) (w 0x2334475828991da 0x14a41bf818285c3 0x6940c841838856 0x23ac6948182834b)) (q (w 0xe7a0c1c2e1119a 0x28dc3c24323837a 0xc8c09680ef000a 0x23ac0c180050f0a) (w 0xc440554183837a 0xc8e01988c4837b 0x2372198c07f0321 0x34a402e834984ce))) (q (q (w 0x231461381bc8717 0x60c694805d12be 0x1b943f941bd8716 0x25ec34b874f1046) (w 0x34a4464831109d2 0x60c06581bd0716 0x33940dc8cea871f 0x68406c88cb14fe)) (q (w 0x1d9452e87a3059a 0x14bc374830b0602 0xe2c694830b10d2 0xa645ef838f037a) (w 0x13a40c185190196 0x6f60de838f042e 0x271c06c808b021d 0x23144af83d70156)))) (q (q (q (w 0x78c30640ab89d2 0x60c02e8c270156 0xe2c09c8d290196 0x18c077840e8157) (w 0x2324087c88b14ba 0x19c4683871c8307 0x2974268845701ce 0x219c4618b9f1332)) (q (w 0xc2c1898315117e 0xdfc30682170272 0x34a406580ab0306 0x1202055c38b037a) (w 0xcc43f341838116 0x286c0d184e91242 0x24ec49b88bd0616 0x32c69480ab11aa))) (q (q (w 0x32e17080ab80ba 0x22d20dec0ab073d 0x233406581bd021e 0x69c055c0ab11d6) (w 0x43e41184e88197 0x88424c41bd86ca 0x1344136817d00d6 0x1d943a784510a0a)) (q (w 0x1efc39c8bc10866 0x143c28c231372 0x23ac476886f11ce 0x2ac065805d11e6) (w 0x5f603189c680bb 0x4b40778b6f0b92 0x1740028785073e 0x17605580cb109a))))) (q (q (q (q (w 0x2aac4f488a71791 0x156467081ab0dee 0x238c2fc898a8157 0x23442298b9311c2) (w 0x32c05584e88197 0x238445987dd08a6 0x2ae694805d11a2 0x162065ca9f00b9)) (q (w 0xcfc04a8681048a 0x4d44d08687058a 0xa1c5bf86ef0dea 0x114c58e835b00fa) (w 0x1fcc58a89670556 0x1660bb888f1192 0x25656e89c31195 0x25448e405980b2))) (q (q (w 0xb141f3405980b2 0x1b8c336867b03c7 0x9dc139811d0606 0x27740758030848b) (w 0x4d40988245141a 0x259c1558273050e 0x223c46487f3162a 0x6b2122c177128e)) (q (w 0x9b635a82f514da 0x9b406181350f25 0x9dc2cb80e501d6 0x1fd4155830b04e6) (w 0x14a446588931292 0xa1e694801e84ef 0xd6c143830b0125 0x32c02c824504ee)))) (q (q (q (w 0x24e2b48d290156 0xc2c172817f1419 0x5dc0498b031752 0x2ac0658059048a) (w 0x247a02cc5691a52 0x16448988b902de 0x32c0558d290ad2 0xde439a8aaa80b3)) (q (w 0xdec0d584e11792 0x164694805d1166 0x251c2b4816e8127 0xe62055c8c912ce) (w 0x20ec09083bb1902 0x273c5b081e9107e 0xec437786d11342 0xef20d5c30b0556))) (q (q (w 0x1b444f487ad13ce 0x1b04102889f0dae 0x16c4294835706aa 0x2524449830b0122) (w 0x904061826c848b 0x305419f801d040a 0x1bbc36889a1139e 0x4d40988245068a)) (q (w 0xc2c15585690a52 0xc2122c9491126 0x1b7c0c2839900d6 0x227c36b86d30cf6) (w 0x39407586c1040a 0x1f64111835706aa 0x224c4a481ab048a 0xa3c04885b10ad2))))))) (q (q (q (q (q (q (w 0x29c418582ab09d2 0x2a7c055801f0616 0x17469480590126 0x1d9c538891e80b3) (w 0x24c54f80ab00b2 0x99a02cc05d1a52 0x164048c8dd1a52 0xb241aa8cdc8127)) (q (w 0x9e433e8799023a 0xadc6118b3b04ea 0x223c464895f0556 0x285c2a040ab928e) (w 0x7e45e2860d07ba 0x1d3427486d1130a 0x13942aa86ef0de6 0x5440bb81670762))) (q (q (w 0x1b6463489ce82cf 0x1ad428985e50f3e 0x4c36a80c30ec6 0x13942aa84670e9a) (w 0x4d4098849d1a06 0x221c2b481770242 0x139464441ab82a2 0x6ac3ec83531382)) (q (w 0x1f044628c2702ce 0x15a431780ab00ba 0x16469486510a52 0xe5c0b440ab8126) (w 0x2ac48c891d09d2 0x5bc4b340ab80b2 0x25820b3c9471192 0x15a40b38c2714e2)))) (q (q (q (w 0x24c02c8d290ca2 0x5bc45c40598156 0x244c48f84e9072e 0x24c2b480ab00b2) (w 0xd5413c829480b3 0x2c6c02e409386ae 0x6ae0aa84308157 0x9e4035806d0af5)) (q (w 0x7e615b850904ea 0x34a423a81ab0c19 0x6ae02c851900ba 0x246469485d91171) (w 0x1640d5891d0156 0x2ae07780b880b3 0x38405cc3b509d1 0x17402c840b19de))) (q (q (w 0xc74271882880b3 0x22d415584e111f2 0x166c5f741ab919a 0x1b841128cc28447) (w 0x6ac11188f90bf2 0x22d415588f700ba 0x101402c839f119a 0x6ae02e8b1b00ba)) (q (w 0x6ac111c65111e5 0x6920d5c05911ce 0x27cc4ea844b0242 0x13f20d2c40b07ae) (w 0x29ec0908b4b175e 0x22d40d2860d01de 0x6ac20580591a52 0x3bc38b405980ba))))) (q (q (q (q (w 0x14642028aa0834b 0x69c02c41ab872e 0x102c2718486848b 0xf34239814284cf) (w 0x50e07787ab0696 0x1efc39c839f025a 0x2334437852911ce 0x91447b80050f0a)) (q (w 0x1402e826700b2 0x9160bb80590d3e 0x97c23387410695 0x15545a881ab025a) (w 0x5dc34f805d09c6 0x91402c80050f0a 0x6ae0b588c880b3 0x232441e82ab16c1))) (q (q (w 0xa5c360424591c2 0x15e41068303044e 0x259c15582b71642 0x251c44788e11192) (w 0x1bbc02883770b62 0x97e69480590eca 0x232c44989490651 0x22fc4338d1084cf)) (q (w 0x30b45908795149a 0x1bbc14b82670bf2 0x1eec33b87650f72 0x14412f837b012a) (w 0x16c402e8a9f06ee 0x16469487650dde 0xd5c1aa829a84bf 0x1f044e18345113e)))) (q (q (q (w 0x221c4a188c5184e 0x1eec33b87650dde 0x148c292897284db 0x14a4328826c84ef) (w 0xec415580928533 0x21cc3b388b90ac6 0x1d9437782991226 0x14a413687bb0cee)) (q (w 0x24e049834484db 0x34a4614826d1991 0x6b212fc1a704be 0x31c4310889f0416) (w 0x17e452687250d6e 0x32c47c41ad8556 0x19dc1cf88b5035a 0x1d3c3d687b90f76))) (q (q (w 0x23dc47888e70eca 0x16443788ed119a 0x1ac16240cb8a52 0x109c2f88b2b0e1a) (w 0x239c0658222835b 0x1ce40a140cb84be 0x50e00287850f7e 0x32c0a1839f0259)) (q (w 0x21bc46688f711ce 0x1d72065c52904be 0xbf45ef80d90dfa 0x2acc2ae81e9072a) (w 0x4b646480350f7a 0xd5c0a1c227067d 0x4d400c83070af6 0x16c38d888d178a)))))) (q (q (q (q (q (w 0x19dc33e812d0c1a 0x1eec61182ab0cf6 0x256469488c90f7e 0x1744a3888f11c2) (w 0x22b2096c0590a3e 0x1ebc4d782490bfa 0x2e4c4cc89c3068a 0x97e294886b1166)) (q (w 0x3d600f830b01e9 0x3d430680ab003d 0x34a412f87bb0a3e 0x16c40968c230df2) (w 0x1df207ac0cb00b2 0x3bc38d812d8242 0x1efc33d88c904bf 0xa66104897684db))) (q (q (w 0x231414dc1a10fb6 0x9b43b287bb0156 0x3d467c860d1a52 0x32c02c851f00ba) (w 0x31b400b8b2a8157 0x8a434b81dd0186 0x197428686ef044e 0x69c05540f58246)) (q (w 0xb262258c968157 0x172463d42cd9332 0x18344cc888d0896 0x17461189b9059a) (w 0xb3605588b50196 0x131c1e1806301ad 0x117c2718d0f088a 0xe7c16640d787fe)))) (q (q (q (w 0x2641b242cd8156 0x32c0bb82cd05c3 0x17245b9805a859b 0x308c36c839f116a) (w 0x23341668cf90c1a 0x16428f80cb0156 0xd641a088808157 0x32e3b286ef0246)) (q (w 0x13942d385b90b9d 0xd040908628859b 0x259c1ad8b2105cb 0x9c43b286ef059a) (w 0x24744a3888f056e 0x1832166c0cb107a 0x2ac02e82cd0356 0x2324470817701a2))) (q (q (w 0x344614891d1a52 0xb245a541ab82ee 0x48410042c98246 0xb365cf86a1099e) (w 0x2d2c17ac44b0921 0x2d44100875d0242 0x364164883d09c6 0xd4470847d169e)) (q (w 0x11ec18f42c980ba 0x155c0ee80670e22 0x8a407a84db0d82 0xa8c6398307044e) (w 0x31b40cc843b0552 0x3bc09183590576 0x4b609686a081eb 0x117c52f419981de))))) (q (q (q (q (w 0x138c5a8875d0116 0x183407a883d09d2 0x251c25785b10592 0x1644ac88e1111e) (w 0xaee02e80351192 0x1af2164c0cb1191 0x4843ae8b4b128a 0xd42728d0316a2)) (q (w 0xc7e23e8b4f01b2 0xc7c33d825f0c19 0xb2441e80790f7e 0x23240d582bb12be) (w 0x5dc06888e11a52 0x6ae02e80ab00b2 0x346c0ea81d7149d 0x97e23e84e516a2))) (q (q (w 0x21ac4688b9302a5 0x16c469481ab0a52 0xd4c44e8c2e82a7 0xc2c4e1856304e2) (w 0x2bc44d742bb8046 0x27a448f889313ce 0x2624124835b06aa 0x8c18580950ac6)) (q (w 0xc7e07581868593 0x16c429482bb0591 0xca614787fe8577 0x20c185831302c2) (w 0x54c15d8b9f099e 0x17405581ab1a52 0xc5436a871c82c3 0x2c843ca871510ce)))) (q (q (q (w 0x3bc07380ed06b6 0xafc2188159089a 0x1bbc3d6837700a2 0x14a45cf89990eca) (w 0x1640d5860d1a52 0x54c15d816102b3 0x34a40d580ab00ba 0x18a430641538b62)) (q (w 0x54e0a984e882c3 0x97c14542bb8122 0x129409083dd042e 0x11f450d80d90c52) (w 0x1c212fc0230616 0xaec12f860d034a 0x34a40d580ab00ba 0x85c46e425f82a6))) (q (q (w 0x176416442179726 0x1764038428b8046 0x97c10b828b02b2 0x6ac055805d0a52) (w 0x54e0d381531a52 0x6ac0accb930139 0xc2c04e42179a52 0x184c5d3425f8046)) (q (w 0xa2e32486470b52 0xd4c38e827f0b85 0xc5418983910516 0x219c46187db099e) (w 0xafc07380ed0896 0x26640d283f7013a 0x1eb412f860d025a 0xbc3b286ef0e9e))))))))) (q (q (q (q (q (q (q (q (w 0x5dc02c839d042e 0x2ac69481530356 0x36408141a580ba 0x8c23e830b169e) (w 0x13a401787da842f 0x219c46580950e66 0x266415f80ef1166 0x1eb410b860d025a)) (q (w 0x17405581a50eca 0xbe69481530356 0xd4c1ac8ca91049 0x2d2c17a81d6834b) (w 0x18a406c81211736 0xd423a847d169e 0x23143b2829a842f 0x1740a98d29005e))) (q (q (w 0x85c30681990356 0x1740558d2902a6 0x54e1cf802f834e 0x1a820d5c3290739) (w 0xe22024c5090092 0x85e02480eb01ca 0x1c9447c81ab0445 0x143c3ef8393042e)) (q (w 0x23b44378475052e 0x1de445a88f1119a 0x1d3c47381771676 0x5ac30641ab8eca) (w 0x6ae47388b50356 0x1a7c2718b510051 0x54c0d5802986ca 0x17402c80ab02ee)))) (q (q (q (w 0x2cd42134223805e 0x131452383ef0a1e 0x26dc267848b16a2 0x119c1e2822311e6) (w 0x1a7c0cd834b0f56 0x1de40d580050f0a 0x239c3df8b3b0e72 0x5dc02e80ab095e)) (q (w 0x22d402c88f111da 0xb320cdc02f02a6 0xf5c23e84a501b2 0x6ac0cc860c8357) (w 0xbc0a988b50156 0x25da111c05d0336 0x292c0908b6f00c6 0xd2c23380ef00ba))) (q (q (w 0x143c287bf0e72 0x66c1118365116a 0x1760bb802f02a6 0x187452688990c69) (w 0x23e42c68027118e 0xc1404c88f300ba 0xd2c2338103061a 0x1eac3c687b90e72)) (q (w 0x21bc05587650f7e 0x16447888cd11da 0x23dc0bb83650336 0x88c002878501de) (w 0xbe0178153116a 0x234202ecd2906f5 0xbe2055c8d519be 0x34a445e88b916ce))))) (q (q (q (q (w 0x2cec5e087791156 0xbc28e80810f7e 0x1dfa081c5b10c5e 0x2a7c081415386b2) (w 0x66e28e80808207 0x20cc0194223805e 0x32c2e281cb1062 0x4940558ac3175a)) (q (w 0x308c33e87bf1782 0x1c3c120836c8157 0x270c1a28b8f1526 0x2e4c46c8cf705e6) (w 0x21ac46888e111b6 0x1bbc17688d511ae 0x1de43dd8ae10eca 0x2ac0b1802f1676))) (q (q (w 0x2f0409c82f88157 0x6b460641258f7e 0x4a444289e70bf6 0x21ec498893b1266) (w 0x1d3c37782ed024a 0x19dc3df867b0eca 0x49615587bb14c2 0x4940d6c3331221)) (q (w 0x2cec3bc82ed0156 0x88c54f80ab805e 0x40e2d8862f0206 0x40c017851d0879) (w 0x2e4c02589c2824b 0x12e4708d291166 0x1c0a0accd2902b1 0x5c2ba856f0bae)))) (q (q (q (w 0x1112111ca5d1116 0x1de411183ef069a 0x222c2888b3b00c6 0xbc49d895112b2) (w 0x112c192425f8b62 0x88c1f784450517 0x6c40318b3b0ef2 0x34a445e88c31732)) (q (w 0x18bc017817704be 0x12c09281030b62 0xa6e66a84e88447 0x222c15dcbad00c6) (w 0x33412f42c98272 0x88c09281030c5e 0x3424265404b8096 0x12a066c1210246))) (q (q (w 0x119c44d404b953e 0x24602580908207 0x1c2092cd291191 0x2472111c04b1a52) (w 0x19b2052c93b014a 0x96c5d0827f04ee 0x32045d6425b82ee 0x74102825b030a)) (q (w 0xd541ab81e90392 0xd144e782711436 0x13a405289c30616 0x12c11182ed0556) (w 0x19ec3b2878d0dde 0x2963dd86770f7e 0xc208dc0e70235 0x278c072803d06ae)))))) (q (q (q (q (q (w 0x5c69488c9175a 0x24ec4be81391116 0x1efc33d8177111e 0x176c05d83d08447) (w 0x12fc3f184d10bba 0x1eb401f803d0f8a 0x2b843df8bc10eca 0x1bec1fd425b8f76)) (q (w 0x1a1403785d70d06 0x68400b811b04b6 0x23142a3888b14ba 0x22fc43388bd16ce) (w 0x1be01787651182 0x4e413f89310cd9 0x46c15d81848237 0x7a40e4801d040a))) (q (q (w 0x9c450d835506ae 0x270c1858345139e 0x88c694806f0556 0x1efc33d87650dde) (w 0x29421587bb0cee 0x7604885690096 0xb1413f806b0309 0x3ac66e83550cda)) (q (w 0x7e408e827504f2 0x247469488c9056e 0x257c470888f128e 0x308c33e87bf0cf6) (w 0x8945d6812480df 0x1bc2058589019a 0x1be2b4851d11c2 0x31da048c04b1991)))) (q (q (q (w 0x6842dd87dd0896 0x9ec0da40a58f1a 0x162c3b280a4819b 0x2442a4840b0afe) (w 0x147446e88d90a8e 0xbc025801d00de 0x1b7409a81ee8123 0x227c442835703d6)) (q (w 0x1f0427483451436 0x253469488c5184e 0x1bbc48c88871286 0x19dc3df867b0eca) (w 0x31f2052c02f0f76 0x9d413c80eb06aa 0x270c0fc8345139e 0x24fc43f88c10556))) (q (q (w 0x19dc3b286ef122a 0x19440b4411d8f76 0x7403780a51a52 0x29601780910096) (w 0x2ac41e1891b0c19 0x60c3a68a9914de 0x5a620580350192 0x2eb403f81211685)) (q (w 0x1f420dac8c10fd6 0x864088807f09ca 0x6d42a385bb0896 0x54c0b481a11a52) (w 0x15fc2c4858b044a 0x1ce405285490816 0x2443b287bf0f1a 0x12c00e806f0a3a))))) (q (q (q (q (w 0x2ac462401d805e 0x194400e804b0c5e 0x1be00e8d29035a 0x8a434289270af5) (w 0x3ac0728bad044e 0x25f446481391116 0x251c447893b12b2 0x19ec3b286ef02ee)) (q (w 0x13ac46240918f7e 0xf0c0be40a5984e 0x23045cc81b117aa 0x2943dd8ae102ee) (w 0x10ac69483490122 0x12c017801d00de 0xd2404880a50bb2 0x74037842b1a52))) (q (q (w 0xd5c0f7406f8096 0x286c66e8a930726 0x255461388c50a22 0x1eec5708919129a) (w 0xbc2748b3b0ef2 0x9e401080ce8123 0x17045ea839304ea 0x2e6465189e708a2)) (q (w 0x1d3c46188b9117e 0x151c4b887790eca 0x4742ec87bb15c2 0x34a46648c290122) (w 0xbc025801d1676 0x139408285e48043 0x232412285110556 0x1eec530895112b2)))) (q (q (q (w 0x24a048cc230cfa 0x230415589c30616 0x1bbc4a6893f10fe 0x24e3dd86770eca) (w 0x2f1404587430c19 0x1f04462874d09d2 0x1eec33b80c9184e 0x2424274408b806a)) (q (w 0x2e645ea83c3069a 0x24c3b281a10fb6 0x176401787bb15c2 0x34a41a480910116) (w 0xbc025801d0042 0x16543b4401d80de 0x1c9469488b31726 0x238c46c88d10bf2))) (q (q (w 0x1d3c46b886b11c2 0xbc00e87650f5a 0x12e39086368043 0x1b04336827f0db9) (w 0xd541ab81ed040a 0x224c1558345139e 0x1be4a988cb1292 0x18dc43383150e41)) (q (w 0x30b41ad8b210f2a 0x59c04a806f0bf2 0x16c40108d2906ee 0x19ec3b287b90dde) (w 0x743dd86770f7e 0x64a010c02f0ad2 0x259c49d88bb0272 0x5bc1cb88c880df))))))) (q (q (q (q (q (q (w 0x259c1ad806f0a92 0x1be2b4894711c2 0xd5c01e872d012d 0x232c1a2839906aa) (w 0x339c52e8d29012a 0x24f467a89491126 0x19ec3b286ef02ee 0x19f43dd86770f7e)) (q (w 0x21ec64c408b9846 0x18dc2768315049a 0xd6c56e8b210f2a 0x1ee4377808b0bf2) (w 0x9fc33640918eca 0x9cc1aa80eb014b 0xd1408f83990d1a 0x252444988cb04ce))) (q (q (w 0x2ac2fc8c868157 0x162404a858b044a 0x2442058d290afe 0x15a428e806f00ba) (w 0x19dc3b287b90dde 0xbc611867d0f76 0x8601085b1003a 0x238c46c85f91361)) (q (w 0x4aa02ec8e111ba 0x2efc2a4803507b2 0x194448f808b191a 0x17428e896712c2) (w 0x251c0b7812480df 0x24c4d88c268117 0x34a42fc835b19ba 0xbc02e806f0116)))) (q (q (q (w 0x860108569003a 0xe344d6873308b9 0x1b1c38487070e4a 0x1be36486cb0d9a) (w 0x1bc15882ed06f5 0x1e5405d85e1016e 0x1be44f487ad14c2 0x1d2c3b287bb0b62)) (q (w 0x17461185f90f7e 0x238447188d919ee 0x11da02ec8d710d6 0x123433a82c90e5e) (w 0xd541ab81e901ca 0x1c3c5e285e50bc2 0xd1444f8a9304e2 0x232c04a82ab0616))) (q (q (w 0x1b645708a611a52 0x308c28887bb0df2 0x259c4a4889312b6 0x74010805d12a6) (w 0x16442b8406f805e 0x78c360408b844e 0x67418181350cda 0x22c27483971192)) (q (w 0x19ec33e8779041a 0x308c59d8add19ba 0x25444ac87bf0a22 0xd6c2d88947111e) (w 0x74010805d00de 0xc540254091805e 0x2b7466e87b90626 0x12e441835b0eca))))) (q (q (q (q (w 0x22fc43380bb018d 0xc4c18a8a4d1182 0x1eb43dc84d90616 0x1d945b68cdd0096) (w 0x24469485f906b6 0x8402e85b100de 0x232a025c02f003a 0x259c4b08d290bb2)) (q (w 0x24656a871480df 0x2114049c4710b1a 0x223c4a8895912be 0x1d943dc878d128e) (w 0x2de25889548157 0x2a344a680bb134d 0x18dc26c824d016e 0x2ac2fc879516da))) (q (q (w 0xd6c56e8b21041a 0x1bbc3d687b900de 0xbc02e804b0eca 0x15c200ec021003a) (w 0x1ea416383350b32 0xd541ab86750f12 0x15c2010c7bb14c2 0xb72025c227049a)) (q (w 0x11b40108211040a 0x30a02ec51119ba 0x6142ba8017007e 0xabc19b83350d42) (w 0x19d40ee87a9058e 0x1efc33d835506ae 0x121201fc7bb14c2 0x2132037ca9d04c2)))) (q (q (q (w 0x1bc1a9834f153e 0x14743498a9d044a 0x1be017801d119a 0x90c35080970631) (w 0x15bc64280450672 0xb4c3dd8ae10426 0x25c1278796812f 0x21bc1698a2f0216)) (q (w 0x2cec3bc88cd11da 0x23bc3dd8ae10426 0x331a04bc02f003a 0x132c42640ab9a52) (w 0x133c0ae80b78242 0x1de42b783ef173e 0x2ee4788aef1676 0x4ec1a183ef016d))) (q (q (w 0x177a063c8cd048e 0x31c3cb85fd054e 0x25c05d8b9f099e 0x1bc57788f10426) (w 0x23bc47b88cd10de 0x1eec57085b111f2 0xbc00e8c230cfa 0x2bc153871c812f)) (q (w 0x1892063c6a1121e 0x2c406181dd0a9e 0x177c2f280170bfa 0x90c19a86a1030a) (w 0x15bc64280450672 0x23bc46688ed10de 0x1efc33d87650f5a 0x2cec3bc87bb14c2)))))) (q (q (q (q (q (w 0x2e7a022c8f115de 0xd4c022858b0466 0x2fbc47c404591f2 0x2ec2c58b9f099e) (w 0xbc04b88f7008a 0x11600e88f900de 0x2c24031888b11d5 0xf0c145806f888e)) (q (w 0x1eec57088f716b2 0x1fc2a4409791ce 0x2c6090884d1686 0x1b0c3e284d10b49) (w 0x86413e83ef11d6 0x2c40c28063088a 0x1f7c1e18a43040a 0x924225845b00de))) (q (q (w 0x23b456a8bc30b76 0x1f8a037c547119a 0x894475884d141e 0x15fc2c083ef0816) (w 0x2ee3df8bc1119a 0x116c3ef80b102b9 0x2ec2c585bb00de 0x147432888e7012e)) (q (w 0x23dc4798547119a 0x19ec3b2878d11de 0x1eec57087bf1782 0x1be00e802f008a) (w 0x13946818103016d 0x48442681231052 0x1de43dd8a61119a 0x194447340979676)))) (q (q (q (w 0x177c2fb836a8163 0x2de1a988cd066a 0x33e03186b30685 0x2c406780b702b9) (w 0x2b844798b590786 0x23c404b81850f76 0x1efc33d88f915de 0x33e138829a816f)) (q (w 0x23dc022806f016d 0x210a022c02f003a 0x119c19b84c9099e 0x29842fc874b0bc2) (w 0x2a1a037c1210f76 0xb5c31b84cf066e 0xcea05bc1210bf2 0x239c081c725042e))) (q (q (w 0x1bc05b858b0176 0x23b4437851d026a 0x1d3c02288f7119a 0x1eec53087650f72) (w 0xcea037c02f003a 0x17e446685e10556 0x187a05bc7bb14c2 0x274c26c835f0e02)) (q (w 0x233443782d70c6e 0x1d943dc87ad0bf2 0x1ac1578388820b 0x89447387e30e4a) (w 0x4142c585810176 0x1a840c28017016e 0x14743d188eb00de 0x23bc46688ed10de))))) (q (q (q (q (w 0x1d943a788f7008a 0xbc00e87bf0cf6 0x23dc02285f90156 0x76017801d119a) (w 0xba2022c7191741 0x235c02288d51a52 0xbc00e88d911c2 0x1be6948b66808b)) (q (w 0x3ac08d81eb139d 0x286c1248355066e 0x21ec4e1830b068a 0x19dc3b286ef0272) (w 0x24ec499806f0f76 0x11601780450272 0x1be471815911c1 0x13a41cb834b1191))) (q (q (w 0x119c30687bf0e72 0x20f42728d030402 0x2ae091812112ce 0xcdc100817f0eb1) (w 0xc2c1a284e51436 0x4840bb88c114ae 0x146a05bc7650dde 0x2ee01184750ab2)) (q (w 0xd5c1e485c308b9 0x1c8c3368c510656 0x1324433827f08ce 0x3bc0768313062a) (w 0x1df404e82bf099e 0x2ec306899907ee 0x1bbc0908d29016e 0x1ce43b287ad0e9e)))) (q (q (q (w 0x286a05bc5b10f7e 0xbc05b410581de 0x33bc10040b7803a 0x1df407783848237) (w 0x2dc090811b0c1a 0x74022806f0156 0xe5c0df8c26816f 0x109c24787af09d2)) (q (w 0x1324233832b07ca 0xafc3be84cf01de 0x46c306899907ee 0x1eb43a78123095e) (w 0x2ac3df87390eca 0x74022812100de 0x2e2a022c0b7005e 0x582037c78702fe))) (q (q (w 0xd4c61940ab81de 0x22cc4e1834504e2 0x1bbc47184e9072e 0x2e4c0c740b78eca) (w 0x238405b88dd1a52 0x224205bc02f11b2 0xa34274411b88be 0xbe42cd8280823b)) (q (w 0x222c48e84e9162a 0x16c449d87bf1782 0x259c08d89671a52 0x9e413a857a823f) (w 0x68a092c2b700d6 0x8943f987e305e2 0xcf2095ca770782 0x308c0d18065058a)))))))) (q (q (q (q (w 0x30f4675413b8d42 0x260401b85730eba 0x18c447828d0d0a 0x13a43f981b9123a) (w 0x2474095851b0276 0x183408f895f024a 0x3ac031883d1032 0x19043bc80ef01ca)) (q (w 0x2cec350888b0196 0x259c49d8d291192 0x740178947111e 0x2c0a08fc0b7008a) (w 0x166c2ac839d0502 0xc2c041412b82ee 0x230c2f588b88107 0x291c2338083117a))) (q (q (w 0xac59c812b0a36 0x3645e087650dde 0x1a843df867b030a 0x1ac4f389bc8107) (w 0x22fc43388b90796 0x1834490871b09f6 0x1d943a781770106 0x19ec0c280170e72)) (q (w 0x7469486a10f7e 0x1941c34083805e 0xbc08d80828257 0x250c19189368107) (w 0x1c620a9c651110e 0x54c48c89151226 0x20c00e802f1a52 0x54e02280b7023e)))) (q (w 0x39401b812b0d09 0x250c46280c10e9a 0x47400b842b110e 0x105c0dc81f4806f) (w 0x20441a984190836 0xd142308981106a 0x23043f580cb01be 0x4763b286ef02ee)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1062182780209906294825939099673),(1,1805962143481282566),(2,1761313),(3,8117553798961654112403),(4,571996610354788217590283305126),(5,1121528263040679960),(6,1139547610694778994),(7,968387732626915470),(8,810742502202146832),(10,247603725516224686323537100806),(14,9150449853950691901471),(15,12214755382),(16,33067857354168633469377840186987115144480955891746),(17,986406528108871734),(18,15704342561),(19,309521583996821001256193769505),(20,8892317037410118418465),(21,995415378846400626),(22,13826056343),(23,1117019714067316767),(24,32038157726939636452900870),(25,247615513834323594056525152287),(26,14698537099),(27,1961773901270769586556998950753265104581880053760469950479),(28,14362787926),(31,11327975890574078690025982299762274319761003511839),(32,86442144147048117584379915),(34,614076294787637396060374294555),(35,76170370253855136965451798),(36,123615579906890551083130902),(37,13355924648405873598509),(38,517972787932028935),(39,8670956108524597166144),(40,6490995069910369124448569723273248),(41,47834259308566),(42,111829881547431942942285874),(43,4612194975767178207264),(44,9150643533478849101855),(45,93695994163116321102151711),(46,33067857354168633469377841093755266830647962124320),(47,136904701427881),(52,71032915284528045936205938),(55,3800421135787424473115),(56,131955221250102),(57,71032878373012853006155840),(58,3691708065215589379378009461702673),(59,1450151),(60,623996741834561727563032961079),(61,932325396946477086),(62,11806479192865622065184),(64,139104396075234),(65,344406966280459571789478193979873225334810),(66,8486484108109022879766),(67,71032029719146590541930511),(68,4611978784842451255321),(69,13356005718149585920045),(70,1058466323049865370),(71,113808983597131),(72,1010270297844469834767580037213),(73,4103507276490611040609705952638512468616036384),(74,76169041795535761282826272),(75,5131925054918252048440466153398299),(76,16174932113),(77,4422040717582882746451657926844438),(78,1139477230540750880),(79,4612095881731566403616),(80,1058472920454709362),(82,2028387053007461865898507810070534),(83,23624130592),(84,7084360469554777956385),(85,66195551506313385737445399),(88,927847083938414624),(91,614076294787637396062119133215),(92,127007486197895),(93,3568463637567882561882894246960518153323946016),(94,1040418382992457758),(95,8043298377925415657494),(96,1080944732324888602),(97,1823976541990764550),(98,927789355685380127),(99,19109822904841900322993826641530314778),(100,1080984320984899696),(101,2398342472198974070813),(102,508957339790278673),(103,91268994965547),(104,1116998271308333089),(105,927789354141868054),(106,34760380900121621876555808),(107,4888602994784963705030073028706335),(109,371),(110,76473745654661374050680946),(112,8670960626971927199878),(113,34759015656392787813941270),(121,212942008510136900825406062598),(122,10414448153371271224838439786769940970523383291933),(123,1121528813869211697),(124,105564860842038),(125,186373932482632),(126,309519467896958272198691831840),(127,47524667728132812164930309793295630367),(128,1139543212648366268),(129,479149476632129006880343404043195488919562),(130,26296534919090934823256095),(131,968389382498607239),(132,616563962704912443743230885952),(134,15503515783),(135,15772278929),(136,1058466873409667279),(137,4868347819560867213301995561811999),(138,52176093448425660340653438063232688143),(139,1134990675088244760),(140,30829084315358019092299782),(141,1139547061341700303),(142,172126348080276089571652430355152999244330334886748176),(143,5030577381598044779748723530137631),(146,153824246800682805661130817378852448362502),(147,4612167953620597465105),(148,916146359274931756155043266610),(149,3568283945047157886884918652681718630296182790),(150,986336149297684502),(151,139104395567159),(157,153824246516714214719835415006817818910735),(160,222846737750257574251306500102),(161,11585037196439035723821),(163,66196141946249932333359162),(165,1134987379708313724),(167,126459072700619),(168,131956093378672),(169,42041865944083793987371452467442352159),(170,581898014753630906328421752855),(171,16107044894),(173,66499000662538279307149450),(175,1139547609687883890),(178,132506923581620),(181,391856601981779999),(182,74962256118053584033284126),(183,309519770349819128640803627040),(184,4665464295148024255744633737576479),(185,121509928059022),(188,1625818158386462726),(189,5801393134317497750423480742182943),(192,10551947481160811274251),(193,8855369496720516964464),(194,1288047087694594062),(195,1288047087694561294),(196,65894353213230434427863071),(197,1121528813870399654),(198,170161124172583240076370522944585802842146),(199,66528037625912),(200,127008023109774),(203,1080983771161509920),(204,986336150841196575),(205,1139543212648349811),(207,37783174906860529969782809),(208,15200662114418351669265),(209,508942495779119121),(210,76473450240959693707501622),(212,9335173996571838972018),(213,69823546725036846611693599),(217,792339660444858289422978187312),(219,108202661326179745518772275),(221,5050914267512092084483130803871770),(222,1058459724771737633),(223,614087779435349809391328477216),(224,9335174030111171895410),(225,1135026966689980494),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,111234457600773039487164461),(237,1135009366786129952),(238,14905419600110310195234),(239,99515601338502),(240,20771621605576233774097302412889178144),(241,7890565455356656166736593024065546),(242,450642212826580781818586660874),(243,194621209362531),(248,1324114368224616454),(249,76473265746556739791331473),(251,309521583996816497656566399009),(252,18777373877036475300431007980816949270),(253,5111707020011618394229641671090206),(254,1612415116274950179),(255,1058456975187476648),(256,990912328974418034),(257,5111707009734531442373339111489566),(260,13892722831),(263,563009333223759931),(265,1612345298024603689),(267,1012658830597341971164761939978),(268,1058466322915647630),(269,623987672086680725627378860062),(270,8782716688776668839248514517295126),(271,247615513834305568113009352727),(272,247614305093061500953086279690),(277,1751932143837470730),(278,62870636635070971071570060),(279,15772000427),(280,1121525514999603314),(282,35737819283481),(283,8855148803292720791582),(284,517972787932479526),(285,132506923425978),(286,1121525515335147634),(287,1080983771161509969),(293,891425031574052344718489354278),(296,8043600154838469697559),(297,8855477611153751400601),(298,26297162157928485549760538),(299,9335137998011993661554),(300,1121528813870252205),(302,1139547609687761010),(305,71335294263840300300902575),(308,12618090910408098897951),(309,1121523315238051975),(310,74961481309732402333220895),(311,30226244867647978648715270),(315,202317723639887),(319,14351832620417824284678),(321,8670956121173276205203),(322,623996739915974212867479306270),(323,942134),(324,62266763669740461387677727),(328,39881586432819927529369380045145423904),(329,10604478497),(330,51509653890049997393332488773183012898),(331,5301862417),(332,14698537105),(334,55011437846615456238264343),(336,13893189777),(338,1414163272303001611),(345,2312442299146564760276648040136722),(346,34456525915544701768908806),(347,2028436574538595664740951072702495),(348,34458297014635613919461382),(350,1058472916629209118),(352,391843406298734618),(353,9335043395481851289746),(354,14351814606019314769930),(355,921139219441970303187357696050),(359,2312355644552888195229675807752209),(360,104575478007445985117290511),(365,1080969474289303585),(366,517972787999858726),(368,1085481322535960609),(369,9335174026812368273522),(370,4442380051873208270412149067874335),(373,856725236208682401443369926682),(377,3772978823959487820298184087035927),(391,1121528263039909912),(392,71032915135853724371771415),(397,2434136759790973803798492227059736),(398,562982392370028573),(399,10551785325735635435527),(400,1116998272919207993),(405,188022327492678),(406,127008023109647),(413,12885426230),(416,18136064266755552825303066),(419,139103993348315),(422,1712160),(423,32989308600346),(424,1121528814205984976),(430,15772434602),(432,932350685579051024),(434,105563720646689),(437,16980541628),(440,66196436765362096076742670),(441,12886081569),(442,1139514620849135674),(443,6490995069909336106780441988153376),(446,767579045237236939775961128998),(457,13355924648407215857675),(460,777502511240898437642916806682),(461,1012721393541430119660534218762),(468,950361788171845811),(469,35738154893360),(470,1441187618913452064),(471,64475265903537215234865257122017591328),(472,1441187618644951072),(479,1058470171944542343),(480,129206508986510),(489,132506722107595),(490,1139547611097432272),(492,8670956121173276352647),(495,927825093705998360),(497,39881586242154793436902133908132724768),(501,14832754830),(505,1121528813870309583),(507,23623073824),(508,199018853261347),(518,41377089686910275375493276264953020447),(520,1062978719373975691),(529,130306826485875),(530,1135012671697158205),(534,86441553801713007995387935),(536,391856600438267926),(538,8276050094276458866470414835113994),(539,792354167776081625900378226718),(543,7505070978810781734718419558088734),(544,37783175023969513712836634),(554,36271648796553706618806312),(564,626472923849592661209804882034),(566,35737886392352),(568,67959316865511071794822338479277752352),(570,8338914727845095194738),(571,12470404365078758055954),(574,120410953375858),(577,120410684416114),(589,1540278906014588959),(591,1728663),(592,13577366650333239451665),(593,1666447868322136114),(602,1139547609620996210),(605,187),(606,193520221159456),(608,517963990765592607),(619,86871082803233),(623,1121528813869981841),(628,174),(631,1585335794150318160),(632,56831271426894235342286922207321514018),(633,3394561215127013769238),(635,19109680905698101652654307808546906138),(636,10551947470165694996494),(637,8486322015906839584791),(639,12987588797364873723936),(644,17594266599438),(645,562985690770702365),(649,194620672491619),(651,792357794553666578273781809182),(652,129208120270962),(653,15705358563),(654,15436898419),(655,15705333875),(661,1049400838805782545),(663,1058472916428152946),(666,563012083009683516),(668,156547503083042128428006817740758154731546),(669,1080977172481056822),(678,389298149470488493894053819065873750753298),(684,792358098593123057195991621664),(688,1121528812326477993),(689,35738154893343),(690,1080977170870444062),(698,58830449360938),(699,9335174030106943537182),(700,562985691509047338),(701,1115125743146102711470055765401584230054576134),(707,37782289530698984778358806),(713,136901681160278),(725,16174653585),(732,990912328974868594),(735,1657386792527724592),(740,8523328116590299766815),(746,170161124192880507379636556270046649131042),(751,70730646814484620961644594),(753,864793393640194081),(756,134705409581170),(758,421969577030705656456758333513648002187274),(761,136905372598441),(762,124258908258418),(771,1135012669817847841),(772,13724918087124272185396),(773,68723839270941),(774,14362820694),(775,139104933027954),(776,136905640812658),(780,901329760961728956335557140559),(785,594277112176858300195380060191),(787,20771621605576233774097302412956287008),(788,120410952908914),(789,129207784562827),(793,14831714336),(795,1711436585663037500),(796,18438295717155610491609113),(797,1711436585126035516),(798,1612398074918617126),(800,3357573164031870754841),(806,1450155),(808,7583948832),(809,28723617905),(810,8388870173),(811,563012081130143773),(812,6107439133),(813,193522167316512),(814,1441187618913386528),(815,86446092128594904578514970),(816,8855491084563197567006),(817,3189129079498501617188107814150684140422447110),(818,1751918947952836614),(820,1769933346462318598),(821,1085496717511090318),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(825,179610698221409561374890615317449401709117292385878022),(827,3449143),(828,5131994377749018893908951772061841),(829,3514655),(830,3547451),(831,127008761372807),(834,23575307942155871548686342),(836,1058466323385000050),(840,3318043),(842,41377089686916921811170006811160076314),(846,28455182449),(847,105563720744993),(848,17594266632214),(849,14499591230488700059682),(851,14794739135668052885538),(852,14942272545964605792262),(853,2398346975798534291481),(854,1040455773166362759),(855,416),(860,30225285546889652440727562),(861,1139547607540146290),(864,277328793864097631546246447120),(876,3547447),(879,3416379),(882,193521630052369),(885,442401),(886,7084261373319203307553),(892,3547457),(895,68727597850680),(898,1504264403250921486),(899,1824026575273435208),(901,2765553771718734384636165637805048505731506231),(903,30790016974870),(904,3318099),(905,563012083009577008),(906,1837537374155546696),(908,37481165033591828967620640),(909,10551929453568162258970),(910,145657469609199642671983077534381105168402),(911,3514703),(914,15054128499942016802848),(915,1035908187906162790),(918,6491138615640113003696900110884896),(923,309515236398254127075517857826),(924,3514711),(926,3383643),(927,1058472919582482546),(930,1085496717980590253),(932,68725584298016),(934,1080944184179867760),(939,100067437764751),(943,1053922586415644778),(946,413),(947,9150512907648506642489),(949,279804675381586495686838599712),(950,4746653355892999837050313785360439),(956,3416427),(957,199018785882147),(958,986372986628210710),(960,8892195430875069136929),(962,14362001441),(963,463918595677175822),(965,27808651491856696322809878),(967,9187564043223227007144),(969,43432789884945),(970,11806479223652350337056),(977,8389353504),(979,114859759342597481028821024),(981,47833453879327),(983,8121122872),(984,777474102996887604790609461278),(985,1400975),(986,1058470171944599667),(987,1585329197416046624),(989,420),(991,428),(993,8707845090874372104222),(997,139104597410001),(998,226506979270688),(1001,23575640055607891937320966),(1003,3948067152569081397327),(1010,1010267275345448851108805279782),(1015,235851351326749),(1022,986402131404865678),(1029,1017933924591100018),(1040,616566985867709920896671506464),(1047,136904768463029),(1053,129207314391194),(1062,8043645209524696244251),(1070,579425458704447166655320440862),(1074,193519415730207),(1076,819735405792378934),(1078,837749804301860922),(1080,864771402066083904),(1082,927840490828922958),(1083,981890280272166944),(1084,1135026965750218784),(1092,103371201177208933120139334),(1093,409860003831472142),(1094,10551929453568162258958),(1098,1135006073687965820),(1099,120407060594827),(1100,309515236398254119927551426594),(1103,11437499272096421175334),(1106,1058466873409716339),(1117,1135043460169924701),(1146,986406529787093127),(1159,32989308665882),(1168,8043744286519219970071),(1169,1630431714076123171),(1170,1558357077675171922),(1171,11806208971389213605905),(1173,139103993348269),(1180,7505070978810781986962331767668786),(1191,1121528814138736847),(1206,1504264403250921542),(1207,563013732679901244),(1209,1657386792527921231),(1211,120410415964302),(1212,9187527987483609186358),(1213,10551947470165694996502),(1215,139103993290962),(1220,28723126303),(1223,1558314196654440474),(1224,8486484160886587252763),(1225,12214255646),(1228,655392),(1231,127006882013353),(1236,120960977551507),(1238,6174670880),(1239,8121024568),(1241,1058466873409683663),(1243,7584055375),(1244,3547423),(1247,86441553801716306798895135),(1250,10551947473466041819150),(1251,13893157006),(1252,98416425255046),(1253,563012083009732650),(1257,14020088512500382261301),(1259,563012083009585200),(1263,1139543212648366288),(1265,517946946456313882),(1267,1585333594590093344),(1268,3514721),(1270,1139544860908757149),(1271,139102986346675),(1275,1139539913039593587),(1277,2312442301262406305528384630046738),(1278,1121523315976298665),(1279,193521630437408),(1282,139102919450778),(1283,111829918476942290041921591),(1284,132506990280849),(1285,9187537021625127215218),(1293,19647221536770239666315286),(1296,3416445),(1298,276899572657911084732245871725231149004965029429477410),(1299,1139547610090455154),(1300,481935743771099215),(1306,8486430102296889712670),(1307,63228026216470),(1308,139104932561077),(1310,13651113095330338922551),(1316,8633787858466026315806),(1318,14020088509751536082989),(1319,1017933926738837618),(1320,1058470171138973869),(1321,132505111175335),(1322,9335174021863693795442),(1324,136905372786864),(1325,3481969),(1326,409860003831472150),(1328,3449203),(1330,1044962122311000233),(1331,14698561690),(1338,113812741693455),(1340,1540340481685938263),(1344,193521630044177),(1345,9298275992726473170974),(1346,13577366650333239771215),(1348,8486466158039661658246),(1350,4612231017211802509372),(1353,13208413748962376736809),(1355,129207784136843),(1356,1058466322848465038),(1360,8670987639222433071242),(1363,1139544862318485724),(1364,139104932561010),(1365,837768498281513018),(1366,7084369466306188484638),(1368,139102919475402),(1373,810742502202261534),(1374,864790096045736000),(1375,3481963),(1376,139104060407989),(1377,11585073225236054728730),(1378,16175136944),(1379,13355960682153647882282),(1380,75263971181234360897831026),(1381,1058472919313989746),(1383,4612194960923368349713),(1386,1657386792527913033),(1387,1135026963468754974),(1390,562985691509030944),(1391,16174686381),(1392,3449191),(1395,1067421837338091579),(1397,12885426206),(1399,8634112159971199967296),(1405,127008760971335),(1408,1080977173152145472),(1409,7600878292668978028559),(1410,132506923630737),(1411,139103993290906),(1412,1058466322915647686),(1414,1139547610761887925),(1416,159),(1420,1139547610090717298),(1424,11806479192865622130720),(1425,68725584314442),(1428,139104597278893),(1430,138553096110173),(1431,960749673774033640112840310822),(1434,13356005721448725102666),(1435,1121528813870252208),(1437,3408064),(1441,1058466322848104590),(1442,16175136989),(1443,35738154827808),(1445,360305564456271894),(1448,990912325082046578),(1449,8120926288),(1453,139103993348303),(1455,1139531116610969715),(1457,76472675437228434505547921),(1459,8043618185727237677083),(1460,1035948325181456591),(1461,1139543212648366256),(1467,1044962121035858055),(1468,1139547610761887858),(1472,130306021081230),(1477,56630687948822),(1480,16174686377),(1481,9150449853955188408377),(1482,103371644007166290231484498),(1483,12765664862997775466522),(1487,753696),(1488,8855419042361449373723),(1489,990912328974811250),(1490,13651153631026661310514),(1494,517946396431958042),(1497,1058466322915647623),(1498,11437373169657520111647),(1502,123617277192009961460531234),(1503,8670987648570161225843),(1504,3514715),(1506,11437373169657520209951),(1507,8892141388778314014750),(1509,1035945575999725770),(1514,13208413754460270772294),(1517,132506722107533),(1519,1040455772629491847),(1520,1693419987324641335),(1526,124806650757288),(1529,30225396254380090508771338),(1530,120410080518298),(1532,12322934004626561294410),(1534,16174686353),(1540,1139547610493157490),(1544,1121528813870358736),(1545,12322934004626561294350),(1546,11437499272096421175318),(1550,11806208974138932191257),(1551,9150449851754554531870),(1552,193),(1553,432),(1557,1080966170586767418),(1558,96718677800160054364004384),(1563,6490985157319089344654892337651744),(1564,1819518574713471015),(1569,539804123892523433964757057568),(1570,508942496047562769),(1571,105563720712225),(1572,1288108112200589337),(1575,1139531664151781490),(1576,1540287703248683087),(1577,1139539913106604205),(1578,9187564043226314358990),(1580,8043744285425212391538),(1581,9187537018878160076914),(1582,1121530463137374361),(1584,1058470171944280203),(1585,1139547605325471858),(1586,9335169526511544615120),(1590,1288061931101593622),(1594,292766964819165209),(1601,15906595026),(1602,517973337956999210),(1607,1878069771338743868),(1610,12987070839973459787793),(1611,1040451924875935951),(1614,1058466873409659027),(1615,111829881506892948957519927),(1616,6368939089060312379133258705018920),(1619,132506923434160),(1621,129207784677578),(1622,139104597450972),(1623,6641625099887354978334),(1626,132506923581659),(1629,435807790716356108556700885127),(1630,1121530463808970936),(1631,72542633438249964938723358),(1632,120960977551443),(1633,132506923524266),(1635,579425458704555253046377447483),(1636,1080977172749303840),(1640,8043645190834743615543),(1641,1121528814205984971),(1644,792729751214448679),(1645,1139547611097522384),(1646,35738154893344),(1648,9335137998015349252265),(1651,708177872841491411418101317646),(1656,8486466157489234174016),(1658,9298140900131283918875),(1659,8634112156672665083962),(1663,86871888109601),(1664,927847086958428193),(1665,1139531116342124698),(1666,1035933478015516705),(1669,203417369329699),(1676,542275771476216340261331058721),(1684,183),(1685,1053947876525031457),(1686,981890282486972449),(1688,1135044009724444696),(1692,11437526317883373985814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4745ea85210e31 0x1eec570800f0786 0x1d940d080d900c6 0x47c041801d006e) (w 0x1bbc3508153016e 0x1efc33d81850eca 0x3e022802f1a52 0x183438d81bf1189)) (q (w 0x47c041801d001e 0x34a43df867b008a 0xcc48f400f805e 0xce49e88931292) (w 0x118401bc0610145 0x206c3fa81b90066 0x37c138883f0256 0x232c04a80cb01ca))) (q (q (w 0x18c00b86ef1a52 0x24f444587650d42 0x47c00789491126 0x293a007c0b7008a) (w 0xd423e810703aa 0x63c46e40339016 0x2e4c077860d0176 0xbc47088d91166)) (q (w 0x53c5d14083803a 0x20f430684e508ea 0x28e46480cb01de 0x1ac4f3848b04dd) (w 0xfdc0bb8767172a 0x230c0d2871c816f 0xc4c18a80b70432 0x219c4cc809d0896)))) (q (q (q (w 0x183438d80e7117e 0x18c39c874f0176 0x1efc33d8185002e 0x1d9437780830146) (w 0x3c69480450d42 0x146a05bc02f003a 0x2ee23e847512fe 0x13ec45f87191189)) (q (w 0x2dc05d860d0e36 0x3c0bb80830146 0x19ec3b286ef003a 0xbc69486a10f7e) (w 0x1a2428d4083808a 0x3bc41f860d08ea 0x20c47188cb0196 0x740178d290d42))) (q (q (w 0x16e2007c00f008a 0x552022cc6509c2 0x116022860d0cd6 0x196c267844b0221) (w 0x11843ed408387ee 0xd0466e40a38432 0x4e469480b79192 0x3c470835b1276)) (q (w 0x3663d188d48177 0x1d943778b67185a 0x21ac17988d4820f 0xd3c18a81e48223) (w 0xd6c04a8b21185a 0x1e542b4806b0222 0x61435087650dde 0x1efc33d80bb020e))))) (q (q (q (q (w 0x446007862f1a52 0x111408ec44b0e91 0x3ca08fc8d50802 0xc5c43380af007a) (w 0x2c84616890f069e 0x4441bb811f06b6 0x1a840c28063002e 0x1efc377867b020e)) (q (w 0x18bc2498d290eca 0xad2079c0bb001e 0x2ed45e2813703da 0x23544598b930e36) (w 0x41e00e802f11b2 0x243c1a780e70565 0xc545b388bf0d42 0xd6c04a8b21185a))) (q (q (w 0x19dc3ca8d29020e 0x1efc3dd86ef0cf6 0x2ec079860d0eca 0x256007862f003a) (w 0x30da05dc0d9001d 0x22f2073cb670272 0xf400b86850a9a 0x6141a081cd015e)) (q (w 0x1d4350890f069e 0x2c84190810b01ce 0x19ec24980bb06b6 0x1d9437780510f7e) (w 0x34a404a800f0c5e 0x23843ca810680a3 0x1c6c3d188bc812b 0x144306809501ce)))) (q (q (q (w 0x1eec377867b0cee 0x3c69487650f7e 0x133c1b483ae80a3 0x3b426586650282) (w 0x2e2c1f78043015a 0x1ee437784af00de 0x18da037c1210eca 0x14204ac5270a4a)) (q (w 0x2b6090801d0c52 0xd9c0598d3913f5 0x1eec66e870f0cee 0x3c056860d01de) (w 0x238443588d7003a 0x2e4c459802f11b2 0x138c41340ad9a52 0x146c202860b1746))) (q (q (w 0x3c00e802f08ea 0x2ce6948b9300a2 0x2cc05dc2c10c19 0x2b669488b3015a) (w 0xd6c66e82e50045 0x2cc136860c8167 0x1440078d29015a 0xf9419540e7803a)) (q (w 0x13241cd84670e2a 0x26643be84cf02fe 0x39c616886707ee 0x1d3c3778121026a) (w 0x2543df87390cf6 0x2cc30687650f72 0x14469480ad06b6 0xaca028c01d001e)))))) (q (q (q (q (q (w 0xd3c3508313015e 0x14405b8341121e 0x337410687b9012a 0x2b41ad8add0eca) (w 0x3e00e800f1a52 0x14609080631685 0x20a056c71b111a 0xa22041c6f713d2)) (q (w 0x3c46688eb0236 0x2f0416840af805e 0x2ce473888b0f7e 0x134c2c3808f0f15) (w 0x2bc38c88f2811f 0x23b400e88790c5e 0xbc00788ef11ee 0x2de077833a815f))) (q (q (w 0x2c1c073c10311f1 0x23b44378121026a 0x3b63b2874f119a 0x11410b872511f1) (w 0x13a40358397116a 0x19ec07686a1030a 0x21bc3b287bf0e9e 0x13c01788cd11da)) (q (w 0x239c057801d001e 0x2c44794045801e 0x22d2022c045001e 0x1834694846704aa) (w 0xf0c0b98ba31366 0x102c5a18a990242 0x74022804f809e 0x1832022c0af001e)))) (q (q (q (w 0x340c100846718a2 0x4d441480e709ca 0x23b443781210246 0x1d943a788ef119a) (w 0x11d2073c7bf0e72 0x1c6c07c40ed872e 0x39c27480ed0c1a 0x19ec28d801d015e)) (q (w 0xbc00780450f7e 0xce019847481cf 0xcc30680b70259 0x7405780e711ce) (w 0x3c022802f0a36 0x1baa00ec1a7001f 0x1467887850f56 0xce007801d005e))) (q (q (w 0xd94274807f138d 0xf0c0078177008b 0x22d400287850f56 0x7400780331a52) (w 0x1fd467a8792801f 0xd4c080401d923e 0xce5b58271168e 0x3c1a6859d06a1)) (q (w 0x2de5fe8b36815f 0x2cdc5298265053d 0x147c0c5834d04b2 0x2dc057c00f015e) (w 0x2be0578465001e 0x39e11e851902c9 0x183c66d85a70f95 0x2cb42128c8e81db))))) (q (q (q (q (w 0xb9c0d981750de2 0x1844417862d0602 0x3cc2f9878e81e7 0x2f6c6088259038a) (w 0xd442c58b3704e2 0x18b2079c55b01da 0xe7207cc611064e 0xb462a85e905fe)) (q (w 0x15844cf8215197a 0x129c07c878f065e 0x96459b801d01e6 0x3c076855b02ee) (w 0x234409388da805b 0x9c403e87dd11aa 0x21943ad8a590df2 0x3b4016844b003a))) (q (q (w 0x7600780af01ce 0x119400e80b7001d 0x250c27b401d803a 0x8fc5d08919110e) (w 0xb432083de805b 0x34a400f8cc9047e 0xb600e800f094e 0x183405f80ef050d)) (q (w 0x1d943c6402d805a 0xb44cc407d84ee 0x2be13c83b0805b 0x2374462835b13c5) (w 0x238a05bcba112c2 0x2342073c8d50e92 0x6ec34a40ed9856 0xd4c355880881e7)))) (q (q (q (w 0x2ec015815f094e 0x3b409c80f308a2 0x34a44cc853b047e 0x11443d189608177) (w 0x247c0e1805681e7 0x8fc07680f31232 0x2be18380ae81e7 0x1dcc0ee81d9075d)) (q (w 0x4cc3d386a90cca 0x1b6036831e81f3 0x3e4175831109e5 0x28840c080af00da) (w 0x1be44dc873d14b6 0x1d6c3a787550ea2 0x237445984d3097a 0x235c43588e311a2))) (q (q (w 0x1e8c46540f98a52 0x297406f8d308203 0x3bc0fc41038e92 0x224c4a481030c1a) (w 0x1d244b0891f0e92 0x3cc30d80f90202 0x21ec0fc40f38176 0x3e646a89371262)) (q (w 0x3e418881e11269 0x24c443d800f0c36 0x24f446a8937117a 0xb405d80f31222) (w 0x76694800f003a 0x1864123822b0f05 0x15d43bc81810ade 0x1efc1f88b3b0cf6))))))) (q (q (q (q (q (q (w 0x2ee4688cf711b6 0x1741098021018d 0x2cec2888ae10ef2 0x244c43989170f76) (w 0x3ce007861b122a 0x329a07cc511007d 0x76c46a410188ca 0xbdc1388cd88207)) (q (w 0xaac29c82b70732 0x247c4a4889309d2 0x4e403187a31196 0x19f43dd86771116) (w 0x5bc49e41079846 0x40c0838931117a 0x40e28e85690102 0x3c462840d0c45))) (q (q (w 0x52083c1030ca2 0x3941aa8357007a 0x22e40578ac3175a 0x41c489891910e6) (w 0x29744458139002e 0x308c33e87650dde 0x44c30641078206 0x332408381968223)) (q (w 0x40e694801d0206 0x1f74080c28f0201 0x1fd2083c8d1052e 0x1f9a089c2970f46) (w 0x3740808113052e 0x133c2cd8b788227 0x26fc3d18b9f1196 0x21649080848237)))) (q (q (q (w 0x18343df867b0236 0x1e8c48f41138226 0x47e2c988088237 0x22e452e864101de) (w 0xe7408381131222 0x3c694801d02ee 0x224c09241138206 0x5c46589611292)) (q (w 0x46c52e888b0f46 0x49e015800d0237 0x183452e80ef00e1 0x44c0cb8cc9024e) (w 0x40e694800f0206 0x16c446a80d90175 0xb1c290821e8177 0x2b0c10b83550f52))) (q (q (w 0x7c0c089230556 0x4e452e87a301e6 0x29843df867b0c36 0x1de4611867d0f76) (w 0x2ec2d8800f1676 0x39404d880c81e7 0x22f42498477094e 0x183423985ec8137)) (q (w 0x85c246872f0136 0xe4c02581290bca 0x24d415b82ab0a22 0x21ec4988911117a) (w 0x19dc05d80f31266 0x2cec3bc87bb14c2 0x1f4092409b801e 0x248c56183570ce6))))) (q (q (q (q (w 0x4e4611867d003e 0x1f64458a5d002e 0x245c05780f91585 0x244c48c88731172) (w 0x4e43d1807d122a 0x19f43b286ef0c36 0x26c66481971846 0x740078b3b0ef2)) (q (w 0x76a03ec1031a52 0xf2c24d409b81ba 0x1efc39c809b0c1a 0x26e46c88d11166) (w 0x247c4a48893043d 0x11a452e87a31196 0x26e04d851b0056 0x1efc33d8a5502f5))) (q (q (w 0x26c05dc60d0f46 0x129c406409b8a36 0x3ce06e893d0112 0x22f407980850c19) (w 0x21604d88d51222 0x146c01584690235 0x146c05d80851992 0x2484234893c8137)) (q (w 0x26b40fc81e1099e 0x244445e8937126a 0x26c43d8931047e 0x146c03e80851992) (w 0x74007861b0206 0x9c452c407d9a52 0x2ee65584ca8137 0x28e432485ad10e9)))) (q (q (q (w 0x3e60a6889681e7 0x296204dc09b15b9 0xa5c3ee810397fa 0x2962089c00f11a2) (w 0xcc28f818b04ca 0x1fd2019c55b073a 0x26c48f829709be 0x3c0bb8033073a)) (q (w 0x12c51240338226 0xf52025c51100ba 0x1d3c43284e10896 0x5c446c409b8eca) (w 0x26c03e411382ee 0x9045a3409b801e 0xfd40f58bf30d72 0xb2c642856f05ba))) (q (q (w 0x1744555858b0a8a 0xa3c2b08a090b56 0x33dc274846511ae 0xa5c65a87dd11b6) (w 0x147446c88d11166 0x49e18186c08237 0x2c84288808b041a 0x1fa43ea87ed15ba)) (q (w 0x1d9437787f50fd6 0x25040b7895a8257 0x1741138a248267 0x254c4a48c850a22) (w 0xfe43dd8a6115c2 0x8341208126826f 0x2b745908579012a 0x4cc1fc813706b6)))))) (q (q (q (q (q (w 0x4ac1478a090b16 0x186c65a801f0556 0x1d943dc86ef0b62 0x46c14b84e90a3a) (w 0x67c2538808824f 0x49c45c812b923e 0x5c4460411b8236 0x33a093c17702d6)) (q (w 0x2b742bc806303d2 0x247c155888d00b6 0x183408981271172 0x19dc3bc809b0236) (w 0x1efc3dd8b3b0cf6 0x34a403e800f0066 0x2fb204dccc90067 0x25fa067c1d704d6))) (q (q (w 0x143c28f85e508ce 0xadc3e689428227 0x3e43a6411b8eca 0x1ab432881511072) (w 0x298415581130196 0x3ca07cc4e90f76 0x3ce4fe88750706 0x13a4079861513d9)) (q (w 0x44c07c882d09ca 0x298400f80cb0556 0xcc694809b0f76 0x1832079c00f00fa) (w 0x183400f80ef01a6 0x2a079cd2901e6 0x19dc0e4889f0612 0x12c1f140f98f76)))) (q (q (q (w 0x19444a6894312aa 0x2b84317861b068e 0x2cec3bc87bb14c2 0x190a025c00f0a3a) (w 0x17942fb84671906 0x245c28881278bc2 0x245441684e5068e 0x32c15580f90096)) (q (w 0x2984019801f0136 0x1474694807d0f76 0x3cc088800f01e6 0x12e0198d2902ee) (w 0xc0c12081310029 0x15e44f182a5060e 0x258408d835b1642 0x1d9437788871286))) (q (q (w 0x19ec0368c230cfa 0x224a079c2ab0f7e 0x72c0e788831396 0x3ce32880f281f3) (w 0xcc02582870136 0x26c09588d08137 0x26e007804b050e 0x26c30680c500e1)) (q (w 0x332204dc0331a52 0x242079c01f01e6 0x2bc049411188e2 0x5bc049c05715ba) (w 0x2344439891f1232 0x7c07989151226 0x3ce3b2878d0dde 0x2d146418cd31745))))) (q (q (q (q (w 0x2d2a08dc47d0ab6 0x200c53380df0242 0x8c23e80ed094e 0x2584044830e8257) (w 0x3e413b8124826f 0x19ec036813706e2 0x11f43b287bf0f1a 0x245a092c519096a)) (q (w 0x21cc48f891903c2 0x46c09581251226 0x8c23a84b50a32 0x26c694807d0c36) (w 0x2c0c2844125801e 0x137c0cc88b9053a 0x1f46948177073a 0x4ae092860d001e))) (q (q (w 0x1834095819900e1 0x1c6694807d024a 0x2c6451384830585 0x3f4465412589c2) (w 0x183445f84af024a 0x2e2c0aa851b0046 0x22e4011860d0796 0x72408c41259182)) (q (w 0x45c1284119840e 0x46417e4117894e 0x4661558c150262 0x47a095c03b0032) (w 0x266208fc0ef01be 0x4de2e4850914ea 0x18c12884f91005 0x37c3068191094e)))) (q (q (q (w 0x142433d814181de 0x27a4540414f8f7e 0x127c4e485f482a7 0x566272829282ab) (w 0x17942f0848d08ed 0x484077877c82bb 0x17b407d847682c3 0x4a42f2808b091a)) (q (w 0x298433b82ab0a22 0x4d435787790f76 0x4e4498887b0262 0x1d943c6858d15aa) (w 0x2a4c45d8b9e81f7 0x149c16c866d022e 0x90c11485e1058a 0x278c1558bad0a22))) (q (q (w 0x37c3dd8a6115c2 0x1fbc0ae41178d42 0xb64373872b06de 0x8a42f082c50006) (w 0x2eb428882430396 0x1eec53089e30556 0x3943df867b0e36 0xc2094c6a101d6)) (q (w 0x3940e5803d0486 0x5e00b89e3175a 0xc649987a312a5 0x234201ec1cf0571) (w 0x11d446a886b05e6 0x146c45980ef0c1a 0x614021870482bb 0x1474550404380d6)))))))) (q (q (q (q (q (q (q (w 0x2d0c03d807f0906 0x1ae01a840b011a 0x1ec22586331939 0x237203dca991612) (w 0x23543ee88e3192a 0x23607680e680ff 0x39e2b28ad71359 0x3b6427865110b5)) (q (w 0x2c6207ec7a301f9 0x28f20b3ca270752 0x212442b8a491506 0x5c652884e882d3) (w 0x13a20bac74509d1 0x98c274417d9416 0x60663084e882ff 0x13a20c9c21d09d1))) (q (q (w 0x2994274419793fa 0x67e47a84e8833b 0x13a20d0ccbb09d1 0xf6427441a5995e) (w 0x6c65ef84e8835b 0x13a2034c06909d1 0x104427441098212 0x6d63c084e88367)) (q (w 0x13a20dccce109d1 0x41c27441838306 0x40608084e8820f 0x21820ddc0050f09) (w 0x6fe42a884103ee 0x2e92004cbed0011 0x14a405e85130556 0x293454181e68387)))) (q (q (q (w 0x16344e981dd0116 0x298438387610386 0x2afc2a885530f72 0x1a7401387650f76) (w 0x2104294884f136e 0x217c430885b10aa 0x143c64f8518804f 0x307c0c7885a8387)) (q (w 0x3c42f885705da 0x66e0cd81c59842 0xd9412b8bc71411 0x15642cd884b19fe) (w 0x7140cd87650dde 0x3084007884b10be 0xd6c0df8cdc8337 0x3084425884910c2))) (q (q (w 0x217c0418b20837f 0x3c4258849183e 0x2ecc68c40839842 0x33fc1b2846300d6) (w 0x3c42580350106 0x307c04f406b9842 0x1ac170884b10a6 0x3c42d884910c2)) (q (w 0x2b9c2e6406b9842 0x1234385844b0a06 0x2f8462885450f5e 0x1eb439c81bb04e2) (w 0x1d943df8cdd0756 0x6fc42d806b109e 0x307c0cd886106b6 0x212442f88571096))))) (q (q (q (q (w 0x2c44610800f05da 0x133c2258b5280d7 0x17dc2a28aa713be 0x2012041c7af135e) (w 0x5c0c2409f894e 0x3fe61080fe830b 0x1474006807307d5 0x212c07f88e916b6)) (q (w 0x1ac6108c231372 0x1ce61088f30162 0x3bc0878b8b1a01 0x23bc03981bb06ca) (w 0x2fa039cc211096 0x3bc09080631686 0x212405fc71b111a 0xbb401c8c231372))) (q (q (w 0xbb405f80388337 0x6fe28e8b5a817f 0x1d943a780a70019 0x6fe03581bf014f) (w 0x12a0e2c651109d 0x6fc03980ed1842 0x3425a802a839f 0xe406280ec8057)) (q (w 0xbb40df81cf0056 0xd4c0af402b80d6 0x2e8434a41bf899e 0x162c08a85be839f) (w 0xfbc2c4857f044a 0x213c2b28bf91826 0x1cc28e81a7021e 0x1b7c2f183650376)))) (q (q (q (w 0x1c7c3b2878d1676 0xac68282db0f7e 0x139c00640739842 0x3084015869f00e6) (w 0x212a006cb1100d6 0x1782015cc2101fe 0x2122039c5270a42 0x72405240ff9622)) (q (w 0x223402d871b0032 0x68c08787dc814b 0x200a08acc21119a 0x66c08a8309094e) (w 0x308446688490136 0x45658888dd00d6 0xe404fc0df013d 0xaac1768bc5182a))) (q (q (w 0x297404386a08337 0xac01c809f0a12 0x1ac61189b905da 0x10d2015cc211096) (w 0x10c3a484d9042e 0x21e4738b010f6e 0x23cc47c884b0056 0x15a4610886f11de)) (q (w 0x26e43b2874f001a 0x1cc3df871f1846 0x45415587bb14c2 0x19b413f81848057) (w 0x286c124835501d6 0x308c4dc856308da 0xaac3dd8a6100e6 0x206c25380be813f)))))) (q (q (q (q (q (w 0x26c057809f0612 0x5bc430889312c2 0x26e453080730056 0x1d9461187bb0dde) (w 0x3403585691842 0x382015c1150556 0x45620583bf1956 0x160a015cb110055)) (q (w 0x83c11283ef0b16 0x212c56b85791646 0x34b423784410272 0x61615586070376) (w 0xfbc0298cab1981 0x23cc425896d01de 0xd72029c7bf0e3e 0xf2c0298579044a))) (q (q (w 0x140c28bbf1a02 0x178c15586070376 0x14740068c211a0a 0x1a82015cb110056) (w 0x21846738cf5002e 0x26e4530807302de 0x5e1558c230f76 0x238c0d68147173d)) (q (w 0x2b401c41478816 0x19ec1768147015b 0x237400688e30ca6 0x332400688e301b2) (w 0x13c43b41479092 0x1c7c0438c211096 0x308c3df874f1372 0x23cc47c884b0eca)))) (q (q (q (w 0x308443788ed11de 0x13e015800d0ad2 0xd414181ad0295 0x2184065883f015a) (w 0x21e61189b905da 0x1461a080510a11 0x215c21b863d00f5 0x328417782f100a2)) (q (w 0x2c8404a820d0606 0x143c043835b15ba 0x1ee43778569022a 0x2b84611867d0eca) (w 0xf043fa40518f76 0x339c67a80630276 0x2184449894912c2 0x1ee61189b9001a))) (q (q (w 0x16d400dc01b0a61 0x264462285d50d0a 0x14241a0803b1742 0x25456e87bb15c2) (w 0x2c8418187b906b6 0x216a043c7650dde 0xbc415480870406 0xc0c65081cd05de)) (q (w 0x2b745908095041a 0x10ac028807b06b6 0x3430d85691842 0x1bbc0a3804f0056) (w 0x308c33e87650f72 0x194448f405180d6 0x6c48a407b92c2 0x17540fc86850b6a))))) (q (q (q (q (w 0x2b743dd8ae1159e 0x142418187b9012a 0x1bbc5908341026a 0x1f9200dc35b0eca) (w 0x24640368049007a 0xd0409a801b129a 0x7343dd8ae11372 0x328415482f105de)) (q (w 0x834611867d0606 0x2543778b2115ba 0x6e1ad87650f72 0x216c024c9ff109d) (w 0x15a403d801b010f 0x39a00dc7650e9e 0x14400d407b80fa 0xac035800d0c36))) (q (q (w 0x6e5888147009e 0x23e4580874911d5 0x6c61081bc809f 0x13bc27840519622) (w 0x1d943a78b01015b 0x181c3df87390e3e 0x39e25781bb1a02 0x6ec0d385650159)) (q (w 0x1d943a784af01ce 0x181c3df87390e3e 0x2b8468081fd1a0a 0x2e2a056c1bb0f76) (w 0x6ec42580e781de 0xb6c56b89b6828f 0x34040568147034e 0xac0068c211a0a)))) (q (q (q (w 0x3658880510036 0x5fc2e7401b8476 0xae2ce845f0802 0x308446680331091) (w 0x239c0b5884a8067 0x247c0b5886080a3 0x32d2056c05102de 0x212a0b7c00d0a3a)) (q (w 0x2ca0bfc1bb0f56 0x23ac42688f909a6 0x5c059cc211096 0x5bc04085690066) (w 0x68e00d800d0a3a 0x2040d181850bc5 0x14740068c2102de 0x4043ef40819622))) (q (q (w 0x6c61088e7052e 0x48441d4101801a 0x47c06586a1105a 0x47e035801b109e) (w 0x39e43080e712a5 0x328442b8a35036d 0x254183830302d6 0x39c1ad8add1642)) (q (w 0x129c01c8cb50a1e 0x1d943dc86ef0ad2 0x1eec5708c230cfa 0x40400d8107023e) (w 0x3458882ed0382 0x206a0b5c08100d6 0x30720b7cadd046a 0x218440d83090c72))))))) (q (q (q (q (q (q (w 0x2cba0d1c7650dde 0x4c413f803d05de 0xd040368ca1026a 0x203c3fc83070606) (w 0xd6c59088110ff6 0x5ac0b781a30112 0x1bbc2d8861b0ad2 0x308c33e89b90eca)) (q (w 0x41c08f87bb15c2 0x2c440e081010036 0xf6040806b001a 0xe403e884d0e35) (w 0x308406e812f0aee 0x1e8c429406d85da 0x1b4080807d10c2 0x308461189b9007a))) (q (q (w 0x340408b110036 0xc347403d80d6 0xa9407480f1027e 0x308c33e870f121e) (w 0x8c40ba8aba8007 0x1514582406d9622 0x6d4036850f0a5a 0x2b840a38b11034e)) (q (w 0xd9468083cb0f76 0x2c4401e81bb1a0a 0x1ac0068c210102 0x2c440b6400d8036) (w 0x3084176800d00b2 0x8140e482948037 0x11b444f835706aa 0x1cc61186d919ba)))) (q (q (q (w 0xf615587bb14c2 0x19a435183570549 0x17f41be81f10d62 0x1b6407880e90aa6) (w 0x1c3c4d787af0dbe 0xaac6108b3b1846 0x6c0dd852900d7 0x216c176885f155a)) (q (w 0x2154420884b1092 0x2c44610800d00b2 0x20c37f88608037 0x164176885f155a) (w 0x2c4400d8c21001a 0x1b60a28bf48037 0x308402c8b110579 0x239a00dc01b001a))) (q (q (w 0x166610865116b6 0x233415580db0225 0x190440240819842 0xe2041c8eb094e) (w 0x20447580830982 0x233442588f300b2 0x1661768c210036 0x12e6108b5b0095)) (q (w 0x2624016867b017d 0x712040c00d1842 0x164025885b16b6 0x1c62980ce8097) (w 0x10140d98ac102b6 0x6c00685a109c2 0x53a003c04b13ee 0xbb4610802d065a))))) (q (q (q (q (w 0x27b2016c01b001a 0xb4040408389ce 0xf2016c059000e 0x14a425387f90612) (w 0xe042d086448103 0x29e402f40bf8c2a 0x1f0c492858480bf 0x2fb42d1822f0706)) (q (w 0x2f043d880bf00be 0x1e7c3ce867d0e72 0x20401c81c308de 0xb442488530556) (w 0x3402c804b000e 0x1f2a003c2ed0036 0x6e44ef878f0c2a 0x1c2ad812f0b36))) (q (q (w 0x1e588800d0036 0x2fc55e81a71575 0x2c440cb892b0d3e 0x1c006801b1842) (w 0x12e00289f6805b 0x2fb42d1822f03e5 0x70c3ce873900be 0x2fc054804b1a5a)) (q (w 0x2c442f183650d3e 0x6ec006801b1842 0x18540414007800e 0x1e003802c8097) (w 0x74a016c0c51091 0x32ac4d48a970cfe 0x10141ae87b50176 0x119c2664059801a)))) (q (q (q (w 0xaac5d685e50242 0x212202fc7bb14c2 0x20661088cd0136 0xb661085e30059) (w 0x1c2b48c210159 0x298401682ab00e6 0x15f402f402d8f76 0x20202fc50f044a)) (q (w 0x5ca041cc210bc6 0x161405c80e10f66 0x209a056c00d080a 0x2344040865700da) (w 0x1c02f88dd11c6 0x1a7c016405f800a 0xe445284e31622 0x30842c280ad00be))) (q (q (w 0xb6202805905da 0x17941558b110101 0x325c23387bb14c2 0x108c20f8c83000a) (w 0x164287800d005a 0x330c3268a58805b 0xb6006801b005a 0x13a02ccb110bc5)) (q (w 0x2342b48c21002e 0x20a027cb11000e 0x70c696405f9622 0x1aa2036c1bb030a) (w 0x504279818700ce 0xd9c58881dd1092 0xc1c37c89b90cba 0x33413d875b0606)))))) (q (q (q (q (q (w 0x1f74269807f08b6 0x233446e88e311aa 0xbb4610886b11ae 0x21e2033c01b001a) (w 0x1c2b48c21002e 0x1c016810f00ce 0x308408783731622 0x1eec530806c80cf)) (q (w 0x2c44003800d1842 0xb4033804f00be 0x13c1f9894e809f 0x20c02fc00d0036) (w 0x47408440679622 0x5c47c88eb1886 0x6c00685691842 0x13c2d8802d000e))) (q (q (w 0x2082003c06700be 0x2c44003401789a6 0x2c440818364800f 0x13c6108007005b) (w 0x85a003c01b001a 0x1c7c61189b90086 0x308402c40438f7e 0x23c22d8360809f)) (q (w 0x23e447988eb0b0e 0x2840b88ac880b3 0x5f40d8862b02aa 0x6c02fc519022a) (w 0x2332033c00d000e 0xe2036cc2100e2 0x161c47580690862 0x1a647c88e71602)))) (q (q (q (w 0x5f428c840518b5 0x7400680070036 0x6c1718c2100d2 0x19c036831105da) (w 0x340038569017a 0x4340ef401d9622 0x2ec0ff8acb0a5e 0x14c20283c30e7e)) (q (w 0x34040be85190302 0x3084006800700be 0x14e00d801d0376 0x14c69684d3136d) (w 0x3404171860711e6 0xbb400d801d00be 0x69c003800d1842 0x340038569017a))) (q (q (w 0x59200ecb11003a 0x1c28c801d047a 0x5b2003c00d0036 0x361768c21001e) (w 0x1f7200dc3ff1561 0x2cd425083ef0542 0x21b423f801b11c6 0x33dc46d88cd11ba)) (q (w 0x1de43b2878d1842 0x67c01a80070d5e 0x119c23f876c803b 0x24c3af4053800e) (w 0x52c393874d038e 0x1d943c686ef10e2 0xfbc0a484cc80cf 0x2bbc18e8b351052))))) (q (q (q (q (w 0x1a647c8aeb11e2 0x2b7410781111021 0x2bc0d1858d0112 0x1d943c686ef0266) (w 0x1eec53082ab00e6 0x324253806901f2 0x1cc029801b00ce 0x30840cf801d0556)) (q (w 0x1abc3bc87bb14c2 0x6e01a800d000e 0x163c0c983030d71 0xfbc2ba856f044a) (w 0x18c090803b0ffa 0x2bc077888d0e36 0x236c46688dd1092 0x1bbc61088d719ee))) (q (q (w 0x1de461189b90eca 0x6c01c80070d5e 0x6c5af401d85da 0x2bbc25180688077) (w 0xfbc1138ac680a7 0x64544857b0232 0x1c6c02d8063026a 0x1b644dc80ef111a)) (q (w 0xe435787791846 0x2984155807305da 0x2b5444c40698f76 0x198402b86010116) (w 0x215c524885d10c2 0x4cc057806900ff 0x19c06480f900a6 0x1de43b2878d0dde)))) (q (q (q (w 0xaac03980350d5e 0x19b2029c7bb14c2 0x2f1413f8601040e 0x331c045871b00b6) (w 0x23e457588f115de 0x1b644dc82ed10de 0x1cc35787791846 0x19e3dd8a610556)) (q (w 0x15ec288808b058d 0x4d408c83030f42 0x223438d8bc504fe 0x308c36c89b901de) (w 0xaac03986af0ef2 0x1fc046c7bb14c2 0x1e3437780f9015e 0x1cc35787790eca))) (q (q (w 0x4cc3dd8a610556 0x15e4396808c80ff 0x25344b0885b07c6 0x19c099807f110e) (w 0x308c36c87650dde 0x4c02940678556 0xe400e803b00ce 0x1c1768c210036)) (q (w 0x4a200dc00d0c36 0x23bc4788aef012e 0x7631780071842 0x20c61080ed0136) (w 0x10c04887b68077 0x239c42588f10b1a 0x21bc47788f911e6 0x10e3b2878d0e9e))))))))) (q (q (q (q (q (q (q (q (w 0x10c07682ed01e5 0x298415580730076 0x308400380830f76 0xc24000401b8036) (w 0x235c43584a71006 0x23543df8c21119a 0x413480388003 0x23543df873905da)) (q (w 0x600d800d1092 0x27c49a81390a71 0x298415580731106 0x129c668403b8f76) (w 0xfc0638cdd0272 0xaac039861b0a22 0x2bc31787bb14c2 0x1f4a01fc7650dde))) (q (q (w 0x2eb409d80e501d6 0x24cc4c8897b138a 0x308c4dc8c21007e 0x1eec53082ab00e6) (w 0x1d9437780af0076 0x12dc5d6403f800e 0x72c685877b10f6 0x1bbc057803b007e)) (q (w 0x1de43dd8a610eca 0x278a01dc0070d5e 0xf8c5d0805d0742 0x1de4443894d12aa) (w 0x298415580730d5e 0xea01fc0070f76 0x18bc00e803f0856 0x23449a403b8c36)))) (q (q (q (w 0x16c21680190392 0x2bc01d8039111a 0x1bbc176801d007e 0x308c36c89b90eca) (w 0x66317861b000e 0x129c3b583090ff1 0x214c420843f0072 0x308400c884b10b6)) (q (w 0x1cc00d800d05da 0x1eec53080010556 0x45c49c4019800e 0x21bc477884d11e2) (w 0x1eec53082ed1842 0x33d201dc2ab000e 0x3e4176811701f6 0x1fa018c031000e))) (q (q (w 0xc401c80690026 0x4cc05b80f9015e 0x1bbc1768c210076 0x3430d80070eca) (w 0x4e00c80010036 0x4c425821b10b5 0x6c61080010032 0x3b403e801c8003)) (q (w 0x2ca009c0831842 0x4041801300f6 0x38a000cc210036 0x81c2f6831b026a) (w 0x3bc02d8bc50392 0x1cc0dd8c230db2 0x4e3dd8a610556 0xd6c0c683a70005))))) (q (q (q (q (w 0x4c425885b1082 0x1de42fc808b0c02 0x1cc2f08c9f0d5e 0x298428885e508e6) (w 0x660dd82ab0f76 0x643038159024d 0x58c0858c9f1a5a 0x1a7c62385110556)) (q (w 0x6ec6958d05009e 0x1eec5308c210002 0x10da000cb11000e 0x63a00cc86106b6) (w 0x7b400a401b8616 0x8e429684730416 0x22c1c985e50c02 0x23c45778cc719e2))) (q (q (w 0x21bc47788f911ce 0x1abc3bc8ae105da 0x1eec53082ab00e6 0x3c5888168802b) (w 0x64410484fe803b 0x2234095871a8063 0x2bac01dc05b01de 0x14a417680310072)) (q (w 0x1b644dc87650e9e 0x27fc473403f9846 0x1d943a7803f00a7 0x3084466800111e6) (w 0x28dc5af88ea807f 0x6ec002884b01de 0x15ac4b640679622 0x15141e1812712e6)))) (q (q (q (w 0x14f42a188eb09ce 0x16c07781e9146e 0xaac28f884b0d3e 0x308c36c87650f1a) (w 0x1eec53087bf0e3e 0x2c440dd88f311e2 0x233401f806711ce 0xfe00080071842)) (q (w 0x94c0c88c491005 0x428f88490102 0x19e0038c231372 0x2d7c46a40699622) (w 0x212404080ef146e 0x1a458882ed0072 0xbc5888c1e80d3 0x14a401e82ed1842))) (q (q (w 0x82437287ce80f7 0x1fe1298191102a 0xc243b2874f0016 0x1c28f8529007a) (w 0x401f806900f6 0x2d7c06a88528017 0x298415580730856 0x12417680390f76)) (q (w 0x2c01c803b10b6 0x26e43b2874f05da 0x1a42948c230db2 0x216a005cb110002) (w 0x34460f884100d6 0x14a41768c21005e 0x1cc0dd803f0002 0x2984005804f0556)))))) (q (q (q (q (q (w 0xf0c4e3402f8f76 0x135c1048b5f1112 0x6ec002803f05da 0x12600587bf0e72) (w 0x2d8c0d0814d0dd9 0x19e40d38abb034a 0x65469681590096 0x12e623869f09ae)) (q (w 0x123c09e822112d9 0xfc451480e9172e 0x11bc5038a371246 0x34040cb82db0096) (w 0x147c6108025005e 0x1c7c0dd803f0002 0x1abc3bc87bf1782 0x2c02782ab00e6))) (q (q (w 0x12400387bb14c2 0x3bc09b400b9622 0x19c01fc039005f 0x442482ed0106) (w 0x1d3c01880528093 0xec01c88f30eca 0x14a41768c211096 0x308c36c89b90002)) (q (w 0x3084038404b8092 0x1d3c043800100a7 0x25dc56b40678eca 0x6442d820900ae) (w 0x1fc01c803b10c2 0x147c1768c2100ce 0x26e43b2874f0dde 0x2c0038c230db2)))) (q (q (q (w 0x12c294803d0612 0x6658880010092 0x16c0f48afb02fd 0x6ec28f8c211096) (w 0xee0038c230db2 0x9416d8a8d00f1 0x181c027835b000e 0x1260058c210032)) (q (w 0x2f1400184af03f5 0x25bc300818d074e 0x1cc61186d90376 0x1a7c0b187bb14c2) (w 0x181c2bc81cb06b6 0x12430d82db0556 0x1c61080250076 0x64027800b0002))) (q (q (w 0x2c4416d40019622 0x308400780fe8017 0x59c16f8a388033 0x4176803b944e) (w 0x28141ba81888093 0x200c2538c5d1552 0x308446682ed18ea 0x129c32f404b8c1e)) (q (w 0x31d402588030242 0x26e461088cd05da 0xd4c1b5404b9846 0x146c307806d0096) (w 0x400380190092 0x115c4cc404b81fe 0x186c3138b9f0e6e 0x233446b886b0032))))) (q (q (q (q (w 0x1d9437780af1842 0x238c61088cd0002 0x1c46d88dd0096 0x6c42f4019809e) (w 0x3c588884b10ae 0x3c0ab401b9842 0x2baa00dcc210036 0x32025cc21001e)) (q (w 0x1064150400d9622 0x17dc02dc4e70c86 0x2a411640678f5e 0x313c030841f1576) (w 0x133c0ca8b290c86 0x17dc0338d01136e 0x311c0688c1f0f5e 0x2c44176869f06ca))) (q (q (w 0x3084007800d0002 0x19e20c8b8080c3 0x3084007806102ad 0x48c018865e80c3) (w 0x13fc058805b1052 0x1d94611874f1372 0x64610860f05da 0x1c024851b0002)) (q (w 0x12d40a0403180c2 0xbb40828a1b0072 0x12428d80190002 0x1a661189b9000e) (w 0xe0c1c08a810021 0xc0460486bb0abe 0x43b2874f00d2 0x4600380490a36)))) (q (q (q (w 0x1ae1d881530ded 0x4307805b0021 0x1fdc253803e8023 0xbb406580690612) (w 0x1c024851b0032 0x12428d80530022 0x460188061000e 0xc611b81bf197d)) (q (w 0x207432c829910a5 0x714588860f00b6 0x44588884b0062 0x4603080011842) (w 0x6445d080c10305 0xc6588885b096a 0x13940c1806716f1 0xc40e7406782a2))) (q (q (w 0x216c61088f300a6 0x12428d80111622 0x1a60008061000e 0x12bc03380f51071) (w 0x250c443801900d2 0x14c018803912aa 0x2c4442d8c2111e6 0x1c024851b0022)) (q (w 0x46176800100c2 0x14dc1c183810011 0x972004cc090d76 0x2419381a909ce) (w 0xd94623805b18ba 0x2c4400880050d3e 0x146c000860f1842 0x2600380610092))))))) (q (q (q (q (q (q (w 0xd92008cb1110c1 0x9458881fb0532 0x24610800f001a 0x3400580070032) (w 0x2c4401340319842 0x2400c801b0062 0x360068c21001e 0x6e610847510ed)) (q (w 0x3bc38d816100b1 0x5dc021801b0072 0x23b4000801905da 0x308c4dc851b11f2) (w 0x9e61080070012 0x9e0138c2115d5 0xbb4610814100b1 0x9c00680090032))) (q (q (w 0xc40d5803e8063 0x26e4013800105da 0x308447980b11846 0x112013cc2115d6) (w 0x1eac1e18cf11842 0x9c00281bb02ee 0xc66108aeb1842 0x263c1f785c90891)) (q (w 0x82414c8d2d109a 0x23e417687bf1782 0x5dc1b280310012 0x1eaa018c0271842) (w 0x2a14277821108aa 0xc44738b010e26 0x23c4479800d0c36 0x1e343a781bb11f2)))) (q (q (q (w 0x1c00480270eca 0x9e6108aeb1842 0x5dc0d184a70019 0xc60048019004e) (w 0xe4077812d02f5 0x308c4dc82ed0062 0x39c01c40318012 0x3f201fc91f08ea)) (q (w 0x42021c0390796 0x2662008c0090062 0x186c07c85d50b6e 0x1d943dc809515ba) (w 0x6645d0403186b6 0x641ad8cdd0682 0x129c01c8157004e 0xc0c018881505da))) (q (q (w 0x4006835b19ba 0x6401380110112 0x181a008c0070012 0xa8c00140319622) (w 0x134c4eb83a70baa 0x3e42c685350a06 0xd6c04a81af034e 0x2c0dd87650f72)) (q (w 0x9c00880250062 0x3084004800d0c36 0x600c8001000e 0xbb460f809d10bd) (w 0x2c440258c21001e 0x151423285d08013 0x217c1b28bfd135e 0xbb40048b11183e))))) (q (q (q (q (w 0x260008c21001e 0x2e7c22584cf07a9 0x2e00480011332 0x364cc80f708d9) (w 0x15da008c0b5027d 0x17404f40199622 0x227c01e81c903d6 0x1abc3bc8c230db2)) (q (w 0x1eec53082ab00e6 0x840a18a24804f 0x2b84611867d0a22 0xaac03986af0ef2) (w 0x8618387bb14c2 0x1e3c5a285a71619 0x4bc003851f033a 0xc600080090ab6))) (q (q (w 0x89c642824f067d 0xb1c10987a50d4e 0x177c4778aef05aa 0x308c33e886f11e2) (w 0x1eec530807315c2 0x116027800a807b 0x1141558bc50031 0x2c0dd8c230db2)) (q (w 0x660008009025e 0x2c440e580211a09 0x6401e83a3067e 0x308c33e80450556) (w 0x18bc00085b11842 0x1c01280090c36 0x138452a40198016 0x64513816713de)))) (q (q (q (w 0x2400382ed0a36 0xc4005c00b000a 0x183c5a28cac8033 0x2c2ad80190063) (w 0x72004c0010012 0x243dd8a611842 0x194020400b800e 0x1c3a00ccc231372)) (q (w 0x7b406182c5055a 0x77433687750496 0xeb41b18367177a 0x1eec57087650dde) (w 0x17b4139850a803b 0x2234239804d0cc6 0x129c01c805501de 0x26e417685e10bca))) (q (q (w 0x1eec5308c230db2 0x1340bc403d8032 0xbc417781870496 0xc24401803d055a) (w 0x1f744938019003a 0x16c442480330132 0x308c4dc87650dde 0x2c30d87bb15c2)) (q (w 0x236c46b886b0002 0x1c67b8c21119a 0x2c4400488e311b2 0x1a8409884768033) (w 0x77406f86410e22 0x66c109831b014a 0x17fc300808b0bca 0x23bc57788f91096)))))) (q (q (q (q (q (w 0x26e443788f10bbe 0x1de45708c230db2 0xaac039861b0d5e 0x218200ec7bb14c2) (w 0x1d943778b21004e 0x224c0108952804f 0x195400885e48043 0x78c42b8a490f46)) (q (w 0x77433686c10d22 0x278c15281cb0482 0x841ad8add0af2 0x4cc0138303060e) (w 0x19f44dc85b1003a 0xaac039861b1846 0x6458887bb14c2 0x1c00480011842))) (q (q (w 0x46027800b8016 0x278c61c8691027d 0xd6c00980030472 0x11cc0fe83930796) (w 0x340400a85f90c02 0x42c04585e10bca 0x144402a81630132 0x341434f8365188e)) (q (w 0x46108b110c0e 0x2c01281bb000a 0x1de43dd8a6115c2 0xaac00380090d5e) (w 0x11d406c40038022 0x146c1768bc50072 0x1c0018c230db2 0x19ba002c00911c6)))) (q (q (q (w 0x1bbc49382cf01ca 0x57417d400b8eca 0x1f74360809903d6 0xd8c1b380050016) (w 0x16c417683ad08da 0x1b643b286ef0006 0x235c43580071846 0x2447188d9119a)) (q (w 0x1822002c0011842 0x1e9431d863709b2 0x9cc2e786a70b16 0x1d943dc8b4704e2) (w 0x3bc023400b8c36 0x117c253803916d2 0x200c008c00905da 0x400288cd0612))) (q (q (w 0xe2002cc21001e 0x2344350847500de 0x3c002815d010a 0x1c28d800105da) (w 0x233446b886b0006 0x2447188d91842 0x35c414400581fe 0x1c6c4758c6d0242)) (q (w 0xe402887a301de 0x308447c884b0036 0xc28d800105da 0x1c0048c231372) (w 0x3c1424013800a 0x5600482ed1842 0x212008c0110001 0xbb40d18011007e))))) (q (q (q (q (w 0xc003851b0012 0x140008013002a 0x10642538bca8023 0x2a00cc45f0b9e) (w 0x643fd87cf08be 0x1d943dc80950132 0xe2005c3070606 0x1f423a80ab01a6)) (q (w 0x146c1768c210016 0x9c404480030002 0xd6c1a0812115ba 0x1c3b286ef1642) (w 0x4c00a8011000a 0x10c427400b800a 0x9c4429801908ea 0x22456e87a30ff2))) (q (q (w 0x2c430885710aa 0x146c1768013002a 0x1400380090006 0x2da2002cb110002) (w 0x18c01b400b88be 0x1f5c1f8844b0f0e 0x2ff468080291a5a 0x1a7c1b28d050132)) (q (w 0x2c4401281bb032a 0x1c00180011842 0x15145624003800a 0x9c43b287ad17c2) (w 0xbb460f885f0a2e 0x1d943778c21001e 0x2c4402580090002 0xf4c5c088e6800b)))) (q (q (q (w 0x1f7c225845306a2 0x29645fe87571332 0x156c176851f0316 0x46c5fe8c428023) (w 0x441f98a591622 0x1c0008003000a 0xbc02840119842 0x4401c8b111096)) (q (w 0xb4610800305da 0x1400180011842 0xc000800d0023 0x116439b400d800a) (w 0x26645cf8b470fba 0xc1c52c827117fa 0x21ac46b88e3001a 0x1400080110012))) (q (q (w 0x1dc52c40138006 0x4003851f0316 0x2252003c0050006 0x9c456f8b9115ba) (w 0xc0465e861114b2 0x140048013001a 0x1c00880030002 0x40018c21005a)) (q (w 0x4345bb4001800a 0x75c0e8818a8007 0xc01a84e316a2 0x34a442340038ab6) (w 0x3c003c001000b 0x3658880099842 0x232c45e84d300ad 0x308445a88b3118a)))))))) (q (q (q (q (w 0x400f40118002 0x146a00acd290027 0x3400a803b014e 0x4456780a28033) (w 0x23144598c21116a 0x400c88cb108e 0x54006861b0522 0x461080191196)) (q (w 0x82456787da8023 0x211c00c88cb0022 0x308445a88b3118a 0x465888d290002) (w 0xf6c5028c6310d1 0x12aa00cc035138e 0x20941c08c5918ba 0x133c26a815f04ba))) (q (q (w 0x64400c88bd173e 0x302200cc60f0002 0x9ec03583010a56 0x22d400c82090fb6) (w 0x4400a88c51842 0x232a00cc001001a 0x308430d80190522 0x34008801500be)) (q (w 0x34a400089930002 0x4600086ea801b 0x3600086eb0019 0x8c00540158056) (w 0xec465807516ce 0x3c04c87db0026 0x22cc61088b5001a 0x54000851b1186)))) (w 0x5c0011326 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1523767),(1,75264524642106118467985522),(2,10603642910),(3,12483543070),(4,16644522142),(5,1035941726232428576),(6,16107823290),(7,136352328269855),(8,1523745),(9,12483739763),(11,616566985867709920346915692576),(24,1139547611097530482),(41,8523323605835994890271),(62,65894058092349045755609119),(77,62266764097610463937036319),(146,41376886865294350178043729655256842271),(413,12885426230),(605,187),(885,442401),(1040,616566985867709920896671506464),(1212,9187527987483609186358),(1416,159),(1552,193),(1684,183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2404126 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x16c44bc80130061 0x4423800f0a52 0x56005800d1842 0x22f426e80031049) (w 0x5446580171042 0x2c45988b5001a 0x4423800f0026 0x1bac6948b111842)) (q (w 0x308419d40038002 0x26c092400b8002 0x46108d2900fa 0x1c004800b0006) (w 0x2c0018052800f 0x440008005000e 0x4bb1622 0x0))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h95 h97 h102 h108 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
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
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3923,(R u1 Z14 1),(R u1 Z14 1)⟩,Z967,(R u102 Z1881 102),Z2972⟩,⟨⟨Z340,Z4006,Z340,Z340⟩,Z1210,Z2106,Z3372⟩,⟨⟨Z554,Z4087,Z554,Z554⟩,Z1394,(R u48 Z2449 48),Z3635⟩,⟨(R Z745 u31 31),Z1545,(R (R Z2748 u119 119) u125 125),Z3809⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3942,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1011 82),(R u102 (R u98 Z1944 98) 102),(R Z3093 u59 59)⟩,⟨⟨Z402,(R Z4023 u23 23),Z402,Z402⟩,Z1235,(R u108 Z2205 108),Z3467⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,Z1430,(R u34 (R u18 Z2551 18) 34),Z3688⟩,⟨(R u48 Z784 48),Z1617,(R u102 Z2787 102),Z3842⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3961,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),Z3222⟩,⟨⟨(R u65 Z446 65),Z4044,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1280,Z2307,Z3546⟩,⟨⟨Z643,Z4143,Z643,Z643⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3737⟩,⟨(R Z826 u112 112),(R (R u34 (R Z1729 u2 2) 34) u38 38),(R Z2884 u55 55),Z3880⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3980,(R u102 Z288 102),(R u102 Z288 102)⟩,(R u95 Z1157 95),(R u102 Z2041 102),(R u63 Z3273 63)⟩,⟨⟨Z519,Z4063,Z519,Z519⟩,(R u82 Z1322 82),(R u102 Z2363 102),Z3593⟩,⟨⟨Z670,Z4164,Z670,Z670⟩,Z1510,Z2691,Z3773⟩,⟨(R u82 Z906 82),(R (R Z1795 u97 97) u100 100),(R (R Z2934 u59 59) u61 61),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3928,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z973 18),(R u102 Z1888 102),Z2989⟩,⟨⟨Z344,Z4010,Z344,Z344⟩,Z1215,(R (R Z2115 u97 97) u106 106),Z3424⟩,⟨⟨Z564,Z4097,Z564,Z564⟩,Z1400,(R u48 Z2459 48),Z3642⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1583 95) 127),(R (R Z2752 u119 119) u125 125),Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,(R u102 Z1955 102),Z3112⟩,⟨⟨Z406,(R Z4029 u23 23),Z406,Z406⟩,Z1247,(R (R u108 (R (R Z2270 u100 100) u106 106) 108) u112 112),Z3493⟩,⟨⟨Z625,Z4120,Z625,Z625⟩,Z1437,Z2594,Z3697⟩,⟨(R u48 Z790 48),(R Z1627 u31 31),Z2794,Z3849⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3965,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4048,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1287,(R (R Z2325 u111 111) u125 125),Z3559⟩,⟨⟨Z651,Z4151,Z651,Z651⟩,Z1478,Z2653,Z3746⟩,⟨(R u18 (R u1 Z833 1) 18),Z1754,(R (R Z2906 u119 119) u128 128),Z3884⟩⟩,⟨⟨⟨Z309,Z3984,Z309,Z309⟩,(R u95 Z1163 95),Z2065,Z3319⟩,⟨⟨Z528,Z4068,Z528,Z528⟩,(R u82 Z1332 82),(R (R Z2378 u106 106) u112 112),Z3601⟩,⟨Z703,Z1516,Z2700,Z3787⟩,⟨Z917,(R u34 Z1811 34),Z2947,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3934,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),Z1898,Z2995⟩,⟨⟨Z353,Z4014,Z353,Z353⟩,Z1222,(R u34 Z2135 34),Z3447⟩,⟨⟨(R Z590 u44 44),Z4104,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1406,Z2499,Z3663⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1592 95) 127),Z2762,Z3829⟩⟩,⟨⟨⟨Z172,Z3951,Z172,Z172⟩,Z1058,Z1965,Z3194⟩,⟨⟨(R u1 Z421 1),(R Z4033 u23 23),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,Z2281,Z3500⟩,⟨⟨Z630,Z4125,Z630,Z630⟩,Z1442,(R (R Z2619 u55 55) u59 59),Z3716⟩,⟨(R u48 Z795 48),(R Z1631 u31 31),Z2859,Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3970,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),(R u48 Z2019 48),(R u63 Z3265 63)⟩,⟨⟨Z471,Z4053,Z471,Z471⟩,(R u18 Z1297 18),(R u48 Z2330 48),Z3572⟩,⟨⟨Z657,Z4156,Z657,Z657⟩,Z1490,Z2664,Z3759⟩,⟨(R u82 (R u65 Z859 65) 82),Z1768,(R (R Z2910 u119 119) u128 128),Z3896⟩⟩,⟨⟨⟨Z328,Z3988,Z328,Z328⟩,Z1182,Z2077,Z3325⟩,⟨⟨Z532,Z4074,Z532,Z532⟩,Z1344,(R u63 (R u48 Z2390 48) 63),Z3615⟩,⟨Z721,Z1533,(R (R Z2722 u55 55) u61 61),Z3794⟩,⟨(R Z940 u23 23),Z1866,(R (R Z2961 u123 123) u125 125),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3938,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1000 82),(R u102 (R u98 Z1937 98) 102),(R (R Z3017 u106 106) u114 114)⟩,⟨⟨Z395,(R Z4018 u23 23),Z395,Z395⟩,Z1226,(R (R Z2195 u44 44) u59 59),Z3462⟩,⟨⟨Z605,Z4110,Z605,Z605⟩,Z1415,Z2525,Z3680⟩,⟨Z780,(R u127 (R u95 Z1598 95) 127),(R Z2779 u38 38),Z3835⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3957,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1069,(R Z1983 u55 55),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z437 65),Z4038,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1268,(R Z2297 u61 61),Z3517⟩,⟨⟨Z634,Z4130,Z634,Z634⟩,Z1455,Z2630,Z3722⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),Z2878,Z3873⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3976,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,(R u82 Z1115 82),(R u48 Z2029 48),(R u63 Z3269 63)⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,(R u18 Z1306 18),(R u48 Z2341 48),Z3579⟩,⟨⟨Z664,Z4160,Z664,Z664⟩,Z1503,Z2673,Z3763⟩,⟨(R u18 Z890 18),Z1790,Z2921,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z332,Z3996,Z332,Z332⟩,Z1200,Z2088,Z3335⟩,⟨⟨Z545,Z4078,Z545,Z545⟩,(R (R Z1364 u31 31) u59 59),(R u63 Z2398 63),Z3619⟩,⟨Z725,Z1539,Z2733,Z3803⟩,⟨Z962,(R Z1874 u38 38),Z2966,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3924,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u102 Z1882 102),Z2977⟩,⟨⟨Z341,Z4007,Z341,Z341⟩,Z1211,Z2109,Z3384⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,Z1395,(R u48 Z2450 48),Z3637⟩,⟨(R Z747 u31 31),Z1546,(R Z2749 u119 119),Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3943 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),(R u102 (R u98 Z1948 98) 102),(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z403,(R Z4024 u23 23),Z403,Z403⟩,Z1236,Z2211,Z3488⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,Z1432,(R u34 (R u18 Z2557 18) 34),Z3689⟩,⟨Z785,Z1618,Z2788,Z3845⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3962,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),(R Z2006 u111 111),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4045,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,Z2320,Z3547⟩,⟨⟨Z645,Z4145,Z645,Z645⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3738⟩,⟨(R Z827 u112 112),Z1746,Z2897,Z3881⟩⟩,⟨⟨⟨Z300,(R Z3981 u23 23),Z300,Z300⟩,Z1158,Z2047,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z522,Z4064,Z522,Z522⟩,(R u82 Z1323 82),(R u102 Z2364 102),Z3595⟩,⟨⟨Z671,Z4165,Z671,Z671⟩,Z1513,(R (R Z2696 u100 100) u114 114),Z3774⟩,⟨(R u82 Z907 82),(R (R Z1796 u97 97) u100 100),(R (R Z2935 u59 59) u61 61),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3929,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z1892,Z2990⟩,⟨⟨Z345,Z4011,Z345,Z345⟩,Z1216,(R u34 Z2122 34),Z3437⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,Z1401,(R u48 (R Z2460 u44 44) 48),Z3644⟩,⟨Z751,(R u127 (R u95 Z1586 95) 127),Z2753,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1044 u23 23),Z1958,(R u108 Z3113 108)⟩,⟨⟨(R u1 Z411 1),(R Z4030 u23 23),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1248,(R (R u108 (R (R Z2271 u100 100) u106 106) 108) u112 112),Z3495⟩,⟨⟨Z626,Z4121,Z626,Z626⟩,Z1438,Z2597,Z3703⟩,⟨Z791,(R Z1628 u31 31),(R u102 Z2795 102),Z3854⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3966,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1088 18),Z2011,(R Z3229 u128 128)⟩,⟨⟨Z455,Z4049,Z455,Z455⟩,Z1288,(R (R Z2326 u111 111) u125 125),Z3560⟩,⟨⟨Z652,Z4153,Z652,Z652⟩,(R u95 Z1484 95),Z2654,Z3749⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R (R Z2907 u119 119) u128 128),Z3885⟩⟩,⟨⟨⟨Z315,Z3985,Z315,Z315⟩,(R u95 Z1166 95),Z2067,Z3321⟩,⟨⟨Z529,Z4069,Z529,Z529⟩,Z1337,(R u48 Z2384 48),Z3602⟩,⟨Z718,Z1521,Z2706,Z3789⟩,⟨Z926,(R u34 Z1812 34),Z2948,Z3912⟩⟩⟩,⟨⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u18 Z985 18),(R Z1904 u97 97),Z2998⟩,⟨⟨Z361,Z4015,Z361,Z361⟩,Z1223,Z2170,Z3456⟩,⟨⟨Z593,Z4106,Z593,Z593⟩,Z1407,Z2511,Z3665⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1594 95) 127),Z2768,Z3830⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,Z1059,Z1971,Z3196⟩,⟨⟨(R u1 Z423 1),Z4034,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1259,Z2283,Z3503⟩,⟨⟨Z631,Z4127,Z631,Z631⟩,Z1447,(R (R Z2620 u55 55) u59 59),Z3718⟩,⟨(R u48 Z796 48),(R u95 Z1633 95),Z2871,Z3863⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3971,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),(R u48 Z2020 48),(R u63 Z3266 63)⟩,⟨⟨Z486,Z4054,Z486,Z486⟩,(R u18 Z1299 18),(R u48 Z2332 48),Z3574⟩,⟨⟨Z659,Z4157,Z659,Z659⟩,Z1500,Z2665,Z3760⟩,⟨(R u82 (R u65 Z862 65) 82),Z1769,(R Z2911 u128 128),Z3897⟩⟩,⟨⟨⟨Z329,Z3993,Z329,Z329⟩,Z1196,Z2080,Z3327⟩,⟨⟨Z536,Z4075,Z536,Z536⟩,Z1349,(R u63 (R u48 Z2392 48) 63),Z3616⟩,⟨Z722,Z1535,(R (R Z2724 u55 55) u61 61),Z3799⟩,⟨Z950,Z1867,(R Z2962 u123 123),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3939,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1007 82),(R u102 (R u98 Z1938 98) 102),Z3071⟩,⟨⟨Z399,(R Z4019 u23 23),Z399,Z399⟩,Z1227,(R Z2196 u59 59),Z3463⟩,⟨⟨(R u108 Z606 108),Z4111,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1420,(R (R Z2537 u97 97) u114 114),Z3683⟩,⟨(R u48 Z781 48),(R u127 (R u95 Z1599 95) 127),Z2781,Z3837⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3958,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,(R Z1984 u55 55),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z440 65),Z4039,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1271,(R Z2299 u61 61),Z3521⟩,⟨⟨Z637,Z4131,Z637,Z637⟩,Z1464,(R (R Z2641 u119 119) u123 123),Z3724⟩,⟨Z815,(R u34 (R u1 Z1666 1) 34),(R Z2880 u55 55),Z3874⟩⟩,⟨⟨⟨Z275,Z3977,Z275,Z275⟩,(R u82 Z1119 82),(R u48 Z2031 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z513,Z4060,Z513,Z513⟩,Z1311,(R u48 Z2342 48),Z3582⟩,⟨⟨Z665,Z4161,Z665,Z665⟩,Z1504,Z2678,Z3764⟩,⟨(R u18 Z891 18),Z1791,Z2922,Z3901⟩⟩,⟨⟨⟨Z333,Z3997,Z333,Z333⟩,Z1202,Z2089,Z3337⟩,⟨⟨Z547,Z4079,Z547,Z547⟩,(R (R Z1366 u31 31) u59 59),(R u63 Z2399 63),Z3620⟩,⟨Z726,Z1540,Z2736,Z3805⟩,⟨Z963,(R Z1875 u38 38),Z2968,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3925,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),(R u102 Z1886 102),Z2978⟩,⟨⟨Z342,Z4008,Z342,Z342⟩,Z1212,(R (R Z2112 u97 97) u106 106),Z3385⟩,⟨⟨Z557,Z4093,Z557,Z557⟩,Z1398,(R u48 (R Z2456 u44 44) 48),Z3639⟩,⟨(R Z748 u31 31),Z1547,(R (R Z2750 u119 119) u125 125),Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,(R u102 (R u98 Z1949 98) 102),(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z404,(R Z4026 u23 23),Z404,Z404⟩,Z1241,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨⟨Z622,Z4118,Z622,Z622⟩,Z1433,(R u34 (R u18 Z2560 18) 34),Z3691⟩,⟨(R u48 Z786 48),Z1620,(R u102 Z2789 102),Z3847⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3963 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1082 18),(R (R Z2008 u111 111) u119 119),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4046,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1283,(R (R Z2323 u111 111) u125 125),Z3551⟩,⟨⟨Z648,Z4147,Z648,Z648⟩,(R (R Z1473 u31 31) u61 61),Z2647,Z3739⟩,⟨(R Z828 u112 112),Z1751,Z2898,Z3882⟩⟩,⟨⟨⟨Z302,(R Z3982 u23 23),Z302,Z302⟩,(R u95 Z1160 95),(R u102 Z2053 102),Z3317⟩,⟨⟨Z524,Z4065,Z524,Z524⟩,(R u82 Z1325 82),Z2365,Z3596⟩,⟨⟨Z694,Z4166,Z694,Z694⟩,Z1514,(R (R Z2697 u100 100) u114 114),Z3784⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3930,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),Z1893,Z2991⟩,⟨⟨Z346,Z4012,Z346,Z346⟩,Z1217,(R u34 Z2125 34),Z3445⟩,⟨⟨Z568,Z4101,Z568,Z568⟩,Z1403,(R u48 (R Z2461 u44 44) 48),Z3654⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1588 95) 127),Z2755,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1046 u23 23),Z1959,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),(R Z4031 u23 23),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1251,(R (R u108 (R (R Z2275 u100 100) u106 106) 108) u112 112),Z3496⟩,⟨⟨Z627,Z4122,Z627,Z627⟩,Z1439,(R (R Z2615 u55 55) u59 59),Z3704⟩,⟨(R u48 Z792 48),(R Z1629 u31 31),(R u102 Z2799 102),Z3858⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3967,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),(R u48 Z2016 48),(R u63 Z3235 63)⟩,⟨⟨Z460,Z4050,Z460,Z460⟩,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3561⟩,⟨⟨Z653,Z4154,Z653,Z653⟩,(R u95 Z1485 95),Z2655,Z3756⟩,⟨(R u18 (R u1 Z838 1) 18),Z1764,(R Z2908 u119 119),Z3886⟩⟩,⟨⟨⟨Z318,Z3986,Z318,Z318⟩,(R u95 Z1169 95),Z2070,Z3323⟩,⟨⟨Z530,Z4071,Z530,Z530⟩,Z1341,(R u63 (R u48 Z2385 48) 63),Z3613⟩,⟨Z719,Z1525,Z2719,Z3791⟩,⟨Z937,(R Z1824 u44 44),(R (R Z2959 u123 123) u125 125),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3936,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z997 82),(R u102 (R u98 Z1932 98) 102),Z3004⟩,⟨⟨Z377,Z4016,Z377,Z377⟩,Z1224,(R (R Z2191 u44 44) u59 59),Z3458⟩,⟨⟨(R u108 Z595 108),Z4108,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1412,Z2512,Z3668⟩,⟨Z777,(R u127 (R u95 Z1595 95) 127),(R Z2776 u38 38),Z3831⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3955,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1064,(R Z1979 u55 55),(R Z3198 u61 61)⟩,⟨⟨(R u1 Z424 1),Z4035,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1260,Z2285,Z3505⟩,⟨⟨Z632,Z4128,Z632,Z632⟩,Z1452,Z2623,Z3719⟩,⟨(R u48 Z797 48),(R u95 Z1634 95),Z2872,Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3973,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1109 82),Z2021,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,(R u18 Z1303 18),(R u48 Z2333 48),Z3575⟩,⟨⟨Z660,Z4158,Z660,Z660⟩,Z1501,Z2670,Z3761⟩,⟨(R u82 (R u65 Z864 65) 82),Z1770,Z2912,Z3898⟩⟩,⟨⟨⟨Z330,Z3994,Z330,Z330⟩,Z1197,Z2083,Z3328⟩,⟨⟨Z542,Z4076,Z542,Z542⟩,(R Z1362 u31 31),(R u63 Z2394 63),Z3617⟩,⟨Z723,Z1536,(R (R Z2726 u55 55) u61 61),Z3800⟩,⟨Z952,Z1868,(R (R Z2964 u123 123) u125 125),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3940,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),(R u102 (R u98 Z1942 98) 102),Z3086⟩,⟨⟨Z400,(R Z4020 u23 23),Z400,Z400⟩,Z1228,(R u108 Z2198 108),Z3464⟩,⟨⟨(R u108 Z611 108),Z4112,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1424,(R (R Z2538 u97 97) u114 114),Z3684⟩,⟨Z782,(R u95 Z1600 95),(R u102 Z2782 102),Z3840⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3959,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1074,Z1985,Z3220⟩,⟨⟨(R u65 Z441 65),Z4040,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1274,(R Z2300 u61 61),Z3524⟩,⟨⟨Z638,Z4132,Z638,Z638⟩,(R Z1468 u31 31),(R (R Z2642 u119 119) u123 123),Z3733⟩,⟨Z817,(R u34 (R u1 Z1668 1) 34),(R Z2881 u55 55),Z3875⟩⟩,⟨⟨⟨(R u102 Z277 102),Z3978,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u82 Z1120 82),(R Z2034 u38 38),(R u63 Z3271 63)⟩,⟨⟨Z517,Z4061,Z517,Z517⟩,(R u82 Z1316 82),(R u48 Z2345 48),Z3589⟩,⟨⟨Z667,Z4162,Z667,Z667⟩,Z1507,Z2680,Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,Z2932,Z3902⟩⟩,⟨⟨⟨Z335,Z3998,Z335,Z335⟩,(R Z1203 u23 23),Z2102,Z3339⟩,⟨⟨Z548,Z4081,Z548,Z548⟩,(R (R Z1367 u31 31) u59 59),(R u63 Z2401 63),Z3632⟩,⟨Z729,Z1541,Z2745,Z3806⟩,⟨Z964,(R Z1877 u38 38),Z2969,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),(R u102 Z1887 102),Z2981⟩,⟨⟨Z343,Z4009,Z343,Z343⟩,Z1214,(R (R Z2114 u97 97) u106 106),Z3395⟩,⟨⟨Z558,Z4095,Z558,Z558⟩,Z1399,(R u48 (R Z2458 u44 44) 48),Z3641⟩,⟨(R Z749 u31 31),Z1548,(R Z2751 u125 125),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1032,(R u102 (R u98 Z1950 98) 102),(R u108 Z3111 108)⟩,⟨⟨Z405,(R Z4028 u23 23),Z405,Z405⟩,Z1242,(R u108 Z2259 108),Z3491⟩,⟨⟨Z624,Z4119,Z624,Z624⟩,Z1436,(R u34 (R u18 Z2561 18) 34),Z3692⟩,⟨(R u48 Z787 48),Z1623,(R u102 Z2793 102),Z3848⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3964,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4047,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1286,(R Z2324 u111 111),Z3553⟩,⟨⟨Z650,Z4149,Z650,Z650⟩,(R u95 Z1475 95),Z2652,Z3745⟩,⟨Z830,Z1752,Z2904,Z3883⟩⟩,⟨⟨⟨Z305,Z3983,Z305,Z305⟩,Z1161,Z2064,Z3318⟩,⟨⟨Z525,Z4067,Z525,Z525⟩,(R u82 Z1328 82),(R u102 Z2375 102),Z3598⟩,⟨⟨Z695,Z4167,Z695,Z695⟩,Z1515,(R (R Z2699 u100 100) u114 114),Z3786⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1802 34),Z2946,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z982 18),Z1894,Z2992⟩,⟨⟨Z347,Z4013,Z347,Z347⟩,Z1218,(R u34 Z2134 34),Z3446⟩,⟨⟨(R Z588 u44 44),Z4103,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1404,Z2488,Z3661⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1589 95) 127),Z2757,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,Z1962,Z3177⟩,⟨⟨(R u1 Z420 1),(R Z4032 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1254,Z2276,Z3498⟩,⟨⟨Z628,Z4123,Z628,Z628⟩,Z1440,(R (R Z2616 u55 55) u59 59),Z3706⟩,⟨(R u48 Z793 48),(R Z1630 u31 31),(R Z2801 u114 114),Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3969,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1094 18),Z2017,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z469,Z4051,Z469,Z469⟩,(R u18 Z1293 18),Z2329,Z3564⟩,⟨⟨Z654,Z4155,Z654,Z654⟩,(R u95 Z1487 95),Z2656,Z3758⟩,⟨(R u18 (R u1 Z840 1) 18),Z1765,(R (R Z2909 u119 119) u128 128),Z3895⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3987,(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1178 u119 119),Z2076,Z3324⟩,⟨⟨Z531,Z4073,Z531,Z531⟩,Z1343,(R u63 (R u48 Z2388 48) 63),Z3614⟩,⟨Z720,Z1526,(R (R Z2721 u55 55) u61 61),Z3793⟩,⟨(R Z938 u23 23),Z1852,(R (R Z2960 u123 123) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3937,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z999 82),(R u102 (R u98 Z1936 98) 102),(R (R Z3015 u106 106) u114 114)⟩,⟨⟨Z385,(R Z4017 u23 23),Z385,Z385⟩,Z1225,(R (R Z2193 u44 44) u59 59),Z3460⟩,⟨⟨(R u108 Z600 108),Z4109,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1413,Z2513,Z3670⟩,⟨Z779,(R u127 (R u95 Z1597 95) 127),(R Z2778 u38 38),Z3833⟩⟩,⟨⟨⟨Z194,Z3956,Z194,Z194⟩,Z1065,(R Z1982 u55 55),(R Z3199 u61 61)⟩,⟨⟨(R u1 Z426 1),Z4036,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1265,Z2294,Z3506⟩,⟨⟨Z633,Z4129,Z633,Z633⟩,Z1453,Z2624,Z3721⟩,⟨Z804,(R Z1658 u128 128),Z2875,Z3868⟩⟩,⟨⟨⟨Z244,Z3975,Z244,Z244⟩,(R u82 Z1113 82),(R u48 Z2028 48),(R u63 Z3268 63)⟩,⟨⟨(R (R Z510 u66 66) u106 106),Z4057,(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,(R u18 Z1305 18),Z2339,Z3578⟩,⟨⟨Z663,Z4159,Z663,Z663⟩,Z1502,Z2671,Z3762⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,Z2920,Z3899⟩⟩,⟨⟨⟨Z331,Z3995,Z331,Z331⟩,Z1199,Z2086,Z3333⟩,⟨⟨Z543,Z4077,Z543,Z543⟩,(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3618⟩,⟨Z724,Z1538,Z2732,Z3801⟩,⟨Z953,Z1872,Z2965,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3941,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),(R u102 (R u98 Z1943 98) 102),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z401,(R Z4022 u23 23),Z401,Z401⟩,Z1229,(R u108 Z2200 108),Z3465⟩,⟨⟨Z612,Z4113,Z612,Z612⟩,Z1429,(R (R Z2539 u97 97) u114 114),Z3686⟩,⟨Z783,Z1606,Z2783,Z3841⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3960,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,Z1997,Z3221⟩,⟨⟨(R u65 Z443 65),Z4042,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1277,(R Z2302 u61 61),Z3525⟩,⟨⟨Z640,Z4141,Z640,Z640⟩,(R (R Z1469 u31 31) u61 61),(R Z2644 u123 123),Z3735⟩,⟨Z820,(R u34 (R u1 Z1669 1) 34),(R Z2883 u55 55),Z3878⟩⟩,⟨⟨⟨Z287,Z3979,Z287,Z287⟩,Z1126,(R u102 Z2040 102),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z518,Z4062,Z518,Z518⟩,(R u82 Z1319 82),(R Z2354 u38 38),Z3591⟩,⟨⟨Z668,Z4163,Z668,Z668⟩,Z1509,Z2682,Z3769⟩,⟨(R u82 Z903 82),(R (R Z1794 u97 97) u100 100),(R (R Z2933 u59 59) u61 61),Z3903⟩⟩,⟨⟨⟨Z336,Z4005,Z336,Z336⟩,(R Z1205 u23 23),Z2103,Z3341⟩,⟨⟨Z551,Z4083,Z551,Z551⟩,(R Z1391 u123 123),(R u63 Z2402 63),Z3633⟩,⟨Z735,Z1542,(R (R Z2747 u119 119) u125 125),Z3808⟩,⟨Z966,(R u102 Z1880 102),Z2971,(R Z3922 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
