import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2520702 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115288719529) (lf 139104664330421) (lf 138553498501216)) (node (lf 47832447000599) (lf 1630279) (lf 3506491) (lf 47832447000599)) (node (lf 53330676293661) (lf 1777753) (lf 126453501706256) (lf 53330676293661)) (node (lf 12684992653) (lf 893029) (lf 16912769148) (lf 12684992653))) (node (node (lf 13355835527) (lf 846779546229620890) (lf 1693419988130267192) (lf 138555109113976)) (node (lf 87421711769747) (lf 6241787981) (lf 3490135) (lf 87421711769747)) (node (lf 811043) (lf 1558296054712647754) (lf 14630469656) (lf 811043)) (node (lf 62126769446929) (lf 136905372803241) (lf 126456051843126) (lf 62126769446929))) (node (node (lf 1171471) (lf 139100906021037) (lf 139104060407996) (lf 1171471)) (node (lf 121506840682651) (lf 53331750412305) (lf 3309929) (lf 121506840682651)) (node (lf 100617059377319) (lf 123709890978005) (lf 123155772080156) (lf 100617059377319)) (node (lf 102816619602099) (lf 925743) (lf 12885770304) (lf 102816619602099))) (node (node (lf 1812111379) (lf 106115557171361) (lf 3408159) (lf 1812111379)) (node (lf 87971601760398) (lf 981902380739747986) (lf 3416479) (lf 87971601760398)) (node (lf 58827831894059) (lf 1585320401323098144) (lf 10604068894) (lf 58827831894059)) (node (lf 16443220149) (lf 1085497268139327664) (lf 16912449614) (lf 16443220149)))) (node (node (node (lf 1204363) (lf 1531963) (lf 2040039) (lf 16242221170)) (node (lf 963857191810515078) (lf 117661167575174) (lf 3408193) (lf 963857191810515078)) (node (lf 53330676293649) (lf 66526426882073) (lf 138548129792016) (lf 53330676293649)) (node (lf 3154468903) (lf 1941733) (lf 119858445107246) (lf 3154468903))) (node (node (lf 92368641532038) (lf 68723839311931) (lf 16712016057) (lf 92368641532038)) (node (lf 102814874558611) (lf 15906480331) (lf 3490139) (lf 102814874558611)) (node (lf 1859747) (lf 121510733439131) (lf 15435874328) (lf 1859747)) (node (lf 106114751783081) (lf 7181459499) (lf 105565599039546) (lf 106114751783081))) (node (node (lf 43433863667727) (lf 106115557073053) (lf 3326211) (lf 43433863667727)) (node (lf 8117414157133615939724) (lf 132506252353741) (lf 3539315) (lf 8117414157133615939724)) (node (lf 127005338427527) (lf 139103053766869) (lf 136349911810076) (lf 127005338427527)) (node (lf 133603213598867) (lf 843855) (lf 639043) (lf 133603213598867))) (node (node (lf 10403111059) (lf 106115489988768) (lf 3178789) (lf 10403111059)) (node (lf 35736342749213) (lf 6241820693) (lf 3383707) (lf 35736342749213)) (node (lf 837765199746654370) (lf 123709890961569) (lf 11678277678) (lf 837765199746654370)) (node (lf 1396146674501730326) (lf 1666395641519816754) (lf 14362165334) (lf 1396146674501730326)))) (node (node (node (lf 1006706695) (lf 1414162721943142426) (lf 1990871) (lf 131956831289446)) (node (lf 1269787) (lf 14027399367) (lf 3547567) (lf 1269787)) (node (lf 123705863954577) (lf 136904298930389) (lf 1335320) (lf 123705863954577)) (node (lf 97318524510351) (lf 15638257831) (lf 131953073193006) (lf 97318524510351))) (node (node (lf 2885902347) (lf 68723839311901) (lf 1711436585663037500) (lf 2885902347)) (node (lf 120407194820755) (lf 15906611405) (lf 3408225) (lf 120407194820755)) (node (lf 1482921) (lf 120410617757850) (lf 16912449560) (lf 1482921)) (node (lf 132503030849681) (lf 139104396091597) (lf 126456320278586) (lf 132503030849681))) (node (node (lf 96217938911371) (lf 139100905906333) (lf 3383707) (lf 96217938911371)) (node (lf 1288047087694561294) (lf 132506252353681) (lf 3424633) (lf 1288047087694561294)) (node (lf 7046766631) (lf 123709890928797) (lf 102265185058846) (lf 7046766631)) (node (lf 3557187605) (lf 7584161873) (lf 15033172046) (lf 3557187605))) (node (node (lf 14161240211) (lf 811075) (lf 3244331) (lf 14161240211)) (node (lf 53328528793625) (lf 14832836821) (lf 10939924496) (lf 53328528793625)) (node (lf 4094042157) (lf 123709823844512) (lf 14631067738) (lf 4094042157)) (node (lf 828762948696850582) (lf 1099011914909499570) (lf 14630600794) (lf 828762948696850582)))) (node (node (node (lf 2617434119) (lf 846779546229620890) (lf 1761463) (lf 16107044970)) (node (lf 32437673615379) (lf 15638143177) (lf 3162439) (lf 32437673615379)) (node (lf 123708011454609) (lf 1117015867454570708) (lf 12885426200) (lf 123708011454609)) (node (lf 96768768688270) (lf 136905372803303) (lf 105565330604086) (lf 96768768688270))) (node (node (lf 11476885643) (lf 139101174472891) (lf 139104127525053) (lf 11476885643)) (node (lf 120409073868939) (lf 5302214671) (lf 3539297) (lf 120409073868939)) (node (lf 1026919682631073954) (lf 68725718605853) (lf 100066027552796) (lf 1026919682631073954)) (node (lf 132504104607913) (lf 1135037413527748780) (lf 12885540928) (lf 132504104607913))) (node (node (lf 114908697059469) (lf 1441187618913452064) (lf 3490073) (lf 114908697059469)) (node (lf 88521357582479) (lf 120410953392339) (lf 3187075) (lf 88521357582479)) (node (lf 12416589993) (lf 139103053717661) (lf 119857371365406) (lf 12416589993)) (node (lf 16443154611) (lf 132506990739664) (lf 868430) (lf 16443154611))) (node (node (lf 1237015) (lf 1876169) (lf 3506487) (lf 1237015)) (node (lf 35736342732825) (lf 1761367) (lf 9664315408) (lf 35736342732825)) (node (lf 11611234445) (lf 126459139874978) (lf 1335402) (lf 11611234445)) (node (lf 66524279136297) (lf 139104933028083) (lf 15033253984) (lf 66524279136297))))) (node (node (node (node (lf 1138823) (lf 136902151184565) (lf 9298276040563618513076) (lf 868453)) (node (lf 47830836371463) (lf 56630687948871) (lf 3522875) (lf 47830836371463)) (node (lf 35736342700049) (lf 66526963769431) (lf 9664544784) (lf 35736342700049)) (node (lf 15906349229) (lf 958565) (lf 100067235512366) (lf 15906349229))) (node (node (lf 11208417415) (lf 102816283967642) (lf 1693419988130136120) (lf 11208417415)) (node (lf 87421711769739) (lf 7315628109) (lf 3539287) (lf 87421711769739)) (node (lf 1368227) (lf 1558296054712647706) (lf 15033171992) (lf 1368227)) (node (lf 106114751783085) (lf 9150634525732254580904) (lf 12214681654) (lf 106114751783085))) (node (node (lf 25840603766799) (lf 139100906021021) (lf 1139544861982818492) (lf 25840603766799)) (node (lf 103914386186381) (lf 62127843434513) (lf 3244397) (lf 103914386186381)) (node (lf 127005338443943) (lf 123709890977997) (lf 126454307012636) (lf 127005338443943)) (node (lf 102816485367955) (lf 876647) (lf 131954281152576) (lf 102816485367955))) (node (node (lf 5570256915) (lf 106115557105825) (lf 3440927) (lf 5570256915)) (node (lf 87421510402190) (lf 1089988771796639890) (lf 3441021) (lf 87421510402190)) (node (lf 90068884478223274941366282) (lf 1585320401323032608) (lf 131951999451166) (lf 90068884478223274941366282)) (node (lf 1499191) (lf 1990771) (lf 119861129461846) (lf 1499191)))) (node (node (node (lf 1335435) (lf 1414163272303001642) (lf 2040023) (lf 16644874360)) (node (lf 963870385950048390) (lf 7047094345) (lf 3440961) (lf 963870385950048390)) (node (lf 106113677910173) (lf 66526963769369) (lf 10469212184) (lf 106113677910173)) (node (lf 3154468879) (lf 2007269) (lf 123156980039726) (lf 3154468879))) (node (node (lf 109962438189190) (lf 68723570860061) (lf 1121530463204868280) (lf 109962438189190)) (node (lf 102814874558603) (lf 14832771277) (lf 3539291) (lf 102814874558603)) (node (lf 10773348927599370633250) (lf 120960977617098) (lf 868376) (lf 10773348927599370633250)) (node (lf 132503030849705) (lf 1941613) (lf 12482887738) (lf 132503030849705))) (node (node (lf 81605370723237347941498886) (lf 139101174472877) (lf 3449251) (lf 81605370723237347941498886)) (node (lf 1302559) (lf 132505178579089) (lf 3252619) (lf 1302559)) (node (lf 8486322021408760414342) (lf 139103053766861) (lf 138548935098396) (lf 8486322021408760414342)) (node (lf 8929043885775664726162) (lf 843823) (lf 868419) (lf 8929043885775664726162))) (node (node (lf 12013723795) (lf 106115221553312) (lf 3195173) (lf 12013723795)) (node (lf 53328528793629) (lf 14564368595) (lf 9663873040) (lf 53328528793629)) (node (lf 783720904639398026) (lf 123709890896033) (lf 12886237248) (lf 783720904639398026)) (node (lf 1396146124410372118) (lf 1666395641519685682) (lf 136353804124246) (lf 1396146124410372118)))) (node (node (node (lf 2617319431) (lf 103916399648939) (lf 1990839) (lf 133056342933606)) (node (lf 32437673631771) (lf 14564335817) (lf 3178821) (lf 32437673631771)) (node (lf 123708011454623) (lf 136904298930377) (lf 11677319192) (lf 123708011454623)) (node (lf 97318524477583) (lf 1044962122311188646) (lf 136351119769646) (lf 97318524477583))) (node (node (lf 10403045515) (lf 106115557187765) (lf 1711436585662906428) (lf 10403045515)) (node (lf 102815008776331) (lf 5436465227) (lf 3440993) (lf 102815008776331)) (node (lf 1482925) (lf 1810525) (lf 86871887822876) (lf 1482925)) (node (lf 132504104607917) (lf 139104396091565) (lf 12483117114) (lf 132504104607917))) (node (node (lf 96217938911367) (lf 9298010295745849426076) (lf 3244303) (lf 96217938911367)) (node (lf 1288046537603203086) (lf 1008921229187940496) (lf 3449251) (lf 1288046537603203086)) (node (lf 7046832169) (lf 139103322218701) (lf 105563719991326) (lf 7046832169)) (node (lf 4094107701) (lf 7584161841) (lf 827470) (lf 4094107701))) (node (node (lf 14161436819) (lf 11953940565911115726914) (lf 3359031) (lf 14161436819)) (node (lf 35736342749201) (lf 16443449557) (lf 100065222246416) (lf 35736342749201)) (node (lf 7315267629) (lf 123709823778976) (lf 15033720928) (lf 7315267629)) (node (lf 1515577) (lf 2007157) (lf 136354072559706) (lf 1515577)))) (node (node (node (lf 11208302727) (lf 103366643826858) (lf 1117025763931635894) (lf 16241279082)) (node (lf 32437673615371) (lf 8560262142083443769480) (lf 3359063) (lf 32437673615371)) (node (lf 1008894837821505680) (lf 1117012018962530504) (lf 548888) (lf 1008894837821505680)) (node (lf 96768768655502) (lf 132506789404873) (lf 12214452278) (lf 96768768655502))) (node (node (lf 13624369291) (lf 103916399665309) (lf 139104597410012) (lf 13624369291)) (node (lf 8043618171440365453450) (lf 5302181903) (lf 3162467) (lf 8043618171440365453450)) (node (lf 1368103) (lf 68725987057749) (lf 105563585773596) (lf 1368103)) (node (lf 132504104607889) (lf 925803) (lf 119859653066816) (lf 132504104607889))) (node (node (lf 114909770817679) (lf 1441187618913386528) (lf 3522841) (lf 114909770817679)) (node (lf 720663361889681550) (lf 120410819158163) (lf 3219847) (lf 720663361889681550)) (node (lf 11879653513) (lf 139103053652125) (lf 123155906297886) (lf 11879653513)) (node (lf 12685090997) (lf 132506990739632) (lf 16107044942) (lf 12685090997))) (node (node (lf 17044108140563) (lf 1745101) (lf 3522871) (lf 17044108140563)) (node (lf 53328528777241) (lf 1540279456911474710) (lf 119856431841296) (lf 53328528777241)) (node (lf 15906218155) (lf 133056209641634) (lf 16107462768) (lf 15906218155)) (node (lf 66524279136281) (lf 139104664576213) (lf 131956428636256) (lf 66524279136281))))) (node (node (node (node (lf 1204359) (lf 136902151184553) (lf 9150688575524852891828) (lf 1876074)) (node (lf 47832447049751) (lf 98531217785703672605851654) (lf 3350935) (lf 47832447049751)) (node (lf 53328528744465) (lf 53332287348761) (lf 131951059927056) (lf 53328528744465)) (node (lf 1433647) (lf 1876195) (lf 105564793733166) (lf 1433647))) (node (node (lf 13355901063) (lf 1548349) (lf 1693419987324829752) (lf 13355901063)) (node (lf 102815008792731) (lf 14027432139) (lf 3359067) (lf 102815008792731)) (node (lf 1400995) (lf 1558296054712582170) (lf 827416) (lf 1400995)) (node (lf 97318524526737) (lf 9150666052578913616040) (lf 136351656640566) (lf 97318524526737))) (node (node (lf 43432789811215) (lf 106115557138589) (lf 3162371) (lf 43432789811215)) (node (lf 8117288054694580748428) (lf 53331750363153) (lf 3359091) (lf 8117288054694580748428)) (node (lf 100617059360903) (lf 139103322218715) (lf 10469851164) (lf 100617059360903)) (node (lf 133603213615283) (lf 876623) (lf 136352327729216) (lf 133603213615283))) (node (node (lf 5570453523) (lf 106115490054320) (lf 3490079) (lf 5570453523)) (node (lf 1318945) (lf 6241820755) (lf 3506557) (lf 1318945)) (node (lf 102816082665643) (lf 1585320401054597152) (lf 136350046027806) (lf 102816082665643)) (node (lf 1396146674501828646) (lf 64329148424243) (lf 123159664394326) (lf 1396146674501828646)))) (node (node (node (lf 1335443) (lf 1414163272303001626) (lf 2039991) (lf 16913309820)) (node (lf 84628054252200188107210772) (lf 5436416009) (lf 3506497) (lf 84628054252200188107210772)) (node (lf 123705863954589) (lf 123709622509781) (lf 10603446296) (lf 123705863954589)) (node (lf 3154436111) (lf 1892455) (lf 15369355310) (lf 3154436111))) (node (node (lf 1812062219) (lf 68723839311925) (lf 2072701) (lf 1812062219)) (node (lf 120409073885339) (lf 15906513101) (lf 3318163) (lf 120409073885339)) (node (lf 1417379) (lf 120960977617050) (lf 16107044888) (lf 1417379)) (node (lf 106114751783057) (lf 68726792478765) (lf 117660227125306) (lf 106114751783057))) (node (node (lf 96216999387271) (lf 139101174472861) (lf 3514795) (lf 96216999387271)) (node (lf 1288047087694594070) (lf 132506252353737) (lf 3375481) (lf 1288047087694594070)) (node (lf 1384489) (lf 139103053766813) (lf 10940039198) (lf 1384489)) (node (lf 8929061900174174208146) (lf 647215) (lf 14362001486) (lf 8929061900174174208146))) (node (node (lf 14161207443) (lf 581699) (lf 3227941) (lf 14161207443)) (node (lf 18144022437905) (lf 14832804051) (lf 85771570872336) (lf 18144022437905)) (node (lf 837764100167843978) (lf 123709622460577) (lf 639011) (lf 837764100167843978)) (node (lf 101717107957927) (lf 1666395090623021106) (lf 138552827412566) (lf 101717107957927)))) (node (node (node (lf 4764803079) (lf 103916399583387) (lf 1892567) (lf 136354877866086)) (node (lf 50029859676187) (lf 15638077641) (lf 3293509) (lf 50029859676187)) (node (lf 106113677893777) (lf 9150593986187843240136) (lf 12214255640) (lf 106113677893777)) (node (lf 96218744414351) (lf 1908841) (lf 138550143057966) (lf 96218744414351))) (node (node (lf 11476787339) (lf 106115557187757) (lf 1711436585126035516) (lf 11476787339)) (node (lf 120409073901723) (lf 5436465223) (lf 3490145) (lf 120409073901723)) (node (lf 1876141) (lf 68725987057755) (lf 10469269532) (lf 1876141)) (node (lf 132503030833297) (lf 132507057627309) (lf 136351925076026) (lf 132503030833297))) (node (node (lf 711647915559436422) (lf 9298023808193998979228) (lf 3178773) (lf 711647915559436422)) (node (lf 88521357615255) (lf 1728595) (lf 3506553) (lf 88521357615255)) (node (lf 12416524455) (lf 123709890863261) (lf 10603839518) (lf 12416524455)) (node (lf 12416622771) (lf 7583965233) (lf 1876046) (lf 12416622771))) (node (node (lf 10182981059645553156114) (lf 1679561) (lf 3408183) (lf 10182981059645553156114)) (node (lf 53328528793617) (lf 14564368533) (lf 102264245534736) (lf 53328528793617)) (node (lf 11879686315) (lf 123709555343520) (lf 15436374118) (lf 11879686315)) (node (lf 35737953558553) (lf 68727597867123) (lf 138553095848026) (lf 35737953558553)))) (node (node (node (lf 10134610055) (lf 103366643826842) (lf 2039929) (lf 16643981418)) (node (lf 50031738740763) (lf 58829979639883) (lf 3408215) (lf 50031738740763)) (node (lf 319523) (lf 1117015867454570696) (lf 639000) (lf 319523)) (node (lf 96218677297294) (lf 132506789404841) (lf 117659958689846) (lf 96218677297294))) (node (node (lf 13624500363) (lf 139100906021045) (lf 139104597409980) (lf 13624500363)) (node (lf 1286173) (lf 1712209) (lf 3228003) (lf 1286173)) (node (lf 30239724216359) (lf 68725987057741) (lf 10469621788) (lf 30239724216359)) (node (lf 1466419) (lf 925799) (lf 123158187999296) (lf 1466419))) (node (node (lf 6493974569610265067656) (lf 1441187618644951072) (lf 3244315) (lf 6493974569610265067656)) (node (lf 87971601793174) (lf 133605361377491) (lf 3375485) (lf 87971601793174)) (node (lf 15637881001) (lf 8265136760400524181660) (lf 15369224222) (lf 15637881001)) (node (lf 16443187381) (lf 132506990543024) (lf 16241279054) (lf 16443187381))) (node (node (lf 30238650343447) (lf 1876181) (lf 3359035) (lf 30238650343447)) (node (lf 35736342732817) (lf 1540279456911376406) (lf 123154966773776) (lf 35736342732817)) (node (lf 12685025453) (lf 827491) (lf 16241680498) (lf 12685025453)) (node (lf 66524816023577) (lf 139104664576181) (lf 133055940280416) (lf 66524816023577))))) (node (node (node (node (lf 1335431) (lf 1116994424628740264) (lf 2040051) (lf 16108003440)) (node (lf 47832446984199) (lf 127007083520135) (lf 3375425) (lf 47832446984199)) (node (lf 53330676293657) (lf 66526426882121) (lf 136349106503696) (lf 53330676293657)) (node (lf 26941189349415) (lf 1908965) (lf 11677581358) (lf 26941189349415))) (node (node (lf 40133852274697) (lf 35738222026781) (lf 16712114361) (lf 40133852274697)) (node (lf 120407194837147) (lf 14832738507) (lf 3391835) (lf 120407194837147)) (node (lf 1466531) (lf 1558295504352788506) (lf 1875992) (lf 1466531)) (node (lf 132503030849709) (lf 7315742819) (lf 138550679928886) (lf 132503030849709))) (node (node (lf 43433863553039) (lf 139101174472885) (lf 3227907) (lf 43433863553039)) (node (lf 8117414157133615939732) (lf 62128917192721) (lf 3506547) (lf 8117414157133615939732)) (node (lf 127005875364007) (lf 123709890977949) (lf 133051376877596) (lf 127005875364007)) (node (lf 102816619585683) (lf 876591) (lf 138551351017536) (lf 102816619585683))) (node (node (lf 10134659219) (lf 106115490054304) (lf 3522847) (lf 10134659219)) (node (lf 18144022470681) (lf 5704933397) (lf 3539325) (lf 18144022470681)) (node (lf 102816082649227) (lf 123709890961617) (lf 138549069316126) (lf 102816082649227)) (node (lf 1396146674501828630) (lf 1666395641519816786) (lf 126458199326806) (lf 1396146674501828630)))) (node (node (node (lf 89070240874630) (lf 1414163272302936090) (lf 1990887) (lf 15435907174)) (node (lf 84628054252200188107210760) (lf 7047159881) (lf 3522881) (lf 84628054252200188107210760)) (node (lf 106113677910161) (lf 123709622509769) (lf 286744) (lf 106113677910161)) (node (lf 97318524510375) (lf 7047274535) (lf 11677810734) (lf 97318524510375))) (node (node (lf 5033287691) (lf 68723839311917) (lf 1711436585663037532) (lf 5033287691)) (node (lf 102815008776339) (lf 14027432077) (lf 3375457) (lf 102815008776339)) (node (lf 1417385) (lf 120960977551514) (lf 16643981336) (lf 1417385)) (node (lf 132504104607919) (lf 110016382146554406048989228) (lf 123157785346106) (lf 132504104607919))) (node (node (lf 96217938927759) (lf 139100905971869) (lf 3547567) (lf 96217938927759)) (node (lf 1288047087694594062) (lf 132505178546321) (lf 3408249) (lf 1288047087694594062)) (node (lf 3825541159) (lf 139103322218709) (lf 100066161770526) (lf 3825541159)) (node (lf 1482805) (lf 1974385) (lf 14630469710) (lf 1482805))) (node (node (lf 12013756563) (lf 680003) (lf 3162407) (lf 12013756563)) (node (lf 35736342749209) (lf 16443416787) (lf 86871082516496) (lf 35736342749209)) (node (lf 4094009387) (lf 123709823844560) (lf 1335374) (lf 4094009387)) (node (lf 12416639155) (lf 16443662515) (lf 123159932829786) (lf 12416639155)))) (node (node (node (lf 4764852231) (lf 102816351084699) (lf 1892535) (lf 138553901154406)) (node (lf 50031738724379) (lf 14027399305) (lf 3342661) (lf 50031738724379)) (node (lf 123708011454621) (lf 1008925627905638600) (lf 12482723864) (lf 123708011454621)) (node (lf 96768768688294) (lf 108807456308923179341512744) (lf 102266795671606) (lf 96768768688294))) (node (node (lf 13624270987) (lf 106115557187741) (lf 139104664527037) (lf 13624270987)) (node (lf 120409073868947) (lf 5436465167) (lf 3514795) (lf 120409073868947)) (node (lf 1876149) (lf 53332555816989) (lf 10940022812) (lf 1876149)) (node (lf 106114751733905) (lf 1080994217999302828) (lf 138550948364346) (lf 106114751733905))) (node (node (lf 44533509398543) (lf 1441187618913452080) (lf 3424537) (lf 44533509398543)) (node (lf 88521357615247) (lf 63228026216531) (lf 3539321) (lf 88521357615247)) (node (lf 15637749927) (lf 139103322218653) (lf 117658348077086) (lf 15637749927)) (node (lf 12685058227) (lf 132507057856689) (lf 15435874382) (lf 12685058227))) (node (node (lf 116560313360530) (lf 1745097) (lf 3424567) (lf 116560313360530)) (node (lf 53330676293663) (lf 16443482325) (lf 105562780467216) (lf 53330676293663)) (node (lf 12684992683) (lf 106993846205060452603936802) (lf 868387) (lf 12684992683)) (node (lf 66524816023607) (lf 66528306159701) (lf 126458870415456) (lf 66524816023607)))) (node (node (node (lf 11208351879) (lf 103366643761306) (lf 1693419988130267224) (lf 16912449642)) (node (lf 85232590957988797898440714) (lf 13691871370) (lf 3424599) (lf 85232590957988797898440714)) (node (lf 352291) (lf 1794139) (lf 14362001432) (lf 352291)) (node (lf 1450033) (lf 136905372803273) (lf 123157516910646) (lf 1450033))) (node (node (lf 918828891648401546) (lf 103916399599773) (lf 139104597278908) (lf 918828891648401546)) (node (lf 51129237069845) (lf 62128917192783) (lf 3211625) (lf 51129237069845)) (node (lf 88859811084653856798556166) (lf 68725987057693) (lf 119857237147676) (lf 88859811084653856798556166)) (node (lf 63225878470707) (lf 925775) (lf 15369502784) (lf 63225878470707))) (node (node (lf 7674638256168252850316) (lf 106115557171377) (lf 3359007) (lf 7674638256168252850316)) (node (lf 87971601793166) (lf 120410953375891) (lf 3391869) (lf 87971601793166)) (node (lf 1400875) (lf 1843297) (lf 126454441230366) (lf 1400875)) (node (lf 12685058197) (lf 132506722107568) (lf 16643981390) (lf 12685058197))) (node (node (lf 47830836387863) (lf 125358554317000) (lf 3391803) (lf 47830836387863)) (node (lf 53328528777233) (lf 1540278906820018198) (lf 15369109520) (lf 53328528777233)) (node (lf 15906250925) (lf 860261) (lf 16644333688) (lf 15906250925)) (node (lf 106115288719541) (lf 139104933028053) (lf 136354475212896) (lf 106115288719541))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x117a311c29304fd 0x189e243862589d2 0x2740664629819a 0x123e227848e8c57) (w 0x119412e844d0919 0x18be26984d08c5b 0x97421086318916 0x18d626984b28c67)) (q (w 0x108c1b284d189a2 0x18e607b83648c6f 0x133231dc625095d 0x7f4211463d89d2) (w 0x190627484ae8c7f 0x11ca23ec4e908f9 0xc2c28f463d8c7a 0x1916185852a8c87))) (q (q (w 0x119a323c2a50c45 0xc242914467889e 0xeec1e186108c93 0x3dc07984fc8c97) (w 0x49c0e4800e8c9b 0x194608880e08c9f 0x121a329c1f703c9 0x118c068465588fa)) (q (w 0xdcc17586468caf 0x191e197832d06e2 0x196626f84e10961 0x16042ca8051001d) (w 0x114622884dc8b2b 0x9aa32dc4b70969 0xb341ba465d8372 0x112e22584768cbf)))) (q (q (q (w 0x1222228c45108bd 0x96c22fc4df09c2 0x129627484a48cc3 0x11fa331c44d0901) (w 0x1996230847f89c2 0x3a331c6630951 0x160400745718ae2 0x15ae2b5800e8b03)) (q (w 0x9fa2b9c573001d 0x11ca333c353069e 0x18c4211466989d2 0x19b633484868cd7) (w 0x7a4337c44d08f1 0xe2c21d467188ca 0x134c24f46738712 0xbf433bc4630ceb))) (q (q (w 0x126e274849a8cf3 0x112c231467b899a 0x19fe0d182688cfb 0xd2c13f46818496) (w 0x167418185a48d07 0x126c25746858b3e 0x137e27084de8d0f 0x17fa226c44d08c9)) (q (w 0x11962cf85bd03ee 0x10f2344c49304e5 0x1552345c3890716 0xe5a2b1c563077e) (w 0x16e2346c3c10796 0x8e410e468f877e 0x162c0b385728d23 0x2cc05785708ae7))))) (q (q (q (q (w 0x1440714571816a 0x6bc13246938166 0x14ac1e385128d2b 0x1a5e23f84748a27) (w 0x129a34cc2cd0ccd 0x134c32b469b89c2 0x6cc134447788ee 0x34234ec24b0caf)) (q (w 0xf142c7469f8cf2 0x15522c3c5870d43 0x1582351c55f0792 0x187a352c555078a) (w 0x16e2353c5450462 0x3a2c2c585079a 0xf242f345698ad2 0x15bc00746a98b9a))) (q (q (w 0x150404a85ee8adf 0x1ab60b381988d57 0xf741ed82950745 0xf0c1de86188d5f) (w 0x5040d4819a877b 0x157c04985428d63 0x70410d45b18b62 0xa641ef46b38466)) (q (w 0xf1c2c846b58526 0xeec2c745918c32 0x17e22c7c5910782 0x162e2c58591878e) (w 0x150430083390bdd 0x4bc09982068d6f 0x131627484c48d73 0xcb419882a7053d)))) (q (q (q (w 0x117e22f8258854f 0xee2274c1db04a5 0x76c10e43b98712 0x137c26746bb83aa) (w 0x111626c84448d7b 0x108a35fc3950841 0xfd42b243f787ee 0x17fc0fd85228d83)) (q (w 0x18740fb85c08d87 0x1b0636085668d8b 0x5b2363c3f507d5 0x1b260ce819b02ea) (w 0x1b2409181250339 0x7d40fb852e8d93 0x6e412982648d97 0x164a129c12f0262))) (q (q (w 0x14320b0c5b502c2 0x113c241459383f6 0x120e1fa8432889f 0x1092366c1f704b9) (w 0x57c0ce46cf89a2 0x7ec28e46d18276 0x1a0e1a486828da7 0x79a179c2f30809)) (q (w 0xcb2336c2590cda 0xe40ce46d5816e 0x6fc10646c98d92 0x1b6610082648daf) (w 0x110236dc39b07b1 0xfd42f046dd85ee 0x1b861ca83928dbf 0x7a2371c239087d)))))) (q (q (q (q (q (w 0x7ec2e246e58276 0x1b9e1a1827e8b8b 0x1ba6186830f04fd 0x1b9a375c31304fd) (w 0xc2421146e78682 0xfcc21046ed87ea 0x1446288800e8ddf 0x1bc613581db04d1)) (q (w 0x9cc00084450925 0x99c0ac8206888b 0xb3413f449384d2 0xdd41558370859b) (w 0xc6e13a827b0636 0xa4e1b9829306e1 0x10fa1bcc38506f1 0x1fc06646f3868a))) (q (q (w 0x138627084608deb 0xcb4195803b053d 0x11de23b81e68077 0x96237bc23104b1) (w 0x2d410e466b8cd6 0x1bee0dc83da8df3 0xd9237ec39907bd 0x129a343c2fd0d0e)) (q (w 0xe541ef44a789c2 0x1bfe212819f09c3 0xb32375c3110dd5 0x78410d42cd8592) (w 0xc1433c470183b2 0x1282381c6f500fe 0x19f40f3466f8cde 0xd82382c0cd0cfb)))) (q (q (q (w 0x34224fc49f0c6a 0x19de17d86358cee 0x19e604286790199 0x9ca383c24d04cd) (w 0x19042394497892e 0x128625b84a088e7 0x10d223dc49108f5 0x12d625a84b709ca)) (q (w 0x33a320c47b03d5 0x33231dc3630c76 0x19d417d4709810a 0x9ce24a82728e17) (w 0xf7224ac4d1083d 0x12dc254470d8596 0x1c3e05c83308953 0x962388c3490875))) (q (q (w 0xd3c21d47138c62 0x894132471587f6 0x1c661ca83da8e2f 0x19aa38dc2bd06c9) (w 0x4a41bc471d83fa 0x73609381cc86f3 0xdea202c38b0809 0x49c0e541298252)) (q (w 0x5a609281688397 0x5aa0b6c12502d9 0x48c0a5416b824a 0xdee1c584028297) (w 0xe921dbc389076d 0xe1c1d143a5870e 0xbce1c582f28747 0xe5a0b1c11f02c5))))) (q (q (q (q (w 0xe041d7439786fe 0x4fe08e813e8703 0xdda136c26d0509 0xdfc34641218242) (w 0xdde2248000850b 0x4aa000c4470001 0x11ac09543af88d2 0x4ae236812a8807)) (q (w 0x1162223c4d308ad 0x124422d4449896e 0x116626c84ba88af 0x11ba22dc4d90931) (w 0x136c201446989b2 0x11ae26584bc8807 0x4aa000c4cb0001 0x12b4139412b8996))) (q (q (w 0xdde242837684e7 0x3a091c123001d 0x49c0074125824a 0x4b6096800e824f) (w 0x3a236c54d001d 0x15f4007446f8aea 0x12462bd800e890b 0x3a24cc537001d)) (q (w 0x15e400744ad8afe 0x3e278800e896f 0x4e2003c0070271 0x3409c400b8016) (w 0xdf41388120801b 0x4a61c281288243 0x49a09cc0f10e05 0x962093c00b000e)))) (q (q (q (w 0xe40b54271844e 0x108c33d82fa870b 0xf7c0bf83b88977 0x114421a44bd87b2) (w 0x19c0ef807688a3 0x1de06e80c50192 0x32612e86310849 0xf741ec819f072a)) (q (w 0x34003856883bf 0xc2438544cb8016 0x7cc38b44d388c6 0x12ee04084ba89b3) (w 0x163410182050995 0x129e25383228997 0x10ca26dc2ef087d 0xfd419c82310cc2))) (q (q (w 0x1fc26944f181fa 0x14de04082fa89a7 0x12ea2a6c01f0245 0x3b433b44bb83f6) (w 0xe5a2b4c30900fe 0x108a201c403097e 0xea25fc1e707ca 0x8d413442eb85d6)) (q (w 0xce419145758366 0x7842024579812a 0x9fa0f0c43b0882 0x11041adc35906b6) (w 0x15f60dd82688af7 0x15fe1ee829507b5 0x9a22c6c1bb07bd 0x6ec1354631822a))))))) (q (q (q (q (q (q (w 0x19641b04661822a 0x75c0e544338866 0xdca33dc223043e 0xe6c25e468d859a) (w 0x1a3418683708e07 0x1c0e13a87028e17 0x1c438bc29f065d 0x1c7e01d82e30012)) (q (w 0x4ae095847102c5 0x8ac0b1c4b506c5 0xe7c13f4471867e 0xbc415586228e43) (w 0x1c8e11482588c47 0x72a392c23d087d 0x1c9e10d821f00de 0x1a1e078807f0d0d))) (q (q (w 0xf82394c2510881 0x60c21f472b836a 0x1cbe03e80cc8e5b 0x992398c3b30879) (w 0xc1429b4733846a 0x1ae035821c8a6f 0xf4e21283d304b9 0x79a268c4d106c1)) (q (w 0x214068473587ca 0x1ce615483d88e6f 0xc5613a827b0629 0xd9225ec7390979) (w 0x6fc33647398606 0x12541b2466d8452 0x131e25084c6892b 0x78613d83b103c1)))) (q (q (q (w 0xbea39dc27b076d 0xfd4335473d85ae 0x1fc16b86768cd7 0x83e331820e8e7f) (w 0xdd41b983130ccd 0x198e03e84768627 0xd823a0c07305c5 0x3fc21944b5896a)) (q (w 0x1b40914433867e 0xf142cd47438046 0x14523a3c5a30e8b 0x16923a4c5a50612) (w 0x8ac21a41fd83fa 0x26404d83768e97 0xd541a8827e86ef 0x87c0eb822286a3))) (q (q (w 0x1d360d7819686ab 0x65a3a7c0450b35 0xf342c147518722 0x1d4e026819a8b07) (w 0x6623aac07f0a29 0x75c21f47578362 0x1a7e03f869e8eb3 0x37a3adc1b10335)) (q (w 0x1d7e052875d821a 0xc6618c82770639 0x52a18ec1c90439 0x50c0cb415782ae) (w 0x87c037821a8ec3 0x1d8e0be83dc80df 0xfa3b2c0090115 0xfe06280c70302))))) (q (q (q (q (w 0x1aba063c6830659 0xb4a0c0c12f034e 0x59c33d42a5854a 0x494091819c8cf7) (w 0x1da60df81e48ecf 0x10823b5c1b30e65 0x1dbe317876d87ea 0xcba001c0030ec9)) (q (w 0x1c3e38782e305da 0x10c231fc3090c7d 0xbb417146bd8d7a 0xd2426d80c68ecb) (w 0xaf427040c784ee 0x7360eb81cc8693 0x13ba051c0a301bd 0x13e2023c0470092))) (q (q (w 0x11e02385550086 0x13da26dc08505f5 0x13862de855301ea 0x16ac2aa80930a79) (w 0x1dce19f83608ee3 0x121223bc08508ed 0x1216304800b000e 0x65a3bac05301c1)) (q (w 0x2c00381250246 0x65c019854c8eef 0x1de6037854d8332 0x87a3bbc00d0eed) (w 0x1dee0b287798ef2 0x1574003800b08d9 0x1082236c55d001a 0x342b5455d8d7a)))) (q (q (q (w 0x16fe2df80070016 0xf6c1ef82ad0771 0x1af62688422855b 0x15ae05780b30ad5) (w 0x86a3bec0730661 0x5540cb41db83b6 0x904393477f82b2 0xb8617682e08f03)) (q (w 0x60236ec6dd0809 0x7540ed47838766 0xdee36e837a83b7 0xb1e16082c70bb5) (w 0x1b7619a83370a95 0x3a3c2c2cd07bd 0x1e1e029804f00a2 0x17d23c4c0b5043d))) (q (q (w 0x17d636e853f067e 0x10f236ec6df0bb9 0x127c39e43f987f2 0x10f415883b6893f) (w 0x4a41c943b7887e 0x17d435b46df881e 0x1ade102826a8beb 0xfc41bcc40f06f1)) (q (w 0xb8218ec31d00e2 0xb861f884110652 0xca600e80230335 0xaac333868306b9) (w 0x157a3c5c2f706b6 0xf1c1e18587028e 0x66c01a816c8f1b 0x554097877f0f1f)))))) (q (q (q (q (q (w 0x8e4132477f82b2 0x9dc16687028f23 0x10f43c584408e07 0x1e4e1cc83da8f17) (w 0x157a3cac3030929 0x1e5e2b084090786 0xdba3ccc2050f21 0xb3c13f436f859a)) (q (w 0x1e76056832c8f37 0xe923cfc24f087d 0x3ec28647a18532 0xc2425d47a38a66) (w 0xd6c12884428977 0xa5614a83a48f4b 0x17fa1d2c3030c91 0x14be1d2852f060a))) (q (q (w 0x17ac321c6430bc9 0xc1429545eb8a5e 0xd40cb46498bf2 0x20428640358336) (w 0x1cf426383ec8f4f 0xe8415643ed85ae 0x1cbe073872e898f 0x10243d4c3c90c1d)) (q (w 0x1ab602886ac8f57 0x17d6199832d0be9 0x193427781090ab5 0x191e1a386468c9b) (w 0x9fa2cec7550b39 0x193427044018802 0xe961d2864289c3 0x1a82321c3fb0e21)))) (q (q (q (w 0x34093464d879a 0x1a8609a8782824f 0x31a343c3050d0d 0x4d43d240c784fa) (w 0x131e09784c68e23 0x6020e4c1c90639 0x2433d4181826a 0x4229804a863b)) (q (w 0x114e011808a8097 0x99233dc6b904c9 0x14223aac1ff048e 0x14f2284c5e10582) (w 0x5b23c1c4ed0582 0x1e960cb803502f6 0x1ddc3d6c1ff04c9 0x9d613a83b88f5f))) (q (q (w 0x1ec61c3838907b5 0x1ece2f082830c2d 0x1ed60a381410d5d 0x740f884130399) (w 0x9d41d1401d800a 0x9d607d853a839b 0x28a01cc0390a99 0x42c38340a380a2)) (q (w 0x97e12f843c8747 0xb0e27e82c30ba1 0x1432328c04f0ca1 0x343b34707820a) (w 0x2c00684ac8f6f 0x17923dcc60b000e 0x17962fe85ef0e7a 0x10923ddc21303e1))))) (q (q (q (q (w 0xcc02a44d189a2 0x8d411987768067 0x1acc1c2821c8f7b 0x1b62359c2330266) (w 0xecc22046d98372 0xecc1bd87308f7f 0x18241fa860c8f83 0xfd424246098c16)) (q (w 0x2c00684ad0b02 0x49a242c609000e 0x3409144ad8382 0x18260d187328b03) (w 0x182e05b877d0439 0x183611b80a90431 0xc621bdc37b0879 0x1cec202431986d2))) (q (q (w 0x774202c3b706f6 0x1b8614086e08e67 0x5fe202817f06f5 0x120a0e6c1cd0559) (w 0x1d8232cc3610cb2 0x8dc3d1473b8352 0x1f0e1ce86a28efb 0xf7c1d582bd02c5)) (q (w 0x158c0dc87c307b6 0x8cc23682250efa 0x159c2ad833f046a 0x58e11b85330472) (w 0x1552119c0b70a99 0x6fc0f3446d8506 0x1df611e821c8ac7 0x340058007096d)))) (q (q (q (w 0x1c09247c38c0a 0x1c2b747c5801a 0x1f1e2ea800d0016 0xf6c1ef83b105a5) (w 0xf1c3d585d88f93 0x1f0a3d5c6950b0e 0x91c125846f0786 0xf641b3831688df)) (q (w 0xe1c1c486730856 0x9f613c838b04fa 0x92c123840b000e 0x9f400543178f56) (w 0x91c205840908de 0xc5e18b87ab0496 0x102c18b827d0019 0x9f63d582470496))) (q (q (w 0x1f2218bc4370df5 0x1eac18b842b0d6a 0xc5e13e83a10372 0x17a42ec82830271) (w 0x24c204840b0c1e 0x17e42d985450a56 0x43c3cb824d0472 0x9f40dc86b7062e)) (q (w 0xf142eb43178f56 0xc5c20483678786 0x10dc1b6842a862f 0x1adc18b83db07be) (w 0x1eac13e81b90742 0x1d341e384ca84fb 0x1c3e18123024a 0xe241d9800b001a)))))))) (q (q (q (q (q (q (q (w 0xc5e13e82050406 0x109c18b825f07b5 0x86a12fc27d0852 0x8e421e427d8472) (w 0xdb63d88776862f 0xe1e09d815f032d 0xe2e042807d0a3d 0x13aa1d0c3c70be1)) (q (w 0x16aa07fc0ff01f6 0x1772213c5b3078a 0x1472215c61b078a 0x177a21bc52b078a) (w 0x1742237c61d078a 0x173a265c5f9078a 0x1fc2d6451f878a 0x16722d6c5170aa2))) (q (q (w 0x3c427e438b8716 0x2c007459d81da 0xf341e385d8801f 0x7a235bc5870bbb) (w 0x3bc12c46fb810a 0x13c3ab41f583ea 0x83e10783248e9b 0x125a3abc1830ef1)) (q (w 0x4fa19dc33d0676 0xe2c2ab40198032 0xcf602780de827f 0x125e2f483c50b99) (w 0x34a2abc0410335 0x6b431846658cca 0x75c0ea86948c63 0x11042bf835a83ab)))) (q (q (q (w 0xb341ee47ab8766 0x1f2e2bf86828f93 0xdc20abc01f02ad 0x82a188c68d0622) (w 0x2ea3e6c769070e 0x1b5a05dc0690006 0x1b5a3e7c48708fa 0x65a3e8c4b9089e)) (q (w 0x11fc36b478f8f1e 0x1ad4158827e8fa7 0x4f40f242b187ba 0x18f42b1413d83f2) (w 0x13a635c84e883f3 0x48231ec6eb0cbd 0x10fa1d7c3af08b2 0xb441b9445987f6))) (q (q (w 0xac2375c1110d6b 0x1c417042b185e2 0x199c1b8407187e2 0xf7c1da872085c3) (w 0xb2c3cd43b587ba 0x65a1dac3b50597 0xb3c36d43f18f6a 0xe6c16783de8e43)) (q (w 0x15ee390857a8f37 0x151e2a383f50a95 0xef632583bd0c1d 0xab2325c1f70a71) (w 0xb5c1f5472182ca 0x422e809e87d7 0x27e1e1861c8003 0xcea22ec19b0b0d))))) (q (q (q (q (w 0x1c22162c365058a 0x14f219dc0850cfa 0x5f43c942318462 0xeec2ed467d8306) (w 0xafc28247d5878a 0x175a15fc2c709f2 0xf042ed42c78796 0xefc30c47d7879a)) (q (w 0x145423b850c8fb3 0x1b2c0fe85148fb7 0x1b2c2e2851883fb 0x134619a84d08a2b) (w 0xbe617c838b0f4d 0x1f122e2c3c5096d 0x5ac03747a78016 0x1efa3e2c1cb0012))) (q (q (w 0x7dc27947bf8482 0x27c30a47dd8a0e 0x7ac0c48210813f 0x173c04b853c8c2b) (w 0x190632084a28fbf 0x3e003800d001d 0x3120b0c1610c39 0x192c2a447e18c46)) (q (w 0x166c0fb85de8c97 0x1c00684908fc7 0x40429e400d8016 0xf6c0c182ac8923) (w 0x187c19a85f08fcb 0x1fa6075853a8fcf 0x1e9a3f5c18307b5 0x92c3e0417582ea)))) (q (q (q (w 0x186412f861c8fdb 0x1242a847ef8c3e 0x112c30a47f18b56 0x1856230846308fe) (w 0x9923f9c3fd076d 0x3ac28547f58366 0x46a3d1c7a301e2 0x1fde13382650376)) (q (w 0x177a006c6070019 0x13aa303c51d0616 0x181c16085070616 0x9f23fcc36106c6) (w 0x1a2c256827d8f4e 0x3e27f800e895b 0x3fc285810509d9 0x14c4185862081ff))) (q (q (w 0x14743b886f489ff 0x1ff619f85488ff7 0x1ffe29e833f0bc1 0xd941b083350a11) (w 0x1fe419a84fe9003 0x13fe3fe8620866b 0x1c1a19ac3351001 0x3c427540f581ea)) (q (w 0x197207ac0f509de 0xefc00642018402 0x3ec29e400d8f8e 0x4542be465d8a3a) (w 0x1c1e021873e8afb 0x1d023f6c1330fd9 0xd343ce821d018e 0x70435940c7815a)))))) (q (q (q (q (q (w 0x1ace12587f48383 0x160600580070b01 0x1243f8809d0b9d 0xab2024c0d1019a) (w 0x4bc0dc8741873a 0xfd418184328f3b 0x184c2a185010bce 0xcfc3c144338c2e)) (q (w 0x19242f445098a12 0x192623885448a87 0x1e0e0d987eb04d1 0x17402f82970055) (w 0x17e12486568057 0x1c0a14bc1e305f1 0x97c3f6427984f2 0x7600f801c85f3))) (q (q (w 0x1f0232bc7b10d5d 0x4d41da46af8266 0x31e12180c6876b 0xac2381c1350f55) (w 0x6d41da42b18f62 0x1c0e1288702876b 0x14261b2850906c1 0xb8c176827b0e2d)) (q (w 0x5ec3d342e3854e 0x9f6093827c85db 0x1a0c21f81e10801 0xf242e84717826e) (w 0x1f061e3861c8f57 0x86a236c46d0abd 0x71c30641ef83de 0x17a4184852a838f)))) (q (q (q (w 0x1fae1a283728c1b 0xef22fbc7ab0bed 0xc2429447ab882e 0x35c10c47ed8bce) (w 0x5ec0cb819903da 0x7fc32b87b10eee 0x161c36c8695035e 0x1ddc0bd81ee8fe3)) (q (w 0x6bc0ff86570f62 0x17743f885870fee 0x8620f7c7ab0db2 0x7bc0f681c70a9a) (w 0x1ec43bb817b032e 0x1a540d781ff0cae 0x17743d586d90b0e 0x150411585ae838f))) (q (q (w 0x137c32d84310a12 0xfd421184cf09aa 0x187c1e1861683df 0x27c21581ef0457) (w 0x17ac072810b021e 0x1fec1e485b083df 0x16c626b8467019e 0x17ac21286a50d52)) (q (w 0x16c1ef8395013e 0x1040d780e50236 0x1e363c685608c2f 0x143c28d83770589) (w 0x20c29184eb0a4a 0x33c21785ad00fe 0x119c26f865b01a2 0x108c26b84cf09aa))))) (q (q (q (q (w 0x186c1e1861280ff 0x1aa41fa807e8107 0x27c3c680830456 0x1040f78617022a) (w 0xeac0bd81970332 0x7fc32b87b10eee 0x161c34a81af03e6 0x17ac36c80e5038e)) (q (w 0x1fe20b85dd0f56 0x1ac40cb80d90f75 0x9843d887bd0282 0x114411540d984c6) (w 0x22403680d10bea 0xf740f883ab00f2 0x1340b18213042a 0x1ac40cb804100b6))) (q (q (w 0x1ec408d87bd0282 0x3942ee858701b2 0x98c13082250f56 0x22620b807f046e) (w 0x1d2a06cc1cd0cad 0x16ac29e87ff09be 0x10cc28483c90962 0x58c1e485e082c7)) (q (w 0x58e1d585f70866 0x17fc31084ff0969 0x71c0878162838f 0x151a0b1c0e50756) (w 0x73621a8431067e 0xad41e4869f0a51 0x196c3fd8365056e 0x73427384e508ce)))) (q (q (q (w 0x3942fb86a30d52 0x1ecc09c41cd8756 0x159c29885b70126 0x73430085ed0a96) (w 0x195c1d581c702c6 0x17ac131822501ca 0x1fc130808904a6 0x7402a41398f56)) (q (w 0x1ddc0a086b1006a 0x45408582450492 0x105c13187b10272 0x9842ee80890b0e) (w 0x86200ec7ab00fe 0x6640a281ed0066 0x1eb43bb8165032e 0x46408986d90d2a))) (q (q (w 0x152019c1af0f62 0xd410981f10652 0x1ef40a086b1032e 0x464089803304c2) (w 0x602019c1af0f62 0xd60cb817b082e 0x1aa41fa85b10845 0x1fb203fc78d0106)) (q (w 0x27c03f860d0786 0x5ec0cc80410456 0x1ddc01a87b5028e 0x1b6434a87ad03e6) (w 0x6bc3d8811701ca 0x177408985870066 0x36201ac7ab003a 0x105c12986570306))))))) (q (q (q (q (q (q (w 0x6bc019803504c2 0x1eac00e81170b0e 0x1bc41b6401d8bba 0xce1008587035e) (w 0x161c0c1817707e1 0xcc09a81b304d2 0x762ee801d0f56 0xce30083030bd9)) (q (w 0x19fa00ec4130039 0x39c2a040358492 0x20e16e832a80ff 0x9fa00ec4190039) (w 0x2261a0834304f2 0xd9c04fc7a90bb1 0x1abc0e084ac822b 0x163c20982390db2))) (q (q (w 0x1a843d74139803a 0x4e41de86d9035e 0x4e600e82390d16 0x1ddc0d481410f1d) (w 0x6bc35087b10eaa 0x7409c83bd0d6e 0x5943d3401d882e 0x50601e81988273)) (q (w 0x664015c1790055 0x51e08284f6828b 0x58e2d481070a2d 0x12620bcc337093d) (w 0x14620c1c0af014a 0x1fa42a94147828e 0x123c31783d28383 0x3220e3c4b90966)))) (q (q (q (w 0x71c1b283d507a2 0x40407b85328193 0x3dc2aa41018382 0x10e43e541c18b72) (w 0x1d620e6c7b1038f 0xcfc29d41ed83b2 0xc0c32c41ef8b8e 0x42408384ea83e3)) (q (w 0x806077851c83ff 0x1c3a109c1670445 0x10c210cc0090172 0xa5c09f422b88be) (w 0x3f607e84ea827f 0x13b2122c3090a39 0x142a129c0f90206 0x40c29640fd81fa))) (q (q (w 0x56c01442978a0a 0x9a2014c3df0536 0x16e20adc26b09d2 0x3f2162c5c1078a) (w 0xf142d940fd84a6 0xb7628a859884a7 0x1f62194c5c50add 0x1e941ee432b8faa)) (q (w 0x187c1e285e086cf 0xdde3ea85d886db 0xf0e29e83c50a89 0xf462ea83c50c09) (w 0x16742ad43d3859a 0x174207ac0f50a46 0x3dc2e041c18382 0x1a941e280f78bf2))))) (q (q (q (q (w 0x42427c41c18382 0xdda084c5d10b72 0xf1c2c343778656 0x1464073855287ab) (w 0x3bc28540e78a76 0x1704083852a87e3 0x7d403e86288827 0x148c08184fc83eb)) (q (w 0x147c2f841ff83fe 0x10be07784ea8833 0x3a41f8443381e6 0x1504074855a87e3) (w 0x332074c1010b7a 0x6c43cd41018ce2 0x10e60ff8146886b 0x51e0ff81470b79))) (q (q (w 0x16e2187c30f0ccd 0x7f412e44518922 0x143407c853288bf 0x1782073c0e707e2) (w 0x15e42aa42318462 0x59409343f18a7a 0x4bc3a04491838a 0x87c248821c8933)) (q (w 0x12b60a487528923 0x16ba258c3c50f85 0x59c092416382c6 0x117e243845e824b) (w 0x117a25ac0f10a2d 0x11442e8445f8c4a 0x11ae23584c288a3 0x18ea261c6dd0bbd)))) (q (q (q (w 0xd8a159c2b90566 0x119c25780cf056e 0xacc19284ab094a 0xae60cc85868567) (w 0x4fe1c5813f0a9d 0x1552192c1af0b0d 0xe2e2e6859b08ee 0x179c2af84770b41)) (q (w 0x7e00f814a8957 0x52e10282030eed 0x55e0cb81570331 0x17842e782d707e1) (w 0x80c39342058b9a 0x4e21f8c7910472 0x1e641f882030d16 0xdd209cc7910472))) (q (q (w 0x18c22242038562 0x184222406385ca 0xecc3b142e585d2 0x23403080cc85d3) (w 0x2401c406180f6 0x118c22586fa8073 0xfc6076851880f7 0x1b605b806d054d)) (q (w 0x161a222c7970ac9 0x1c3db44cf8356 0x5dc221400b8016 0x76c39344d58766) (w 0x13a60ce858689cb 0xf60b5803d0431 0x1c7a0b5c1fd05b9 0x6fc0f541fd868a)))))) (q (q (q (q (q (w 0xd5c08683708433 0xb8632f82e085bb 0x5a2276c1ab0015 0xecc394403d807a) (w 0x1c441ff83b482d3 0x9c42a043b58766 0x16f21ffc5bd0b5e 0x13fe07f84fd83fe)) (q (w 0x452284c1a70ef5 0x3bc0fa450f8812 0x7d63f185b881df 0x1f8211bc2370c61) (w 0xe741ef405980b2 0x8d40d187788a37 0x84144423582ca 0x66400f81968513))) (q (q (w 0x1ce03981ca803f 0x72e272817b06f5 0x147e11e87010879 0x199c1a7839b0f09) (w 0x54e0a98402869f 0x66c1c982910511 0xa261ce81430a36 0x100e1ed87570559)) (q (w 0xf640cf83950c65 0xe1435d452587ba 0x1ae435941db83b6 0xe1410d452d84be) (w 0x1b3c3b9421b843a 0x100e3908402870b 0x167c342833f0cb1 0x99c0ac81748a63)))) (q (q (q (w 0x105408a415984d2 0x14ce182836482eb 0xdac33383690535 0xdcc15780c48537) (w 0x18a412c40c5807e 0x134e16b84d286d3 0x151e30f83390a89 0x152e2da81f70b51)) (q (w 0x7204ac0950a89 0xecc32b401d881a 0xa1c1c9440d825e 0x157e0d58760850f) (w 0xbf42b3c66f0ac5 0x15e615d82fc8adf 0xa4a035c06900d5 0x1aec0ac4293821a))) (q (q (w 0x90c10f810b0746 0x188c1584159814a 0xac60d381268487 0xafe15f82c30bf5) (w 0xef2161c4b10f8d 0xc0c3b943a3835e 0x55435d87a68963 0x50c1ce86de8b33)) (q (w 0xc1404082fc8b3b 0x8061008554860b 0xdba2d0c1330f01 0xd822d6c3450dd2) (w 0x1ac07145b18606 0x16de181861c80d7 0x60a176c38905d9 0xd2c0f041838166))))) (q (q (q (q (w 0x1b6004806c83c3 0x1e2a121c7b10485 0x32c024434b8d16 0x2261a280888093) (w 0x54a08fc11f0255 0x4cc0ed412b86fe 0x18e137806282a7 0x5120edc1ab0511)) (q (w 0x9040e54145825e 0x5160d281448397 0x1c20d2c1330395 0x8e410e86e306f2) (w 0x72e18186bc80e3 0x155a109c0b90425 0xfcc371426f833e 0xb6616c85ac8513))) (q (q (w 0xbaa1bcc0970a81 0x1fac339868d0592 0x8e4345827c8593 0xbae0cf82ac84fb) (w 0x1fe3d1807f0a45 0x106415983c50129 0x7b60f68126812b 0x3dc07580350a89)) (q (w 0x8fc3bd403581ca 0xacc04a809d0b66 0x161c0d383c50832 0x151204ac377079a) (w 0x2543f383370e06 0xf342c381a7006a 0x132c1e2841906ee 0x173c04e85aa806b)))) (q (q (q (w 0x1cb421d40958aaa 0x14004805481d7 0x3de2a58596800b 0xec4165829105a5) (w 0x1c8a11fc3db07be 0xff43cf429183ee 0xac60d582b085a7 0xcc619787650661)) (q (w 0xdfe2b285930a9d 0x18721c4c2d70975 0x152e2e085a30d9a 0x168a2aac1a70d6d) (w 0x129c066455783ee 0x164e1d986da894f 0x165e29e82270b71 0x11fc2b184d90dad))) (q (q (w 0x1186231844b08c2 0x16ec2f9863f0a41 0xf1428144d98bc6 0x1e8414a83748b5b) (w 0x9b422d8454852b 0xb9c0e8802700ea 0x194223808d011e 0xc24068856908c6)) (q (w 0x54223808e804f 0x198c068802708c6 0x560fd830900fa 0x18e2013c2010b71) (w 0x118c33a82fd056a 0x1bf2032c625095e 0x1cd417d4075864a 0x11620e8c49b0cd2))))))))) (q (q (q (q (q (q (q (q (w 0x3e42a0420186b2 0x9b614682e481f3 0xa3621983f109ed 0xc9a107c29d041d) (w 0x7b2172c2d7013a 0x129c2ad42e78ce6 0x18aa193c49f05ae 0x1c721acc7230c4e)) (q (w 0xf1429e4375874a 0x18740b0820e874b 0x6842e0420f8b6a 0x44419e41a18a06) (w 0x98e13187bc8223 0x4bc0b28409003d 0x7415686090d72 0xfc618584d0867b))) (q (q (w 0x18bc237876d0855 0x103c21683350966 0x1e74131869503e6 0x132c08a80e5085a) (w 0x10b419e83950f62 0x1a540b2814a866b 0x131c1cc8263003e 0xcf43d8801d066a)) (q (w 0x5743bb4335885a 0x1ec413586f10aea 0x118c3b785fc8867 0x1aac2b9872f0392) (w 0x15042cf85230bfe 0x181a0c2c1850ab6 0x14ac2858385078a 0x4020e4c46f07e2)))) (q (q (q (w 0x61403e81970276 0x156c2cf85230d56 0x3640ee84ad0392 0x1ec400e814b0eee) (w 0x43c11b80e5072a 0x10cc13081f3066a 0x10b418f833d02ba 0x1ae41cc815681b3)) (q (w 0xcf400e80d902ca 0x1e7408a40d9885a 0x10cc06c869504c6 0x3663d8842d067a) (w 0xc441a1863d0dcd 0x616101837282af 0x7a206cc1af01b1 0xf5c1c941c983f6))) (q (q (w 0x90c32f83508407 0x90e04b853a846f 0x986285811704d5 0xab219ac1170a15) (w 0x740d787e50cf6 0x11ec22787cc867b 0x2842884343837e 0x1da40c3820a8143)) (q (w 0x10540ed4187837e 0x4a40d28207080a 0xe6639983b6834b 0x35c029864f0d21) (w 0x8fc2ce8114880b 0xfec103815d0f0a 0x52c00e807103ba 0x85c132868b046a))))) (q (q (q (q (w 0x8fe1bb82390ef2 0xede11c83ef076d 0x167434f82830955 0x52c3318749076e) (w 0x125c0de87db0d16 0x7cc13480e50822 0xa0e00e823904ca 0x128417e840f08d9)) (q (w 0x153c18481e708f2 0xe2c3ed82830aca 0x12440de864f0042 0x7cc020823f0d22) (w 0x1de40b3826901ca 0x1a2c11a814b092e 0x7409f823904ca 0xff4038423f8822))) (q (q (w 0x16640aa821704fa 0x8fa10bc2390d16 0x59c10b819b080a 0x9a413282350ef2) (w 0x1d3c27942178472 0x141c02285de847f 0x68c3f9827c808b 0x8e410b81af0352)) (q (w 0x6a60d783768347 0x1b8c11c868b069d 0x10ac1938418842f 0x4fc08d879b0e2e) (w 0xa0e2f580e5092e 0x2bc0cd81490ecd 0x30410b828301ae 0x77404886e30666)))) (q (q (q (w 0x59c13481a50d76 0x7409c84e50732 0x8e40d181a904ca 0x740d481390836) (w 0x5942d040c18346 0x30600e81a30182 0x1ae43b541398b1e 0x68e00e813904be)) (q (w 0x1c20d2c25f0271 0x161a038c3fd038a 0x1a7a0e2c0c1058e 0x71200ac043002a) (w 0xa220e2c0c10c9a 0x742cd41dd8666 0x30400e8582842f 0xa0436f4217842e))) (q (q (w 0x79c23c84a105fa 0x574141c21b037a 0x6dc13281f302aa 0x744257415d8472) (w 0x6ec0a98264836f 0x4fc0ae827d0272 0x125c08c810f0bd6 0x6940d180c10472)) (q (w 0x46610b81c5003a 0x4e61c481dd093d 0x1434222855b0ab2 0xf1c021850282bb) (w 0x5427d41d18e7e 0x1c1c2f9401583a2 0x18d200ac0150a0e 0x1484275873d0086)))))) (q (q (q (q (q (w 0x10c1e680148087 0x161c05e80c702ba 0xe3406084970236 0x4640728217038a) (w 0x5621581a50bd6 0x10e2a481390a7d 0x5e42c481790741 0x8e434581590086)) (q (w 0x142c0bc85208087 0x8e434581590086 0x79c0de821a8087 0x1b0c2f284a308f6) (w 0x30411c84970086 0x17ac07282170346 0x1c400a842b034a 0x10c01e87888087))) (q (q (w 0x30411c8071002a 0x55414140158346 0x6e41ce826503e6 0x8e424b801504fa) (w 0x71410b81a30182 0x144a00ac1a50bd6 0x30424b80150102 0xdfc0f34015842e)) (q (w 0xf6233847b0e6e 0xb5c29083090be5 0xa2021c2fd05fe 0xdac333829b0036) (w 0x128c02182810dbe 0xc5c1eb8047007a 0x7b40ec8319068a 0x125c09881530f22)))) (q (q (q (w 0x85c08c80e50d16 0x74089813f0b0e 0x540e2840f0856 0x68c10d81bd034a) (w 0x86c3e282390182 0x30411c801d081e 0x161c3eb81c50346 0x10942ff40158182)) (q (w 0x18bc257839506c2 0x118c312813b0726 0x19e438481010502 0x3040a9402980fe) (w 0x99c0d2801d0926 0x1c2a00ac239002a 0xb8201ec2e1061e 0x10aa021c3450592))) (q (q (w 0x1f421b4047881e 0x1fe00e815a80e3 0xd2a05ec4610199 0x612060c3dd0afe) (w 0xeec0d040c785a2 0x126c2bc87368203 0x21425c84af08ce 0x46e04084368233)) (q (w 0x143209cc42f09dd 0x3ce09c810301e6 0x15d40d784330559 0x54e040851c8273) (w 0x10aa0acc6970421 0x101c215415b8822 0x4a61f1812882bb 0xbca0bcc3fb0855))))) (q (q (q (q (w 0x1c5421541a187c6 0x696321842a8347 0xc720dcc3e30e3d 0xf8c35741c587c6) (w 0x7761f1848483a3 0xdea0f6c3f90855 0xf8c0bf421787c6 0x86e1f1871682ff)) (q (w 0x782133c3e305f1 0x20c21541e187c6 0x9f61f184c28107 0x7f2140c3e305c5) (w 0xf8c2d041fd87c6 0xa261f183308507 0x10aa14dc2d30855 0xf8c03942018402))) (q (q (w 0xb1e3ee84f680e7 0xb2620c80d906d9 0x1082169c0af0651 0xb8e2dc87e304fa) (w 0xbce24386690ac5 0xec420042f9884e 0x4de09b8441087e 0xbf619c83a50a8d)) (q (w 0xc52187c4d30de9 0xabc03b431586a6 0x16401f407784fe 0x9ec18682f50006) (w 0xdcc3ae80dd00ee 0x43405383470526 0x106419b83c2807f 0x7d416082c680b3)))) (q (q (q (w 0x1de18181cb092a 0x1dc2de84650a49 0x72a03bc3d9072a 0x1f042c884ff0a2a) (w 0x10f41f9815b092e 0x6cc0d3817d0b0e 0xccc1d9857f036a 0x4d43418345069a)) (q (w 0x9ee023840c814f 0x11ba149c17d0819 0x20c24b84cb0f2a 0xb34152839509fe) (w 0xba41ed82bd0596 0x92c0be83f30afe 0x29c220816901d6 0x5741d981a5026a))) (q (q (w 0x29e167872a8107 0x20c287829303a1 0x7dc0c3825682d3 0x11ec247858702c2) (w 0x5860df844f0416 0xecc1ed81770ea1 0x143c0e8816902fa 0x1bbc07541698106)) (q (w 0x135c30e81c703ee 0x4d40b4816107aa 0xf6c1ca8241044a 0x143c0e8817d0766) (w 0x20c13382c50106 0x143c0e88241084e 0x1cf426c40838106 0x11e433484a1099a))))))) (q (q (q (q (q (q (w 0x58c2f5811b0ac6 0x15542bf411b892e 0x20c08d41618766 0x39409a82e10d3a) (w 0x13543a686b68237 0x12b4027802a82d3 0x17742c381810e9a 0x1c4427f80e9036a)) (q (w 0xb8434e83b3025e 0x46c1f980e5026a 0x9440e8402b82c2 0xf840be81d08237) (w 0xbc418a827f0532 0x4be1d981350c46 0x1a7427f816901d1 0x3f4162416181ca))) (q (q (w 0x110c174816105a2 0xac0d0811b025e 0x39434e83b30266 0x4cc12082168057) (w 0xae1d9802b0237 0x3a43a6864d08a1 0x4be128817709fe 0x6cc08481a70c99)) (q (w 0xd72060c3b30182 0x15ec08a41098e1a 0x4d406081b50212 0x10f40bc84410106) (w 0x9fa060c02b0766 0x164c08a410986a6 0x5e406082cd0212 0xecc09a8441087a)))) (q (q (q (w 0x5f413d40c18056 0xae01580c10213 0x4d401e824b025d 0x7440ad40c181ca) (w 0x1452015c02b0182 0xae01580e50d3a 0x39418886990625 0x6d43c981148183)) (q (w 0xecc015825f09fe 0xed41cf80a6825f 0x4bc21c80a78766 0x29c27e802b04be) (w 0x304015825f025e 0x161a015c1350056 0x155438140a7834e 0x4be0f1852c8183))) (q (q (w 0x58626b842508dd 0x25c13882270f9d 0x17c42a285c10b66 0x5e60d383d482d3) (w 0x16ba0c0c2430b75 0x10ec199834f06c6 0x18bc32d842107e6 0x16a412c848b091a)) (q (w 0xf6c1ca85b501ee 0xd8c1bc85ee81ef 0x123423e865b0dae 0x25c3e84187890e) (w 0xffc2dd853b06c6 0x17ca0c3c18704b2 0x192c0fb8097812e 0x12e422786d70302))))) (q (q (q (q (w 0x78c0c3846506c6 0xaf407b8333069e 0x744112817d05d2 0x20c06084090236) (w 0xecc015812f022a 0x108207bc1e3026a 0x177c2dc811b8e26 0x1d442c3418783ea)) (q (w 0x5dc0c383cd0343 0x8940be83db072a 0x4bc08a840903a2 0xfcc0f183b30056) (w 0x46a075c0f701d6 0x25c2a440f783ee 0x3dc162409781ee 0xe54097802b08de))) (q (q (w 0x3ac0ae83b307b6 0xe8403b820e8237 0xe542c38209030e 0x69c0da802b07b2) (w 0x56c24b8333025e 0xd7407581ed0556 0x1104041843d05ee 0x3041d9811b02fa)) (q (w 0x25c0c0407783c6 0xac1ec839500ee 0xaac07581ed025e 0x20c21e82f706ba) (w 0x46c0be84410182 0x1c6407b40778766 0x1efc22085b502fa 0x1c6204bc02b0766)))) (q (q (q (w 0x16d42d980f702f2 0xf5407b861c8237 0xaac28483d9072a 0x90421e82f706ba) (w 0xac04183b30236 0x25e03b80970182 0x16a412085090b09 0x143c03b812f012e)) (q (w 0xfcc084873080ef 0x3ac0ae80eb00ee 0x4d42c9866680ef 0x4d41668077022a) (w 0x3ac03b83b30346 0x11040be87c8812f 0xecc0d18135012e 0x45203bc0eb00ee))) (q (q (w 0xbdc33382cd0db6 0x89409a8441087a 0x1b1204bc3b300ee 0xf740d3812f07aa) (w 0x10f417b835d0556 0x3042208083012e 0xecc03b822503da 0x72c30e410981d6)) (q (w 0x56c24b858b07aa 0xf740d381090666 0xbdc04b835d0556 0x110421e81ed07e6) (w 0x3040758077044a 0xae1d980830056 0x660f3801903c9 0x3e203bc4350b0d)))))) (q (q (q (q (q (w 0x9d42de4083820e 0x12ea041c4370106 0x1a042c3409787ea 0x3ae05981c48183) (w 0x11d423f820b084d 0x6fc32040f983d6 0x42618087470e7a 0x46e02981490339)) (q (w 0x4be15e86fd057d 0x2bc037819500d5 0x1ac11e82c280d7 0x50c0a480eb0246) (w 0x6ac161406f882e 0x70c194413586ee 0x4920adc23d043a 0x76c1bb415d80a6))) (q (q (w 0x5f609487c302f3 0x5f41e281790f8d 0x14c169812902b6 0x9620bec41701d6) (w 0x8f409a418183ee 0x5fa0c3c06f0336 0x80a0bfc68b09da 0x7640ad843d004a)) (q (w 0x56e09480e3043a 0x110409b83d7050d 0xb5c25283230666 0x7dc12e8419090e) (w 0x24405a82d3058a 0x67c094801502b6 0x3ac0c3817f06ee 0x10243a3817d0336)))) (q (q (q (w 0x56e20b849700de 0x20c1c981b10529 0x5fc012813101fa 0x29410a82d3058a) (w 0x3ac07280df01c2 0x66c0ce8129082e 0x940ad846e804b 0x54037840902fa)) (q (w 0xc34940258b0e 0x1be16980e28007 0x44c045806d0591 0x52403783770272) (w 0xc01281a90336 0x1aec3bb4083803a 0x1a5413480d70932 0x1ef2045c1af0f62))) (q (q (w 0x6bc3d8808b0f3a 0x20e012808306ee 0x70c161812902f1 0x14c169821d0652) (w 0x13c43c3408b80a2 0x15ac2b881830b2a 0x3ae1aa813481af 0x11bc07580af01ad)) (q (w 0x940cb819f0812 0x1afa06bc0530106 0xddc1b682ad07ea 0x95c075c48b0c5e) (w 0x8dc062413183ee 0x3f414b81ff0f62 0x19e07280dd00ce 0x40403380eb0301))))) (q (q (q (q (w 0x57416281f70262 0x105c204874708de 0x89406b8191042a 0x14404180250116) (w 0xd540064067809e 0x14c1c882d3055a 0x64c0ca814300a2 0x14617e836c801b)) (q (w 0xb8c210829d0aad 0x138c252862f0642 0xe54028848309ba 0x10643f283f505ae) (w 0x894162837706da 0x34033408b88de 0xa9c045400d804a 0x52403782150e86))) (q (q (w 0x8ec0cd86ad0332 0x85408d876680cf 0xa02037c0af0166 0x14420c821300da) (w 0x96c24484df0906 0x67c162846f06da 0x89411d81d700ce 0x1bc06f80e501c6)) (q (w 0xdd42934067892e 0x16fc0ee87b90016 0x50c09a819a8017 0x9543af800b00db) (w 0x1bc06f80e500ce 0x1b4161400b844a 0xb5c37c841880cf 0x1b61f483e7037a)))) (q (q (q (w 0xb8c211828f0255 0x131424784cd04ae 0xeb41d3806d0992 0xfd41bb83cf058a) (w 0x7d42b6846f06da 0xbac12b406f878a 0x15742738395091e 0x7d4037808b8862)) (q (w 0xfd41628377078a 0x11ba037c46f06da 0x22e1b683770116 0x31623786ed0a55) (w 0x5cc090846b0701 0x123c262825700da 0xa8c06284d7099a 0x11bc1fa8377079e))) (q (q (w 0x5cc183812a80db 0x18bc12b84230842 0x120c27384e3091e 0x15dc362808b00da) (w 0xf3c1fa806f0b46 0x11bc1bb836d058a 0x125c03381cf071a 0x1ac09140678016)) (q (w 0x1082001c0030292 0x126c31782ff0dc2 0x1ae12e84870916 0xb5416b82a70831) (w 0x4a407280d500d6 0x1a9c1e2823080d7 0x5ac03c806a80db 0x1b405280e301be)))))))) (q (q (q (q (q (q (q (w 0x11bc1b682c507ea 0x6740cd8167033e 0xb0a001c4970006 0x19a035c37703b6) (w 0x20c006800b0006 0x161c20b8409004a 0x11bc03a83768007 0xcc310400b8bba)) (q (w 0x9625a8550801b 0x32019c0370281 0x36210842507ea 0x9fa01bc42907b5) (w 0xf44333406787a2 0x1e1e8800680df 0x49a03ac3d106b5 0xf443c2408387a2))) (q (q (w 0x2961e887768117 0x1e9a062c3d10f79 0xf4404440d587a2 0x35e1e886e68113) (w 0x52a071c3d106a1 0xf4417040eb87a2 0x4861e886468203 0xdba091c3d10b01)) (q (w 0xf4416c412787a2 0x5061e882b08263 0x55a0a5c3d104c5 0xf4401e415787a2) (w 0x10e1e88042807b 0x72201fc3d1007d 0x1dfc052415b8102 0x17c0aec6f104d6)))) (q (q (q (w 0x8e409c41738216 0x23a09cc1af04d2 0x5e6150808d04da 0x520bec3c50b91) (w 0xe541c2417f882a 0x5f60be85ca8307 0x3420c3c1b10309 0x123c233825d04de)) (q (w 0x64e31680ce8323 0x146427b80ed0aa5 0x6b42e140f381e6 0x6761798270832b) (w 0x68e0c086270e6d 0x1a220d2c17d04e5 0x5f400041a782fa 0x12e0be804a8003))) (q (q (w 0x4520bcc17d02f1 0xa4430e406b80d6 0x187c2d185c10b66 0x6a60fd817882fb) (w 0x1a920d9c1f7097d 0x1343ad40cd819a 0x82c018820c809b 0x18400880008063)) (q (w 0x14a2000c02d011e 0x177a008c501020a 0x1bc4007402d8da6 0x14140a181af00be) (w 0x13e41e483bf0022 0xd7c072814701fe 0x1bc4162400f820a 0x18608382c48023))))) (q (q (q (q (w 0x5540a186610c21 0x29402f832a81ff 0x394008806101fe 0xefc1e4800f020e) (w 0x17e0d881948023 0xefc02f80110a89 0x3c08380fb078a 0x36c061857c8023)) (q (w 0x6c01183bd00ba 0x6e0d6804f0292 0x1bc40aa80eb040d 0x6b400d814504d6) (w 0x19742dc804f003a 0x41c072800f0022 0x6b4347805e801f 0x13e2008c04f0336))) (q (q (w 0x41c0078011020a 0x41400780110b5a 0x3e07886a5020e 0x9342048499040d) (w 0x6ec2be86610de2 0xf041e685db003a 0xf2c1e685d70b0e 0xf34072865d0b0e)) (q (w 0x41c2c2800f0b0e 0x161c1e684f9001e 0x10dc007c105001e 0x6e33282108023) (w 0x1c12011c1f90845 0x84202ec1fb00fa 0x8fc0df86530da2 0x11f40678041008a)))) (q (q (q (w 0x97202fc6250cd2 0x16e40fa805f090e 0x1760df805c80bf 0x18636b86550301) (w 0x120432983870421 0x174295407d88f2 0x57c0ac87688187 0x1040cd81990276)) (q (w 0x16e403e844d019e 0x166c0df85df03ea 0x7cc09d81e480fb 0x8940af8265032e) (w 0x11e424086d70422 0x60416240db837e 0x93c03a813681e3 0x3ee00884ca80eb))) (q (q (w 0x161c07fc0110b21 0x4f41d783e8820b 0x4f60d88586820f 0x17a2007c00f0a55) (w 0x51620a84090b6e 0x556185840b0c39 0x566295835f0a86 0x11c01c80330511)) (q (w 0xf2430c860f035e 0x5d42ec8009077e 0x31407582648013 0xdc34a4033846a) (w 0x7c0b6817702f6 0xef412f84c70066 0x2400e84090746 0x16cc02e8560803f)))))) (q (q (q (q (q (w 0xcb436a80910162 0x11ec2b185b28067 0xfcc251861f0dc6 0x7ec25d8537012e) (w 0x742d1852b0102 0x1740298560806f 0xe604885b30d92 0x1584014833f0a89)) (q (w 0x5405a80ad0c3e 0x24425b81490072 0xdc16a832d0066 0x7ec004800f06be) (w 0x4a40ba85e90102 0x56400f861d008e 0x2600e85a30a56 0xccc1b081b70395))) (q (q (w 0x56400780470012 0x20400f861d03f6 0x168c29581750bd2 0x1a7a004c09f003a) (w 0x46429982b5056e 0xd84239815a803f 0x5cc3c780590276 0x560d780150056)) (q (w 0x187c19e839507e1 0x17c420e81fb002a 0xefc30c801f0ac2 0x168c29585e90012) (w 0x192200ac00f003a 0xaf41d585b302e6 0x1fbc005879301b2 0x7c2b080150c3a)))) (q (q (q (w 0xefc3078619035e 0x17c4007835f0792 0x168c29585e90012 0x260ba85d9003a) (w 0x242a181550a55 0x602004c6b706be 0xfcc247843f044a 0x2e1b286370972)) (q (w 0x121c26686ff0a95 0x5620e8009001e 0x5340d582850b0d 0x5441c78396803f) (w 0x1f0c39285b30ed2 0xac26083df003e 0xaf4150861f034a 0xfcc1fa83950516))) (q (q (w 0x108c21283f706ca 0x1234334862f0cb6 0xccc30184870916 0x170400780c90c32) (w 0x1c6c00a401f8012 0x3c23c86690cb6 0xf7c1cd8114802b 0x18640058137057a)) (q (w 0x242e0800f0192 0xaa41974029833e 0x18dc15e81df0772 0x1a9c0be83f5015a) (w 0x4cc014861f0fce 0x89406486190666 0x7c2a585c10302 0x24007841d03c6))))) (q (q (q (q (w 0xbb40de82208053 0x13140ef83cb020e 0x142426682bd0b0e 0x8b405684230c6e) (w 0x1f9c353817d07ea 0x15dc3e1802b0c3e 0x6040b882250c06 0x5420e801f0a96)) (q (w 0x170400780c90c32 0x5601481e30012 0x152c0cf851b0229 0x24007841d03c6) (w 0xfd4005861e8053 0x5401482bd0c6e 0x7c06486190666 0x3e00485c1001e))) (q (q (w 0x19aa00ac1650b0d 0x159c39e401f8452 0xccc14d80588053 0xd8400981a88067) (w 0x11ec257808f03d2 0x128c24d809b08ae 0x4e18286790d0e 0x23400080bf06c1)) (q (w 0x126c2338457095e 0x19e434f80130946 0xd92000c1fb060a 0x19408c80d1056e) (w 0x19d40d982fa8027 0x12a01bc62f0896 0x26c12e873900ae 0x122c25980170132)))) (q (q (q (w 0xe2c01b856f0e0a 0x4c2b685df03ea 0x4e0df8497010a 0x1cda01cc0850431) (w 0x1d6c022404b80f6 0x1f9c15940458082 0x51400740538996 0x132c3a382b303ee)) (q (w 0x11bc162809d078a 0x32c0e0841704a6 0x11bc0618746801f 0x105c129809d078a) (w 0xa34168818680af 0x161c007805701ca 0x1914005400f879a 0x1f0c09a851b057a))) (q (q (w 0xacc36283330066 0xd426582c50e8e 0x105c2c383c508de 0x94c04e83cd001e) (w 0x2c1e280528017 0xda2005c253013a 0xce04e822700e2 0xe7411282010115)) (q (w 0x14ac3e1813501de 0xcc2a283570536 0xce213809d0056 0xcc1b6807106b1) (w 0xb1421387470d8a 0x161c1e284170016 0x17e2005c00f079a 0x6c40728413018e))))))) (q (q (q (q (q (q (w 0x161c1e2800b051a 0x17a005c419079a 0x161c03e819f0362 0x32c2d580950bba) (w 0x3e02384170016 0x2c00780cb004d 0x21401b400b86ee 0x39435a828c801f)) (q (w 0x17742978012804f 0x32c24b87470996 0x70420b8427082a 0x4e02382c50196) (w 0xce00980890015 0x6e201ac2f904b1 0x1054379803b05de 0x19b41b6403783c2))) (q (q (w 0xd41128037084e 0x2c3a3816b00e2 0xddc01984170026 0xdda019c2c5008e) (w 0x32c0738347004e 0x2e00580130066 0x452009c469034d 0x45c090400b8016)) (q (w 0x7ac1f2841e804f 0xd9c1ef813b072a 0x112c2578739057a 0x19dc23186250c5e) (w 0xce18180850e6e 0x196c3fc817906c9 0x11e400b86310892 0x3e40f58001044a)))) (q (q (q (w 0x57c09d851d005a 0x15b43b881990336 0xcc1e280410ba6 0x11bc06580090606) (w 0x6bc05e809b037e 0x1d1c2ee8587010a 0x62138377003a 0x5e0f981fb04c1)) (q (w 0x15bc15d80270ee1 0xcd413440278122 0x9c1058309044a 0x11d40cc847f02be) (w 0x5c23b85630082 0x2f404980010996 0x6fc0428587035e 0xddc21387470bba))) (q (q (w 0xc7c065801d08de 0x5e12285de8003 0x11c20a8001092d 0x16ac30a80488003) (w 0x9e06583cd012a 0x1d1a019c18b0421 0x1c40134037803a 0x6bc03880bc804f)) (q (w 0x106404e80270b0e 0xddc0008037037e 0x62048047084e 0x3d2012c0250b5d) (w 0x9e072826b035a 0x74c0b783a9023d 0x844172802f029e 0x1a6c06985630dae))))) (q (q (q (q (w 0xdf4233847b089e 0x1cf41f684a3093a 0x125c04283010212 0x2743a381bf02ea) (w 0xde0768516805f 0x113423f803301a5 0x2019c47908ea 0x342a44049820a)) (q (w 0x1e0c33e8249072a 0x57c39d80a50056 0x11fc36b820b0126 0x158c1a1847509ae) (w 0x9a437881f3044a 0x6fc02481af004e 0x1d1c04280e50196 0x40ba8497003a))) (q (q (w 0x4065802506ee 0xb400b8022801b 0x10c0ab85df04fa 0x2941248544802f) (w 0x82c049815f0e76 0x158c23a847f0dae 0x1bc4135822503e6 0xf342c381af04d2)) (q (w 0x5a011c1bf078a 0x1d1c0ba849701ca 0x63400d4017803a 0x21401980390312) (w 0x12a4102401b837e 0xdc408080db01c6 0x161c01781af0cbe 0x5c2e780950036)))) (q (q (q (w 0x21407280cb0046 0x5d424b801d0e8e 0x5e00683770002 0xdc0c282d109e9) (w 0x16ac1e68587035e 0x3941bb800d002e 0x17e2000c0470002 0x408a40098012)) (q (w 0x3634a85868003 0x57200bc1af00fd 0x8e2c3801b835e 0x5a000c0010d49) (w 0x6bc00d81730056 0x454204800107aa 0x45200dc3770012 0x6c3a34025808e))) (q (q (w 0xd241b2401b803a 0x11e423d865b02c2 0x7cc21386070ed2 0x50c09182470d2a) (w 0xf540d7878f0276 0x4540048047078a 0x9e1bb825f0056 0xcf4237802d0305)) (q (w 0x11c2016c36d0c0e 0xb43c9812f0756 0x6bc213836d0a7a 0x43c08583c507aa) (w 0x2408a80270002 0x2626583770036 0x161a00dc1490b0d 0x59c2c34027832e)))))) (q (q (q (q (q (w 0xbe0278586805b 0x161a019c18f0b0d 0x7142c340378ece 0x10e3bc85868073) (w 0x161a024c54d0b0d 0x19442c3404f814a 0x15e119858680a7 0x161a02cc1d50b0d)) (q (w 0x76c2c3405d895a 0x196201858680bf 0x161a038c55f0b0d 0x52c2c3407b8282) (w 0x1fe051858680fb 0x161a044c1110b0d 0x1ac2c3408b824a 0x23608d858680d7))) (q (q (w 0x161a047c1730b0d 0x4e42c340938d92 0x25e3c78586812b 0x161a04cc1910b0d) (w 0x1dd42c3404d809a 0x5e00b85868137 0x22022c0450b0d 0x742d1800981f6)) (q (w 0x2600e80090e8a 0x8c04780c1002d 0x44c1bb85dd064a 0x628780090002) (w 0x261c1837d07d1 0x67200bc00102c5 0x760fb853d02a6 0x3f402980bb0111)))) (q (q (q (w 0x26c050402382ea 0x1fc03c808101ba 0x1dc1a0806680a7 0x3f4011831b0dd6) (w 0x16f2011c17501ca 0xbc0a340118022 0x1e43728092805f 0x401780e101be)) (q (w 0x4162406781ca 0x784098803a80ef 0x2c352403b868a 0x1f7c03040798002) (w 0x1860b483c50b2e 0x196c0b083490e71 0x4ec3b4847908f6 0x109c1bb802b012e))) (q (q (w 0x6203fc07703ee 0x54414582a10026 0x241fb83610e72 0x18bc32d81610ca6) (w 0x12342478669098a 0x67c12e84870916 0xe340df852f00fe 0x109c08a84cb03ee)) (q (w 0x105424b401380ee 0x4e23781150026 0x37c03484530125 0x3940ba802f01c2) (w 0x78c00080790026 0x125c02980288027 0xfc01e83010832 0x660f1810d05ba))))) (q (q (q (q (w 0xa60fb800100c1 0x89429580810069 0x9dc00e8137078a 0xec0fe849700d6) (w 0x64014834503c2 0x4a41bb802b03ee 0x1dc213801300f2 0x64011401d88de)) (q (w 0x74237811503ee 0x78c213801300f2 0x1774012837700ee 0x19a009c1150812) (w 0x4f40c240198d96 0xc1c031401d85a2 0x7c363822b0546 0x47423783f50906))) (q (q (w 0x1da436b80310012 0x19a423e84c509be 0x19b42438489010e 0x1b2c11481bf0e46) (w 0x4c1b68175092e 0xdb2004c42700ee 0x2443e940138026 0x6401780df08ea)) (q (w 0x4400982290d4a 0x2407280ff002e 0x45402380010016 0x45400480468017) (w 0x140c081852a8013 0x13e4081851c8023 0x741628011078a 0x394005800106ee)))) (q (q (q (w 0x45420485dd0012 0x2600e80f28003 0x45400084170e8d 0xe403982a68003) (w 0x2e00083550446 0x2008c1c30001 0x8ec0004013847a 0x6605c8000802f)) (q (w 0x200ec0b70001 0x2cc000401f815a 0x9605580008047 0x2014c0af0001) (w 0x87c000402b8152 0xc610e8000805f 0x201ac2230001 0xb40004015802a))) (q (q (w 0xe610a8000805b 0x201dc0430001 0x1df4000403d8c16 0x10e02b8000807f) (w 0x2029c51f0001 0xa0c000405780ca 0x18e03e800080c3 0x2032c3550001)) (q (w 0xc00040678116 0x1a604a80008007 0xcba000c17f0001 0x35414f84cf039a) (w 0x1ae016801303c2 0xa02039c1f70325 0xb4035829f007a 0x1c2411f403d83c2)))))))))) (q (q (q (w 0x3940044077819e 0x18403280828013 0x18c02c803080f3 0x43ce806901aa) (w 0x16600a8377022a 0x14ec2de84af0961 0x1cdc0d186250b8e 0x154c36080f680c7)) (q (w 0x1174020846f00c6 0x8943f283950722 0x16f40f781f080c7 0x14c429c407d8b8e) (w 0x126203fc5a50b4e 0x10541404081899e 0x1f2041c02d022a 0x136c02284a30132))) (w 0xcc0b585eb0cee 0x1a9403f808500c6 0x20406a8017044a 0x19c497002a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980435137),(1,8523359626942741372974),(2,86871284777103),(3,98967590600839),(4,8892344059007882084385),(5,8080493652885789106222),(6,1085473625686343726),(7,1042382087327481035551121268767),(8,12148170899),(9,16980091061),(10,11611234350),(11,12685058205),(12,14698111115),(13,127004801294382),(14,14698111123),(15,14698127515),(17,10671579275),(18,10537361547),(19,96768433111086),(20,10671579283),(21,10537361555),(22,11476754478),(23,12617859226),(24,12617924762),(25,1544941102841162151249872631607430819278607546488667357216),(26,11946770586),(27,657603620183785518),(28,12684976283),(29,103365905563694),(30,42041866001032965615006407350553567278),(31,139100369076378),(33,986385086827159598),(34,74962292894414048764092431),(35,1892466),(36,792727003308638254),(37,26296202859673312393682958),(38,1085458779393286190),(39,810744701494034478),(40,138548934844507),(41,139104060088490),(43,1135039612819210286),(44,106114348957742),(46,1040428280677720110),(47,8892371099301103083566),(48,1139510772894089331),(50,12148097178),(51,94018043166766),(52,132504104468526),(53,42041866001032964692669203665075986478),(54,138548934615101),(55,139103322218696),(56,1085494515199189038),(57,299601136580988802734108131342),(58,1139543210299138205),(59,86444911365854993513177114),(60,76471273511705928640184435),(61,1085466478256726062),(64,1135039612752044078),(65,8080444104493258137646),(70,1040424983082360878),(76,1072106246840982281625681518614),(83,132503030833198),(102,1288116356994252822),(106,98967590625448),(107,123709890977992),(116,1008911880251736097),(120,11806780964827048632352),(138,230),(147,1085491220020134100),(148,1859699),(149,277330306866150144393750085666),(150,95117554827398),(158,132503030603822),(159,117659959279639),(186,215),(192,11806461178467179749408),(208,1049465718582886446),(224,123158188507169),(269,626472622171535567917967384691),(316,1135039612752502985),(323,8560329705973458714759),(339,120410617364618),(348,96768432914478),(354,1572928),(371,1139531664017686696),(391,299616249482075199291347124249),(402,132504104607790),(413,26296202859679909463449626),(438,2064508),(443,240),(452,36574286205931623916429337),(489,132506252378321),(501,13651113095329869389874),(524,1785946),(539,24),(559,10589548091076791107616),(563,3547423),(567,2031736),(577,14020088512500852293692),(583,3547457),(587,1753174),(606,1135039612819472587),(621,12617969311018801094687),(623,3416445),(624,1008911880251637793),(628,93469629595694),(647,249),(710,1085495067505336465),(728,12987052816778924843040),(750,47),(786,3383583),(791,3449209),(827,26599578134303431016497166),(850,1294366),(853,8265123215508995563547),(879,127558852591782),(891,11806479192865420607517),(931,1490998),(1010,1135039612819316912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520702,get4 s2520702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x19dc24780f10089 0x136c04283910946 0xcbc1808747097a 0x9e41e980d7024e) (w 0xb6c16f84970066 0xa9c03582d50106 0xb400a8377022a 0xb602c82250d4a)) (q (w 0xfc20a805f01a9 0x1442414033802a 0x122426f841906da 0x11bc01fc2c50302) (w 0x89401680170e8e 0x20406a80590062 0x4541bb81290066 0x1b401f4017802a))) (q (q (w 0xc61cd8286805b 0xcec25c85b10d55 0x21416281f70132 0x1d43a3846f0d4a) (w 0x19c00d803100de 0x35417380110666 0x105424b805f007a 0x4a400a8377022a)) (q (w 0xce00b81bd00b2 0x26426483eb0831 0x1a943a3808503ee 0x1641b683f5058a) (w 0x125c237801b037a 0x440418067082a 0x4541bb808101aa 0x460198017002a)))) (q (q (q (w 0x39403480090381 0xd2008c3770022 0x4401a401780f2 0x1ec0d087e48067) (w 0x1c400b802f00ca 0xddc01981150022 0x1d1c016846e8023 0x7dc0254017858a)) (q (w 0x4540088046805b 0x135c23380cc8023 0x11bc1b683f50842 0x15c0f9813f072a) (w 0x86c0488325001a 0x5420a805f01aa 0x19c00d80310072 0xddc0948011003a))) (q (q (w 0x14d4095400d822a 0x1bdc12e83070842 0x3c0c083f5045e 0xdb4317848703ee) (w 0x18943a3846f058a 0x3e352807708c6 0x3540e7821b001a 0xc4026849700be)) (q (w 0x74033801b082a 0x24408a838d003e 0x4a40088039002a 0x10da006c377079e) (w 0x125c3528419061e 0x244006817508de 0x174033400d8022 0x3a4270802b027a))))) (q (q (q (q (w 0x3407280690012 0x11c008811506ee 0x15401b400d822a 0xec009804e805f) (w 0xf5c029800e8027 0x13a424b80210dbe 0x1c00d8415039e 0xc9409e80a7005e)) (q (w 0x7c00e80190086 0xf3c0088091071a 0x454006837700e2 0x1a9422f8076800f) (w 0x67c09e8497058a 0x40308013082a 0xddc03880110122 0x1632000c115001a))) (q (q (w 0xae40d0806900b6 0xb1401686a4801f 0x1d1c0ba8497001e 0x4ec020846f000a) (w 0x45401382b90092 0x161bb800d0022 0x10423780730e8d 0xbc00d84e9058a)) (q (w 0x1a9400b802b004a 0x140cf8325027a 0x4541bb80070002 0x600680110122) (w 0x122002c00909c1 0x14074813d0056 0x3941bb80690012 0x11c00680110002)))) (q (q (w 0x102408a8417022a 0x2340964001822a 0xa40118115002a 0xe2421b40058002) (w 0x1d1c1b6841907ea 0x11bc03084970016 0x143c0ba8003002a 0x5d408a8003000a)) (q (w 0x105c08a80470002 0x5dd022a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h95 h97 h103 h117 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2520702 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1425,Z3010,Z4140⟩,⟨Z522,Z1746,Z3595,Z522⟩,⟨Z793,Z2223,Z3912,Z793⟩,⟨(R u82 Z1119 82),(R u34 (R u18 Z2560 18) 34),Z4016,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1498 u125 125),(R (R Z3093 u59 59) u64 64),Z4167⟩,⟨Z645,(R u34 Z1916 34),Z3722,Z645⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2297 u47 47) u61 61),(R Z3930 u76 76),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1202,Z2691,Z4044,Z1202⟩⟩,⟨⟨Z300,Z1535,(R (R Z3227 u125 125) u128 128),Z300⟩,⟨Z701,Z2020,Z3799,Z701⟩,⟨Z948,Z2356,Z3952,Z948⟩,⟨Z1262,(R u63 (R u55 Z2815 55) 63),(R Z4074 u117 117),Z1262⟩⟩,⟨⟨(R u1 Z411 1),Z1644,Z3462,(R u1 Z411 1)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z2112 u97 97),Z3875,(R (R Z775 u95 95) u111 111)⟩,⟨Z1038,(R (R Z2458 u47 47) u64 64),(R Z3976 u117 117),Z1038⟩,⟨(R u82 Z1332 82),(R Z2911 u128 128),(R Z4113 u103 103),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1447,(R u127 (R u123 Z3049 123) 127),Z4148⟩,⟨(R Z560 u76 76),(R (R Z1794 u97 97) u103 103),Z3615,(R Z560 u76 76)⟩,⟨Z797,Z2233,Z3917,Z797⟩,⟨(R u55 Z1142 55),(R u98 (R u82 Z2586 82) 98),Z4024,(R u55 Z1142 55)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1504,(R u123 Z3106 123),(R (R Z188 u66 66) u76 76)⟩,⟨Z650,(R u98 Z1937 98),Z3739,Z650⟩,⟨(R u82 (R u65 Z866 65) 82),Z2309,(R Z3934 u76 76),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1213,(R u55 Z2713 55),Z4050,Z1213⟩⟩,⟨⟨Z320,Z1540,Z3327,Z320⟩,⟨Z721,Z2051,Z3841,Z721⟩,⟨Z962,Z2361,Z3959,Z962⟩,⟨Z1280,(R u63 (R u55 Z2823 55) 63),(R Z4079 u103 103),Z1280⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1656 u95 95) u128 128),Z3488,(R u65 Z443 65)⟩,⟨Z780,(R u34 Z2135 34),Z3881,Z780⟩,⟨(R Z1071 u117 117),Z2474,Z3982,(R Z1071 u117 117)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2934 u59 59) u61 61),(R Z4119 u117 117),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1473 u31 31) u61 61),(R u127 (R u123 Z3056 123) 127),Z4154⟩,⟨Z618,(R u98 Z1826 98),Z3620,Z618⟩,⟨Z812,Z2261,(R Z3921 u76 76),Z812⟩,⟨Z1158,(R u123 Z2629 123),Z4030,Z1158⟩⟩,⟨⟨(R u1 Z211 1),Z1516,(R (R Z3199 u61 61) u64 64),(R u1 Z211 1)⟩,⟨Z657,(R u98 Z1948 98),Z3759,Z657⟩,⟨(R u82 Z907 82),(R (R Z2328 u111 111) u125 125),(R Z3939 u76 76),(R u82 Z907 82)⟩,⟨Z1218,Z2793,Z4059,Z1218⟩⟩,⟨⟨Z340,Z1546,Z3341,Z340⟩,⟨(R (R Z749 u31 31) u47 47),Z2057,Z3860,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z974 18),Z2368,Z3965,(R u18 Z974 18)⟩,⟨(R u18 Z1296 18),(R u55 Z2865 55),(R Z4105 u103 103),(R u18 Z1296 18)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),Z3521,(R u65 Z450 65)⟩,⟨Z784,(R u98 Z2154 98),Z3899,Z784⟩,⟨(R u18 Z1087 18),(R (R Z2484 u111 111) u128 128),Z3998,(R u18 Z1087 18)⟩,⟨(R Z1388 u95 95),(R Z2963 u125 125),(R Z4128 u117 117),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1494 u95 95),(R u127 (R u123 Z3063 123) 127),(R Z4158 u117 117)⟩,⟨Z630,(R u98 Z1839 98),Z3642,Z630⟩,⟨Z823,(R Z2272 u76 76),(R Z3925 u76 76),Z823⟩,⟨(R (R Z1179 u95 95) u119 119),Z2678,Z4035,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1530,Z3223,(R u65 Z237 65)⟩,⟨Z664,(R u55 Z1974 55),Z3764,Z664⟩,⟨(R u82 (R Z916 u66 66) 82),Z2339,Z3944,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1226,(R Z2804 u117 117),(R Z4067 u103 103),Z1226⟩⟩,⟨⟨Z383,(R (R Z1629 u31 31) u64 64),Z3437,Z383⟩,⟨Z755,Z2091,Z3866,Z755⟩,⟨(R u82 Z1007 82),Z2374,Z3971,(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),(R (R Z2906 u119 119) u128 128),(R (R Z4109 u103 103) u117 117),(R u82 Z1323 82)⟩⟩,⟨⟨Z512,(R u98 Z1737 98),Z3578,Z512⟩,⟨Z789,Z2170,(R Z3906 u103 103),Z789⟩,⟨(R u82 Z1108 82),(R (R Z2537 u97 97) u117 117),(R Z4008 u117 117),(R u82 Z1108 82)⟩,⟨Z1403,Z2992,(R Z4136 u117 117),Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1433,Z3013,(R Z4143 u117 117)⟩,⟨Z530,Z1763,Z3596,Z530⟩,⟨Z794,Z2229,(R Z3913 u117 117),Z794⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2561 18) 34),Z4017,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1499 u95 95) u125 125),(R (R Z3094 u59 59) u64 64),(R u65 Z128 65)⟩,⟨Z646,(R u34 Z1922 34),Z3724,Z646⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2299 u47 47) u61 61),(R Z3931 u76 76),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1210,Z2697,(R Z4045 u117 117),Z1210⟩⟩,⟨⟨Z308,Z1536,(R Z3229 u128 128),Z308⟩,⟨Z705,Z2021,Z3813,Z705⟩,⟨Z950,Z2357,Z3955,Z950⟩,⟨Z1267,(R u63 (R u55 Z2817 55) 63),Z4075,Z1267⟩⟩,⟨⟨(R u1 Z424 1),Z1646,Z3463,(R u1 Z424 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2114 u97 97),Z3876,(R (R Z776 u95 95) u111 111)⟩,⟨Z1046,(R (R Z2459 u47 47) u64 64),Z3977,Z1046⟩,⟨Z1341,Z2912,Z4114,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1469 u31 31) u61 61),(R u127 (R u123 Z3050 123) 127),Z4150⟩,⟨(R Z562 u76 76),(R u34 Z1811 34),Z3616,(R Z562 u76 76)⟩,⟨Z806,Z2242,(R Z3918 u76 76),Z806⟩,⟨(R u55 Z1145 55),(R u98 (R u82 Z2587 82) 98),Z4025,(R u55 Z1145 55)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1510,(R Z3123 u128 128),(R (R Z191 u66 66) u76 76)⟩,⟨Z652,(R u98 Z1942 98),Z3741,Z652⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2323 u111 111) u125 125),(R (R Z3935 u76 76) u117 117),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1215,Z2753,(R Z4053 u103 103),Z1215⟩⟩,⟨⟨Z323,Z1541,Z3333,Z323⟩,⟨Z724,Z2053,Z3854,Z724⟩,⟨Z967,Z2363,Z3960,Z967⟩,⟨Z1285,(R u63 (R u55 Z2824 55) 63),(R Z4093 u117 117),Z1285⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1657 u95 95) u128 128),Z3489,(R u65 Z446 65)⟩,⟨Z781,(R u98 Z2145 98),(R Z3895 u76 76),Z781⟩,⟨(R Z1072 u117 117),Z2476,Z3988,(R Z1072 u117 117)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2935 u59 59) u61 61),Z4122,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1478,(R u127 (R u123 Z3057 123) 127),Z4155⟩,⟨Z621,(R u98 Z1836 98),Z3632,Z621⟩,⟨Z813,Z2266,(R Z3922 u76 76),Z813⟩,⟨Z1161,(R Z2643 u119 119),Z4032,Z1161⟩⟩,⟨⟨(R u65 Z231 65),Z1527,(R (R Z3200 u61 61) u64 64),(R u65 Z231 65)⟩,⟨Z658,(R u55 Z1961 55),Z3760,Z658⟩,⟨(R u82 Z910 82),Z2329,Z3940,(R u82 Z910 82)⟩,⟨Z1223,Z2794,(R Z4060 u117 117),Z1223⟩⟩,⟨⟨Z343,Z1551,Z3385,Z343⟩,⟨(R (R Z750 u31 31) u47 47),(R Z2059 u103 103),Z3861,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z983 18),Z2369,Z3966,(R u18 Z983 18)⟩,⟨(R u18 Z1299 18),(R u55 Z2866 55),(R Z4106 u103 103),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),Z3572,(R u65 Z452 65)⟩,⟨Z785,(R u98 Z2157 98),Z3901,Z785⟩,⟨(R u18 Z1089 18),(R (R Z2485 u111 111) u128 128),Z4000,(R u18 Z1089 18)⟩,⟨Z1394,Z2965,Z4131,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1495 u95 95) u125 125),(R u123 Z3068 123),(R Z4159 u117 117)⟩,⟨Z632,Z1850,Z3716,Z632⟩,⟨(R Z825 u76 76),(R Z2273 u76 76),(R Z3926 u76 76),(R Z825 u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2679,(R Z4038 u103 103),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1532,(R (R Z3224 u125 125) u128 128),(R u65 Z238 65)⟩,⟨Z669,(R u55 Z1977 55),Z3765,Z669⟩,⟨Z917,Z2341,Z3946,Z917⟩,⟨Z1228,(R u63 (R u55 Z2808 55) 63),Z4069,Z1228⟩⟩,⟨⟨Z388,(R (R Z1630 u31 31) u64 64),Z3439,Z388⟩,⟨(R Z771 u95 95),Z2097,Z3868,(R Z771 u95 95)⟩,⟨(R u82 Z1008 82),Z2375,Z3972,(R u82 Z1008 82)⟩,⟨(R u82 Z1325 82),(R (R Z2907 u119 119) u128 128),(R Z4110 u103 103),(R u82 Z1325 82)⟩⟩,⟨⟨Z513,(R u98 Z1739 98),Z3579,Z513⟩,⟨Z790,(R (R Z2193 u47 47) u59 59),Z3908,Z790⟩,⟨(R u82 Z1109 82),(R (R Z2539 u97 97) u117 117),Z4010,(R u82 Z1109 82)⟩,⟨Z1404,Z2997,Z4137,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1438,Z3015,(R Z4144 u117 117)⟩,⟨Z531,Z1769,Z3613,Z531⟩,⟨Z795,Z2230,Z3914,Z795⟩,⟨Z1129,(R u98 (R u82 Z2577 82) 98),Z4019,Z1129⟩⟩,⟨⟨(R u65 Z129 65),Z1500,(R (R Z3096 u59 59) u64 64),(R u65 Z129 65)⟩,⟨Z647,(R u98 Z1932 98),Z3733,Z647⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2300 u47 47) u61 61),(R Z3932 u76 76),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1211,Z2699,Z4048,Z1211⟩⟩,⟨⟨Z309,Z1538,Z3317,Z309⟩,⟨Z719,Z2029,Z3833,Z719⟩,⟨Z960,Z2358,(R Z3956 u117 117),Z960⟩,⟨Z1268,(R u63 (R u55 Z2820 55) 63),Z4077,Z1268⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1654 u95 95) u128 128),Z3465,(R u1 Z426 1)⟩,⟨Z777,(R u34 Z2122 34),Z3878,Z777⟩,⟨Z1051,(R (R Z2460 u47 47) u64 64),Z3979,Z1051⟩,⟨(R (R Z1363 u31 31) u59 59),Z2922,Z4115,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1470 u31 31) u61 61),(R u127 (R u123 Z3051 123) 127),Z4152⟩,⟨Z588,(R u34 Z1812 34),Z3618,Z588⟩,⟨Z807,Z2250,(R Z3919 u76 76),Z807⟩,⟨(R u55 Z1148 55),Z2594,Z4027,(R u55 Z1148 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1513,Z3177,(R u1 Z205 1)⟩,⟨Z654,(R u98 Z1943 98),Z3756,Z654⟩,⟨(R u82 Z902 82),(R (R Z2325 u111 111) u125 125),(R Z3936 u76 76),(R u82 Z902 82)⟩,⟨Z1216,Z2762,Z4054,Z1216⟩⟩,⟨⟨Z332,Z1542,Z3337,Z332⟩,⟨(R (R Z747 u31 31) u47 47),Z2054,Z3858,(R (R Z747 u31 31) u47 47)⟩,⟨Z970,Z2365,Z3962,Z970⟩,⟨Z1286,(R u63 (R u55 Z2826 55) 63),(R Z4103 u103 103),Z1286⟩⟩,⟨⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),Z3491,(R u65 Z447 65)⟩,⟨Z782,(R u98 Z2148 98),Z3896,Z782⟩,⟨(R Z1074 u117 117),Z2479,(R Z3993 u103 103),(R Z1074 u117 117)⟩,⟨Z1369,(R (R Z2938 u59 59) u61 61),Z4123,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1481,(R u127 (R u123 Z3061 123) 127),Z4156⟩,⟨Z622,(R u98 Z1837 98),Z3639,Z622⟩,⟨Z817,Z2270,(R Z3923 u76 76),Z817⟩,⟨Z1167,Z2647,Z4033,Z1167⟩⟩,⟨⟨(R u65 Z232 65),Z1528,(R (R Z3201 u61 61) u64 64),(R u65 Z232 65)⟩,⟨Z660,(R u55 Z1964 55),Z3762,Z660⟩,⟨(R u82 Z912 82),Z2332,Z3941,(R u82 Z912 82)⟩,⟨Z1224,Z2795,Z4063,Z1224⟩⟩,⟨⟨(R Z348 u103 103),Z1552,Z3412,(R Z348 u103 103)⟩,⟨Z751,Z2064,Z3863,Z751⟩,⟨(R u82 Z998 82),Z2370,(R Z3969 u103 103),(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),(R u55 Z2869 55),(R Z4107 u103 103),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z484 u2 2),(R u98 Z1735 98),Z3574,(R Z484 u2 2)⟩,⟨Z786,(R u98 Z2158 98),Z3902,Z786⟩,⟨(R u82 Z1103 82),(R (R Z2486 u111 111) u128 128),Z4006,(R u82 Z1103 82)⟩,⟨Z1400,Z2966,Z4132,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1496 u95 95) u125 125),Z3071,(R Z4160 u117 117)⟩,⟨Z634,Z1866,Z3718,Z634⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2274 u76 76),(R (R Z3928 u76 76) u103 103),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2680,Z4039,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1533,(R (R Z3225 u125 125) u128 128),(R u65 Z239 65)⟩,⟨Z671,Z2011,Z3769,Z671⟩,⟨Z922,Z2343,(R Z3949 u103 103),Z922⟩,⟨Z1235,(R u63 (R u55 Z2811 55) 63),Z4070,Z1235⟩⟩,⟨⟨Z400,(R (R Z1631 u31 31) u64 64),Z3445,Z400⟩,⟨(R (R Z773 u95 95) u111 111),Z2102,Z3873,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1011 82),Z2377,Z3974,(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),(R (R Z2909 u119 119) u128 128),(R Z4111 u103 103),(R u82 Z1329 82)⟩⟩,⟨⟨Z518,(R u98 Z1742 98),Z3589,Z518⟩,⟨Z791,(R (R Z2195 u47 47) u59 59),Z3909,Z791⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2551 18) 34),Z4012,(R u82 Z1113 82)⟩,⟨Z1413,Z2998,Z4138,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1444 u76 76),(R u127 (R u123 Z3045 123) 127),Z4146⟩,⟨Z532,Z1782,Z3614,Z532⟩,⟨Z796,Z2231,Z3916,Z796⟩,⟨Z1130,(R u98 (R u82 Z2583 82) 98),(R Z4022 u103 103),Z1130⟩⟩,⟨⟨Z159,Z1503,(R u123 Z3101 123),Z159⟩,⟨Z648,(R u98 Z1936 98),Z3735,Z648⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2302 u47 47) u61 61),(R Z3933 u76 76),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1212,(R u55 Z2701 55),Z4049,Z1212⟩⟩,⟨⟨Z310,Z1539,Z3321,Z310⟩,⟨Z720,Z2031,Z3840,Z720⟩,⟨Z961,Z2359,Z3958,Z961⟩,⟨Z1273,(R u63 (R u55 Z2821 55) 63),Z4078,Z1273⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1655 u95 95) u128 128),Z3467,(R u65 Z434 65)⟩,⟨Z778,(R u34 Z2126 34),Z3879,Z778⟩,⟨Z1063,Z2472,Z3980,Z1063⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2933 u59 59) u61 61),Z4118,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1471 u31 31) u61 61),(R u127 (R u123 Z3055 123) 127),(R Z4153 u117 117)⟩,⟨Z590,(R u34 Z1813 34),Z3619,Z590⟩,⟨Z811,Z2254,(R Z3920 u76 76),Z811⟩,⟨Z1156,(R u55 Z2601 55),(R Z4029 u117 117),Z1156⟩⟩,⟨⟨(R u1 Z207 1),Z1515,(R (R Z3198 u61 61) u64 64),(R u1 Z207 1)⟩,⟨Z656,(R u98 Z1944 98),Z3758,Z656⟩,⟨(R u82 Z906 82),(R (R Z2326 u111 111) u125 125),(R Z3938 u76 76),(R u82 Z906 82)⟩,⟨Z1217,Z2776,Z4056,Z1217⟩⟩,⟨⟨Z334,Z1545,Z3339,Z334⟩,⟨(R (R Z748 u31 31) u47 47),Z2056,Z3859,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z972 18),Z2367,Z3964,(R u18 Z972 18)⟩,⟨Z1288,Z2859,(R Z4104 u103 103),Z1288⟩⟩,⟨⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),Z3498,(R u65 Z449 65)⟩,⟨Z783,(R u98 Z2151 98),Z3897,Z783⟩,⟨(R u18 Z1081 18),(R (R Z2482 u111 111) u128 128),(R Z3994 u103 103),(R u18 Z1081 18)⟩,⟨(R u123 Z1371 123),(R u123 Z2942 123),Z4124,(R u123 Z1371 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1490,(R u127 (R u123 Z3062 123) 127),Z4157⟩,⟨Z628,(R u98 Z1838 98),Z3641,Z628⟩,⟨Z819,(R Z2271 u76 76),(R Z3924 u76 76),Z819⟩,⟨(R (R Z1177 u95 95) u119 119),Z2670,Z4034,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1529,Z3221,(R u65 Z233 65)⟩,⟨Z663,(R u55 Z1968 55),Z3763,Z663⟩,⟨(R u82 Z914 82),Z2333,Z3942,(R u82 Z914 82)⟩,⟨Z1225,(R Z2802 u117 117),Z4064,Z1225⟩⟩,⟨⟨Z363,(R (R Z1628 u31 31) u64 64),Z3434,Z363⟩,⟨Z752,Z2076,Z3864,Z752⟩,⟨(R u82 Z1000 82),Z2371,Z3970,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z2898,(R Z4108 u103 103),(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R u98 Z1736 98),Z3575,(R (R Z509 u66 66) u76 76)⟩,⟨Z787,(R u98 Z2160 98),Z3903,Z787⟩,⟨(R u82 Z1107 82),Z2511,(R Z4007 u117 117),(R u82 Z1107 82)⟩,⟨Z1401,Z2968,Z4135,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1497 u95 95) u125 125),(R (R Z3092 u59 59) u64 64),(R Z4161 u117 117)⟩,⟨Z643,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3719,Z643⟩,⟨(R u18 (R u1 Z836 1) 18),Z2276,(R Z3929 u76 76),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,Z2690,Z4041,Z1182⟩⟩,⟨⟨(R Z296 u66 66),Z1534,(R (R Z3226 u125 125) u128 128),(R Z296 u66 66)⟩,⟨Z678,Z2019,Z3794,Z678⟩,⟨Z940,Z2345,Z3951,Z940⟩,⟨Z1248,(R u63 (R u55 Z2814 55) 63),Z4072,Z1248⟩⟩,⟨⟨Z403,Z1643,Z3460,Z403⟩,⟨(R (R Z774 u95 95) u111 111),Z2103,Z3874,(R (R Z774 u95 95) u111 111)⟩,⟨Z1023,Z2435,Z3975,Z1023⟩,⟨(R u82 Z1331 82),(R (R Z2910 u119 119) u128 128),(R Z4112 u103 103),(R u82 Z1331 82)⟩⟩,⟨⟨Z519,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3591,Z519⟩,⟨Z792,(R (R Z2196 u47 47) u59 59),Z3911,Z792⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2557 18) 34),Z4014,(R u82 Z1115 82)⟩,⟨Z1421,Z3003,Z4139,Z1421⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
